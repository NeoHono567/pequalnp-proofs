import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101031__k9

-- The base lower bound is adapted from PEqualNP/Outside/V_meta_71652__k8.lean.
-- The restriction lemma is adapted from PEqualNP/Outside/V_meta_70877__k7.lean.
-- Both source files are distributed under the repository's Apache-2.0 license.

namespace Base

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

lemma wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

lemma wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w =
        wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

lemma length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

lemma getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

lemma getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

lemma getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def depGate {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

lemma mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

lemma mem_depGate {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ depGate L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def depsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [depGate L g]) L

lemma depsFrom_append {n : ℕ} (gs gs' : List Gate) (L : List (Finset (Fin n))) :
    depsFrom (gs ++ gs') L = depsFrom gs' (depsFrom gs L) := by
  simp [depsFrom, List.foldl_append]

lemma length_depsFrom {n : ℕ} (gs : List Gate) : ∀ L : List (Finset (Fin n)),
    (depsFrom gs L).length = L.length + gs.length := by
  induction gs with
  | nil => intro L; simp [depsFrom]
  | cons g gs ih =>
    intro L
    have : depsFrom (g :: gs) L = depsFrom gs (L ++ [depGate L g]) := rfl
    rw [this, ih]; simp; omega

def initDeps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

lemma agree_step {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (depsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [depGate L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_depGate L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

lemma agree_init {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (initDeps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [initDeps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [initDeps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

lemma normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

lemma normGate_ok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate]

lemma wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w =
        wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpGate (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

lemma simpGate_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simpGate op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simpGate] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simpAnd, Ok]
    subst g; simp
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simpOr, Ok]
    subst g; simp
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp_all [simpNot, Ok]
    subst g; simp
  · simp at hg
  · simp at hg

lemma simpGate_const_none (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simpGate op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simpGate, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simpGate, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simpGate, simpNot]

def isOr : GateOp → Bool
  | GateOp.or => true
  | _ => false

lemma simpGate_kill_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : Sum.inl (isOr op) ∈ ins) :
    (simpGate op m ins).1 = none ∧ ∃ c, (simpGate op m ins).2 = Sum.inl c := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [isOr, simpGate, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [isOr, simpGate, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [isOr, simpGate, simpNot]

lemma simpGate_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simpGate op w.length ins).1.toList.length) (simpGate op w.length ins).2 ∧
    statVal (wiresFrom (simpGate op w.length ins).1.toList w) (simpGate op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simpGate, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simpGate, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
        simp_all [simpGate, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simpGate, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simpGate, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
        simp_all [simpGate, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simpGate, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simpGate, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simpGate g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simpGate g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

lemma elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

lemma elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

lemma elim_len1 (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

lemma elim_getD_lt (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

lemma opt_toList_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

lemma elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simpGate_ok _ _ _ g' (by simpa using h1)

lemma elim_len_le (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := opt_toList_le (simpGate g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

lemma elim_drops_one (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simpGate g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simpGate_const_none
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simpGate g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len_le n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := opt_toList_le (simpGate g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

lemma statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

lemma statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

lemma elim_inv (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simpGate_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simpGate g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def initStat (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

lemma inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStat n b, []) := by
  refine ⟨by simp [initStat], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStat]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStat]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

lemma ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

lemma deps_avoid_set (n : ℕ) (S : Finset ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, ∀ a ∈ S, a ∉ g.inputs) → (∀ j : ℕ, j ∉ S → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ∉ S → Fin.last n ∉ (depsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [depGate L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_depGate L g _).1 hmem
      exact h a (fun haS => hno g List.mem_cons_self a haS ha) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

lemma initDeps_getD (m j : ℕ) (h : j < m) : (initDeps m).getD j ∅ = {⟨j, h⟩} := by
  simp [initDeps, h]

lemma initDeps_last (n : ℕ) : ∀ j : ℕ, j ≠ n → Fin.last n ∉ (initDeps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (initDeps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := initDeps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [initDeps]; omega)]; simp

lemma split_first_mem {α : Type} (P : α → Prop) [DecidablePred P] :
    ∀ l : List α, (∃ x ∈ l, P x) → ∃ pre x post, l = pre ++ x :: post ∧ (∀ y ∈ pre, ¬ P y) ∧ P x
  | [], h => by obtain ⟨_, hx, _⟩ := h; simp at hx
  | a :: l, h => by
    by_cases ha : P a
    · exact ⟨[], a, l, rfl, fun _ hy => by simp at hy, ha⟩
    · have h' : ∃ x ∈ l, P x := by
        obtain ⟨x, hx, hpx⟩ := h
        rcases List.mem_cons.1 hx with rfl | hx
        · exact absurd hpx ha
        · exact ⟨x, hx, hpx⟩
      obtain ⟨pre, x, post, heq, hpre, hpx⟩ := split_first_mem P l h'
      exact ⟨a :: pre, x, post, by simp [heq], fun y hy => by
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ha
        · exact hpre y hy, hpx⟩

lemma elim1_last (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ s', s' + 1 ≤ s ∧ HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_ok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStat n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact elim_inv n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      statVal (wiresFrom acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false)) = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
    have hlen : acc.2.length + 1 ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_drops_one n n gs (initStat n b, []) hnok (by simp [initStat])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD_lt n n _ gs _ (by simp [initStat])] at hst
          have hb : (initStat n b).getD n (Sum.inl false) = Sum.inl b := getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStat n b, ([] : List Gate))).1 = initStat n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := deps_avoid_set n {n} gs (initDeps (n + 1))
          (fun g hg a ha => by rw [Finset.mem_singleton.1 ha]; exact hread g hg)
          (fun j hj => initDeps_last n j (by simpa using hj)) C.output (by simpa using hout)
        have hag := (agree_step (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_init _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨acc.2.length, hlen, ⟨acc.2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

lemma elim2_last (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc0 : ∃ y y' : Fin n → Bool, f (Fin.snoc y false) ≠ f (Fin.snoc y' false))
    (hnc1 : ∃ y y' : Fin n → Bool, f (Fin.snoc y true) ≠ f (Fin.snoc y' true))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ b : Bool, ∃ s' : ℕ, s' + 2 ≤ s ∧ HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_ok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  have hread : ∃ g ∈ gs, n ∈ g.inputs := by
    by_contra hno
    push Not at hno
    by_cases hout : C.output = n
    · obtain ⟨y, y', hne⟩ := hnc0
      apply hne
      rw [← hevg, ← hevg, hout, ofFn_snoc, ofFn_snoc]
      obtain ⟨t1, ht1, _⟩ := wiresFrom_prefix gs (List.ofFn y ++ [false])
      obtain ⟨t2, ht2, _⟩ := wiresFrom_prefix gs (List.ofFn y' ++ [false])
      have h1 : (List.ofFn y ++ [false] ++ t1).getD n false = false := by
        rw [List.getD_append _ _ _ _ (by simp), getD_snoc_len _ _ _ _ (by simp)]
      have h2 : (List.ofFn y' ++ [false] ++ t2).getD n false = false := by
        rw [List.getD_append _ _ _ _ (by simp), getD_snoc_len _ _ _ _ (by simp)]
      rw [ht1, ht2, h1, h2]
    · obtain ⟨x, hx⟩ := hdep
      apply hx
      have hns := deps_avoid_set n {n} gs (initDeps (n + 1))
        (fun g hg a ha => by rw [Finset.mem_singleton.1 ha]; exact hno g hg)
        (fun j hj => initDeps_last n j (by simpa using hj)) C.output (by simpa using hout)
      have hag := (agree_step (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
        (agree_init _ _)).2.2 C.output (by
          intro k hk
          have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
          simp [Function.update_of_ne this])
      rw [← hevg, ← hevg]
      exact hag
  obtain ⟨pre, g, post, hsplit, hpre_no, hg_in⟩ := split_first_mem (fun g : Gate => n ∈ g.inputs) gs hread
  have hnok_pre : ∀ g' ∈ pre, NOk g' := fun g' hg' => hnok g' (by rw [hsplit]; simp [hg'])
  have hnok_g : NOk g := hnok g (by rw [hsplit]; simp)
  have hnok_post : ∀ g' ∈ post, NOk g' := fun g' hg' => hnok g' (by rw [hsplit]; simp [hg'])
  let b : Bool := isOr g.op
  set acc := elim n gs (initStat n b, []) with hacc
  set acc1 := elim n pre (initStat n b, []) with hacc1
  set acc2 := elimStep n acc1 g with hacc2
  have hacc_eq : acc = elim n post acc2 := by
    rw [hacc, hsplit, elim_append, elim_cons, ← hacc1, ← hacc2]
  have hn_lt1 : n < acc1.1.length := by
    rw [hacc1, elim_len1]; simp [initStat]; omega
  have hn_val1 : acc1.1.getD n (Sum.inl false) = Sum.inl b := by
    rw [hacc1, elim_getD_lt n n _ pre _ (by simp [initStat])]
    exact getD_snoc_len _ _ _ _ (by simp)
  have hkill : (simpGate g.op (n + acc1.2.length)
      (g.inputs.map fun i => acc1.1.getD i (Sum.inl false))).1 = none ∧
      ∃ c, (simpGate g.op (n + acc1.2.length)
      (g.inputs.map fun i => acc1.1.getD i (Sum.inl false))).2 = Sum.inl c := by
    apply simpGate_kill_const
    · exact hnok_g.1.1
    · simpa using hnok_g.1.2
    · intro h; simpa using hnok_g.2 h
    · exact List.mem_map.2 ⟨n, hg_in, hn_val1⟩
  have hacc2_len2 : acc2.2.length = acc1.2.length := by
    show (acc1.2 ++ (simpGate g.op (n + acc1.2.length)
      (g.inputs.map fun i => acc1.1.getD i (Sum.inl false))).1.toList).length = _
    rw [hkill.1]; simp
  have hacc1_le : acc1.2.length ≤ pre.length := by
    have := elim_len_le n pre (initStat n b, [])
    simpa [hacc1] using this
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact elim_inv n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      statVal (wiresFrom acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false)) = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  have hnc_b : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b) := by
    cases hb : b
    · exact hnc0
    · exact hnc1
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc_b
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
    have hlen : acc.2.length + 2 ≤ s := by
      have hglen : pre.length + 1 + post.length = C.gates.length := by
        have h1 : gs.length = C.gates.length := by simp [hgs]
        rw [hsplit, List.length_append, List.length_cons] at h1
        omega
      by_cases hpost_n : ∃ g' ∈ post, n ∈ g'.inputs
      · have hn_lt2 : n < acc2.1.length := by simp [hacc2, elimStep]; omega
        have hn_val2 : acc2.1.getD n (Sum.inl false) = Sum.inl b := by
          simp only [hacc2, elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega), hn_val1]
        have hdrop := elim_drops_one n n post acc2 hnok_post hn_lt2 ⟨b, hn_val2⟩ hpost_n
        rw [← hacc_eq, hacc2_len2] at hdrop
        omega
      · push Not at hpost_n
        set k := acc1.1.length with hk_def
        have hk_val : k = n + 1 + pre.length := by
          rw [hk_def, hacc1, elim_len1]; simp [initStat]
        have hk_lt2 : k < acc2.1.length := by simp [hacc2, elimStep, hk_def]
        have hk_const : ∃ c, acc2.1.getD k (Sum.inl false) = Sum.inl c := by
          obtain ⟨c, hc⟩ := hkill.2
          refine ⟨c, ?_⟩
          simp only [hacc2, elimStep, hk_def]
          rw [getD_snoc_eq, hc]
        have hpost_k : ∃ g' ∈ post, k ∈ g'.inputs := by
          by_contra hno_k
          push Not at hno_k
          have hout_n : C.output ≠ n := by
            intro e
            rw [e, hacc, elim_getD_lt n n _ gs _ (by simp [initStat])] at hst
            have hb : (initStat n b).getD n (Sum.inl false) = Sum.inl b := getD_snoc_len _ _ _ _ (by simp)
            rw [show ((initStat n b, ([] : List Gate))).1 = initStat n b from rfl, hb] at hst
            cases hst
          have hout_k : C.output ≠ k := by
            intro e
            rw [e, hacc_eq, elim_getD_lt n k _ post acc2 hk_lt2] at hst
            obtain ⟨c, hc⟩ := hk_const
            rw [hc] at hst
            cases hst
          obtain ⟨x, hx⟩ := hdep
          apply hx
          have hL1 : ∀ j : ℕ, j ≠ n → Fin.last n ∉ (depsFrom pre (initDeps (n + 1))).getD j ∅ :=
            fun j hj => deps_avoid_set n {n} pre (initDeps (n + 1))
              (fun g' hg' a ha => by rw [Finset.mem_singleton.1 ha]; exact hpre_no g' hg')
              (fun j' hj' => initDeps_last n j' (by simpa using hj')) j (by simpa using hj)
          have hL1_len : (depsFrom pre (initDeps (n + 1))).length = k := by
            rw [length_depsFrom, hk_val]; simp [initDeps]
          have hL2 : ∀ j : ℕ, j ∉ ({n, k} : Finset ℕ) →
              Fin.last n ∉ (depsFrom (pre ++ [g]) (initDeps (n + 1))).getD j ∅ := by
            intro j hj
            rw [depsFrom_append]
            have hj1 : j ≠ n := fun e => hj (by simp [e])
            have hj2 : j ≠ k := fun e => hj (by simp [e])
            have : depsFrom [g] (depsFrom pre (initDeps (n + 1))) =
                depsFrom pre (initDeps (n + 1)) ++ [depGate (depsFrom pre (initDeps (n + 1))) g] := rfl
            rw [this, getD_snoc_ne _ _ _ _ (by omega)]
            exact hL1 j hj1
          have hL3 : Fin.last n ∉ (depsFrom gs (initDeps (n + 1))).getD C.output ∅ := by
            have hgs2 : gs = (pre ++ [g]) ++ post := by rw [hsplit]; simp
            rw [hgs2, depsFrom_append]
            apply deps_avoid_set n {n, k} post _ _ hL2 C.output
            · simp [hout_n, hout_k]
            · intro g' hg' a ha
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha
              rcases ha with rfl | rfl
              · exact hpost_n g' hg'
              · exact hno_k g' hg'
          have hag := (agree_step (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
            (agree_init _ _)).2.2 C.output (by
              intro i hi
              have : i ≠ Fin.last n := fun e => hL3 (e ▸ hi)
              simp [Function.update_of_ne this])
          rw [← hevg, ← hevg]
          exact hag
        have hdrop := elim_drops_one n k post acc2 hnok_post hk_lt2 hk_const hpost_k
        rw [← hacc_eq, hacc2_len2] at hdrop
        omega
    refine ⟨b, acc.2.length, hlen, ⟨acc.2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def rstep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

lemma rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (rstep W g) (rstep W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [rstep]; omega, by simp [rstep]; omega, ?_⟩
  intro w
  simp only [rstep, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

lemma rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl rstep W) ((gs.map (relGate n m π)).foldl rstep W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

lemma rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

lemma relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    exact (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output

def gateTT (op : GateOp) (ins : List ℕ) : ℕ :=
  match op with
  | GateOp.and => ins.foldr Nat.land 255
  | GateOp.or => ins.foldr Nat.lor 0
  | GateOp.not => Nat.xor 255 (ins.headD 0)
  | _ => 0

lemma testBit_land_255 (r : ℕ) (hr : r < 8) : (255 : ℕ).testBit r = true := by
  interval_cases r <;> decide

lemma testBit_gateTT (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (ins : List ℕ) (r : ℕ) (hr : r < 8) :
    (gateTT op ins).testBit r = op.eval (ins.map fun a => a.testBit r) := by
  rcases hop with rfl | rfl | rfl
  · induction ins with
    | nil => simp [gateTT, GateOp.eval, testBit_land_255 r hr]
    | cons a l ih =>
      simp only [gateTT, List.foldr_cons, List.map_cons, GateOp.eval, List.all_cons, id_eq]
      change (a &&& List.foldr Nat.land 255 l).testBit r = _
      rw [Nat.testBit_and]
      exact congrArg (a.testBit r && ·) ih
  · induction ins with
    | nil => simp [gateTT, GateOp.eval]
    | cons a l ih =>
      simp only [gateTT, List.foldr_cons, List.map_cons, GateOp.eval, List.any_cons, id_eq]
      change (a ||| List.foldr Nat.lor 0 l).testBit r = _
      rw [Nat.testBit_or]
      exact congrArg (a.testBit r || ·) ih
  · cases ins with
    | nil => simp [gateTT, GateOp.eval, testBit_land_255 r hr]
    | cons a l =>
      simp only [gateTT, List.headD_cons, List.map_cons, GateOp.eval]
      change (255 ^^^ a).testBit r = _
      rw [Nat.testBit_xor, testBit_land_255 r hr]
      cases a.testBit r <;> rfl

def evalTT (gs : List Gate) (ws : List ℕ) : List ℕ :=
  gs.foldl (fun ws g => ws ++ [gateTT g.op (g.inputs.map fun i => ws.getD i 0)]) ws

lemma evalTT_sound (x : Fin 3 → Bool) (gs : List Gate) :
    ∀ (ws : List ℕ) (wb : List Bool), (∀ g ∈ gs, Ok g) →
      ws.length = wb.length → (∀ i, (ws.getD i 0).testBit (tableIndex x) = wb.getD i false) →
      (evalTT gs ws).length = (wiresFrom gs wb).length ∧
      ∀ i, ((evalTT gs ws).getD i 0).testBit (tableIndex x) = (wiresFrom gs wb).getD i false := by
  induction gs with
  | nil => intro ws wb _ hl h; exact ⟨hl, h⟩
  | cons g gs ih =>
    intro ws wb hok hl h
    have hr : tableIndex x < 8 := by
      have h3 : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
      rw [h3]; generalize x 0 = a; generalize x 1 = b; generalize x 2 = c
      cases a <;> cases b <;> cases c <;> decide
    have hg := hok g List.mem_cons_self
    apply ih (ws ++ [gateTT g.op (g.inputs.map fun i => ws.getD i 0)])
      (wb ++ [g.op.eval (g.inputs.map fun i => wb.getD i false)])
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (by simp [hl])
    intro i
    by_cases hi : i = ws.length
    · subst hi
      rw [getD_snoc_eq, hl, getD_snoc_eq, testBit_gateTT g.op hg.1 _ _ hr, List.map_map]
      congr 1
      apply List.map_congr_left
      intro a _
      exact h a
    · rw [getD_snoc_ne _ _ _ _ hi, getD_snoc_ne _ _ _ _ (by omega)]
      exact h i

lemma evalTT_init (x : Fin 3 → Bool) :
    ∀ i, (([170, 204, 240] : List ℕ).getD i 0).testBit (tableIndex x) = (List.ofFn x).getD i false := by
  have h3 : x = ![x 0, x 1, x 2] := by funext j; fin_cases j <;> rfl
  rw [h3]
  intro i
  by_cases hi : i < 3
  · interval_cases i <;> generalize x 0 = a <;> generalize x 1 = b <;> generalize x 2 = c <;>
      cases a <;> cases b <;> cases c <;> decide
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp

def insSort (v : ℕ) : List ℕ → List ℕ
  | [] => [v]
  | a :: l => if v < a then v :: a :: l else if v = a then a :: l else a :: insSort v l

lemma mem_insSort (v x : ℕ) (l : List ℕ) : x ∈ insSort v l ↔ x = v ∨ x ∈ l := by
  induction l with
  | nil => simp [insSort]
  | cons a l ih =>
    unfold insSort
    split
    · simp
    · split
      · subst_vars; simp
      · simp [ih, or_left_comm]

def nextVals (ws : List ℕ) : List ℕ :=
  (ws.map (Nat.xor 255)) ++
  (ws.flatMap fun a => ws.map fun b => Nat.land a b) ++
  (ws.flatMap fun a => ws.map fun b => Nat.lor a b)

lemma mem_nextVals_not (ws : List ℕ) (a : ℕ) (ha : a ∈ ws) : Nat.xor 255 a ∈ nextVals ws := by
  simp only [nextVals, List.mem_append, List.mem_map]
  exact Or.inl (Or.inl ⟨a, ha, rfl⟩)

lemma mem_nextVals_and (ws : List ℕ) (a b : ℕ) (ha : a ∈ ws) (hb : b ∈ ws) :
    Nat.land a b ∈ nextVals ws := by
  simp only [nextVals, List.mem_append, List.mem_flatMap, List.mem_map]
  exact Or.inl (Or.inr ⟨a, ha, b, hb, rfl⟩)

lemma mem_nextVals_or (ws : List ℕ) (a b : ℕ) (ha : a ∈ ws) (hb : b ∈ ws) :
    Nat.lor a b ∈ nextVals ws := by
  simp only [nextVals, List.mem_append, List.mem_flatMap, List.mem_map]
  exact Or.inr ⟨a, ha, b, hb, rfl⟩

lemma land_255_eq (a : ℕ) (ha : a < 256) : Nat.land a 255 = a := by
  interval_cases a <;> decide

lemma lor_0_eq (a : ℕ) : Nat.lor a 0 = a := by
  change a ||| 0 = a
  simp

lemma land_lt256 (a b : ℕ) (ha : a < 256) : Nat.land a b < 256 := by
  change a &&& b < 2 ^ 8
  rw [Nat.and_comm]
  exact Nat.and_lt_two_pow b (show a < 2 ^ 8 from ha)

lemma lor_lt256 (a b : ℕ) (ha : a < 256) (hb : b < 256) : Nat.lor a b < 256 := by
  change a ||| b < 2 ^ 8
  exact Nat.or_lt_two_pow (show a < 2 ^ 8 from ha) (show b < 2 ^ 8 from hb)

lemma xor255_lt256 (a : ℕ) (ha : a < 256) : Nat.xor 255 a < 256 := by
  change 255 ^^^ a < 2 ^ 8
  exact Nat.xor_lt_two_pow (by omega) (show a < 2 ^ 8 from ha)

lemma getD_mem_of_sub {ws w : List ℕ} (hsub : ∀ x ∈ ws, x ∈ w) (h0 : 0 ∈ w) (i : ℕ) :
    ws.getD i 0 ∈ w := by
  by_cases hi : i < ws.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact hsub _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact h0

lemma gateTT_mem_next (g : Gate) (hg : Ok g) (ws w : List ℕ)
    (hsub : ∀ x ∈ ws, x ∈ w) (h0 : 0 ∈ w) (h255 : 255 ∈ w) (hb : ∀ x ∈ w, x < 256) :
    gateTT g.op (g.inputs.map fun i => ws.getD i 0) ∈ w ∨
    gateTT g.op (g.inputs.map fun i => ws.getD i 0) ∈ nextVals w := by
  rcases hg with ⟨hop, hlen⟩
  rcases hop with h | h | h
  · have : g.op = GateOp.and := h
    rw [this]
    rcases h_in : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · exact Or.inl h255
    · simp only [gateTT, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
      have ha := getD_mem_of_sub hsub h0 a
      rw [land_255_eq _ (hb _ ha)]
      exact Or.inl ha
    · simp only [gateTT, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
      have ha := getD_mem_of_sub hsub h0 a
      have hb' := getD_mem_of_sub hsub h0 b
      rw [land_255_eq _ (hb _ hb')]
      exact Or.inr (mem_nextVals_and w _ _ ha hb')
    · rw [h_in] at hlen; simp at hlen
  · have : g.op = GateOp.or := h
    rw [this]
    rcases h_in : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · exact Or.inl h0
    · simp only [gateTT, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, lor_0_eq]
      exact Or.inl (getD_mem_of_sub hsub h0 a)
    · simp only [gateTT, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, lor_0_eq]
      exact Or.inr (mem_nextVals_or w _ _ (getD_mem_of_sub hsub h0 a) (getD_mem_of_sub hsub h0 b))
    · rw [h_in] at hlen; simp at hlen
  · have : g.op = GateOp.not := h
    rw [this]
    cases g.inputs with
    | nil =>
      simp only [gateTT, List.map_nil, List.headD_nil]
      exact Or.inl h255
    | cons a _ =>
      simp only [gateTT, List.map_cons, List.headD_cons]
      exact Or.inr (mem_nextVals_not w _ (getD_mem_of_sub hsub h0 a))

def reach1 (t : ℕ) (w : List ℕ) : Bool :=
  (t ∈ w) || (w.any fun a => Nat.xor 255 a == t) ||
  (w.any fun a => w.any fun b => (Nat.land a b == t) || (Nat.lor a b == t))

lemma reach1_false_ne (t : ℕ) (w : List ℕ) (hr : reach1 t w = false) :
    t ∉ w ∧ t ∉ nextVals w := by
  simp only [reach1, Bool.or_eq_false_iff, decide_eq_false_iff_not, List.any_eq_false] at hr
  obtain ⟨⟨h1, h2⟩, h3⟩ := hr
  refine ⟨h1, ?_⟩
  simp only [nextVals, List.mem_append, List.mem_map, List.mem_flatMap, not_or, not_exists, not_and]
  refine ⟨⟨fun a ha e => h2 a ha (by subst e; simp),
    fun a ha b hb e => h3 a ha (List.any_eq_true.2 ⟨b, hb, by subst e; simp⟩)⟩,
    fun a ha b hb e => h3 a ha (List.any_eq_true.2 ⟨b, hb, by subst e; simp⟩)⟩

def S0 : List (List ℕ) := [[0,170,204,240,255]]

def S1 : List (List ℕ) :=
  [[0,15,170,204,240,255],
  [0,51,170,204,240,255],
  [0,85,170,204,240,255],
  [0,136,170,204,240,255],
  [0,160,170,204,240,255],
  [0,170,192,204,240,255],
  [0,170,204,238,240,255],
  [0,170,204,240,250,255],
  [0,170,204,240,252,255],
  [0,170,204,240,255]]

def S2 : List (List ℕ) :=
  [[0,3,170,204,240,252,255],
  [0,5,170,204,240,250,255],
  [0,10,15,170,204,240,255],
  [0,12,15,170,204,240,255],
  [0,15,51,170,204,240,255],
  [0,15,85,170,204,240,255],
  [0,15,136,170,204,240,255],
  [0,15,160,170,204,240,255],
  [0,15,170,175,204,240,255],
  [0,15,170,192,204,240,255],
  [0,15,170,204,207,240,255],
  [0,15,170,204,238,240,255],
  [0,15,170,204,240,250,255],
  [0,15,170,204,240,252,255],
  [0,15,170,204,240,255],
  [0,17,170,204,238,240,255],
  [0,34,51,170,204,240,255],
  [0,48,51,170,204,240,255],
  [0,51,85,170,204,240,255],
  [0,51,136,170,204,240,255],
  [0,51,160,170,204,240,255],
  [0,51,170,187,204,240,255],
  [0,51,170,192,204,240,255],
  [0,51,170,204,238,240,255],
  [0,51,170,204,240,243,255],
  [0,51,170,204,240,250,255],
  [0,51,170,204,240,252,255],
  [0,51,170,204,240,255],
  [0,63,170,192,204,240,255],
  [0,68,85,170,204,240,255],
  [0,80,85,170,204,240,255],
  [0,85,136,170,204,240,255],
  [0,85,160,170,204,240,255],
  [0,85,170,192,204,240,255],
  [0,85,170,204,221,240,255],
  [0,85,170,204,238,240,255],
  [0,85,170,204,240,245,255],
  [0,85,170,204,240,250,255],
  [0,85,170,204,240,252,255],
  [0,85,170,204,240,255],
  [0,95,160,170,204,240,255],
  [0,119,136,170,204,240,255],
  [0,128,136,170,204,240,255],
  [0,128,160,170,204,240,255],
  [0,128,170,192,204,240,255],
  [0,136,160,170,204,240,255],
  [0,136,170,192,204,240,255],
  [0,136,170,204,238,240,255],
  [0,136,170,204,240,248,255],
  [0,136,170,204,240,250,255],
  [0,136,170,204,240,252,255],
  [0,136,170,204,240,255],
  [0,160,170,192,204,240,255],
  [0,160,170,204,236,240,255],
  [0,160,170,204,238,240,255],
  [0,160,170,204,240,250,255],
  [0,160,170,204,240,252,255],
  [0,160,170,204,240,255],
  [0,168,170,204,240,252,255],
  [0,170,192,204,234,240,255],
  [0,170,192,204,238,240,255],
  [0,170,192,204,240,250,255],
  [0,170,192,204,240,252,255],
  [0,170,192,204,240,255],
  [0,170,200,204,240,250,255],
  [0,170,204,224,238,240,255],
  [0,170,204,238,240,250,255],
  [0,170,204,238,240,252,255],
  [0,170,204,238,240,254,255],
  [0,170,204,238,240,255],
  [0,170,204,240,250,252,255],
  [0,170,204,240,250,254,255],
  [0,170,204,240,250,255],
  [0,170,204,240,252,254,255],
  [0,170,204,240,252,255],
  [0,170,204,240,255]]

lemma h_S0_prop : S0.all (fun w => (0 ∈ w) && (255 ∈ w) && w.all (fun x => x < 256)) = true := by
  decide

lemma h_S1_prop : S1.all (fun w => (0 ∈ w) && (255 ∈ w) && w.all (fun x => x < 256)) = true := by
  decide

lemma h_S2_prop : S2.all (fun w => (0 ∈ w) && (255 ∈ w) && w.all (fun x => x < 256)) = true := by
  decide

lemma h01 : S0.all (fun w => (w ∈ S1) && (nextVals w).all (fun v => insSort v w ∈ S1)) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
lemma h12 : S1.all (fun w => (w ∈ S2) && (nextVals w).all (fun v => insSort v w ∈ S2)) = true := by
  decide +kernel

lemma list_props {S : List (List ℕ)} (hS : S.all (fun w => (0 ∈ w) && (255 ∈ w) && w.all (fun x => x < 256)) = true)
    {w : List ℕ} (hw : w ∈ S) : 0 ∈ w ∧ 255 ∈ w ∧ ∀ x ∈ w, x < 256 := by
  have := List.all_eq_true.1 hS w hw
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

lemma step_closed {S S' : List (List ℕ)}
    (hS : S.all (fun w => (0 ∈ w) && (255 ∈ w) && w.all (fun x => x < 256)) = true)
    (hstep : S.all (fun w => (w ∈ S') && (nextVals w).all (fun v => insSort v w ∈ S')) = true)
    (g : Gate) (hg : Ok g) (ws w : List ℕ) (hw : w ∈ S) (hsub : ∀ x ∈ ws, x ∈ w) :
    ∃ w' ∈ S', ∀ x ∈ ws ++ [gateTT g.op (g.inputs.map fun i => ws.getD i 0)], x ∈ w' := by
  obtain ⟨h0, h255, hb⟩ := list_props hS hw
  have hst := List.all_eq_true.1 hstep w hw
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hst
  rcases gateTT_mem_next g hg ws w hsub h0 h255 hb with hm | hm
  · refine ⟨w, hst.1, ?_⟩
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hsub x hx
    · simp at hx; subst hx; exact hm
  · refine ⟨insSort (gateTT g.op (g.inputs.map fun i => ws.getD i 0)) w, hst.2 _ hm, ?_⟩
    intro x hx
    rw [mem_insSort]
    rcases List.mem_append.1 hx with hx | hx
    · exact Or.inr (hsub x hx)
    · simp at hx; exact Or.inl hx

lemma no_tgt_of_le2 (tgt : ℕ)
    (h24 : S2.all (fun w => !reach1 tgt w && (nextVals w).all (fun v => !reach1 tgt (v :: w))) = true)
    (gs : List Gate) (hgs : ∀ g ∈ gs, Ok g) (hl : gs.length ≤ 2)
    (ws w : List ℕ) (hw : w ∈ S2) (hsub : ∀ x ∈ ws, x ∈ w) :
    tgt ∉ evalTT gs ws := by
  obtain ⟨h0, h255, hb⟩ := list_props h_S2_prop hw
  have h2 := List.all_eq_true.1 h24 w hw
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h2
  rcases gs with _ | ⟨g1, _ | ⟨g2, _ | ⟨g3, l⟩⟩⟩
  · intro hm
    exact (reach1_false_ne tgt w h2.1).1 (hsub tgt hm)
  · intro hm
    simp only [evalTT, List.foldl_cons, List.foldl_nil, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hm
    · exact (reach1_false_ne tgt w h2.1).1 (hsub tgt hm)
    · rcases gateTT_mem_next g1 (hgs g1 List.mem_cons_self) ws w hsub h0 h255 hb with h1 | h1
      · exact (reach1_false_ne tgt w h2.1).1 (hm ▸ h1)
      · exact (reach1_false_ne tgt w h2.1).2 (hm ▸ h1)
  · intro hm
    simp only [evalTT, List.foldl_cons, List.foldl_nil] at hm
    set v1 := gateTT g1.op (g1.inputs.map fun i => ws.getD i 0) with hv1
    set ws1 := ws ++ [v1] with hws1
    have hg1 := hgs g1 List.mem_cons_self
    have hg2 := hgs g2 (List.mem_cons_of_mem _ List.mem_cons_self)
    rcases gateTT_mem_next g1 hg1 ws w hsub h0 h255 hb with h1 | h1
    · have hsub1 : ∀ x ∈ ws1, x ∈ w := by
        intro x hx; rcases List.mem_append.1 hx with hx | hx
        · exact hsub x hx
        · simp at hx; exact hx ▸ h1
      rcases List.mem_append.1 hm with hm | hm
      · exact (reach1_false_ne tgt w h2.1).1 (hsub1 tgt hm)
      · simp at hm
        rcases gateTT_mem_next g2 hg2 ws1 w hsub1 h0 h255 hb with h2' | h2'
        · exact (reach1_false_ne tgt w h2.1).1 (hm ▸ h2')
        · exact (reach1_false_ne tgt w h2.1).2 (hm ▸ h2')
    · have hsub1 : ∀ x ∈ ws1, x ∈ v1 :: w := by
        intro x hx; rcases List.mem_append.1 hx with hx | hx
        · exact List.mem_cons_of_mem _ (hsub x hx)
        · simp at hx; exact hx ▸ List.mem_cons_self
      have h0' : 0 ∈ v1 :: w := List.mem_cons_of_mem _ h0
      have h255' : 255 ∈ v1 :: w := List.mem_cons_of_mem _ h255
      have hv1_lt : v1 < 256 := by
        have hnv : ∀ y ∈ nextVals w, y < 256 := by
          intro y hy
          simp only [nextVals, List.mem_append, List.mem_map, List.mem_flatMap] at hy
          rcases hy with (⟨a, ha, rfl⟩ | ⟨a, ha, b, hb', rfl⟩) | ⟨a, ha, b, hb', rfl⟩
          · exact xor255_lt256 a (hb a ha)
          · exact land_lt256 a b (hb a ha)
          · exact lor_lt256 a b (hb a ha) (hb b hb')
        exact hnv v1 h1
      have hb' : ∀ x ∈ v1 :: w, x < 256 := by
        intro x hx; rcases List.mem_cons.1 hx with rfl | hx
        · exact hv1_lt
        · exact hb x hx
      have hr := h2.2 v1 h1
      rcases List.mem_append.1 hm with hm | hm
      · exact (reach1_false_ne tgt (v1 :: w) hr).1 (hsub1 tgt hm)
      · simp at hm
        rcases gateTT_mem_next g2 hg2 ws1 (v1 :: w) hsub1 h0' h255' hb' with h2' | h2'
        · exact (reach1_false_ne tgt (v1 :: w) hr).1 (hm ▸ h2')
        · exact (reach1_false_ne tgt (v1 :: w) hr).2 (hm ▸ h2')
  · simp at hl

lemma no_tgt_of_le4 (tgt : ℕ)
    (h24 : S2.all (fun w => !reach1 tgt w && (nextVals w).all (fun v => !reach1 tgt (v :: w))) = true)
    (gs : List Gate) (hgs : ∀ g ∈ gs, Ok g) (hl : gs.length ≤ 4) :
    tgt ∉ evalTT gs [170, 204, 240] := by
  have hsub0 : ∀ x ∈ ([170, 204, 240] : List ℕ), x ∈ ([0, 170, 204, 240, 255] : List ℕ) := by decide
  have hw0 : ([0, 170, 204, 240, 255] : List ℕ) ∈ S0 := List.mem_cons_self
  rcases gs with _ | ⟨g1, rest1⟩
  · have h1 : ([0, 170, 204, 240, 255] : List ℕ) ∈ S2 := by decide
    exact no_tgt_of_le2 tgt h24 [] hgs (by simp) _ _ h1 hsub0
  · obtain ⟨w1, hw1, hsub1⟩ := step_closed h_S0_prop h01 g1 (hgs g1 List.mem_cons_self) _ _ hw0 hsub0
    have hrest1 : ∀ g ∈ rest1, Ok g := fun g hg => hgs g (List.mem_cons_of_mem _ hg)
    rcases rest1 with _ | ⟨g2, rest2⟩
    · have hw1' : w1 ∈ S2 := by
        have := List.all_eq_true.1 h12 w1 hw1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        exact this.1
      exact no_tgt_of_le2 tgt h24 [] hrest1 (by simp) _ _ hw1' hsub1
    · obtain ⟨w2, hw2, hsub2⟩ := step_closed h_S1_prop h12 g2 (hrest1 g2 List.mem_cons_self) _ _ hw1 hsub1
      have hrest2 : ∀ g ∈ rest2, Ok g := fun g hg => hrest1 g (List.mem_cons_of_mem _ hg)
      have hl2 : rest2.length ≤ 2 := by simp at hl; omega
      exact no_tgt_of_le2 tgt h24 rest2 hrest2 hl2 _ _ hw2 hsub2

def fn3 (tgt : ℕ) (x : Fin 3 → Bool) : Bool := tgt.testBit (tableIndex x)

lemma no_tgt_of_le1 (tgt : ℕ)
    (h23 : S2.all (fun w => !reach1 tgt w) = true)
    (gs : List Gate) (hgs : ∀ g ∈ gs, Ok g) (hl : gs.length ≤ 1)
    (ws w : List ℕ) (hw : w ∈ S2) (hsub : ∀ x ∈ ws, x ∈ w) :
    tgt ∉ evalTT gs ws := by
  obtain ⟨h0, h255, hb⟩ := list_props h_S2_prop hw
  have h2 := List.all_eq_true.1 h23 w hw
  simp only [Bool.not_eq_true'] at h2
  rcases gs with _ | ⟨g1, _ | ⟨g2, l⟩⟩
  · intro hm
    exact (reach1_false_ne tgt w h2).1 (hsub tgt hm)
  · intro hm
    simp only [evalTT, List.foldl_cons, List.foldl_nil, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hm
    · exact (reach1_false_ne tgt w h2).1 (hsub tgt hm)
    · rcases gateTT_mem_next g1 (hgs g1 List.mem_cons_self) ws w hsub h0 h255 hb with h1 | h1
      · exact (reach1_false_ne tgt w h2).1 (hm ▸ h1)
      · exact (reach1_false_ne tgt w h2).2 (hm ▸ h1)
  · simp at hl

lemma no_tgt_of_le3 (tgt : ℕ)
    (h23 : S2.all (fun w => !reach1 tgt w) = true)
    (gs : List Gate) (hgs : ∀ g ∈ gs, Ok g) (hl : gs.length ≤ 3) :
    tgt ∉ evalTT gs [170, 204, 240] := by
  have hsub0 : ∀ x ∈ ([170, 204, 240] : List ℕ), x ∈ ([0, 170, 204, 240, 255] : List ℕ) := by decide
  have hw0 : ([0, 170, 204, 240, 255] : List ℕ) ∈ S0 := List.mem_cons_self
  rcases gs with _ | ⟨g1, rest1⟩
  · have h1 : ([0, 170, 204, 240, 255] : List ℕ) ∈ S2 := by decide
    exact no_tgt_of_le1 tgt h23 [] hgs (by simp) _ _ h1 hsub0
  · obtain ⟨w1, hw1, hsub1⟩ := step_closed h_S0_prop h01 g1 (hgs g1 List.mem_cons_self) _ _ hw0 hsub0
    have hrest1 : ∀ g ∈ rest1, Ok g := fun g hg => hgs g (List.mem_cons_of_mem _ hg)
    rcases rest1 with _ | ⟨g2, rest2⟩
    · have hw1' : w1 ∈ S2 := by
        have := List.all_eq_true.1 h12 w1 hw1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        exact this.1
      exact no_tgt_of_le1 tgt h23 [] hrest1 (by simp) _ _ hw1' hsub1
    · obtain ⟨w2, hw2, hsub2⟩ := step_closed h_S1_prop h12 g2 (hrest1 g2 List.mem_cons_self) _ _ hw1 hsub1
      have hrest2 : ∀ g ∈ rest2, Ok g := fun g hg => hrest1 g (List.mem_cons_of_mem _ hg)
      have hl2 : rest2.length ≤ 1 := by simp at hl; omega
      exact no_tgt_of_le1 tgt h23 rest2 hrest2 hl2 _ _ hw2 hsub2

lemma leaf_lb_gen (tgt k : ℕ) (hpos : 0 < tgt) (hlt : tgt < 256)
    (hno : ∀ gs : List Gate, (∀ g ∈ gs, Ok g) → gs.length ≤ k → tgt ∉ evalTT gs [170, 204, 240]) :
    ∀ t : ℕ, HasCircuitSize 3 (fn3 tgt) t → k + 1 ≤ t := by
  intro t ⟨C, hok, hsz, hev⟩
  by_contra hlt5
  have hle : C.gates.length ≤ k := by
    have : C.gates.length ≤ t := hsz
    omega
  have hnot := hno C.gates hok hle
  set ws := evalTT C.gates [170, 204, 240] with hws
  have hbits : ∀ x : Fin 3 → Bool, (ws.getD C.output 0).testBit (tableIndex x) = fn3 tgt x := by
    intro x
    have := (evalTT_sound x C.gates [170, 204, 240] (List.ofFn x) hok (by simp) (evalTT_init x)).2 C.output
    rw [← hws] at this
    rw [this]
    exact hev x
  have hlt256 : ws.getD C.output 0 < 256 := by
    by_cases ho : C.output < ws.length
    · rw [List.getD_eq_getElem _ _ ho]
      have hbound : ∀ (gs : List Gate) (w : List ℕ), (∀ g ∈ gs, Ok g) → (∀ a ∈ w, a < 256) →
          ∀ a ∈ evalTT gs w, a < 256 := by
        intro gs
        induction gs with
        | nil => intro w _ hb; exact hb
        | cons g gs ih =>
          intro w hok' hb
          apply ih _ (fun g' hg' => hok' g' (List.mem_cons_of_mem _ hg'))
          intro a ha
          rcases List.mem_append.1 ha with ha | ha
          · exact hb a ha
          · rw [List.mem_singleton.1 ha]
            have hg := hok' g List.mem_cons_self
            have hget : ∀ i, w.getD i 0 < 256 := fun i => by
              by_cases hi : i < w.length
              · rw [List.getD_eq_getElem _ _ hi]; exact hb _ (List.getElem_mem hi)
              · rw [List.getD_eq_default _ _ (by omega)]; omega
            rcases hg with ⟨hop, hlen⟩
            rcases hop with h | h | h
            · rw [h]
              rcases h_in : g.inputs with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, l⟩⟩⟩
              · simp [gateTT]
              · simp only [gateTT, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
                exact land_lt256 _ _ (hget x1)
              · simp only [gateTT, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
                exact land_lt256 _ _ (hget x1)
              · rw [h_in] at hlen; simp at hlen
            · rw [h]
              rcases h_in : g.inputs with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, l⟩⟩⟩
              · simp [gateTT]
              · simp only [gateTT, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, lor_0_eq]
                exact hget x1
              · simp only [gateTT, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, lor_0_eq]
                exact lor_lt256 _ _ (hget x1) (hget x2)
              · rw [h_in] at hlen; simp at hlen
            · rw [h]
              cases g.inputs with
              | nil => simp [gateTT]
              | cons x1 _ =>
                simp only [gateTT, List.map_cons, List.headD_cons]
                exact xor255_lt256 _ (hget x1)
      exact hbound C.gates [170, 204, 240] hok (by decide) _ (List.getElem_mem ho)
    · rw [List.getD_eq_default _ _ (by omega)]; omega
  have heqT : ws.getD C.output 0 = tgt := by
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases hr : r < 8
    · have hrb : ∃ x : Fin 3 → Bool, tableIndex x = r := by
        refine ⟨fun i => r.testBit i.val, ?_⟩
        interval_cases r <;> decide
      obtain ⟨x, hx⟩ := hrb
      rw [← hx, hbits x, fn3]
    · have h2r : 2 ^ 8 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ r)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show ws.getD C.output 0 < 2 ^ 8 from hlt256) h2r),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (show tgt < 2 ^ 8 from hlt) h2r)]
  by_cases ho : C.output < ws.length
  · rw [List.getD_eq_getElem _ _ ho] at heqT
    exact hnot (heqT ▸ List.getElem_mem ho)
  · rw [List.getD_eq_default _ _ (by omega)] at heqT
    omega

lemma leaf_lb (tgt : ℕ) (hpos : 0 < tgt) (hlt : tgt < 256)
    (h24 : S2.all (fun w => !reach1 tgt w && (nextVals w).all (fun v => !reach1 tgt (v :: w))) = true) :
    ∀ t : ℕ, HasCircuitSize 3 (fn3 tgt) t → 5 ≤ t :=
  leaf_lb_gen tgt 4 hpos hlt (no_tgt_of_le4 tgt h24)

lemma leaf_lb4 (tgt : ℕ) (hpos : 0 < tgt) (hlt : tgt < 256)
    (h23 : S2.all (fun w => !reach1 tgt w) = true) :
    ∀ t : ℕ, HasCircuitSize 3 (fn3 tgt) t → 4 ≤ t :=
  leaf_lb_gen tgt 3 hpos hlt (no_tgt_of_le3 tgt h23)

def pt (n a : ℕ) (i : Fin n) : Bool := a.testBit i.val

lemma vec3 (x : Fin 3 → Bool) : x = ![x 0, x 1, x 2] := by
  funext i; fin_cases i <;> rfl

lemma eq3 {f g : BFn 3} (h : ∀ a b c : Bool, f ![a, b, c] = g ![a, b, c]) : f = g := by
  funext x; rw [vec3 x]; exact h (x 0) (x 1) (x 2)

lemma vec5 (x : Fin 5 → Bool) : x = ![x 0, x 1, x 2, x 3, x 4] := by
  funext i; fin_cases i <;> rfl

lemma eq5 {f g : BFn 5}
    (h : ∀ a b c d e : Bool, f ![a, b, c, d, e] = g ![a, b, c, d, e]) : f = g := by
  funext x; rw [vec5 x]; exact h (x 0) (x 1) (x 2) (x 3) (x 4)

lemma vec6 (x : Fin 6 → Bool) : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
  funext i; fin_cases i <;> rfl

lemma eq6 {f g : BFn 6}
    (h : ∀ a b c d e v : Bool, f ![a, b, c, d, e, v] = g ![a, b, c, d, e, v]) : f = g := by
  funext x; rw [vec6 x]; exact h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

set_option maxRecDepth 1000000 in
lemma h23_232 : S2.all (fun w => !reach1 232 w) = true := by
  decide +kernel

def f6 (x : Fin 6 → Bool) : Bool := (16927599988839213696 : ℕ).testBit (tableIndex x)

def pi_2 : Fin 6 → Fin 6 := ![0, 5, 1, 2, 3, 4]

def g_3 (y : Fin 6 → Bool) : Bool := f6 (y ∘ pi_2)

def h_4 (z : Fin 5 → Bool) : Bool := g_3 (Fin.snoc z true)

lemma dep_5 : ∃ y : Fin 6 → Bool, g_3 (Function.update y (Fin.last 5) (!y (Fin.last 5))) ≠ g_3 y :=
  ⟨pt 6 3, by decide⟩

lemma nc_6 : ∃ y y' : Fin 5 → Bool, g_3 (Fin.snoc y true) ≠ g_3 (Fin.snoc y' true) :=
  ⟨pt 5 0, pt 5 3, by decide⟩

def pi_8 : Fin 5 → Fin 5 := ![0, 1, 2, 3, 4]

def g_9 (y : Fin 5 → Bool) : Bool := h_4 (y ∘ pi_8)

def h0_10 (z : Fin 4 → Bool) : Bool := g_9 (Fin.snoc z false)

def h1_11 (z : Fin 4 → Bool) : Bool := g_9 (Fin.snoc z true)

lemma dep_12 : ∃ y : Fin 5 → Bool, g_9 (Function.update y (Fin.last 4) (!y (Fin.last 4))) ≠ g_9 y :=
  ⟨pt 5 10, by decide⟩

lemma nc0_13 : ∃ y y' : Fin 4 → Bool, g_9 (Fin.snoc y false) ≠ g_9 (Fin.snoc y' false) :=
  ⟨pt 4 0, pt 4 3, by decide⟩

lemma nc1_14 : ∃ y y' : Fin 4 → Bool, g_9 (Fin.snoc y true) ≠ g_9 (Fin.snoc y' true) :=
  ⟨pt 4 0, pt 4 3, by decide⟩

def pi_16 : Fin 4 → Fin 4 := ![0, 1, 2, 3]

def g_17 (y : Fin 4 → Bool) : Bool := h0_10 (y ∘ pi_16)

def h_18 (z : Fin 3 → Bool) : Bool := g_17 (Fin.snoc z false)

lemma dep_19 : ∃ y : Fin 4 → Bool, g_17 (Function.update y (Fin.last 3) (!y (Fin.last 3))) ≠ g_17 y :=
  ⟨pt 4 1, by decide⟩

lemma nc_20 : ∃ y y' : Fin 3 → Bool, g_17 (Fin.snoc y false) ≠ g_17 (Fin.snoc y' false) :=
  ⟨pt 3 0, pt 3 3, by decide⟩

lemma eq_leaf_22 : h_18 = fn3 232 := eq3 (by decide)

lemma lb_21 : ∀ t : ℕ, HasCircuitSize 3 h_18 t → 4 ≤ t := by
  rw [eq_leaf_22]
  exact leaf_lb4 232 (by decide) (by decide) h23_232

lemma lb_15 : ∀ t : ℕ, HasCircuitSize 4 h0_10 t → 5 ≤ t := by
  intro t ht
  have hg : HasCircuitSize 4 g_17 t := relabel_size pi_16 h0_10 t ht
  obtain ⟨s1, hs1, hsub⟩ := elim1_last 3 g_17 false t dep_19 nc_20 hg
  have hlb := lb_21 s1 hsub
  omega

def pi_24 : Fin 4 → Fin 4 := ![0, 1, 3, 2]

def g_25 (y : Fin 4 → Bool) : Bool := h1_11 (y ∘ pi_24)

def h_26 (z : Fin 3 → Bool) : Bool := g_25 (Fin.snoc z false)

lemma dep_27 : ∃ y : Fin 4 → Bool, g_25 (Function.update y (Fin.last 3) (!y (Fin.last 3))) ≠ g_25 y :=
  ⟨pt 4 1, by decide⟩

lemma nc_28 : ∃ y y' : Fin 3 → Bool, g_25 (Fin.snoc y false) ≠ g_25 (Fin.snoc y' false) :=
  ⟨pt 3 0, pt 3 3, by decide⟩

lemma eq_leaf_30 : h_26 = fn3 232 := eq3 (by decide)

lemma lb_29 : ∀ t : ℕ, HasCircuitSize 3 h_26 t → 4 ≤ t := by
  rw [eq_leaf_30]
  exact leaf_lb4 232 (by decide) (by decide) h23_232

lemma lb_23 : ∀ t : ℕ, HasCircuitSize 4 h1_11 t → 5 ≤ t := by
  intro t ht
  have hg : HasCircuitSize 4 g_25 t := relabel_size pi_24 h1_11 t ht
  obtain ⟨s1, hs1, hsub⟩ := elim1_last 3 g_25 false t dep_27 nc_28 hg
  have hlb := lb_29 s1 hsub
  omega

lemma lb_7 : ∀ t : ℕ, HasCircuitSize 5 h_4 t → 7 ≤ t := by
  intro t ht
  have hg : HasCircuitSize 5 g_9 t := relabel_size pi_8 h_4 t ht
  obtain ⟨b, s1, hs1, hb⟩ := elim2_last 4 g_9 t dep_12 nc0_13 nc1_14 hg
  cases b
  · have hlb := lb_15 s1 hb
    omega
  · have hlb := lb_23 s1 hb
    omega

lemma lb_1 : ∀ t : ℕ, HasCircuitSize 6 f6 t → 8 ≤ t := by
  intro t ht
  have hg : HasCircuitSize 6 g_3 t := relabel_size pi_2 f6 t ht
  obtain ⟨s1, hs1, hsub⟩ := elim1_last 5 g_3 true t dep_5 nc_6 hg
  have hlb := lb_7 s1 hsub
  omega

theorem lower : ∀ t : ℕ, HasCircuitSize 6 f6 t → 8 ≤ t := lb_1

def witnessCirc : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.and, [0, 6]⟩,
    ⟨GateOp.and, [5, 6]⟩,
    ⟨GateOp.and, [1, 2]⟩,
    ⟨GateOp.or, [7, 9]⟩,
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.or, [8, 11]⟩,
    ⟨GateOp.and, [10, 12]⟩], 13⟩

theorem upper : HasCircuitSize 6 f6 8 := by
  refine ⟨witnessCirc, by simp [FanInTwo, witnessCirc], by decide, ?_⟩
  have eq : (fun x : Fin 6 → Bool => witnessCirc.eval (List.ofFn x)) = f6 := eq6 (by decide)
  exact congrFun eq

end Base

open PEqualNP.Outside.V_meta_101031__k9.Base in
theorem referenceExact : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927599988839213696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927599988839213696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) :=
  ⟨upper, lower⟩

namespace Restriction

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev WVal := Bool ⊕ ℕ

def evalWVal (w : List Bool) : WVal → Bool
  | .inl b => b
  | .inr idx => w.getD idx false

def extractWires : List WVal → List ℕ
  | [] => []
  | .inr idx :: rest => idx :: extractWires rest
  | .inl _ :: rest => extractWires rest

def hasConst (b : Bool) : List WVal → Bool
  | [] => false
  | .inl c :: rest => (c == b) || hasConst b rest
  | .inr _ :: rest => hasConst b rest

def usedInputs (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

def stepGate (n : ℕ) (acc : List Gate × List WVal) (g : Gate) : List Gate × List WVal :=
  let gs' := acc.1
  let m := acc.2
  let vs := g.inputs.map (fun u => m.getD u (.inl false))
  match g.op with
  | .not =>
    match vs.headD (.inl false) with
    | .inl b => (gs', m ++ [.inl (!b)])
    | .inr idx => (gs' ++ [⟨.not, [idx]⟩], m ++ [.inr (n + gs'.length)])
  | .and =>
    if hasConst false vs then (gs', m ++ [.inl false])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.inl true])
      | [idx] => (gs', m ++ [.inr idx])
      | ws => (gs' ++ [⟨.and, ws⟩], m ++ [.inr (n + gs'.length)])
  | .or =>
    if hasConst true vs then (gs', m ++ [.inl true])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.inl false])
      | [idx] => (gs', m ++ [.inr idx])
      | ws => (gs' ++ [⟨.or, ws⟩], m ++ [.inr (n + gs'.length)])
  | _ => (gs', m ++ [.inl false])

def initMap (n i : ℕ) (c : Bool) : List WVal :=
  (List.range (n + 1)).map fun k =>
    if k == i then .inl c else if k < i then .inr k else .inr (k - 1)

def insertBit {n : ℕ} (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun k =>
    if h1 : k.val = i.val then c
    else if h2 : k.val < i.val then x ⟨k.val, by omega⟩
    else x ⟨k.val - 1, by omega⟩

theorem extractWires_length_le (vs : List WVal) : (extractWires vs).length ≤ vs.length := by
  induction vs with
  | nil => simp [extractWires]
  | cons v rest ih =>
    cases v <;> simp only [extractWires, List.length_cons] <;> omega

theorem extractWires_mem {vs : List WVal} {a : ℕ} (h : a ∈ extractWires vs) :
    .inr a ∈ vs := by
  induction vs with
  | nil => simp [extractWires] at h
  | cons v r ih =>
    cases v with
    | inl _ => simp only [extractWires] at h; exact List.mem_cons_of_mem _ (ih h)
    | inr idx =>
      simp only [extractWires, List.mem_cons] at h
      rcases h with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hr)

theorem extractWires_length_lt_of_const {vs : List WVal} {b : Bool} (hmem : .inl b ∈ vs) :
    (extractWires vs).length < vs.length := by
  induction vs with
  | nil => simp at hmem
  | cons v r ih =>
    rcases List.mem_cons.1 hmem with rfl | hr
    · simp only [extractWires, List.length_cons]
      have := extractWires_length_le r; omega
    · cases v <;> simp only [extractWires, List.length_cons] <;> have := ih hr <;> omega

theorem hasConst_false_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = true → (vs.map (evalWVal w)).all id = false := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | false => intro _; simp [evalWVal]
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, id_eq, ih h, Bool.and_false]

theorem extractWires_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = false →
    (vs.map (evalWVal w)).all id = ((extractWires vs).map fun idx => w.getD idx false).all id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | false => intro h; simp [hasConst] at h
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and, extractWires]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, evalWVal, id_eq, extractWires, ih h]

theorem hasConst_true_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = true → (vs.map (evalWVal w)).any id = true := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | true => intro _; simp [evalWVal]
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, id_eq, ih h, Bool.or_true]

theorem extractWires_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = false →
    (vs.map (evalWVal w)).any id = ((extractWires vs).map fun idx => w.getD idx false).any id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | true => intro h; simp [hasConst] at h
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or, extractWires]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, evalWVal, id_eq, extractWires, ih h]

theorem list_getD_append_right {α : Type} (l : List α) (a d : α) (k : ℕ) :
    (l ++ [a]).getD k d = if k < l.length then l.getD k d else if k = l.length then a else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · subst h2; simp
  · have hge : 1 ≤ k - l.length := by omega
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl

theorem getD_of_lt_append {α : Type} (l : List α) (a d : α) (k : ℕ) (hk : k < l.length) :
    (l ++ [a]).getD k d = l.getD k d := by
  rw [list_getD_append_right]
  simp [hk]

theorem evalWVal_append (w : List Bool) (b : Bool) (v : WVal)
    (h : match v with | .inl _ => True | .inr idx => idx < w.length) :
    evalWVal (w ++ [b]) v = evalWVal w v := by
  cases v with
  | inl c => rfl
  | inr idx => exact getD_of_lt_append w b false idx h

def ValidMap (bound : ℕ) (m : List WVal) : Prop :=
  ∀ v ∈ m, match v with | .inl _ => True | .inr idx => idx < bound

def ValidGateOp (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def SimInv (n : ℕ) (x : List Bool) (w : List Bool) (gs' : List Gate) (m : List WVal) : Prop :=
  (∀ g' ∈ gs', ValidGateOp g') ∧
  w.length = m.length ∧
  ValidMap (n + gs'.length) m ∧
  (∀ k, w.getD k false = evalWVal (Circuit.wires ⟨gs', 0⟩ x) (m.getD k (.inl false)))

theorem wires_length (gs : List Gate) (x : List Bool) :
    (Circuit.wires ⟨gs, 0⟩ x).length = x.length + gs.length := by
  unfold Circuit.wires
  dsimp
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton, ih]
    omega

theorem wires_append_singleton (gs : List Gate) (g : Gate) (x : List Bool) :
    Circuit.wires ⟨gs ++ [g], 0⟩ x =
      let w := Circuit.wires ⟨gs, 0⟩ x
      w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)] := by
  unfold Circuit.wires
  simp [List.foldl_append]

theorem validMap_mono {b1 b2 : ℕ} {m : List WVal} (hle : b1 ≤ b2) (h : ValidMap b1 m) : ValidMap b2 m := by
  intro v hv
  have := h v hv
  cases v with
  | inl _ => trivial
  | inr idx => omega

theorem getD_mem_or_const (m : List WVal) (k : ℕ) :
    m.getD k (.inl false) ∈ m ∨ m.getD k (.inl false) = .inl false := by
  by_cases hk : k < m.length
  · left
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  · right
    rw [List.getD_eq_default _ _ (by omega)]

theorem evalWVal_map_inputs (w w' : List Bool) (m : List WVal) (ins : List ℕ)
    (heq : ∀ k, w.getD k false = evalWVal w' (m.getD k (.inl false))) :
    ins.map (fun u => w.getD u false) = (ins.map fun u => m.getD u (.inl false)).map (evalWVal w') := by
  rw [List.map_map]
  apply List.map_congr_left
  intro u _
  exact heq u

theorem stepGate_len_le (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    (stepGate n acc g).1.length ≤ acc.1.length + 1 := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · cases List.headD _ _ <;> simp
  · simp
  · simp

theorem foldl_stepGate_len_le (n : ℕ) (gs : List Gate) (acc : List Gate × List WVal) :
    (gs.foldl (stepGate n) acc).1.length ≤ acc.1.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g r ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := stepGate_len_le n acc g
    have h2 := ih (stepGate n acc g)
    omega

theorem stepGate_simInv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (w : List Bool) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (hinv : SimInv n x w gs' m) :
    let res := stepGate n (gs', m) g
    SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) res.1 res.2 := by
  rcases hinv with ⟨hfan, hwlen, hvm, heq⟩
  set w' := Circuit.wires ⟨gs', 0⟩ x
  have hw'len : w'.length = n + gs'.length := by rw [wires_length, hx]
  set vs := g.inputs.map (fun u => m.getD u (.inl false))
  have hmap : g.inputs.map (fun u => w.getD u false) = vs.map (evalWVal w') :=
    evalWVal_map_inputs w w' m g.inputs heq
  have hvm_vs : ∀ v ∈ vs, match v with | .inl _ => True | .inr idx => idx < n + gs'.length := by
    intro v hv
    rcases List.mem_map.1 hv with ⟨u, _, rfl⟩
    rcases getD_mem_or_const m u with hm | hc
    · exact hvm _ hm
    · rw [hc]; trivial
  have hsame : ∀ (vnew : WVal),
      (match vnew with | .inl _ => True | .inr idx => idx < n + gs'.length) →
      (evalWVal w' vnew = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) gs' (m ++ [vnew]) := by
    intro vnew hvnew heval
    refine ⟨hfan, by simp [hwlen], ?_, ?_⟩
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact hvm v hm
      · rw [List.mem_singleton.1 hs]; exact hvnew
    · intro k
      rw [list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · exact heq k
      · exact heval.symm
      · rfl
  have hemit : ∀ (gnew : Gate),
      ValidGateOp gnew →
      (gnew.op.eval (gnew.inputs.map fun u => w'.getD u false) = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)])
        (gs' ++ [gnew]) (m ++ [.inr (n + gs'.length)]) := by
    intro gnew hgnew heval
    refine ⟨?_, by simp [hwlen], ?_, ?_⟩
    · intro g0 hg0
      rcases List.mem_append.1 hg0 with h0 | h0
      · exact hfan g0 h0
      · rw [List.mem_singleton.1 h0]; exact hgnew
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact validMap_mono (by simp) hvm v hm
      · rw [List.mem_singleton.1 hs]; simp
    · intro k
      rw [wires_append_singleton, list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · rw [heq k]
        have hvk : match m.getD k (.inl false) with | .inl _ => True | .inr idx => idx < w'.length := by
          rw [hw'len]
          rcases getD_mem_or_const m k with hm | hc
          · exact hvm _ hm
          · rw [hc]; trivial
        exact (evalWVal_append w' _ _ hvk).symm
      · simp only [evalWVal]
        rw [list_getD_append_right, hw'len]
        have hnot : ¬ (n + gs'.length < n + gs'.length) := by omega
        simp only [hnot, ite_false, ite_true]
        exact heval.symm
      · rfl
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [stepGate, hop]
    split_ifs with hcf
    · simpa [hop] using hsame (.inl false) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_false_and w' vs hcf).symm)
    · have hcf' : hasConst false vs = false := Bool.eq_false_iff.2 hcf
      have hev := extractWires_and w' vs hcf'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.inl true) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .inr a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.inr a) ha
          simpa [hop] using hsame (.inr a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.and, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    split_ifs with hct
    · simpa [hop] using hsame (.inl true) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_true_or w' vs hct).symm)
    · have hct' : hasConst true vs = false := Bool.eq_false_iff.2 hct
      have hev := extractWires_or w' vs hct'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.inl false) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .inr a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.inr a) ha
          simpa [hop] using hsame (.inr a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.or, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    cases hv : vs.headD (.inl false) with
    | inl b =>
      simpa [hop] using hsame (.inl (!b)) trivial (by
        rw [hop, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)
    | inr idx =>
      simpa [hop] using hemit ⟨.not, [idx]⟩ ⟨by simp, by simp⟩ (by
        rw [hop, GateOp.eval, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)

theorem stepGate_map_append (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    ∃ v, (stepGate n acc g).2 = acc.2 ++ [v] := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · cases List.headD _ _ <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem stepGate_drops_of_const_in (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g) (b : Bool) (hm : m.getD u (.inl false) = .inl b) :
    (stepGate n (gs', m) g).1.length = gs'.length := by
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [usedInputs, hop] at hu
    have hmem : .inl b ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.inl false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.inl false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.inl false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    have hmem : .inl b ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.inl false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.inl false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.inl false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    cases hgi : g.inputs with
    | nil => rw [hgi] at hu; simp at hu
    | cons a tl =>
      rw [hgi] at hu
      simp only [List.take, List.mem_singleton] at hu
      subst hu
      simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm]

theorem foldl_stepGate_inv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (w : List Bool) (gs' : List Gate) (m : List WVal)
    (hinv : SimInv n x w gs' m) :
    let res := gs.foldl (stepGate n) (gs', m)
    let wf := gs.foldl (fun w0 g => w0 ++ [g.op.eval (g.inputs.map fun u => w0.getD u false)]) w
    SimInv n x wf res.1 res.2 := by
  induction gs generalizing w gs' m with
  | nil => exact hinv
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    have h1 := stepGate_simInv n x hx w gs' m g hg hinv
    exact ih hrest _ (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 h1

theorem foldl_stepGate_drops (n : ℕ) (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (u : ℕ) (b : Bool) (gs' : List Gate) (m : List WVal)
    (hu : u < m.length) (hm : m.getD u (.inl false) = .inl b)
    (hused : ∃ g ∈ gs, u ∈ usedInputs g) :
    (gs.foldl (stepGate n) (gs', m)).1.length + 1 ≤ gs'.length + gs.length := by
  induction gs generalizing gs' m with
  | nil => rcases hused with ⟨g, hg, _⟩; simp at hg
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    obtain ⟨vnew, hvnew⟩ := stepGate_map_append n (gs', m) g
    have hstep_le : (stepGate n (gs', m) g).1.length ≤ gs'.length + 1 := stepGate_len_le n (gs', m) g
    rcases hused with ⟨g0, hg0, hu0⟩
    rcases List.mem_cons.1 hg0 with rfl | hmem
    · have hdrop := stepGate_drops_of_const_in n gs' m g0 hg u hu0 b hm
      have h2 := foldl_stepGate_len_le n rest (stepGate n (gs', m) g0)
      simp only [List.foldl_cons, List.length_cons]
      omega
    · have hu' : u < (stepGate n (gs', m) g).2.length := by rw [hvnew]; simp; omega
      have hm' : (stepGate n (gs', m) g).2.getD u (.inl false) = .inl b := by
        rw [hvnew, getD_of_lt_append _ _ _ u hu, hm]
      have h2 := ih hrest (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 hu' hm' ⟨g0, hmem, hu0⟩
      simp only [Prod.mk.eta] at h2
      simp only [List.foldl_cons, List.length_cons]
      omega

theorem wires_eq_of_unused (i : ℕ) (gs : List Gate)
    (hunused : ∀ g ∈ gs, i ∉ usedInputs g)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length) (hi : i < w1.length)
    (heq : ∀ k, k ≠ i → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, k ≠ i → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi : i ∉ usedInputs g := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, i ∉ usedInputs g0 := fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          simp only [List.take, List.mem_singleton] at hgi
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a (Ne.symm hgi)]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
    apply ih hrest
    · simp [hlen]
    · simp; omega
    · intro k hk
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hk
      · rfl
      · rfl

theorem initMap_simInv (n : ℕ) (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) :
    SimInv n (List.ofFn x) (List.ofFn (insertBit i c x)) [] (initMap n i.val c) := by
  refine ⟨by simp, by simp [initMap], ?_, ?_⟩
  · intro v hv
    rcases List.mem_map.1 hv with ⟨k, hk, rfl⟩
    have hkl : k < n + 1 := List.mem_range.1 hk
    dsimp
    split_ifs with h1 h2
    · trivial
    · simp; omega
    · simp at h1; simp; omega
  · intro k
    have hlen_x : (List.ofFn (insertBit i c x)).length = n + 1 := List.length_ofFn
    have hlen_m : (initMap n i.val c).length = n + 1 := by simp [initMap]
    by_cases hk : k < n + 1
    · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      simp only [List.getElem_ofFn, initMap, List.getElem_map, List.getElem_range, insertBit]
      by_cases h1 : k = i.val
      · simp [h1, evalWVal]
      · by_cases h2 : k < i.val
        · simp only [h1, h2, dite_false, dite_true, beq_iff_eq, ite_false, ite_true, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
        · simp only [h1, h2, dite_false, beq_iff_eq, ite_false, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      rfl

theorem size_ge_add_one_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1)) (c : Bool)
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2))
    (lb : ℕ)
    (hsub : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 1 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  set res := C.gates.foldl (stepGate n) ([], initMap n i.val c) with hres_def
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i c x))) res.1 res.2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i c x)) [] (initMap n i.val c) (initMap_simInv n i c x)
    simpa [Circuit.wires, hres_def] using h
  cases hout : res.2.getD C.output (.inl false) with
  | inl b =>
    rcases hnc with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | inr out' =>
    have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
      by_contra hno
      push Not at hno
      have hout_ne : C.output ≠ i.val := by
        intro heq_out
        have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
          rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
          simp [initMap]
        have hpres : ∀ (l : List Gate) (a : List Gate × List WVal),
            i.val < a.2.length → a.2.getD i.val (.inl false) = .inl c →
            (l.foldl (stepGate n) a).2.getD i.val (.inl false) = .inl c := by
          intro l
          induction l with
          | nil => intro a _ h; exact h
          | cons g r ih =>
            intro a hlt hm
            obtain ⟨v, hv⟩ := stepGate_map_append n a g
            apply ih
            · rw [hv]; simp; omega
            · rw [hv, getD_of_lt_append _ _ _ i.val hlt, hm]
        have hfin : res.2.getD i.val (.inl false) = .inl c :=
          hpres C.gates ([], initMap n i.val c) (by simp [initMap]; omega) hmi
        rw [← heq_out] at hfin
        rw [hfin] at hout
        cases hout
      rcases hdep with ⟨x0, hne⟩
      have h01 := wires_eq_of_unused i.val C.gates hno
        (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
        (by simp) (by simp; omega) (by
          intro k hk
          by_cases hkn : k < n + 1
          · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
            simp only [List.getElem_ofFn, insertBit, hk, dite_false]
          · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
      have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) :=
        h01 C.output hout_ne
      rw [hev, hev] at hsame_ev
      exact hne hsame_ev
    have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
      rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
      simp [initMap]
    have hdrop : res.1.length + 1 ≤ C.gates.length := by
      have h := foldl_stepGate_drops n C.gates hgs i.val c [] (initMap n i.val c)
        (by simp [initMap]; omega) hmi hused
      simpa [hres_def] using h
    have hC' : HasCircuitSize n (fun x => f (insertBit i c x)) res.1.length := by
      refine ⟨⟨res.1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i c x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub res.1.length hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega



end Restriction

namespace Transport

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def renameWire {n : ℕ} (p : Fin n → Fin n) (i : ℕ) : ℕ :=
  if hi : i < n then (p ⟨i, hi⟩).val else i

def renameGate {n : ℕ} (p : Fin n → Fin n) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (renameWire p)⟩

def renameCircuit {n : ℕ} (p : Fin n → Fin n) (C : Circuit) : Circuit :=
  ⟨C.gates.map (renameGate p), renameWire p C.output⟩

def fire (bits : List Bool) (g : Gate) : List Bool :=
  bits ++ [g.op.eval (g.inputs.map fun i => bits.getD i false)]

theorem extend {n : ℕ} (p : Fin n → Fin n) {a b : List Bool}
    (hlen : a.length = b.length) (hmin : n ≤ a.length)
    (h : ∀ j, a.getD j false = b.getD (renameWire p j) false) (v : Bool) :
    ∀ j, (a ++ [v]).getD j false = (b ++ [v]).getD (renameWire p j) false := by
  intro j
  by_cases hj : j < a.length
  · have hj' : renameWire p j < b.length := by
      unfold renameWire
      split
      · exact lt_of_lt_of_le (Fin.isLt _) (hlen ▸ hmin)
      · exact hlen ▸ hj
    rw [List.getD_append _ _ _ _ hj, List.getD_append _ _ _ _ hj', h j]
  · have hj' : a.length ≤ j := Nat.le_of_not_lt hj
    have hren : renameWire p j = j := dite_eq_right (Nat.not_lt.mpr (hmin.trans hj'))
    rw [hren, List.getD_append_right _ _ _ _ hj', List.getD_append_right _ _ _ _ (hlen ▸ hj'),
      hlen]

theorem foldl_eq {n : ℕ} (p : Fin n → Fin n) (gates : List Gate)
    (a b : List Bool) (hlen : a.length = b.length) (hmin : n ≤ a.length)
    (h : ∀ j, a.getD j false = b.getD (renameWire p j) false) :
    ∀ j, (gates.foldl fire a).getD j false =
      ((gates.map (renameGate p)).foldl fire b).getD (renameWire p j) false := by
  induction gates generalizing a b with
  | nil => exact h
  | cons g tail ih =>
    simp only [List.foldl_cons, List.map_cons]
    apply ih
    · simp [fire, hlen]
    · simp [fire]; omega
    · have hvalue :
        g.op.eval (g.inputs.map fun i => a.getD i false) =
        (renameGate p g).op.eval ((renameGate p g).inputs.map fun i => b.getD i false) := by
          simp only [renameGate, List.map_map, Function.comp_def, h]
      unfold fire
      rw [← hvalue]
      exact extend p hlen hmin h _

theorem eval_eq {n : ℕ} (p : Fin n → Fin n) (C : Circuit) (x : Fin n → Bool) :
    (renameCircuit p C).eval (List.ofFn x) =
      C.eval (List.ofFn fun i => x (p i)) := by
  let a := List.ofFn fun i => x (p i)
  let b := List.ofFn x
  have ha : a.length = n := List.length_ofFn
  have hb : b.length = n := List.length_ofFn
  have h : ∀ j, a.getD j false = b.getD (renameWire p j) false := by
    intro j
    by_cases hj : j < n
    · have hr : renameWire p j < b.length := by
        rw [hb, renameWire, dite_eq_left hj]
        exact Fin.isLt _
      rw [List.getD_eq_getElem _ _ (ha ▸ hj), List.getD_eq_getElem _ _ hr]
      simp [a, b, renameWire, hj]
    · have hn : n ≤ j := Nat.le_of_not_lt hj
      rw [renameWire, dite_eq_right hj, List.getD_eq_default _ _ (ha.symm ▸ hn),
        List.getD_eq_default _ _ (hb.symm ▸ hn)]
  exact (foldl_eq p C.gates a b (ha.trans hb.symm) (by omega) h C.output).symm

theorem hasSize {n t : ℕ} (p : Fin n → Fin n) (f : (Fin n → Bool) → Bool)
    (h : HasCircuitSize n f t) :
    HasCircuitSize n (fun x => f (fun i => x (p i))) t := by
  obtain ⟨C, hfan, hsize, hvalue⟩ := h
  refine ⟨renameCircuit p C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
    simpa [renameGate] using hfan g0 hg0
  · simpa [renameCircuit, Circuit.size] using hsize
  · intro x
    rw [eval_eq]
    exact hvalue _

end Transport


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def word : ℕ := 17870283325432659968 + 18445896337342857216 * 2 ^ 64

def part0 (x : Fin 7 → Bool) : Bool := word.testBit (tableIndex x)

def part1 (x : Fin 6 → Bool) : Bool :=
  part0 (Restriction.insertBit (5 : Fin 7) true x)

def referenceTarget (x : Fin 6 → Bool) : Bool :=
  (16927599988839213696 : ℕ).testBit (tableIndex x)

def witness : Circuit :=
  ⟨[⟨.or, [2, 1]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.and, [12, 14]⟩], 15⟩

def back (i : Fin 6) : Fin 6 := ![5, 4, 3, 1, 2, 0] i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coreEq : ∀ x : Fin 6 → Bool, part1 (fun i => x (back i)) = referenceTarget x := by
  decide +kernel

theorem bound1 (t : ℕ) (h : HasCircuitSize 6 part1 t) : 8 ≤ t := by
  have hp := Transport.hasSize back _ h
  rw [show (fun x => part1 (fun i => x (back i))) = referenceTarget from funext coreEq] at hp
  exact referenceExact.2 t hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound0 : ∀ t : ℕ, HasCircuitSize 7 part0 t → 9 ≤ t := by
  refine Restriction.size_ge_add_one_of_restrict part0 (5 : Fin 7) true ?_ ?_ 8 bound1
  · exact ⟨(fun i => (27 : ℕ).testBit i.val), by decide +kernel⟩
  · exact ⟨(fun i => (0 : ℕ).testBit i.val), (fun i => (27 : ℕ).testBit i.val), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem solution : HasCircuitSize 7 part0 9 ∧ ∀ t : ℕ, HasCircuitSize 7 part0 t → 9 ≤ t :=
  ⟨⟨witness, by simp [FanInTwo, witness], by decide, by decide +kernel⟩, bound0⟩

end PEqualNP.Outside.V_meta_101031__k9

theorem PEqualNP.Outside.V_meta_101031__k9 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (PEqualNP.Outside.V_meta_101031__k9.word : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (PEqualNP.Outside.V_meta_101031__k9.word : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t) :=
  PEqualNP.Outside.V_meta_101031__k9.solution
