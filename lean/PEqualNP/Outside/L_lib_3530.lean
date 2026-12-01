import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3530_aux

def relation : Finset (Fin 3 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 3, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 7} : Finset Nat) ↔ (0 : Nat) = 1))

def bits (k : Nat) (v : Bool) : ZMod k := if v then 1 else 0

def belongs (k : Nat) (R : Finset (Fin 3 → Bool)) (x : Fin 3 → Bool) : Prop :=
  ∃ c : (Fin 3 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bits k (p i)) = bits k (x i)

noncomputable def hull (k : Nat) (R : Finset (Fin 3 → Bool)) : Finset (Fin 3 → Bool) :=
  @Finset.filter _ (fun x => belongs k R x) (fun x => Classical.propDecidable (belongs k R x)) Finset.univ

def point (code : Nat) (i : Fin 3) : Bool := code.testBit i.val

theorem threePoints {k : Nat} {R : Finset (Fin 3 → Bool)} {a b c x : Fin 3 → Bool}
    (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R)
    (value : ∀ i, bits k (a i) + bits k (b i) - bits k (c i) = bits k (x i)) :
    belongs k R x := by
  classical
  refine ⟨fun p => (if p = a then 1 else 0) + (if p = b then 1 else 0) -
      (if p = c then 1 else 0), ?_, ?_⟩
  · simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, ha, hb, hc]
  · intro i
    simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
    simpa [ha, hb, hc] using value i

set_option maxHeartbeats 4000000 in
theorem chosenBelongs : belongs 2 relation (point 0) := by
  exact threePoints (a := point 1) (b := point 2) (c := point 3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem chosenMissing : point 0 ∉ relation := by decide +kernel

end PEqualNP.Outside.L_lib_3530_aux

open PEqualNP.Outside.L_lib_3530_aux

theorem PEqualNP.Outside.L_lib_3530 :
    ¬ (
    let rel : Finset (Fin 3 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 3, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 7} : Finset Nat) ↔ (0 : Nat) = 1))
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 3 → Bool) → (Fin 3 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 3 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 3 → Bool) → Finset (Fin 3 → Bool) := fun k R =>
      @Finset.filter (Fin 3 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    hull 2 rel = rel
    ) := by
  classical
  intro equality
  have same : hull 2 relation = relation := equality
  have inside : point 0 ∈ hull 2 relation :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, chosenBelongs⟩
  exact chosenMissing (same ▸ inside)
