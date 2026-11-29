import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66754_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.or, [8, 12]⟩,
    ⟨GateOp.or, [12, 13]⟩,
    ⟨GateOp.or, [11, 12]⟩,
    ⟨GateOp.or, [9, 11]⟩,
    ⟨GateOp.and, [0, 16]⟩,
    ⟨GateOp.and, [2, 17]⟩,
    ⟨GateOp.and, [3, 13]⟩,
    ⟨GateOp.and, [4, 15]⟩,
    ⟨GateOp.and, [5, 14]⟩,
    ⟨GateOp.or, [18, 19]⟩,
    ⟨GateOp.or, [23, 20]⟩,
    ⟨GateOp.or, [24, 21]⟩,
    ⟨GateOp.or, [25, 22]⟩], 26⟩

end PEqualNP.Outside.L_meta_66754_aux

theorem PEqualNP.Outside.L_meta_66754 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7975632931 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_66754_aux.witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_66754_aux.witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
  · decide +kernel
