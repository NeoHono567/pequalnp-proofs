import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70213_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [4]⟩,
    ⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.or, [7, 11]⟩,
    ⟨GateOp.or, [8, 11]⟩,
    ⟨GateOp.and, [10, 12]⟩,
    ⟨GateOp.and, [4, 13]⟩,
    ⟨GateOp.or, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_70213_aux

theorem PEqualNP.Outside.L_meta_70213 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771111 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_70213_aux.witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_70213_aux.witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide
  · decide +kernel
