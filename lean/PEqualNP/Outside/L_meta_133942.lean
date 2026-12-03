import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133942

open PEqualNP.CircuitLowerBounds

/-- A 13-gate AND/OR/NOT circuit on 10 input wires (rows 0 to 4, columns 5 to 9). -/
def circ : Circuit :=
  { gates := [⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [2, 5]⟩,
      ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.not, [11]⟩,
      ⟨GateOp.and, [13, 15]⟩, ⟨GateOp.or, [12, 16]⟩, ⟨GateOp.or, [9, 14]⟩,
      ⟨GateOp.and, [17, 18]⟩, ⟨GateOp.not, [19]⟩, ⟨GateOp.or, [17, 18]⟩,
      ⟨GateOp.and, [20, 21]⟩],
    output := 22 }

theorem circ_fanInTwo : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

theorem circ_readsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circ := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
  decide

theorem circ_represents :
    PEqualNP.Represents.Represents
      (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20559175 (5 * i.val + j.val)) circ := by
  decide

end PEqualNP.Outside.L_meta_133942

theorem PEqualNP.Outside.L_meta_133942 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 13 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20559175 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_133942.circ, PEqualNP.Outside.L_meta_133942.circ_fanInTwo,
    PEqualNP.Outside.L_meta_133942.circ_readsBack, by decide,
    PEqualNP.Outside.L_meta_133942.circ_represents⟩
