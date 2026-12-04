import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143627 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (18206078570575429632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [8, 9]⟩], 10⟩, ?_, by decide, ?_⟩
  · intro gate member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
