import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_140828 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (3689348814944026431 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.not, [7]⟩], 8⟩, ?_, by decide, ?_⟩
  · intro gate member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> simp
  · decide +kernel
