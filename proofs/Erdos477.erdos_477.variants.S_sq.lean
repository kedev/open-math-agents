import FormalConjectures.ErdosProblems.«477»

/-! Two elements of the complement with the same residue modulo four yield two
representations using squares. The complement is therefore finite, so adding
nonnegative squares cannot cover all the negative integers. -/

open Set

theorem OMA.solution : type_of% @Erdos477.erdos_477.variants.S_sq := by
  intro A
  by_contra! h
  obtain ⟨m, hm⟩ := (Finite.of_finite_image (toFinite _) (s := A)
    (f := fun a : ℤ => (a : ZMod 4)) (by
      intro a ha b hb e
      obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
      exact congrArg Prod.fst ((h _).unique (y₁ := (a, (k + 1)^2)) (y₂ := (b, (k - 1)^2))
        ⟨⟨ha, k + 1, by simp⟩, rfl⟩ ⟨⟨hb, k - 1, by simp⟩, by norm_num at hk; nlinarith⟩))).bddBelow
  obtain ⟨⟨a, _⟩, ⟨⟨ha, n, rfl⟩, e⟩, -⟩ := h (m - 1)
  simp at e
  nlinarith [hm ha]
