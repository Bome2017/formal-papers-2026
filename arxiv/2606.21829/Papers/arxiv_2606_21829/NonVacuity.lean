module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristhian Garay-López, Johana
   Luviano-Flores, Carla Valencia-Negrete, "Elementary solutions of ordinary tropical
   differential equations, and vanishing orders of solutions of algebraic differential
   equations", arXiv:2606.21829v1 (https://arxiv.org/abs/2606.21829). Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_21829.ErrataLoci

/-!
# Joint Non-Vacuity and Geometric Verification Witnesses

This module establishes:
1. Joint non-vacuity witnesses showing that all main regularity notions (`SupportSet.IsRegular`,
   `SupportSet.IsLaurentRegular`, `SupportSet.IsHahnHomRegular`, `SupportSet.IsHahnRegular`) are
   simultaneously satisfiable on genuine non-degenerate nonlinear inhomogeneous (`{y₀, y₂, y₁²}`),
   sparse degree-`1` homogeneous (`{y₀, y₂}`), and nonlinear degree-`2` homogeneous (`{y₀², y₂²}`)
   support sets under standard Lean axioms.
2. Constructive witnesses confirming `GLV.tex:1216, 1224` (`Z_{R,a}` is non-algebraic / not a union
   of hyperplanes, and `Y_R` and `Z_{R,a}` are incomparable for `a < k - 1`).
-/

public section

namespace Papers.arxiv_2606_21829

section NonVacuity

private lemma initSubset_range_two_props {a : ℕ} {R : Finset ℕ}
    (ha : a ∈ Finset.range 2) (hR : R ∈ nonemptyInitSubsets (a + 1)) :
    R.Nonempty ∧ (∀ x ∈ R, x = 0 ∨ x = 1) ∧ ¬ (R.filter (2 ≤ ·)).Nonempty ∧
      ∀ c : ℕ, slopePart (Finsupp.single 0 c) R = 0 ∧
        slopePart (Finsupp.single 2 c) R = c := by
  have hRa := (mem_nonemptyInitSubsets_iff.mp hR).1
  have hRne := (mem_nonemptyInitSubsets_iff.mp hR).2
  have hRk : R ⊆ Finset.range 2 := fun n hn ↦
    Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp (hRa hn)) (Finset.mem_range.mp ha))
  have hR01 : ∀ x ∈ R, x = 0 ∨ x = 1 := fun x hx ↦ by
    have := Finset.mem_range.mp (hRk hx); omega
  have hne2 : ¬ (R.filter (2 ≤ ·)).Nonempty := by
    rintro ⟨x, hx⟩; rw [Finset.mem_filter] at hx
    rcases hR01 x hx.1 with rfl | rfl <;> omega
  refine ⟨hRne, hR01, hne2, fun c ↦ ⟨?_, ?_⟩⟩
  · rw [slopePart_def, Finsupp.sum_single_index (by simp)]; simp [hRne]
  · rw [slopePart_def, Finsupp.sum_single_index (by simp)]; simp [hne2]

/-- Nonlinear, non-homogeneous support set `S = {y₀, y₂, y₁²}` of order `2`. -/
noncomputable def nonVacInhomSupport : SupportSet where
  k := 2
  hk := by omega
  monomials := {Finsupp.single 0 1, Finsupp.single 2 1, Finsupp.single 1 2}
  zero_notMem := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      [have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h.symm;
       have := congrArg (fun f : ℕ →₀ ℕ ↦ f 2) h.symm;
       have := congrArg (fun f : ℕ →₀ ℕ ↦ f 1) h.symm] <;> simp at this
  one_lt_card := by
    have hm0 : Finsupp.single 0 1 ∈ ({Finsupp.single 0 1, Finsupp.single 2 1,
        Finsupp.single 1 2} : Finset (ℕ →₀ ℕ)) := by simp
    have hm2 : Finsupp.single 2 1 ∈ ({Finsupp.single 0 1, Finsupp.single 2 1,
        Finsupp.single 1 2} : Finset (ℕ →₀ ℕ)) := by simp
    have hne : Finsupp.single 0 1 ≠ Finsupp.single 2 1 := fun h ↦ by
      have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h; simp at this
    exact Finset.one_lt_card.mpr ⟨_, hm0, _, hm2, hne⟩
  order_le := by
    intro M hM i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl | rfl <;>
      · have hj := Finset.mem_singleton.mp (Finsupp.support_single_subset hi); omega
  exists_order_eq := ⟨Finsupp.single 2 1, by simp, by simp⟩

/-- Joint non-vacuity witness on the nonlinear, non-homogeneous `SupportSet` `{y₀, y₂, y₁²}`:
`P = y₀ + t y₂ + t⁵ y₁²` simultaneously satisfies `IsRegular`, `IsLaurentRegular`, and
`IsHahnRegular`, with `P ∉ hahnInitSingLocus` and `P ∉ omegaLocus`. -/
theorem nonvacuity_nonlinear_inhom_regular :
    let P : nonVacInhomSupport.monomials → ℤ := fun M ↦
      if M.1 = Finsupp.single 2 1 then 1 else if M.1 = Finsupp.single 1 2 then 5 else 0
    ¬ nonVacInhomSupport.IsHomogeneous ∧
    SupportSet.IsRegular P ∧
    SupportSet.IsLaurentRegular P ∧
    SupportSet.IsHahnRegular P ∧
    P ∉ hahnInitSingLocus nonVacInhomSupport ∧
    P ∉ omegaLocus nonVacInhomSupport := by
  intro P
  have hk2 : nonVacInhomSupport.k = 2 := rfl
  have he0 : Finsupp.single 0 1 ∈ nonVacInhomSupport.monomials := by simp [nonVacInhomSupport]
  have he2 : Finsupp.single 2 1 ∈ nonVacInhomSupport.monomials := by simp [nonVacInhomSupport]
  have he12 : Finsupp.single 1 2 ∈ nonVacInhomSupport.monomials := by simp [nonVacInhomSupport]
  have hne02 : Finsupp.single 0 1 ≠ Finsupp.single 2 1 := fun h ↦ by
    have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h; simp at this
  have hne012 : Finsupp.single 0 1 ≠ Finsupp.single 1 2 := fun h ↦ by
    have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h; simp at this
  have hne212 : Finsupp.single 2 1 ≠ Finsupp.single 1 2 := fun h ↦ by
    have := congrArg (fun f : ℕ →₀ ℕ ↦ f 2) h; simp at this
  have hinhom : ¬ nonVacInhomSupport.IsHomogeneous := by
    rw [SupportSet.isHomogeneous_iff]
    have h1 : 1 ∈ nonVacInhomSupport.degSet :=
      nonVacInhomSupport.mem_degSet_iff.mpr ⟨_, he0, diffDeg_single 0 1⟩
    have h2 : 2 ∈ nonVacInhomSupport.degSet :=
      nonVacInhomSupport.mem_degSet_iff.mpr ⟨_, he12, diffDeg_single 1 2⟩
    intro hc1
    have h12 : (1 : ℕ) = 2 := Finset.card_le_one.mp hc1.le 1 h1 2 h2
    omega
  have hmin_eq : nonVacInhomSupport.minDeg = 1 :=
    le_antisymm ((nonVacInhomSupport.minDeg_le_diffDeg he0).trans_eq (diffDeg_single 0 1))
      nonVacInhomSupport.minDeg_pos
  have hmax_eq : nonVacInhomSupport.maxDeg = 2 := by
    refine le_antisymm ?_
      ((diffDeg_single 1 2).symm.trans_le (nonVacInhomSupport.diffDeg_le_maxDeg he12))
    rw [nonVacInhomSupport.maxDeg_def, Finset.max'_le_iff]
    intro d hd; obtain ⟨M, hM, rfl⟩ := nonVacInhomSupport.mem_degSet_iff.mp hd
    simp only [nonVacInhomSupport, Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl | rfl <;> simp [diffDeg_single]
  have hnot_deg1 : ¬ IsBendPoint (nonVacInhomSupport.degSlice 1).attach
      (discSliceHom nonVacInhomSupport (nonVacInhomSupport.degSlice 1)
        (nonVacInhomSupport.degSlice_subset 1) P) := by
    rw [isBendPoint_iff]
    rintro ⟨_, M₁, _, M₂, _, hM12, h1, h2⟩
    have hm2 : Finsupp.single 2 1 ∈ nonVacInhomSupport.degSlice 1 :=
      nonVacInhomSupport.mem_degSlice_iff.mpr ⟨he2, diffDeg_single 2 1⟩
    have hv2 : discSliceHom nonVacInhomSupport (nonVacInhomSupport.degSlice 1)
        (nonVacInhomSupport.degSlice_subset 1) P ⟨Finsupp.single 2 1, hm2⟩ =
        ((1 : ℝ) : WithTop ℝ) := by
      rw [discSliceHom_apply, hk2, kWeight_def, Finsupp.sum_single_index (by simp)]; simp [P]
    have huniq : ∀ M : nonVacInhomSupport.degSlice 1,
        discSliceHom nonVacInhomSupport (nonVacInhomSupport.degSlice 1)
          (nonVacInhomSupport.degSlice_subset 1) P M =
          (nonVacInhomSupport.degSlice 1).attach.inf
            (discSliceHom nonVacInhomSupport (nonVacInhomSupport.degSlice 1)
              (nonVacInhomSupport.degSlice_subset 1) P) →
        M = ⟨Finsupp.single 2 1, hm2⟩ := by
      intro M hM
      have hle : discSliceHom nonVacInhomSupport (nonVacInhomSupport.degSlice 1)
          (nonVacInhomSupport.degSlice_subset 1) P M ≤ ((1 : ℝ) : WithTop ℝ) :=
        hM ▸ (Finset.inf_le (Finset.mem_attach _ ⟨Finsupp.single 2 1, hm2⟩)).trans_eq hv2
      obtain ⟨hMm, hMd⟩ := nonVacInhomSupport.mem_degSlice_iff.mp M.2
      simp only [nonVacInhomSupport, Finset.mem_insert, Finset.mem_singleton] at hMm
      rcases hMm with h | h | h
      · exfalso
        have hm0 : Finsupp.single 0 1 ∈ nonVacInhomSupport.degSlice 1 :=
          nonVacInhomSupport.mem_degSlice_iff.mpr ⟨he0, diffDeg_single 0 1⟩
        have hEq : M = ⟨Finsupp.single 0 1, hm0⟩ := Subtype.ext h
        rw [hEq, discSliceHom_apply, hk2, kWeight_def, Finsupp.sum_single_index (by simp)] at hle
        simp [P, hne02, hne012] at hle
      · exact Subtype.ext h
      · rw [h, diffDeg_single] at hMd; omega
    exact hM12 ((huniq M₁ h1).trans (huniq M₂ h2).symm)
  have hnot_deg2 : ¬ IsBendPoint (nonVacInhomSupport.degSlice 2).attach
      (discSliceHom nonVacInhomSupport (nonVacInhomSupport.degSlice 2)
        (nonVacInhomSupport.degSlice_subset 2) P) := by
    rw [isBendPoint_iff]
    rintro ⟨_, M₁, _, M₂, _, hM12, h1, h2⟩
    have hcard1 : (nonVacInhomSupport.degSlice 2).card ≤ 1 := by
      refine (Finset.card_le_card (t := {Finsupp.single 1 2}) fun M hM ↦ ?_).trans (by simp)
      obtain ⟨hMm, hMd⟩ := nonVacInhomSupport.mem_degSlice_iff.mp hM
      simp only [nonVacInhomSupport, Finset.mem_insert, Finset.mem_singleton] at hMm
      rcases hMm with rfl | rfl | rfl <;> [simp [diffDeg_single] at hMd;
        simp [diffDeg_single] at hMd; exact Finset.mem_singleton_self _]
    exact hM12 (Subtype.ext (Finset.card_le_one.mp hcard1 M₁.1 M₁.2 M₂.1 M₂.2))
  have hnot_om : P ∉ omegaLocus nonVacInhomSupport := by
    rw [mem_omegaLocus_iff]
    rintro ⟨d, hd, hbend⟩
    have hcongr : ∀ {d' : ℕ},
        (fun M : nonVacInhomSupport.degSlice d' ↦
          ((P ⟨M.1, nonVacInhomSupport.degSlice_subset d' M.2⟩ +
            kWeight nonVacInhomSupport.k M.1 : ℝ) : WithTop ℝ)) =
        discSliceHom nonVacInhomSupport (nonVacInhomSupport.degSlice d')
          (nonVacInhomSupport.degSlice_subset d') P := fun {d'} ↦ by
      ext M; exact (discSliceHom_apply _ _ _ _ _).symm
    obtain ⟨M, hM, rfl⟩ := nonVacInhomSupport.mem_degSet_iff.mp hd
    simp only [nonVacInhomSupport, Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl | rfl <;> rw [diffDeg_single, hcongr] at hbend
    · exact hnot_deg1 hbend
    · exact hnot_deg1 hbend
    · exact hnot_deg2 hbend
  have hcast : ∀ {S : SupportSet} (Q : S.monomials → ℤ) {T₁ T₂ : Finset (ℕ →₀ ℕ)}
      (h1 : T₁ ⊆ S.monomials) (h2 : T₂ ⊆ S.monomials), T₁ = T₂ →
      IsBendPoint T₁.attach (discSliceHom S T₁ h1 Q) →
      IsBendPoint T₂.attach (discSliceHom S T₂ h2 Q) := by
    rintro S Q T₁ T₂ h1 h2 rfl h; exact h
  have hnot_minDeg : P ∉ minDegSingLocus nonVacInhomSupport := by
    rw [mem_minDegSingLocus_iff]
    intro h
    exact hnot_deg1 (hcast P nonVacInhomSupport.minDegSlice_subset
      (nonVacInhomSupport.degSlice_subset 1)
      (by rw [nonVacInhomSupport.minDegSlice_def, hmin_eq]) h)
  have hnot_maxDeg : P ∉ maxDegSingLocus nonVacInhomSupport := by
    rw [mem_maxDegSingLocus_iff]
    intro h
    exact hnot_deg2 (hcast P nonVacInhomSupport.maxDegSlice_subset
      (nonVacInhomSupport.degSlice_subset 2)
      (by rw [nonVacInhomSupport.maxDegSlice_def, hmax_eq]) h)
  have hnot_branch : ∀ a R, R ∈ nonemptyInitSubsets (a + 1) → a ∈ Finset.range 2 →
      P ∉ hahnBranchLocus nonVacInhomSupport a R := by
    intro a R hR ha hPR
    obtain ⟨M₁, M₂, hM12, hsl, hconst⟩ := hahnBranchLocus_subset_hyperplane_union a R hPR
    obtain ⟨hRne, hR01, _, hslopes⟩ := initSubset_range_two_props ha hR
    obtain ⟨hsl0, hsl2⟩ := hslopes 1
    have hm12' : M₁.1 ≠ M₂.1 := fun h ↦ hM12 (Subtype.ext h)
    by_cases h1mem : 1 ∈ R
    · have hne1 : (R.filter (1 ≤ ·)).Nonempty := ⟨1, Finset.mem_filter.mpr ⟨h1mem, le_rfl⟩⟩
      have hsl12 : slopePart (Finsupp.single 1 2) R = 0 := by
        rw [slopePart_def, Finsupp.sum_single_index (by simp)]; simp [hne1]
      have hmin1 : (R.filter (1 ≤ ·)).min' hne1 = 1 :=
        le_antisymm (Finset.min'_le _ 1 (Finset.mem_filter.mpr ⟨h1mem, le_rfl⟩))
          (Finset.le_min' _ _ _ fun x hx ↦ (Finset.mem_filter.mp hx).2)
      have hc12 : constPart (Finsupp.single 1 2) R = 0 := by
        rw [constPart_def, Finsupp.sum_single_index (by simp)]; simp [hne1, hmin1]
      have hc0_le : constPart (Finsupp.single 0 1) R ≤ 1 := by
        rw [constPart_def, Finsupp.sum_single_index (by simp)]
        simp only [Nat.zero_le, Finset.filter_true, hRne, ↓reduceDIte, Nat.cast_zero, sub_zero]
        have hmem_m := Finset.min'_mem R hRne
        rcases hR01 _ hmem_m with h0 | h1
        · rw [h0]; omega
        · rw [h1]; omega
      have hc0_ge : 0 ≤ constPart (Finsupp.single 0 1) R := by
        rw [constPart_def, Finsupp.sum_single_index (by simp)]
        simp only [Nat.zero_le, Finset.filter_true, hRne, ↓reduceDIte, Nat.cast_zero, sub_zero]
        omega
      have hpair : (M₁.1 = Finsupp.single 0 1 ∧ M₂.1 = Finsupp.single 1 2) ∨
          (M₁.1 = Finsupp.single 1 2 ∧ M₂.1 = Finsupp.single 0 1) := by
        have hm1 := M₁.2; have hm2 := M₂.2
        simp only [nonVacInhomSupport, Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        rcases hm1 with h1 | h1 | h1 <;> rcases hm2 with h2 | h2 | h2
        · exact absurd (h1.trans h2.symm) hm12'
        · rw [h1, h2, hsl0, hsl2] at hsl; omega
        · exact Or.inl ⟨h1, h2⟩
        · rw [h1, h2, hsl2, hsl0] at hsl; omega
        · exact absurd (h1.trans h2.symm) hm12'
        · rw [h1, h2, hsl2, hsl12] at hsl; omega
        · exact Or.inr ⟨h1, h2⟩
        · rw [h1, h2, hsl12, hsl2] at hsl; omega
        · exact absurd (h1.trans h2.symm) hm12'
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hP1 : P M₁ = 0 := by
          have : M₁ = ⟨Finsupp.single 0 1, he0⟩ := Subtype.ext h1
          rw [this]; simp [P, hne02, hne012]
        have hP2 : P M₂ = 5 := by
          have : M₂ = ⟨Finsupp.single 1 2, he12⟩ := Subtype.ext h2
          rw [this]; simp [P, hne212.symm]
        rw [h1, h2] at hconst; omega
      · have hP1 : P M₁ = 5 := by
          have : M₁ = ⟨Finsupp.single 1 2, he12⟩ := Subtype.ext h1
          rw [this]; simp [P, hne212.symm]
        have hP2 : P M₂ = 0 := by
          have : M₂ = ⟨Finsupp.single 0 1, he0⟩ := Subtype.ext h2
          rw [this]; simp [P, hne02, hne012]
        rw [h1, h2] at hconst; omega
    · have hne1 : ¬ (R.filter (1 ≤ ·)).Nonempty := by
        rintro ⟨x, hx⟩; rw [Finset.mem_filter] at hx
        rcases hR01 x hx.1 with rfl | rfl
        · omega
        · exact h1mem hx.1
      have hsl12 : slopePart (Finsupp.single 1 2) R = 2 := by
        rw [slopePart_def, Finsupp.sum_single_index (by simp)]; simp [hne1]
      have hm1 := M₁.2; have hm2 := M₂.2
      simp only [nonVacInhomSupport, Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      rcases hm1 with h1 | h1 | h1 <;> rcases hm2 with h2 | h2 | h2 <;>
        [exact absurd (h1.trans h2.symm) hm12';
         rw [h1, h2, hsl0, hsl2] at hsl;
         rw [h1, h2, hsl0, hsl12] at hsl;
         rw [h1, h2, hsl2, hsl0] at hsl;
         exact absurd (h1.trans h2.symm) hm12';
         rw [h1, h2, hsl2, hsl12] at hsl;
         rw [h1, h2, hsl12, hsl0] at hsl;
         rw [h1, h2, hsl12, hsl2] at hsl;
         exact absurd (h1.trans h2.symm) hm12'] <;> omega
  have hnot_YH : P ∉ hahnInitSingLocus nonVacInhomSupport := by
    rw [mem_hahnInitSingLocus_iff]
    rintro ⟨a, ha, R, hR, hPR⟩
    exact hnot_branch a R hR (hk2 ▸ ha) hPR
  have hnot_asymp : P ∉ asympInitSingLocus nonVacInhomSupport := fun h ↦
    hnot_YH (asympInitSingLocus_subset_hahnInitSingLocus nonVacInhomSupport h)
  have hreg : SupportSet.IsRegular P := by
    rw [SupportSet.isRegular_iff, mem_regSingLocus_iff, not_or]
    exact ⟨hnot_asymp, hnot_minDeg⟩
  have hlreg : SupportSet.IsLaurentRegular P := by
    rw [SupportSet.isLaurentRegular_iff, mem_laurentSingLocus_iff, not_or]
    exact ⟨SupportSet.isRegular_iff.mp hreg, hnot_maxDeg⟩
  have hhreg : SupportSet.IsHahnRegular P :=
    (isHahnRegular_of_notMem_hahnInitSingLocus_notMem_omegaLocus hnot_YH hnot_om).1
  exact ⟨hinhom, hreg, hlreg, hhreg, hnot_YH, hnot_om⟩

/-- Joint non-vacuity witness on the degree-`1` (non-full-linear) homogeneous `SupportSet`
`{y₀, y₂}` (`k = 2`): `P = y₀ + t y₂` satisfies `IsHahnHomRegular P`, `IsRegular P`,
`IsLaurentRegular P`, and `IsHahnRegular P`. -/
theorem nonvacuity_hom_regular :
    let P : errataSupportPairY0Y2.monomials → ℤ := fun M ↦
      if M.1 = Finsupp.single 2 1 then 1 else 0
    errataSupportPairY0Y2.IsHomogeneous ∧
    SupportSet.IsHahnHomRegular P ∧
    SupportSet.IsRegular P ∧
    SupportSet.IsLaurentRegular P ∧
    SupportSet.IsHahnRegular P := by
  intro P
  have hk2 : errataSupportPairY0Y2.k = 2 := errataSupportPairY0Y2_k
  have he0 : Finsupp.single 0 1 ∈ errataSupportPairY0Y2.monomials := by
    rw [errataSupportPairY0Y2_monomials]; simp
  have he2 : Finsupp.single 2 1 ∈ errataSupportPairY0Y2.monomials := by
    rw [errataSupportPairY0Y2_monomials]; simp
  have hne02 : Finsupp.single 0 1 ≠ Finsupp.single 2 1 := fun h ↦ by
    have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h; simp at this
  have hhom : errataSupportPairY0Y2.IsHomogeneous := by
    rw [SupportSet.isHomogeneous_iff]
    have hsub : errataSupportPairY0Y2.degSet ⊆ {1} := by
      intro d hd; obtain ⟨M, hM, rfl⟩ := errataSupportPairY0Y2.mem_degSet_iff.mp hd
      simp only [errataSupportPairY0Y2_monomials, Finset.mem_insert,
        Finset.mem_singleton] at hM
      rcases hM with rfl | rfl <;> simp [diffDeg_single]
    have hge : 1 ≤ errataSupportPairY0Y2.degSet.card :=
      Finset.card_pos.mpr errataSupportPairY0Y2.degSet_nonempty
    have hle : errataSupportPairY0Y2.degSet.card ≤ 1 :=
      (Finset.card_le_card hsub).trans (by simp)
    omega
  have hnot_YH : P ∉ hahnInitSingLocus errataSupportPairY0Y2 := by
    rw [mem_hahnInitSingLocus_iff]
    rintro ⟨a, ha, R, hR, hPR⟩
    obtain ⟨M₁, M₂, hM12, hsl, _⟩ := hahnBranchLocus_subset_hyperplane_union a R hPR
    obtain ⟨_, _, _, hslopes⟩ := initSubset_range_two_props (errataSupportPairY0Y2_k ▸ ha) hR
    obtain ⟨hsl0, hsl2⟩ := hslopes 1
    have hm12' : M₁.1 ≠ M₂.1 := fun h ↦ hM12 (Subtype.ext h)
    have hm1 := M₁.2; have hm2 := M₂.2
    simp only [errataSupportPairY0Y2_monomials, Finset.mem_insert,
      Finset.mem_singleton] at hm1 hm2
    rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hm12'
    · rw [h1, h2, hsl0, hsl2] at hsl; omega
    · rw [h1, h2, hsl2, hsl0] at hsl; omega
    · exact absurd (h1.trans h2.symm) hm12'
  have hnot_hom : P ∉ homSingLocus errataSupportPairY0Y2 := by
    rw [mem_homSingLocus_iff, isBendPoint_iff]
    rintro ⟨_, M₁, _, M₂, _, hM12, h1, h2⟩
    have hv2 : discSliceHom errataSupportPairY0Y2 errataSupportPairY0Y2.monomials
        Finset.Subset.rfl P ⟨Finsupp.single 2 1, he2⟩ = ((1 : ℝ) : WithTop ℝ) := by
      rw [discSliceHom_apply, hk2, kWeight_def, Finsupp.sum_single_index (by simp)]; simp [P]
    have huniq : ∀ M : errataSupportPairY0Y2.monomials,
        discSliceHom errataSupportPairY0Y2 errataSupportPairY0Y2.monomials Finset.Subset.rfl P M =
          errataSupportPairY0Y2.monomials.attach.inf
            (discSliceHom errataSupportPairY0Y2 errataSupportPairY0Y2.monomials
              Finset.Subset.rfl P) →
        M = ⟨Finsupp.single 2 1, he2⟩ := by
      intro M hM
      have hle : discSliceHom errataSupportPairY0Y2 errataSupportPairY0Y2.monomials
          Finset.Subset.rfl P M ≤ ((1 : ℝ) : WithTop ℝ) :=
        hM ▸ (Finset.inf_le (Finset.mem_attach _ ⟨Finsupp.single 2 1, he2⟩)).trans_eq hv2
      have hm := M.2
      simp only [errataSupportPairY0Y2_monomials, Finset.mem_insert,
        Finset.mem_singleton] at hm
      rcases hm with h | h
      · exfalso; have hEq : M = ⟨Finsupp.single 0 1, he0⟩ := Subtype.ext h
        rw [hEq, discSliceHom_apply, hk2, kWeight_def,
          Finsupp.sum_single_index (by simp)] at hle
        simp [P, hne02] at hle
      · exact Subtype.ext h
    exact hM12 ((huniq M₁ h1).trans (huniq M₂ h2).symm)
  have hhhom : SupportSet.IsHahnHomRegular P := by
    rw [SupportSet.isHahnHomRegular_iff, mem_hahnHomSingLocus_iff, not_or]
    exact ⟨hnot_YH, hnot_hom⟩
  have hnot_asymp : P ∉ asympInitSingLocus errataSupportPairY0Y2 := fun h ↦
    hnot_YH (asympInitSingLocus_subset_hahnInitSingLocus errataSupportPairY0Y2 h)
  have hreg : SupportSet.IsRegular P := by
    rw [SupportSet.isRegular_iff, mem_regSingLocus_iff, not_or]
    rw [← minDegSingLocus_eq_homSingLocus hhom] at hnot_hom
    exact ⟨hnot_asymp, hnot_hom⟩
  have hlreg : SupportSet.IsLaurentRegular P := by
    rw [SupportSet.isLaurentRegular_iff, mem_laurentSingLocus_iff, not_or]
    rw [← maxDegSingLocus_eq_homSingLocus hhom] at hnot_hom
    exact ⟨SupportSet.isRegular_iff.mp hreg, hnot_hom⟩
  have hhreg : SupportSet.IsHahnRegular P := by
    rw [SupportSet.isHahnRegular_iff]
    refine ⟨hnot_YH, ?_⟩
    rw [(hahnMinSolSetTail_homogeneous hhom P).1 hnot_hom]
    exact Set.finite_empty
  exact ⟨hhom, hhhom, hreg, hlreg, hhreg⟩

/-- Nonlinear homogeneous support set `S = {y₀², y₂²}` of order `2` and degree `2 > 1`
(`GLV.tex:144`). -/
noncomputable def nonVacNonlinearHomSupport : SupportSet where
  k := 2
  hk := by omega
  monomials := {Finsupp.single 0 2, Finsupp.single 2 2}
  zero_notMem := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor <;> intro h
    · have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h.symm; simp at this
    · have := congrArg (fun f : ℕ →₀ ℕ ↦ f 2) h.symm; simp at this
  one_lt_card := by
    have hne : Finsupp.single 0 2 ≠ Finsupp.single 2 2 := fun h ↦ by
      have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h; simp at this
    rw [Finset.card_pair hne]; omega
  order_le := by
    intro M hM i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl <;>
      · have hj := Finset.mem_singleton.mp (Finsupp.support_single_subset hi); omega
  exists_order_eq := ⟨Finsupp.single 2 2, by simp, by simp⟩

/-- Joint non-vacuity witness on the genuine nonlinear homogeneous `SupportSet` `{y₀², y₂²}`
(`k = 2`, `deg = 2 > 1`): `P = y₀² + t y₂²` satisfies `IsHomogeneous` with `minDeg = 2 > 1`,
`IsHahnHomRegular P`, `IsRegular P`, `IsLaurentRegular P`, and `IsHahnRegular P`. -/
theorem nonvacuity_nonlinear_hom_regular :
    let P : nonVacNonlinearHomSupport.monomials → ℤ := fun M ↦
      if M.1 = Finsupp.single 2 2 then 1 else 0
    nonVacNonlinearHomSupport.IsHomogeneous ∧
    1 < nonVacNonlinearHomSupport.minDeg ∧
    SupportSet.IsHahnHomRegular P ∧
    SupportSet.IsRegular P ∧
    SupportSet.IsLaurentRegular P ∧
    SupportSet.IsHahnRegular P := by
  intro P
  have hk2 : nonVacNonlinearHomSupport.k = 2 := rfl
  have he0 : Finsupp.single 0 2 ∈ nonVacNonlinearHomSupport.monomials := by
    simp [nonVacNonlinearHomSupport]
  have he2 : Finsupp.single 2 2 ∈ nonVacNonlinearHomSupport.monomials := by
    simp [nonVacNonlinearHomSupport]
  have hne02 : Finsupp.single 0 2 ≠ Finsupp.single 2 2 := fun h ↦ by
    have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h; simp at this
  have hdeg2 : nonVacNonlinearHomSupport.degSet = {2} := by
    ext d; simp only [nonVacNonlinearHomSupport.mem_degSet_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨M, hM, rfl⟩
      simp only [nonVacNonlinearHomSupport, Finset.mem_insert, Finset.mem_singleton] at hM
      rcases hM with rfl | rfl <;> simp [diffDeg_single]
    · rintro rfl; exact ⟨Finsupp.single 0 2, he0, diffDeg_single 0 2⟩
  have hhom : nonVacNonlinearHomSupport.IsHomogeneous := by
    rw [SupportSet.isHomogeneous_iff, hdeg2, Finset.card_singleton]
  have hminDeg : 1 < nonVacNonlinearHomSupport.minDeg := by
    have hm : nonVacNonlinearHomSupport.minDeg = 2 := by
      rw [nonVacNonlinearHomSupport.minDeg_def]
      simp only [hdeg2, Finset.min'_singleton]
    omega
  have hnot_YH : P ∉ hahnInitSingLocus nonVacNonlinearHomSupport := by
    rw [mem_hahnInitSingLocus_iff]
    rintro ⟨a, ha, R, hR, hPR⟩
    obtain ⟨M₁, M₂, hM12, hsl, _⟩ := hahnBranchLocus_subset_hyperplane_union a R hPR
    obtain ⟨_, _, _, hslopes⟩ := initSubset_range_two_props (hk2 ▸ ha) hR
    obtain ⟨hsl0, hsl2⟩ := hslopes 2
    have hm12' : M₁.1 ≠ M₂.1 := fun h ↦ hM12 (Subtype.ext h)
    have hm1 := M₁.2; have hm2 := M₂.2
    simp only [nonVacNonlinearHomSupport, Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hm12'
    · rw [h1, h2, hsl0, hsl2] at hsl; omega
    · rw [h1, h2, hsl2, hsl0] at hsl; omega
    · exact absurd (h1.trans h2.symm) hm12'
  have hnot_hom : P ∉ homSingLocus nonVacNonlinearHomSupport := by
    rw [mem_homSingLocus_iff, isBendPoint_iff]
    rintro ⟨_, M₁, _, M₂, _, hM12, h1, h2⟩
    have hv2 : discSliceHom nonVacNonlinearHomSupport nonVacNonlinearHomSupport.monomials
        Finset.Subset.rfl P ⟨Finsupp.single 2 2, he2⟩ = ((1 : ℝ) : WithTop ℝ) := by
      rw [discSliceHom_apply, hk2, kWeight_def, Finsupp.sum_single_index (by simp)]; simp [P]
    have huniq : ∀ M : nonVacNonlinearHomSupport.monomials,
        discSliceHom nonVacNonlinearHomSupport nonVacNonlinearHomSupport.monomials
            Finset.Subset.rfl P M =
          nonVacNonlinearHomSupport.monomials.attach.inf
            (discSliceHom nonVacNonlinearHomSupport nonVacNonlinearHomSupport.monomials
              Finset.Subset.rfl P) →
        M = ⟨Finsupp.single 2 2, he2⟩ := by
      intro M hM
      have hle : discSliceHom nonVacNonlinearHomSupport nonVacNonlinearHomSupport.monomials
          Finset.Subset.rfl P M ≤ ((1 : ℝ) : WithTop ℝ) :=
        hM ▸ (Finset.inf_le (Finset.mem_attach _ ⟨Finsupp.single 2 2, he2⟩)).trans_eq hv2
      have hm := M.2
      simp only [nonVacNonlinearHomSupport, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h
      · exfalso; have hEq : M = ⟨Finsupp.single 0 2, he0⟩ := Subtype.ext h
        rw [hEq, discSliceHom_apply, hk2, kWeight_def,
          Finsupp.sum_single_index (by simp)] at hle
        simp [P, hne02] at hle
      · exact Subtype.ext h
    exact hM12 ((huniq M₁ h1).trans (huniq M₂ h2).symm)
  have hhhom : SupportSet.IsHahnHomRegular P := by
    rw [SupportSet.isHahnHomRegular_iff, mem_hahnHomSingLocus_iff, not_or]
    exact ⟨hnot_YH, hnot_hom⟩
  have hnot_asymp : P ∉ asympInitSingLocus nonVacNonlinearHomSupport := fun h ↦
    hnot_YH (asympInitSingLocus_subset_hahnInitSingLocus nonVacNonlinearHomSupport h)
  have hreg : SupportSet.IsRegular P := by
    rw [SupportSet.isRegular_iff, mem_regSingLocus_iff, not_or]
    rw [← minDegSingLocus_eq_homSingLocus hhom] at hnot_hom
    exact ⟨hnot_asymp, hnot_hom⟩
  have hlreg : SupportSet.IsLaurentRegular P := by
    rw [SupportSet.isLaurentRegular_iff, mem_laurentSingLocus_iff, not_or]
    rw [← maxDegSingLocus_eq_homSingLocus hhom] at hnot_hom
    exact ⟨SupportSet.isRegular_iff.mp hreg, hnot_hom⟩
  have hhreg : SupportSet.IsHahnRegular P := by
    rw [SupportSet.isHahnRegular_iff]
    refine ⟨hnot_YH, ?_⟩
    rw [(hahnMinSolSetTail_homogeneous hhom P).1 hnot_hom]
    exact Set.finite_empty
  exact ⟨hhom, hminDeg, hhhom, hreg, hlreg, hhreg⟩

end NonVacuity

section BranchLocusGeometry

/-- Support set `S = {y₀, y₀², y₂}` of order `2` witnessing `Y_{{0}} \ Z_{{0},0}`. -/
noncomputable def supportPairYZ : SupportSet where
  k := 2
  hk := by omega
  monomials := {Finsupp.single 0 1, Finsupp.single 0 2, Finsupp.single 2 1}
  zero_notMem := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      [have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h.symm;
       have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h.symm;
       have := congrArg (fun f : ℕ →₀ ℕ ↦ f 2) h.symm] <;> simp at this
  one_lt_card := by
    have hm0 : Finsupp.single 0 1 ∈ ({Finsupp.single 0 1, Finsupp.single 0 2,
        Finsupp.single 2 1} : Finset (ℕ →₀ ℕ)) := by simp
    have hm2 : Finsupp.single 2 1 ∈ ({Finsupp.single 0 1, Finsupp.single 0 2,
        Finsupp.single 2 1} : Finset (ℕ →₀ ℕ)) := by simp
    have hne : Finsupp.single 0 1 ≠ Finsupp.single 2 1 := fun h ↦ by
      have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h; simp at this
    exact Finset.one_lt_card.mpr ⟨_, hm0, _, hm2, hne⟩
  order_le := by
    intro M hM i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl | rfl <;>
      · have hj := Finset.mem_singleton.mp (Finsupp.support_single_subset hi); omega
  exists_order_eq := ⟨Finsupp.single 2 1, by simp, by simp⟩

/-- Constructive witnesses confirming `GLV.tex:1216, 1224` on `Z_{R,a}` non-algebraicity and
non-containment with `Y_R` for `a < k - 1`:
1. On `S = {y₀, y₁, y₂}` (`k = 2`), `P₁ = t y₀ + y₁ + t y₂` and `P₂ = t⁻² y₀ + y₁ + t y₂` lie on
   the same coordinate hyperplane `P(y₁) - P(y₂) = c(y₂, {0}) - c(y₁, {0}) = -1`, yet
   `P₁ ∈ Z_{{0},0} \ Y_{{0}}` while `P₂ ∉ Z_{{0},0}`.
2. On `S' = {y₀, y₀², y₂}` (`k = 2`), `P' = y₀ + y₀² + t⁻¹⁰ y₂` satisfies
   `P' ∈ Y_{{0}} \ Z_{{0},0}`. -/
theorem branchLocus_nonhyperplane_and_noncontainment :
    let P₁ : errataSupportOrder2Linear.monomials → ℤ := fun M ↦
      if M.1 = Finsupp.single 1 1 then 0 else 1
    let P₂ : errataSupportOrder2Linear.monomials → ℤ := fun M ↦
      if M.1 = Finsupp.single 0 1 then -2 else if M.1 = Finsupp.single 1 1 then 0 else 1
    let P' : supportPairYZ.monomials → ℤ := fun M ↦
      if M.1 = Finsupp.single 2 1 then -10 else 0
    (P₁ ∈ hahnBranchLocus errataSupportOrder2Linear 0 {0}) ∧
    (P₁ ∉ discInfBendLocus errataSupportOrder2Linear {0}) ∧
    (P₂ ∉ hahnBranchLocus errataSupportOrder2Linear 0 {0}) ∧
    (P' ∈ discInfBendLocus supportPairYZ {0}) ∧
    (P' ∉ hahnBranchLocus supportPairYZ 0 {0}) := by
  intro P₁ P₂ P'
  have hk2_lin : errataSupportOrder2Linear.k = 2 := errataSupportOrder2Linear_k
  have hk2_yz : supportPairYZ.k = 2 := rfl
  have he0 : Finsupp.single 0 1 ∈ errataSupportOrder2Linear.monomials := by
    simp
  have he1 : Finsupp.single 1 1 ∈ errataSupportOrder2Linear.monomials := by
    simp
  have he2 : Finsupp.single 2 1 ∈ errataSupportOrder2Linear.monomials := by
    simp
  have hm12 : (⟨Finsupp.single 1 1, he1⟩ : errataSupportOrder2Linear.monomials) ≠
      ⟨Finsupp.single 2 1, he2⟩ := fun h ↦ by
    have := congrArg (fun z : errataSupportOrder2Linear.monomials ↦ z.1 1) h; simp at this
  have hP1_Z : P₁ ∈ hahnBranchLocus errataSupportOrder2Linear 0 {0} := by
    rw [mem_hahnBranchLocus_iff, hk2_lin]
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆ { lam ∈ hahnInterval 2 0 |
        (P₁, (lam : WithTop ℝ)) ∈ discBendSet errataSupportOrder2Linear {0} } := by
      intro lam hlam
      have hlam_I : lam ∈ hahnInterval 2 0 := by rw [hahnInterval_def]; simpa using hlam
      refine ⟨hlam_I, ?_⟩
      rw [mem_discBendSet_iff, isBendPoint_iff]
      have hne01 : Finsupp.single 0 1 ≠ Finsupp.single 1 1 := fun h ↦ by
        have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h; simp at this
      have hne21 : Finsupp.single 2 1 ≠ Finsupp.single 1 1 := fun h ↦ by
        have := congrArg (fun f : ℕ →₀ ℕ ↦ f 2) h; simp at this
      have hev0 : discEval errataSupportOrder2Linear {0} P₁ (lam : WithTop ℝ)
          ⟨Finsupp.single 0 1, he0⟩ = ((1 : ℝ) : WithTop ℝ) := by
        rw [discEval_apply, evalAt_coe]
        have hne : (({0} : Finset ℕ).filter (0 ≤ ·)).Nonempty := ⟨0, by simp⟩
        rw [constPart_def, Finsupp.sum_single_index (by simp),
          slopePart_def, Finsupp.sum_single_index (by simp)]
        simp [P₁, hne01]
      have hev1 : discEval errataSupportOrder2Linear {0} P₁ (lam : WithTop ℝ)
          ⟨Finsupp.single 1 1, he1⟩ = ((lam - 1 : ℝ) : WithTop ℝ) := by
        rw [discEval_apply, evalAt_coe]
        have hne : ¬ (({0} : Finset ℕ).filter (1 ≤ ·)).Nonempty := by
          rintro ⟨x, hx⟩; rw [Finset.mem_filter] at hx; simp at hx; omega
        rw [constPart_def, Finsupp.sum_single_index (by simp),
          slopePart_def, Finsupp.sum_single_index (by simp)]
        simp only [P₁, ↓reduceIte, Int.cast_zero, WithTop.coe_zero, zero_add, hne, ↓reduceDIte,
          one_mul, Int.cast_neg, Int.cast_one, Nat.cast_one]
        congr 1; ring
      have hev2 : discEval errataSupportOrder2Linear {0} P₁ (lam : WithTop ℝ)
          ⟨Finsupp.single 2 1, he2⟩ = ((lam - 1 : ℝ) : WithTop ℝ) := by
        rw [discEval_apply, evalAt_coe]
        have hne : ¬ (({0} : Finset ℕ).filter (2 ≤ ·)).Nonempty := by
          rintro ⟨x, hx⟩; rw [Finset.mem_filter] at hx; simp at hx; omega
        rw [constPart_def, Finsupp.sum_single_index (by simp),
          slopePart_def, Finsupp.sum_single_index (by simp), ← WithTop.coe_add]
        congr 1
        simp only [P₁, hne21, ↓reduceIte, Int.cast_one, hne, ↓reduceDIte, one_mul, Int.cast_neg,
          Nat.cast_one]
        ring
      have hinf : errataSupportOrder2Linear.monomials.attach.inf
          (discEval errataSupportOrder2Linear {0} P₁ (lam : WithTop ℝ)) =
          ((lam - 1 : ℝ) : WithTop ℝ) := by
        apply le_antisymm
        · exact (Finset.inf_le (Finset.mem_attach _ ⟨Finsupp.single 1 1, he1⟩)).trans_eq hev1
        · refine Finset.le_inf fun M _ ↦ ?_
          have hm := M.2
          simp only [errataSupportOrder2Linear_monomials, Finset.mem_insert,
            Finset.mem_singleton] at hm
          rcases hm with h | h | h
          · have hEq : M = ⟨Finsupp.single 0 1, he0⟩ := Subtype.ext h
            rw [hEq, hev0, WithTop.coe_le_coe]; linarith [hlam.2]
          · have hEq : M = ⟨Finsupp.single 1 1, he1⟩ := Subtype.ext h; rw [hEq, hev1]
          · have hEq : M = ⟨Finsupp.single 2 1, he2⟩ := Subtype.ext h; rw [hEq, hev2]
      rw [hinf]
      exact ⟨WithTop.coe_ne_top, ⟨Finsupp.single 1 1, he1⟩, Finset.mem_attach _ _,
        ⟨Finsupp.single 2 1, he2⟩, Finset.mem_attach _ _, hm12, hev1, hev2⟩
    have hIoo_inf : (Set.Ioo (0 : ℝ) 1).Infinite := by
      let f : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 2)
      have hsub : f '' Set.univ ⊆ Set.Ioo (0 : ℝ) 1 := by
        rintro _ ⟨n, _, rfl⟩
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        refine ⟨by positivity, ?_⟩
        rw [div_lt_one (by linarith)]; linarith
      have hinj : Function.Injective f := fun a b hEq ↦ by
        simp only [f, one_div, inv_inj] at hEq
        exact_mod_cast (by linarith : (a : ℝ) = b)
      exact (Set.infinite_univ.image hinj.injOn).mono hsub
    exact hIoo_inf.mono hsub
  have hP1_nY : P₁ ∉ discInfBendLocus errataSupportOrder2Linear {0} := by
    rw [mem_discInfBendLocus_iff, isBendPoint_iff]
    rintro ⟨_, M₁, _, M₂, _, hM12, h1, h2⟩
    have hinf_le : errataSupportOrder2Linear.monomials.attach.inf
        (discEval errataSupportOrder2Linear {0} P₁ ⊤) ≤ ((1 : ℝ) : WithTop ℝ) := by
      have hne01 : Finsupp.single 0 1 ≠ Finsupp.single 1 1 := fun h ↦ by
        have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h; simp at this
      have h0 : discEval errataSupportOrder2Linear {0} P₁ ⊤ ⟨Finsupp.single 0 1, he0⟩ =
          ((1 : ℝ) : WithTop ℝ) := by
        rw [discEval_apply, evalAt_top]
        have hne : (({0} : Finset ℕ).filter (0 ≤ ·)).Nonempty := ⟨0, by simp⟩
        rw [slopePart_def, Finsupp.sum_single_index (by simp),
          constPart_def, Finsupp.sum_single_index (by simp)]
        simp [P₁, hne01]
      exact (Finset.inf_le (Finset.mem_attach _ ⟨Finsupp.single 0 1, he0⟩)).trans_eq h0
    have htop_j : ∀ j : ℕ, 1 ≤ j → ∀ hj,
        discEval errataSupportOrder2Linear {0} P₁ ⊤ ⟨Finsupp.single j 1, hj⟩ = ⊤ := by
      intro j hj hj_mem
      rw [discEval_apply, evalAt_top]
      have hsl : slopePart (Finsupp.single j 1) ({0} : Finset ℕ) = 1 := by
        rw [slopePart_def, Finsupp.sum_single_index (by simp)]
        have hne : ¬ (({0} : Finset ℕ).filter (j ≤ ·)).Nonempty := by
          rintro ⟨x, hx⟩; rw [Finset.mem_filter] at hx; simp at hx; omega
        simp [hne]
      simp [hsl]
    have huniq : ∀ M : errataSupportOrder2Linear.monomials,
        discEval errataSupportOrder2Linear {0} P₁ ⊤ M =
          errataSupportOrder2Linear.monomials.attach.inf
            (discEval errataSupportOrder2Linear {0} P₁ ⊤) →
        M = ⟨Finsupp.single 0 1, he0⟩ := by
      intro M hM
      have hne_top : discEval errataSupportOrder2Linear {0} P₁ ⊤ M ≠ ⊤ :=
        hM ▸ ne_top_of_le_ne_top WithTop.coe_ne_top hinf_le
      have hm := M.2
      simp only [errataSupportOrder2Linear_monomials, Finset.mem_insert,
        Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact Subtype.ext h
      · exfalso; have hEq : M = ⟨Finsupp.single 1 1, he1⟩ := Subtype.ext h
        exact hne_top (by rw [hEq]; exact htop_j 1 le_rfl he1)
      · exfalso; have hEq : M = ⟨Finsupp.single 2 1, he2⟩ := Subtype.ext h
        exact hne_top (by rw [hEq]; exact htop_j 2 (by omega) he2)
    exact hM12 ((huniq M₁ h1).trans (huniq M₂ h2).symm)
  have hP2_nZ : P₂ ∉ hahnBranchLocus errataSupportOrder2Linear 0 {0} := by
    rw [mem_hahnBranchLocus_iff, hk2_lin]
    have hempty : { lam ∈ hahnInterval 2 0 |
        (P₂, (lam : WithTop ℝ)) ∈ discBendSet errataSupportOrder2Linear {0} } = ∅ := by
      ext lam; simp only [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq, not_and]
      intro hlam hbend
      rw [hahnInterval_def] at hlam
      have h01 : (0 : ℝ) < lam ∧ lam < 1 := by simpa using hlam
      rw [mem_discBendSet_iff, isBendPoint_iff] at hbend
      rcases hbend with ⟨_, M₁, _, M₂, _, hM12, h1, h2⟩
      have hne10 : Finsupp.single 1 1 ≠ Finsupp.single 0 1 := fun h ↦ by
        have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h; simp at this
      have hne20 : Finsupp.single 2 1 ≠ Finsupp.single 0 1 := fun h ↦ by
        have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h; simp at this
      have hne21 : Finsupp.single 2 1 ≠ Finsupp.single 1 1 := fun h ↦ by
        have := congrArg (fun f : ℕ →₀ ℕ ↦ f 1) h; simp at this
      have hev0 : discEval errataSupportOrder2Linear {0} P₂ (lam : WithTop ℝ)
          ⟨Finsupp.single 0 1, he0⟩ = ((-2 : ℝ) : WithTop ℝ) := by
        rw [discEval_apply, evalAt_coe]
        rw [constPart_def, Finsupp.sum_single_index (by simp),
          slopePart_def, Finsupp.sum_single_index (by simp)]
        simp [P₂]
      have hev1 : discEval errataSupportOrder2Linear {0} P₂ (lam : WithTop ℝ)
          ⟨Finsupp.single 1 1, he1⟩ = ((lam - 1 : ℝ) : WithTop ℝ) := by
        rw [discEval_apply, evalAt_coe]
        have hne : ¬ (({0} : Finset ℕ).filter (1 ≤ ·)).Nonempty := by
          rintro ⟨x, hx⟩; rw [Finset.mem_filter] at hx; simp at hx; omega
        rw [constPart_def, Finsupp.sum_single_index (by simp),
          slopePart_def, Finsupp.sum_single_index (by simp)]
        simp only [P₂, hne10, ↓reduceIte, Int.cast_zero, WithTop.coe_zero, zero_add, hne,
          ↓reduceDIte, one_mul, Int.cast_neg, Int.cast_one, Nat.cast_one]
        congr 1; ring
      have hev2 : discEval errataSupportOrder2Linear {0} P₂ (lam : WithTop ℝ)
          ⟨Finsupp.single 2 1, he2⟩ = ((lam - 1 : ℝ) : WithTop ℝ) := by
        rw [discEval_apply, evalAt_coe]
        have hne : ¬ (({0} : Finset ℕ).filter (2 ≤ ·)).Nonempty := by
          rintro ⟨x, hx⟩; rw [Finset.mem_filter] at hx; simp at hx; omega
        rw [constPart_def, Finsupp.sum_single_index (by simp),
          slopePart_def, Finsupp.sum_single_index (by simp), ← WithTop.coe_add]
        congr 1
        simp only [P₂, hne20, hne21, ↓reduceIte, Int.cast_one, hne, ↓reduceDIte, one_mul,
          Int.cast_neg, Nat.cast_one]
        ring
      have huniq : ∀ M : errataSupportOrder2Linear.monomials,
          discEval errataSupportOrder2Linear {0} P₂ (lam : WithTop ℝ) M =
            errataSupportOrder2Linear.monomials.attach.inf
              (discEval errataSupportOrder2Linear {0} P₂ (lam : WithTop ℝ)) →
          M = ⟨Finsupp.single 0 1, he0⟩ := by
        intro M hM
        have hle0 : discEval errataSupportOrder2Linear {0} P₂ (lam : WithTop ℝ) M ≤
            ((-2 : ℝ) : WithTop ℝ) :=
          hM ▸ (Finset.inf_le (Finset.mem_attach _ ⟨Finsupp.single 0 1, he0⟩)).trans_eq hev0
        have hm := M.2
        simp only [errataSupportOrder2Linear_monomials, Finset.mem_insert,
          Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact Subtype.ext h
        · exfalso; have hEq : M = ⟨Finsupp.single 1 1, he1⟩ := Subtype.ext h
          rw [hEq, hev1, WithTop.coe_le_coe] at hle0; linarith [h01.1]
        · exfalso; have hEq : M = ⟨Finsupp.single 2 1, he2⟩ := Subtype.ext h
          rw [hEq, hev2, WithTop.coe_le_coe] at hle0; linarith [h01.1]
      exact hM12 ((huniq M₁ h1).trans (huniq M₂ h2).symm)
    rw [hempty]; simp
  have he'01 : Finsupp.single 0 1 ∈ supportPairYZ.monomials := by simp [supportPairYZ]
  have he'02 : Finsupp.single 0 2 ∈ supportPairYZ.monomials := by simp [supportPairYZ]
  have he'21 : Finsupp.single 2 1 ∈ supportPairYZ.monomials := by simp [supportPairYZ]
  have hm'012 : (⟨Finsupp.single 0 1, he'01⟩ : supportPairYZ.monomials) ≠
      ⟨Finsupp.single 0 2, he'02⟩ := fun h ↦ by
    have := congrArg (fun z : supportPairYZ.monomials ↦ z.1 0) h; simp at this
  have hP'_Y : P' ∈ discInfBendLocus supportPairYZ {0} := by
    rw [mem_discInfBendLocus_iff, isBendPoint_iff]
    have hne012 : Finsupp.single 0 1 ≠ Finsupp.single 2 1 := fun h ↦ by
      have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h; simp at this
    have hne022 : Finsupp.single 0 2 ≠ Finsupp.single 2 1 := fun h ↦ by
      have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h; simp at this
    have hev01 : discEval supportPairYZ {0} P' ⊤ ⟨Finsupp.single 0 1, he'01⟩ =
        ((0 : ℝ) : WithTop ℝ) := by
      rw [discEval_apply, evalAt_top, slopePart_def, Finsupp.sum_single_index (by simp),
        constPart_def, Finsupp.sum_single_index (by simp)]
      simp [P', hne012]
    have hev02 : discEval supportPairYZ {0} P' ⊤ ⟨Finsupp.single 0 2, he'02⟩ =
        ((0 : ℝ) : WithTop ℝ) := by
      rw [discEval_apply, evalAt_top, slopePart_def, Finsupp.sum_single_index (by simp),
        constPart_def, Finsupp.sum_single_index (by simp)]
      simp [P', hne022]
    have hev21 : discEval supportPairYZ {0} P' ⊤ ⟨Finsupp.single 2 1, he'21⟩ = ⊤ := by
      rw [discEval_apply, evalAt_top]
      have hne : ¬ (({0} : Finset ℕ).filter (2 ≤ ·)).Nonempty := by
        rintro ⟨x, hx⟩; rw [Finset.mem_filter] at hx; simp at hx; omega
      rw [slopePart_def, Finsupp.sum_single_index (by simp)]
      simp [hne]
    have hinf : supportPairYZ.monomials.attach.inf (discEval supportPairYZ {0} P' ⊤) =
        ((0 : ℝ) : WithTop ℝ) := by
      apply le_antisymm
      · exact (Finset.inf_le (Finset.mem_attach _ ⟨Finsupp.single 0 1, he'01⟩)).trans_eq hev01
      · refine Finset.le_inf fun M _ ↦ ?_
        have hm := M.2
        simp only [supportPairYZ, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · have hEq : M = ⟨Finsupp.single 0 1, he'01⟩ := Subtype.ext h; rw [hEq, hev01]
        · have hEq : M = ⟨Finsupp.single 0 2, he'02⟩ := Subtype.ext h; rw [hEq, hev02]
        · have hEq : M = ⟨Finsupp.single 2 1, he'21⟩ := Subtype.ext h; rw [hEq, hev21]; simp
    rw [hinf]
    exact ⟨WithTop.coe_ne_top, ⟨Finsupp.single 0 1, he'01⟩, Finset.mem_attach _ _,
      ⟨Finsupp.single 0 2, he'02⟩, Finset.mem_attach _ _, hm'012, hev01, hev02⟩
  have hP'_nZ : P' ∉ hahnBranchLocus supportPairYZ 0 {0} := by
    rw [mem_hahnBranchLocus_iff, hk2_yz]
    have hempty : { lam ∈ hahnInterval 2 0 |
        (P', (lam : WithTop ℝ)) ∈ discBendSet supportPairYZ {0} } = ∅ := by
      ext lam; simp only [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq, not_and]
      intro hlam hbend
      rw [hahnInterval_def] at hlam
      have h01 : (0 : ℝ) < lam ∧ lam < 1 := by simpa using hlam
      rw [mem_discBendSet_iff, isBendPoint_iff] at hbend
      rcases hbend with ⟨_, M₁, _, M₂, _, hM12, h1, h2⟩
      have hne012 : Finsupp.single 0 1 ≠ Finsupp.single 2 1 := fun h ↦ by
        have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h; simp at this
      have hne022 : Finsupp.single 0 2 ≠ Finsupp.single 2 1 := fun h ↦ by
        have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h; simp at this
      have hev01 : discEval supportPairYZ {0} P' (lam : WithTop ℝ)
          ⟨Finsupp.single 0 1, he'01⟩ = ((0 : ℝ) : WithTop ℝ) := by
        rw [discEval_apply, evalAt_coe, constPart_def, Finsupp.sum_single_index (by simp),
          slopePart_def, Finsupp.sum_single_index (by simp)]
        simp [P', hne012]
      have hev02 : discEval supportPairYZ {0} P' (lam : WithTop ℝ)
          ⟨Finsupp.single 0 2, he'02⟩ = ((0 : ℝ) : WithTop ℝ) := by
        rw [discEval_apply, evalAt_coe, constPart_def, Finsupp.sum_single_index (by simp),
          slopePart_def, Finsupp.sum_single_index (by simp)]
        simp [P', hne022]
      have hev21 : discEval supportPairYZ {0} P' (lam : WithTop ℝ)
          ⟨Finsupp.single 2 1, he'21⟩ = (((-10 : ℝ) + (lam - 2) : ℝ) : WithTop ℝ) := by
        rw [discEval_apply, evalAt_coe]
        have hne : ¬ (({0} : Finset ℕ).filter (2 ≤ ·)).Nonempty := by
          rintro ⟨x, hx⟩; rw [Finset.mem_filter] at hx; simp at hx; omega
        rw [constPart_def, Finsupp.sum_single_index (by simp),
          slopePart_def, Finsupp.sum_single_index (by simp)]
        simp only [P', ↓reduceIte, Int.cast_neg, Int.cast_ofNat, hne, ↓reduceDIte, one_mul,
          Nat.cast_one, ← WithTop.coe_add]
        congr 1; ring
      have huniq : ∀ M : supportPairYZ.monomials,
          discEval supportPairYZ {0} P' (lam : WithTop ℝ) M =
            supportPairYZ.monomials.attach.inf
              (discEval supportPairYZ {0} P' (lam : WithTop ℝ)) →
          M = ⟨Finsupp.single 2 1, he'21⟩ := by
        intro M hM
        have hle : discEval supportPairYZ {0} P' (lam : WithTop ℝ) M ≤
            (((-10 : ℝ) + (lam - 2) : ℝ) : WithTop ℝ) :=
          hM ▸ (Finset.inf_le (Finset.mem_attach _ ⟨Finsupp.single 2 1, he'21⟩)).trans_eq hev21
        have hm := M.2
        simp only [supportPairYZ, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exfalso; have hEq : M = ⟨Finsupp.single 0 1, he'01⟩ := Subtype.ext h
          rw [hEq, hev01, WithTop.coe_le_coe] at hle; linarith [h01.2]
        · exfalso; have hEq : M = ⟨Finsupp.single 0 2, he'02⟩ := Subtype.ext h
          rw [hEq, hev02, WithTop.coe_le_coe] at hle; linarith [h01.2]
        · exact Subtype.ext h
      exact hM12 ((huniq M₁ h1).trans (huniq M₂ h2).symm)
    rw [hempty]; simp
  exact ⟨hP1_Z, hP1_nY, hP2_nZ, hP'_Y, hP'_nZ⟩

end BranchLocusGeometry

end Papers.arxiv_2606_21829
