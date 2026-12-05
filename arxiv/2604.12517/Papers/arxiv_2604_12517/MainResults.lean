module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Vejnar, "The converse to Borsuk's
   result on fans fails", arXiv:2604.12517, https://arxiv.org/abs/2604.12517. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_12517.ArcFamily

/-!
# Main Theorems: Counterexample to the Converse of Borsuk's Fan Theorem and Carolyn Pans

This module establishes the main results of Benjamin Vejnar (`arXiv:2604.12517`):
- `Papers.arxiv_2604_12517.three_le_encard_arcFamily`: `3 ≤ (arcFamily f hf_cnt).encard`.
- `Papers.arxiv_2604_12517.exists_embedding_target`: `BroomSpace f hf_cnt` contains a
  homeomorphic copy of `T`.
- `Papers.arxiv_2604_12517.exists_embedding_circle`: `BroomSpace f hf_cnt` contains a
  homeomorphic copy of `Circle`.
- `Papers.arxiv_2604_12517.isBroomWith_broomSpace`: `(xTop f hf_cnt, arcFamily f hf_cnt)`
  witnesses that `BroomSpace f hf_cnt` is a broom.
- `Papers.arxiv_2604_12517.mainTheorem` (`Theorem \ref{mainthm}`): existence of a `1`-dimensional
  broom `(X, t, ℒ)` containing homeomorphic copies of `T` and `Circle` with `|ℒ| ≥ 3`.
- `Papers.arxiv_2604_12517.exists_broom_not_fan` (`Corollary 3`): existence of a broom that is
  not a fan (instantiating `mainTheorem` on `T = [0, 1]` and the Cantor map).
- `Papers.arxiv_2604_12517.broomSpace_not_carolynPan` (`Theorem \ref{theoremanotherproblem}`):
  `BroomSpace f hf_cnt` is not a Carolyn pan, answering Problem 4.17 of Hoehn–Mouron–Minc–etc.
  in the negative.

## Source correspondence

- `main.tex`:
  - Section 1: Theorem 2 (`\label{mainthm}`, lines 89–101), Corollary 3 (lines 105–107).
  - Section 3: "The continuum $X$ contains simple closed curves" (lines 325–328) and
    "Generalizing the whole proof for arbitrary $T$ and $f$" (lines 331–338).
  - Section 4: Theorem 14 (`\label{theoremanotherproblem}`, lines 400–415).
-/

@[expose] public section

namespace Papers.arxiv_2604_12517

open Set Filter Topology TopologicalSpace

section CardinalityAndEmbeddings

private lemma notMem_arcFamilyZ_of_zArcAPt_zero' {T : Type*} (f : cantorSet → T)
    (hf_cnt : (TwoFiberIdx f).Countable) (s : LambdaIdx f) {L : Set (BroomSpace f hf_cnt)}
    (hL : L ∈ arcFamilyZ f hf_cnt s) :
    xInZ f hf_cnt s (zArcAPt 0) ∉ L := by
  have h0_ne_top : zPt cantorZero 0 ≠ zTop := by
    intro h
    change zPt cantorZero 0 = zPt cantorZero 1 at h
    rw [zPt_eq_iff] at h
    have h0_eq : cantorToUnitInterval cantorZero = 0 := by
      have hm : cantorZero ∈ cantorToUnitInterval ⁻¹' {(0 : unitInterval)} := by
        rw [cantorToUnitInterval_preimage_zero]; rfl
      exact hm
    rcases h with ⟨_, h01⟩ | ⟨h01, _⟩ | ⟨_, h10, _⟩ | ⟨_, _, h10⟩ | ⟨h10, _, _⟩ |
      ⟨_, h01, _⟩ | ⟨_, _, h01⟩
    · exact absurd (congrArg (Subtype.val : unitInterval → ℝ) h01) (by norm_num)
    · exact absurd (congrArg (Subtype.val : unitInterval → ℝ) h01) (by norm_num)
    · exact absurd (congrArg (Subtype.val : unitInterval → ℝ) h10) (by norm_num)
    · rw [h0_eq] at h10
      exact absurd (congrArg (Subtype.val : unitInterval → ℝ) h10) (by norm_num)
    · exact absurd (congrArg (Subtype.val : unitInterval → ℝ) h10) (by norm_num)
    · rw [h0_eq] at h01
      exact absurd (congrArg (Subtype.val : unitInterval → ℝ) h01) (by norm_num)
    · exact absurd (congrArg (Subtype.val : unitInterval → ℝ) h01) (by norm_num)
  have h1_eq : cantorToUnitInterval cantorOne = 1 := by
    have hm : cantorOne ∈ cantorToUnitInterval ⁻¹' {(1 : unitInterval)} := by
      rw [cantorToUnitInterval_preimage_one]; rfl
    exact hm
  have h0_eq : cantorToUnitInterval cantorZero = 0 := by
    have hm : cantorZero ∈ cantorToUnitInterval ⁻¹' {(0 : unitInterval)} := by
      rw [cantorToUnitInterval_preimage_zero]; rfl
    exact hm
  have hnotZ : ∀ c : cantorSet, c ≠ cantorZero → c ≠ cantorOne →
      zPt cantorZero 0 ∉ zRayFull c := by
    intro c hc0 hc1 ⟨r, _, heq⟩
    rw [zPt_eq_iff] at heq
    rcases heq with ⟨hcz, _⟩ | ⟨_, h01⟩ | ⟨_, _, hf⟩ | ⟨_, _, h01⟩ | ⟨_, hcz, _⟩ |
      ⟨_, h01, _⟩ | ⟨_, hf1, _⟩
    · exact hc0 hcz
    · exact absurd (congrArg (Subtype.val : unitInterval → ℝ) h01) (by norm_num)
    · have hm : c ∈ cantorToUnitInterval ⁻¹' {(0 : unitInterval)} := hf.trans h0_eq
      rw [cantorToUnitInterval_preimage_zero, mem_singleton_iff] at hm
      exact hc0 hm
    · have hm : c ∈ cantorToUnitInterval ⁻¹' {(0 : unitInterval)} := h01.symm
      rw [cantorToUnitInterval_preimage_zero, mem_singleton_iff] at hm
      exact hc0 hm
    · exact hc0 hcz
    · have hm : c ∈ cantorToUnitInterval ⁻¹' {(1 : unitInterval)} := h01
      rw [cantorToUnitInterval_preimage_one, mem_singleton_iff] at hm
      exact hc1 hm
    · rw [h0_eq] at hf1
      exact absurd (congrArg (Subtype.val : unitInterval → ℝ) hf1) (by norm_num)
  rcases hL with ⟨c, hc0, hc1, _, rfl⟩ | ⟨j, rfl⟩ | rfl
  · rintro ⟨z, hzL, heq⟩
    rw [xInZ_injective f hf_cnt s heq] at hzL
    exact hnotZ c hc0 hc1 hzL
  · rintro ⟨z, hzL, heq⟩
    rw [xInZ_injective f hf_cnt s heq] at hzL
    rcases hzL with hzA | hzB
    · exact hnotZ (a0 j) (a0_ne_cantorZero j) (a0_ne_cantorOne j) hzA
    · exact hnotZ (b0 j) (b0_ne_cantorZero j) (b0_ne_cantorOne j)
        (image_mono (Icc_subset_Icc_right unitInterval.le_one') hzB)
  · rintro ⟨z, hzL, heq⟩
    rw [xInZ_injective f hf_cnt s heq] at hzL
    rcases hzL with ⟨r, _, hreq⟩
    have hreq' : zPt cantorOne r = zPt cantorZero 0 := hreq
    rw [zPt_eq_iff] at hreq'
    rcases hreq' with ⟨h10, _⟩ | ⟨_, h01⟩ | ⟨_, _, h10⟩ | ⟨_, _, h01⟩ | ⟨_, h10, _⟩ |
      ⟨_, _, h01⟩ | ⟨_, h01, _⟩
    · exact cantorZero_ne_cantorOne h10.symm
    · exact absurd (congrArg (Subtype.val : unitInterval → ℝ) h01) (by norm_num)
    · rw [h1_eq, h0_eq] at h10
      exact absurd (congrArg (Subtype.val : unitInterval → ℝ) h10) (by norm_num)
    · rw [h1_eq] at h01
      exact absurd (congrArg (Subtype.val : unitInterval → ℝ) h01) (by norm_num)
    · exact cantorZero_ne_cantorOne h10.symm
    · exact absurd (congrArg (Subtype.val : unitInterval → ℝ) h01) (by norm_num)
    · rw [h0_eq] at h01
      exact absurd (congrArg (Subtype.val : unitInterval → ℝ) h01) (by norm_num)

/-- The arc family `arcFamily f hf_cnt` has at least three distinct members (`|ℒ| ≥ 3`). -/
theorem three_le_encard_arcFamily {T : Type*} [TopologicalSpace T] [ConnectedSpace T] [T2Space T]
    {f : cantorSet → T} (hf_cont : Continuous f) (hf_surj : Function.Surjective f)
    (hf_le2 : ∀ y : T, (f ⁻¹' {y}).encard ≤ 2) (hf_cnt : (TwoFiberIdx f).Countable) :
    3 ≤ (arcFamily f hf_cnt).encard := by
  obtain ⟨i⟩ := nonempty_twoFiberIdx hf_cont hf_surj hf_le2 hf_cnt
  obtain ⟨j⟩ := nonempty_twoFiberIdx continuous_cantorToUnitInterval
    surjective_cantorToUnitInterval cantorToUnitInterval_fiber_encard_le_two
    cantorToUnitInterval_twoFibers_countable
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let L₁ : Set (BroomSpace f hf_cnt) :=
    xInY f hf_cnt '' (yRayFull f (fiberA f i) ∪ yRay f (fiberB f i) 0 (rF f hf_cnt i))
  let L₂ : Set (BroomSpace f hf_cnt) :=
    xInZ f hf_cnt (i, []) '' (zRayFull (a0 j) ∪ zRay (b0 j) 0 (r0 j))
  let L₃ : Set (BroomSpace f hf_cnt) :=
    xInZ f hf_cnt (i, []) '' zRay cantorOne 0 half
  have hL₁_mem : L₁ ∈ arcFamily f hf_cnt := Or.inl (Or.inr ⟨i, rfl⟩)
  have hL₂_mem : L₂ ∈ arcFamily f hf_cnt :=
    Or.inr (mem_iUnion.mpr ⟨(i, []), Or.inr (Or.inl ⟨j, rfl⟩)⟩)
  have hL₃_mem : L₃ ∈ arcFamily f hf_cnt :=
    Or.inr (mem_iUnion.mpr ⟨(i, []), Or.inr (Or.inr rfl)⟩)
  have h0_in_L₁ : xInZ f hf_cnt (i, []) (zArcAPt 0) ∈ L₁ := by
    refine ⟨yPt f (fiberB f i) (rF f hf_cnt i),
      Or.inr ⟨rF f hf_cnt i, ⟨unitInterval.nonneg', le_rfl⟩, rfl⟩, ?_⟩
    have h0lt : (0 : unitInterval) < 1 := zero_lt_one
    have hglue : xInY f hf_cnt (yPt f (fiberB f i) (segF (rF f hf_cnt i) 0)) =
        xInZ f hf_cnt (i, []) (zArcAPt 0) :=
      Quotient.sound (Or.inr (Or.inr (Or.inl (Or.inl ⟨i, 0, h0lt, rfl⟩))))
    rwa [segF_zero] at hglue
  have h12 : L₁ ≠ L₂ := by
    intro h
    have h0_in_L₂ : xInZ f hf_cnt (i, []) (zArcAPt 0) ∈ L₂ := by rw [← h]; exact h0_in_L₁
    exact notMem_arcFamilyZ_of_zArcAPt_zero' f hf_cnt (i, [])
      (Or.inr (Or.inl ⟨j, rfl⟩)) h0_in_L₂
  have h13 : L₁ ≠ L₃ := by
    intro h
    have h0_in_L₃ : xInZ f hf_cnt (i, []) (zArcAPt 0) ∈ L₃ := by rw [← h]; exact h0_in_L₁
    exact notMem_arcFamilyZ_of_zArcAPt_zero' f hf_cnt (i, [])
      (Or.inr (Or.inr rfl)) h0_in_L₃
  have h23 : L₂ ≠ L₃ := by
    intro h
    have hpt_in : xInZ f hf_cnt (i, []) (zPt (a0 j) 0) ∈ L₂ :=
      ⟨zPt (a0 j) 0, Or.inl ⟨0, ⟨unitInterval.nonneg', unitInterval.le_one'⟩, rfl⟩, rfl⟩
    rw [h] at hpt_in
    rcases hpt_in with ⟨z, hz3, heq⟩
    have hzeq := xInZ_injective f hf_cnt (i, []) heq
    rw [hzeq] at hz3
    rcases hz3 with ⟨r, _, hreq⟩
    change zPt cantorOne r = zPt (a0 j) 0 at hreq
    rw [zPt_eq_iff] at hreq
    rcases hreq with ⟨h1a, _⟩ | ⟨_, h01⟩ | ⟨_, _, hf⟩ | ⟨_, ha0, _⟩ | ⟨_, h10, _⟩ |
      ⟨_, _, h01⟩ | ⟨_, h01, _⟩
    · exact a0_ne_cantorOne j h1a.symm
    · exact absurd (congrArg (Subtype.val : unitInterval → ℝ) h01) (by norm_num)
    · have h1_eq : cantorToUnitInterval cantorOne = 1 := by
        have hm : cantorOne ∈ cantorToUnitInterval ⁻¹' {(1 : unitInterval)} := by
          rw [cantorToUnitInterval_preimage_one]; rfl
        exact hm
      have hm : a0 j ∈ cantorToUnitInterval ⁻¹' {(1 : unitInterval)} := hf.symm.trans h1_eq
      rw [cantorToUnitInterval_preimage_one, mem_singleton_iff] at hm
      exact a0_ne_cantorOne j hm
    · exact a0_ne_cantorZero j ha0
    · exact cantorZero_ne_cantorOne h10.symm
    · exact absurd (congrArg (Subtype.val : unitInterval → ℝ) h01) (by norm_num)
    · have hm : a0 j ∈ cantorToUnitInterval ⁻¹' {(1 : unitInterval)} := h01
      rw [cantorToUnitInterval_preimage_one, mem_singleton_iff] at hm
      exact a0_ne_cantorOne j hm
  have hsub : ({L₁, L₂, L₃} : Set (Set (BroomSpace f hf_cnt))) ⊆ arcFamily f hf_cnt := by
    intro L hL
    rcases mem_insert_iff.mp hL with rfl | hL'
    · exact hL₁_mem
    · rcases mem_insert_iff.mp hL' with rfl | hL''
      · exact hL₂_mem
      · rw [mem_singleton_iff.mp hL'']
        exact hL₃_mem
  have hcard3 : ({L₁, L₂, L₃} : Set (Set (BroomSpace f hf_cnt))).encard = 3 := by
    rw [encard_insert_of_notMem, encard_insert_of_notMem, encard_singleton]
    · rfl
    · exact h23
    · rintro (h | h)
      · exact h12 h
      · exact h13 (mem_singleton_iff.mp h)
  exact hcard3 ▸ encard_le_encard hsub

/-- `BroomSpace f hf_cnt` contains a topological copy of the target continuum `T`. -/
theorem exists_embedding_target {T : Type*} [TopologicalSpace T] [T2Space T]
    {f : cantorSet → T} (hf_cont : Continuous f) (hf_surj : Function.Surjective f)
    (hf_cnt : (TwoFiberIdx f).Countable) :
    ∃ eT : T → BroomSpace f hf_cnt, Topology.IsEmbedding eT :=
  ⟨(xInY f hf_cnt) ∘ (tEmbed f hf_surj),
    (isClosedEmbedding_xInY hf_cont hf_cnt).isEmbedding.comp
      (isClosedEmbedding_tEmbed hf_cont hf_surj).isEmbedding⟩

/-- `BroomSpace f hf_cnt` contains a topological copy of the unit circle `Circle` (via
`u(q_f(I_{a_i} ∪ I_{b_i}))` for any two-point fiber `i`). -/
theorem exists_embedding_circle {T : Type*} [TopologicalSpace T] [ConnectedSpace T] [T2Space T]
    {f : cantorSet → T} (hf_cont : Continuous f) (hf_surj : Function.Surjective f)
    (hf_le2 : ∀ y : T, (f ⁻¹' {y}).encard ≤ 2) (hf_cnt : (TwoFiberIdx f).Countable) :
    ∃ eC : Circle → BroomSpace f hf_cnt, Topology.IsEmbedding eC := by
  obtain ⟨i⟩ := nonempty_twoFiberIdx hf_cont hf_surj hf_le2 hf_cnt
  obtain ⟨eY, heY, _⟩ := exists_circle_in_quotientY hf_cont (fiberA_ne_fiberB f i)
    ((f_fiberA f i).trans (f_fiberB f i).symm)
  exact ⟨(xInY f hf_cnt) ∘ eY,
    (isClosedEmbedding_xInY hf_cont hf_cnt).isEmbedding.comp heY⟩

/-- `(xTop f hf_cnt, arcFamily f hf_cnt)` witnesses that `BroomSpace f hf_cnt` is a broom. -/
theorem isBroomWith_broomSpace {T : Type*} [TopologicalSpace T] [CompactSpace T]
    [ConnectedSpace T] [T2Space T] {f : cantorSet → T} (hf_cont : Continuous f)
    (hf_surj : Function.Surjective f) (hf_le2 : ∀ y : T, (f ⁻¹' {y}).encard ≤ 2)
    (hf_cnt : {y : T | (f ⁻¹' {y}).encard = 2}.Countable) :
    IsBroomWith (BroomSpace f hf_cnt) (xTop f hf_cnt) (arcFamily f hf_cnt) := by
  refine ⟨isMetricContinuum_broomSpace hf_cont hf_cnt,
    smallInductiveDimension_broomSpace hf_cont hf_surj hf_le2 hf_cnt,
    three_le_encard_arcFamily hf_cont hf_surj hf_le2 hf_cnt,
    fun L hL ↦ (isArcBetween_of_mem_arcFamily hf_cont hf_cnt hL).choose_spec.isArcSubset,
    sUnion_arcFamily_eq_univ hf_le2 hf_cnt,
    fun K hK L hL hne ↦ inter_eq_singleton_of_mem_arcFamily hf_cont hf_cnt hK hL hne,
    fun L hL ↦ ?_⟩
  obtain ⟨y, hLy⟩ := isArcBetween_of_mem_arcFamily hf_cont hf_cnt hL
  rw [hLy.subEndPoints_eq]
  exact Or.inl rfl

end CardinalityAndEmbeddings

section MainTheorems

/-- **Theorem 2 (`\label{mainthm}`)** of Vejnar (`arXiv:2604.12517`):
Given a continuous surjection `f : C → T` from the Cantor set onto a continuum `T` such that every
fiber `f⁻¹(t)` has cardinality at most `2` and `|f⁻¹(t)| = 2` for only countably many `t ∈ T`,
there exist a `1`-dimensional continuum `X`, a point `t ∈ X`, and a family `ℒ` of arcs in `X`
witnessing that `X` is a broom (`IsBroomWith X t ℒ`) such that `X` contains homeomorphic copies of
both `T` and `Circle`. -/
theorem mainTheorem {T : Type} [TopologicalSpace T] [CompactSpace T] [ConnectedSpace T]
    [T2Space T] {f : cantorSet → T} (hf_cont : Continuous f) (hf_surj : Function.Surjective f)
    (hf_le2 : ∀ y : T, (f ⁻¹' {y}).encard ≤ 2)
    (hf_cnt : {y : T | (f ⁻¹' {y}).encard = 2}.Countable) :
    ∃ (X : Type) (_ : TopologicalSpace X) (t : X) (L : Set (Set X)),
      IsBroomWith X t L ∧
      (∃ eT : T → X, Topology.IsEmbedding eT) ∧
      (∃ eC : Circle → X, Topology.IsEmbedding eC) :=
  ⟨BroomSpace f hf_cnt, inferInstance, xTop f hf_cnt, arcFamily f hf_cnt,
    isBroomWith_broomSpace hf_cont hf_surj hf_le2 hf_cnt,
    exists_embedding_target hf_cont hf_surj hf_cnt,
    exists_embedding_circle hf_cont hf_surj hf_le2 hf_cnt⟩

/-- **Corollary 3** of Vejnar (`arXiv:2604.12517`), answering Question 1 (`\label{questionmain}`)
in the negative: there exists a broom that is not a fan. -/
theorem exists_broom_not_fan :
    ∃ (X : Type) (_ : TopologicalSpace X), IsBroom X ∧ ¬ IsFan X := by
  obtain ⟨X, instX, t, L, hBroomWith, _, eC, heC⟩ := mainTheorem
    continuous_cantorToUnitInterval surjective_cantorToUnitInterval
    cantorToUnitInterval_fiber_encard_le_two cantorToUnitInterval_twoFibers_countable
  exact ⟨X, instX, ⟨t, L, hBroomWith⟩, not_isFan_of_contains_circle heC.toHomeomorph⟩

/-- **Theorem 14 (`\label{theoremanotherproblem}`)** of Vejnar (`arXiv:2604.12517`), answering
Problem 4.17 of Hoehn–Mouron–Minc–etc. in the negative: the broom `BroomSpace f hf_cnt` obtained in
Theorem 2 is not a Carolyn pan. -/
theorem broomSpace_not_carolynPan {T : Type*} [TopologicalSpace T]
    [ConnectedSpace T] [T2Space T] {f : cantorSet → T} (hf_cont : Continuous f)
    (hf_surj : Function.Surjective f) (hf_le2 : ∀ y : T, (f ⁻¹' {y}).encard ≤ 2)
    (hf_cnt : {y : T | (f ⁻¹' {y}).encard = 2}.Countable) :
    ¬ IsCarolynPan (BroomSpace f hf_cnt) := by
  obtain ⟨eC, heC⟩ := exists_embedding_circle hf_cont hf_surj hf_le2 hf_cnt
  exact not_isCarolynPan_of_contains_circle
    (isMetricContinuum_broomSpace hf_cont hf_cnt) heC.toHomeomorph

end MainTheorems

end Papers.arxiv_2604_12517
