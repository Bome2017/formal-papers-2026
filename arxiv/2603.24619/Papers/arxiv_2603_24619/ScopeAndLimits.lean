module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Lela, "The Born Rule as the Unique
   Refinement-Stable Induced Weight on Robust Record Sectors", arXiv:2603.24619 (v1),
   https://arxiv.org/abs/2603.24619. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FunctionalEquation.QuadraticCauchy
public import Papers.arxiv_2603_24619.ProfileReduction

import Mathlib.Data.Finset.Max

/-!
# Scope, Limits, and Local Dense-Saturation Criterion

This module formalizes Proposition 3 in Section 6.9
(`\label{prop:local-dense-saturation-criterion}`) and Remark 7 in Section 4.2
(`\label{rem:equal-split-counterexample}`) of Marko Lela, *"The Born Rule as the Unique
Refinement-Stable Induced Weight on Robust Record Sectors"* (`arXiv:2603.24619v1`).

## Main declarations

- `realizedSplitNorms`, `realizedSplitNorms_def`, `mem_realizedSplitNorms_iff`, and
  `realizedSplitNorms_subset_Icc`: Realized projected norms of binary groupings
  `⨆ i ∈ A, S n i` across a sequence of finite orthogonal decompositions of a closed subspace `R`.
- `RecordLayer.dense_realizedSplitNorms` and `RecordLayer.dense_subtype_realizedSplitNorms`: Local
  dense-saturation criterion proving that if all binary groupings of `S n` form admissible
  orthogonal refinements of `R` relative to `Ψ` and the maximal component squared norm satisfies
  `‖projectedComponent (S n i) Ψ‖ ^ 2 ≤ ε n * ‖projectedComponent R Ψ‖ ^ 2` with `ε n → 0`, then
  the realized split norms are dense in `[0, ‖projectedComponent R Ψ‖]`.
- `RecordLayer.inducedWeight_eq_const_mul_norm_sq_of_local_criterion`: Quadratic uniqueness
  `L.inducedWeight Ψ R = c * ‖projectedComponent R Ψ‖ ^ 2` on non-degenerate record layers when
  `L.inducedWeight` factors through a continuous norm profile and every `(Ψ, R)` admits such a
  local orthogonal refinement sequence.
- `equalSplitWeight`, `equalSplitWeight_def`, `equalSplitWeight_nonneg`,
  `continuous_equalSplitWeight`, `equalSplitWeight_self_eq_two_mul`,
  `not_exists_mul_sq_equalSplitWeight`, and `exists_equalSplitWeight_counterexample`: Continuous
  non-negative log-periodic counterexample family `g_ε` (backed by `Real.equalSplitOscillation`
  from `PaperLib.Analysis.FunctionalEquation.QuadraticCauchy`) satisfying
  `g_ε s = 2 * g_ε (s / √2)` on `[0, ∞)` without being quadratic for `ε > 0`.

## Source correspondence

- `\label{prop:local-dense-saturation-criterion}`: `realizedSplitNorms`,
  `RecordLayer.dense_realizedSplitNorms`, `RecordLayer.dense_subtype_realizedSplitNorms`, and
  `RecordLayer.inducedWeight_eq_const_mul_norm_sq_of_local_criterion`
- `\label{rem:equal-split-counterexample}`: `equalSplitWeight` (via `Real.equalSplitOscillation`),
  `equalSplitWeight_nonneg`, `continuous_equalSplitWeight`, `equalSplitWeight_self_eq_two_mul`,
  `not_exists_mul_sq_equalSplitWeight`, and `exists_equalSplitWeight_counterexample`
-/

public section

namespace Papers.arxiv_2603_24619

open Filter
open scoped Topology

section LocalDenseSaturation

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Set of realized projected norms `‖projectedComponent (⨆ i ∈ A, S n i) Ψ‖` as `n` ranges
over `ℕ` and `A` ranges over subsets of `Fin (N n)`. -/
def realizedSplitNorms (Ψ : H) {N : ℕ → ℕ}
    (S : (n : ℕ) → Fin (N n) → ClosedSubmodule 𝕜 H) : Set ℝ :=
  { r : ℝ | ∃ (n : ℕ) (A : Finset (Fin (N n))),
    r = ‖projectedComponent (⨆ i ∈ A, S n i) Ψ‖ }

/-- Unfolding lemma for `realizedSplitNorms`. -/
theorem realizedSplitNorms_def (Ψ : H) {N : ℕ → ℕ}
    (S : (n : ℕ) → Fin (N n) → ClosedSubmodule 𝕜 H) :
    realizedSplitNorms Ψ S =
      { r : ℝ | ∃ (n : ℕ) (A : Finset (Fin (N n))),
        r = ‖projectedComponent (⨆ i ∈ A, S n i) Ψ‖ } := by
  rfl

/-- Membership characterization for `realizedSplitNorms`. -/
@[simp]
theorem mem_realizedSplitNorms_iff (Ψ : H) {N : ℕ → ℕ}
    (S : (n : ℕ) → Fin (N n) → ClosedSubmodule 𝕜 H) (r : ℝ) :
    r ∈ realizedSplitNorms Ψ S ↔
      ∃ (n : ℕ) (A : Finset (Fin (N n))),
        r = ‖projectedComponent (⨆ i ∈ A, S n i) Ψ‖ := by
  rfl

/-- Every realized projected norm from a sequence of finite orthogonal decompositions of `R`
lies in `[0, ‖projectedComponent R Ψ‖]`. -/
theorem realizedSplitNorms_subset_Icc {R : ClosedSubmodule 𝕜 H} (Ψ : H) {N : ℕ → ℕ}
    (S : (n : ℕ) → Fin (N n) → ClosedSubmodule 𝕜 H)
    (hOrtho : ∀ n : ℕ, Pairwise fun i j ↦
      (S n i : Submodule 𝕜 H) ⟂ (S n j : Submodule 𝕜 H))
    (hSup : ∀ n : ℕ, (⨆ i : Fin (N n), S n i) = R) :
    realizedSplitNorms Ψ S ⊆ Set.Icc 0 ‖projectedComponent R Ψ‖ := by
  rintro r ⟨n, A, rfl⟩
  refine ⟨norm_nonneg _, (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
  rw [norm_sq_projectedComponent_iSup_of_pairwise_isOrtho (S n) (hOrtho n) A Ψ]
  calc ∑ i ∈ A, ‖projectedComponent (S n i) Ψ‖ ^ 2
      ≤ ∑ i ∈ (Finset.univ : Finset (Fin (N n))), ‖projectedComponent (S n i) Ψ‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    _ = ‖projectedComponent (⨆ i ∈ (Finset.univ : Finset (Fin (N n))), S n i) Ψ‖ ^ 2 :=
        (norm_sq_projectedComponent_iSup_of_pairwise_isOrtho
          (S n) (hOrtho n) Finset.univ Ψ).symm
    _ = ‖projectedComponent R Ψ‖ ^ 2 := by
        have hUniv : (⨆ i ∈ (Finset.univ : Finset (Fin (N n))), S n i) = R := by
          simpa using hSup n
        rw [hUniv]

/-- Local dense-saturation criterion: if `R` admits a sequence of finite orthogonal
decompositions `S n` whose binary groupings form admissible orthogonal refinements of `R`
relative to `Ψ`, and the maximum component weight `‖projectedComponent (S n i) Ψ‖ ^ 2` is
bounded by `ε n * ‖projectedComponent R Ψ‖ ^ 2` with `ε n → 0`, then the set of realized
split norms is dense in `[0, ‖projectedComponent R Ψ‖]`. -/
theorem RecordLayer.dense_realizedSplitNorms (L : RecordLayer 𝕜 H Ω)
    {Ψ : H} {R : ClosedSubmodule 𝕜 H} {N : ℕ → ℕ}
    (S : (n : ℕ) → Fin (N n) → ClosedSubmodule 𝕜 H)
    (hOrtho : ∀ n : ℕ, Pairwise fun i j ↦
      (S n i : Submodule 𝕜 H) ⟂ (S n j : Submodule 𝕜 H))
    (hSup : ∀ n : ℕ, (⨆ i : Fin (N n), S n i) = R)
    (hAdmiss : ∀ (n : ℕ) (A : Finset (Fin (N n))),
      L.IsAdmissibleRefinement Ψ R (⨆ i ∈ A, S n i) (⨆ i ∈ Aᶜ, S n i))
    {ε : ℕ → ℝ}
    (hBound : ∀ (n : ℕ) (i : Fin (N n)),
      ‖projectedComponent (S n i) Ψ‖ ^ 2 ≤ ε n * ‖projectedComponent R Ψ‖ ^ 2)
    (hTendsto : Filter.Tendsto ε Filter.atTop (nhds 0)) :
    Set.Icc 0 ‖projectedComponent R Ψ‖ ⊆ closure (realizedSplitNorms Ψ S) := by
  classical
  rintro r ⟨hr0, hrs⟩
  rcases eq_or_lt_of_le hrs with rfl | hrs_lt
  · refine subset_closure ⟨0, Finset.univ, ?_⟩
    have hUniv0 : (⨆ i ∈ (Finset.univ : Finset (Fin (N 0))), S 0 i) = R := by
      simpa using (hAdmiss 0 Finset.univ).sup_eq
    rw [hUniv0]
  · set s : ℝ := ‖projectedComponent R Ψ‖
    set x : ℝ := r ^ 2
    set W : ℝ := s ^ 2
    have hxW : x < W := sq_lt_sq' (by linarith) hrs_lt
    let w : (n : ℕ) → Fin (N n) → ℝ :=
      fun n i ↦ ‖projectedComponent (S n i) Ψ‖ ^ 2
    have hw_nonneg : ∀ n i, 0 ≤ w n i := fun n i ↦ sq_nonneg _
    have hTotal : ∀ n : ℕ, ∑ i : Fin (N n), w n i = W := by
      intro n
      dsimp only [w, W, s]
      rw [← norm_sq_projectedComponent_iSup_of_pairwise_isOrtho
        (S n) (hOrtho n) Finset.univ Ψ]
      have hUniv : (⨆ i ∈ (Finset.univ : Finset (Fin (N n))), S n i) = R := by
        simpa using hSup n
      rw [hUniv]
    let valid : (n : ℕ) → Finset (Finset (Fin (N n))) :=
      fun n ↦ Finset.univ.filter fun A ↦ ∑ i ∈ A, w n i ≤ x
    have hEmpty_mem : ∀ n : ℕ, (∅ : Finset (Fin (N n))) ∈ valid n := by
      intro n
      simp [valid, sq_nonneg r, x]
    let A₀ : (n : ℕ) → Finset (Fin (N n)) := fun n ↦
      (Finset.exists_max_image (valid n) (fun A ↦ ∑ i ∈ A, w n i) ⟨∅, hEmpty_mem n⟩).choose
    let A : (n : ℕ) → Finset (Fin (N n)) := fun n ↦
      A₀ n ∪ Finset.univ.filter fun i ↦ w n i = 0
    have hSum_eq : ∀ n : ℕ, ∑ i ∈ A n, w n i = ∑ i ∈ A₀ n, w n i := by
      intro n
      refine (Finset.sum_subset Finset.subset_union_left ?_).symm
      intro i hiA hiA₀
      have hiFilt : i ∈ Finset.univ.filter (fun j ↦ w n j = 0) :=
        (Finset.mem_union.mp hiA).resolve_left hiA₀
      exact (Finset.mem_filter.mp hiFilt).2
    have hA_le : ∀ n : ℕ, ∑ i ∈ A n, w n i ≤ x := by
      intro n
      rw [hSum_eq n]
      have hMem :=
        (Finset.exists_max_image (valid n) (fun B ↦ ∑ i ∈ B, w n i) ⟨∅, hEmpty_mem n⟩).choose_spec.1
      exact (Finset.mem_filter.mp hMem).2
    have hA_max : ∀ (n : ℕ) (B : Finset (Fin (N n))),
        ∑ i ∈ B, w n i ≤ x → ∑ i ∈ B, w n i ≤ ∑ i ∈ A n, w n i := by
      intro n B hB
      rw [hSum_eq n]
      have hMax :=
        (Finset.exists_max_image (valid n) (fun C ↦ ∑ i ∈ C, w n i) ⟨∅, hEmpty_mem n⟩).choose_spec.2
      exact hMax B (Finset.mem_filter.mpr ⟨Finset.mem_univ B, hB⟩)
    have hLower : ∀ n : ℕ, x - ε n * W ≤ ∑ i ∈ A n, w n i := by
      intro n
      by_contra! hLt
      have hNe : A n ≠ Finset.univ := by
        intro hUniv
        have hEqW : ∑ i ∈ A n, w n i = W := by
          rw [hUniv]
          exact hTotal n
        linarith [hA_le n]
      have hExists : ∃ j : Fin (N n), j ∉ A n := by
        by_contra! hAll
        exact hNe (Finset.eq_univ_iff_forall.mpr hAll)
      obtain ⟨j, hj⟩ := hExists
      have hj_ne : w n j ≠ 0 := by
        intro hj0
        exact hj (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0⟩))
      have hj_pos : 0 < w n j := lt_of_le_of_ne (hw_nonneg n j) (Ne.symm hj_ne)
      have hj_bound : w n j ≤ ε n * W := hBound n j
      have hIns_le : ∑ i ∈ insert j (A n), w n i ≤ x := by
        rw [Finset.sum_insert hj]
        linarith
      have hIns_max := hA_max n (insert j (A n)) hIns_le
      rw [Finset.sum_insert hj] at hIns_max
      linarith
    let y : ℕ → ℝ := fun n ↦ ‖projectedComponent (⨆ i ∈ A n, S n i) Ψ‖
    have hy_sq : ∀ n : ℕ, y n ^ 2 = ∑ i ∈ A n, w n i := fun n ↦
      norm_sq_projectedComponent_iSup_of_pairwise_isOrtho (S n) (hOrtho n) (A n) Ψ
    have hLowTend : Tendsto (fun n ↦ x - ε n * W) atTop (nhds x) := by
      simpa using tendsto_const_nhds.sub (hTendsto.mul_const W)
    have hSqTend : Tendsto (fun n ↦ y n ^ 2) atTop (nhds x) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hLowTend tendsto_const_nhds
        (fun n ↦ (hy_sq n).symm ▸ hLower n) (fun n ↦ (hy_sq n).symm ▸ hA_le n)
    have hy_nonneg : ∀ n : ℕ, 0 ≤ y n := fun n ↦ norm_nonneg _
    have hYTend : Tendsto y atTop (nhds r) := by
      have hSqrt : Tendsto (fun n ↦ √(y n ^ 2)) atTop (nhds √(r ^ 2)) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp hSqTend
      simp_rw [Real.sqrt_sq (hy_nonneg _)] at hSqrt
      rwa [Real.sqrt_sq hr0] at hSqrt
    exact mem_closure_of_tendsto hYTend (Eventually.of_forall fun n ↦ ⟨n, A n, rfl⟩)

/-- Subtype version of the local dense-saturation criterion: under the same hypotheses, the
realized split norms form a dense subset of the closed interval subtype
`Set.Icc 0 ‖projectedComponent R Ψ‖`. -/
theorem RecordLayer.dense_subtype_realizedSplitNorms (L : RecordLayer 𝕜 H Ω)
    {Ψ : H} {R : ClosedSubmodule 𝕜 H} {N : ℕ → ℕ}
    (S : (n : ℕ) → Fin (N n) → ClosedSubmodule 𝕜 H)
    (hOrtho : ∀ n : ℕ, Pairwise fun i j ↦
      (S n i : Submodule 𝕜 H) ⟂ (S n j : Submodule 𝕜 H))
    (hSup : ∀ n : ℕ, (⨆ i : Fin (N n), S n i) = R)
    (hAdmiss : ∀ (n : ℕ) (A : Finset (Fin (N n))),
      L.IsAdmissibleRefinement Ψ R (⨆ i ∈ A, S n i) (⨆ i ∈ Aᶜ, S n i))
    {ε : ℕ → ℝ}
    (hBound : ∀ (n : ℕ) (i : Fin (N n)),
      ‖projectedComponent (S n i) Ψ‖ ^ 2 ≤ ε n * ‖projectedComponent R Ψ‖ ^ 2)
    (hTendsto : Filter.Tendsto ε Filter.atTop (nhds 0)) :
    Dense { x : Set.Icc 0 ‖projectedComponent R Ψ‖ |
      (x : ℝ) ∈ realizedSplitNorms Ψ S } := by
  rw [Subtype.dense_iff]
  have hImg :
      (Subtype.val '' { x : Set.Icc 0 ‖projectedComponent R Ψ‖ |
        (x : ℝ) ∈ realizedSplitNorms Ψ S }) = realizedSplitNorms Ψ S := by
    ext t
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, Set.mem_Icc,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, ht⟩ ↦ ht, fun ht ↦ ⟨realizedSplitNorms_subset_Icc Ψ S hOrtho hSup ht, ht⟩⟩
  rw [hImg]
  exact L.dense_realizedSplitNorms S hOrtho hSup hAdmiss hBound hTendsto

/-- On any non-degenerate admissible Hilbert record layer whose induced weight factors through a
continuous norm profile `g` on `[0, ∞)`, if every pair `(Ψ, R)` of a state and a robust record
sector satisfies the local dense-saturation criterion, then the induced weight has the quadratic
form `L.inducedWeight Ψ R = c * ‖projectedComponent R Ψ‖ ^ 2` for some `c ≥ 0`. -/
theorem RecordLayer.inducedWeight_eq_const_mul_norm_sq_of_local_criterion
    (L : RecordLayer 𝕜 H Ω)
    (hNondeg : ∃ Ψ₀ ∈ L.states, ∃ R₀ : ClosedSubmodule 𝕜 H,
      L.IsRobustSector R₀ ∧ projectedComponent R₀ Ψ₀ ≠ 0)
    {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ici 0))
    (hg_eq : ∀ ⦃Ψ : H⦄, Ψ ∈ L.states → ∀ ⦃R : ClosedSubmodule 𝕜 H⦄, L.IsRobustSector R →
      L.inducedWeight Ψ R = g ‖projectedComponent R Ψ‖)
    (hLocal : ∀ ⦃Ψ : H⦄, Ψ ∈ L.states → ∀ ⦃R : ClosedSubmodule 𝕜 H⦄, L.IsRobustSector R →
      ∃ (N : ℕ → ℕ) (S : (n : ℕ) → Fin (N n) → ClosedSubmodule 𝕜 H) (ε : ℕ → ℝ),
        (∀ n : ℕ, Pairwise fun i j ↦
          (S n i : Submodule 𝕜 H) ⟂ (S n j : Submodule 𝕜 H)) ∧
        (∀ n : ℕ, (⨆ i : Fin (N n), S n i) = R) ∧
        (∀ (n : ℕ) (A : Finset (Fin (N n))),
          L.IsAdmissibleRefinement Ψ R (⨆ i ∈ A, S n i) (⨆ i ∈ Aᶜ, S n i)) ∧
        (∀ (n : ℕ) (i : Fin (N n)),
          ‖projectedComponent (S n i) Ψ‖ ^ 2 ≤ ε n * ‖projectedComponent R Ψ‖ ^ 2) ∧
        Filter.Tendsto ε Filter.atTop (nhds 0)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ ⦃Ψ : H⦄, Ψ ∈ L.states →
      ∀ ⦃R : ClosedSubmodule 𝕜 H⦄, L.IsRobustSector R →
        L.inducedWeight Ψ R = c * ‖projectedComponent R Ψ‖ ^ 2 := by
  have hg_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ g r := by
    intro r hr
    have hMem : r ∈ L.realizedNormSet := by
      rw [L.realizedNormSet_eq_Ici hNondeg, Set.mem_Ici]
      exact hr
    obtain ⟨Ψ, hΨ, R, hR, hNorm⟩ := (L.mem_realizedNormSet_iff r).1 hMem
    rw [← hNorm, ← hg_eq hΨ hR]
    exact L.inducedWeight_nonneg hΨ hR
  have hg_dense : ∀ s : ℝ, 0 ≤ s → ∃ A : Set ℝ, A ⊆ Set.Icc 0 s ∧ Set.Icc 0 s ⊆ closure A ∧
      ∀ t ∈ A, g s = g t + g √(s ^ 2 - t ^ 2) := by
    intro s hs
    have hsMem : s ∈ L.realizedNormSet := by
      rw [L.realizedNormSet_eq_Ici hNondeg, Set.mem_Ici]
      exact hs
    obtain ⟨Ψ, hΨ, R, hR, hNorm⟩ := (L.mem_realizedNormSet_iff s).1 hsMem
    obtain ⟨N, S, ε, hOrtho, hSup, hAdmiss, hBound, hTendsto⟩ := hLocal hΨ hR
    refine ⟨realizedSplitNorms Ψ S, ?_, ?_, ?_⟩
    · rw [← hNorm]
      exact realizedSplitNorms_subset_Icc Ψ S hOrtho hSup
    · rw [← hNorm]
      exact L.dense_realizedSplitNorms S hOrtho hSup hAdmiss hBound hTendsto
    · rintro t ⟨n, B, rfl⟩
      have hRef := hAdmiss n B
      have hSq := norm_sq_projectedComponent_of_isAdmissibleRefinement L hRef
      rw [hNorm] at hSq
      have hSqrt :
          √(s ^ 2 - ‖projectedComponent (⨆ i ∈ B, S n i) Ψ‖ ^ 2) =
            ‖projectedComponent (⨆ i ∈ Bᶜ, S n i) Ψ‖ := by
        have hSub :
            s ^ 2 - ‖projectedComponent (⨆ i ∈ B, S n i) Ψ‖ ^ 2 =
              ‖projectedComponent (⨆ i ∈ Bᶜ, S n i) Ψ‖ ^ 2 := by
          linarith
        rw [hSub, Real.sqrt_sq (norm_nonneg _)]
      have hAdd := L.inducedWeight_add_of_isAdmissibleRefinement hΨ hR hRef
      rw [hg_eq hΨ hR, hg_eq hΨ hRef.isRobustSector_left,
        hg_eq hΨ hRef.isRobustSector_right, hNorm] at hAdd
      rw [hSqrt]
      exact hAdd
  obtain ⟨c, hc, hgc⟩ :=
    Real.exists_nonneg_mul_sq_of_dense_pythagorean_add hg_nonneg hg_cont hg_dense
  refine ⟨c, hc, fun Ψ hΨ R hR ↦ ?_⟩
  rw [hg_eq hΨ hR, hgc _ (norm_nonneg _)]

end LocalDenseSaturation

section EqualSplitCounterexample

/-- Continuous log-periodic equal-split counterexample profile `g_ε` on `ℝ`, given by `0` on
`(-∞, 0]` and `s ^ 2 * (1 + ε * sin (4 * π * log_2 s))` on `(0, ∞)`. -/
noncomputable def equalSplitWeight (ε s : ℝ) : ℝ :=
  Real.equalSplitOscillation ε s

/-- Unfolding lemma for `equalSplitWeight`. -/
theorem equalSplitWeight_def (ε s : ℝ) :
    equalSplitWeight ε s = Real.equalSplitOscillation ε s := by
  rfl

/-- For `0 ≤ ε ≤ 1`, `equalSplitWeight ε` is non-negative everywhere. -/
theorem equalSplitWeight_nonneg {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (s : ℝ) :
    0 ≤ equalSplitWeight ε s := by
  exact Real.equalSplitOscillation_nonneg hε0 hε1 s

/-- For every `ε : ℝ`, `equalSplitWeight ε` is continuous on `ℝ`. -/
theorem continuous_equalSplitWeight (ε : ℝ) : Continuous (equalSplitWeight ε) := by
  exact Real.continuous_equalSplitOscillation ε

/-- For every `ε : ℝ` and `s ≥ 0`, `equalSplitWeight ε` satisfies the equal-split functional
equation `g s = 2 * g (s / √2)`. -/
theorem equalSplitWeight_self_eq_two_mul (ε : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    equalSplitWeight ε s = 2 * equalSplitWeight ε (s / √2) := by
  exact Real.equalSplitOscillation_self_eq_two_mul ε hs

/-- For any `ε > 0`, `equalSplitWeight ε` is not of the quadratic form `c * s ^ 2` on
`[0, ∞)`. -/
theorem not_exists_mul_sq_equalSplitWeight {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ c : ℝ, ∀ s : ℝ, 0 ≤ s → equalSplitWeight ε s = c * s ^ 2 := by
  exact Real.not_exists_mul_sq_equalSplitOscillation hε

/-- Existence of a continuous, non-negative profile function satisfying the equal-split relation
`g s = 2 * g (s / √2)` on `[0, ∞)` that is not of the quadratic form `c * s ^ 2`. -/
theorem exists_equalSplitWeight_counterexample :
    ∃ g : ℝ → ℝ, (∀ s : ℝ, 0 ≤ g s) ∧ Continuous g ∧
      (∀ s : ℝ, 0 ≤ s → g s = 2 * g (s / √2)) ∧
      ¬ ∃ c : ℝ, ∀ s : ℝ, 0 ≤ s → g s = c * s ^ 2 :=
  ⟨equalSplitWeight (1 / 2),
    equalSplitWeight_nonneg (by norm_num) (by norm_num),
    continuous_equalSplitWeight (1 / 2),
    fun _ hs ↦ equalSplitWeight_self_eq_two_mul (1 / 2) hs,
    not_exists_mul_sq_equalSplitWeight (by norm_num)⟩

end EqualSplitCounterexample

end Papers.arxiv_2603_24619
