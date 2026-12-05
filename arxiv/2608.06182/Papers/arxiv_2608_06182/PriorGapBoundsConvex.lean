module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
TaeHo Yoon and Nicolas Loizou, "On Same-Sample and Independent-Sample Stochastic Extragradient
for Monotone Variational Inequalities", arXiv:2608.06182 (v1),
https://arxiv.org/abs/2608.06182v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2608_06182.PlanarCounterexample
public import Papers.arxiv_2608_06182.Setup

import Papers.arxiv_2608_06182.PriorGapBounds

/-!
# Closed Convex Domain Gap Bounds for I-SEG, Errata Counterexamples, and Repaired Guarantees

This module formalizes the closed-convex-domain `I-SEG` expected restricted-ball-gap bound and
its weighted-average remark reviewed in Yoon
and Loizou (`arXiv:2608.06182v1`), providing a genuine-carrier erratum counterexample for the
literal uncentered statement and proving sharp repaired positive theorems:

1. **Shifted-center counterexample (`iseg_gap_convex_closed_shifted_counterexample`)**:
   On `X = Set.Ici (-1 : ℝ)`, constant operator `F _ = 2` (`1`-Lipschitz, monotone, Minty solution
   at `-1`), `y = 0`, `D = 1`, `x0 = 1 ∈ X ∩ Metric.closedBall 0 1`, `σ = 1 / 10`, `N = 1`, and
   `γ = 1 / (2 * Real.sqrt 3)`, every hypothesis of the literal statement holds, yet the expected
   ball gap `4 - Real.sqrt 3` strictly exceeds `D ^ 2 / (γ * (N + 1)) + 7 * γ * σ ^ 2 / 2`.
2. **Repaired positive bounds**:
   - `iseg_gap_convex_closed_weighted_radius`: weighted-average bound under arbitrary center
     proximity radius `R0 ≥ 0` on `X ∩ Metric.closedBall y D` and `0 ≤ γ k ≤ 1 / (√3 * L)`.
   - `iseg_gap_convex_closed_weighted`: centered weighted-average bound (`y = x0`, `0 ≤ D`).
   - `iseg_gap_convex_closed_centered`: repaired centered constant-step bound (`y = x0`, `0 < D`,
     `0 < γ_c ≤ 1 / (2 * √3 * L)`).
   - `iseg_gap_convex_closed_general`: arbitrary-initialization bound for
     `x0 ∈ X ∩ Metric.closedBall y D`, replacing `D ^ 2` by `4 * D ^ 2`.

## Main declarations

- `Papers.arxiv_2608_06182.iseg_gap_convex_closed_shifted_counterexample`
- `Papers.arxiv_2608_06182.iseg_gap_convex_closed_weighted_radius`
- `Papers.arxiv_2608_06182.iseg_gap_convex_closed_weighted`
- `Papers.arxiv_2608_06182.iseg_gap_convex_closed_centered`
- `Papers.arxiv_2608_06182.iseg_gap_convex_closed_general`

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2608.06182v1`):

- `\label{proposition:I-SEG-gap-convex-closed}` (lines 578–586):
  `iseg_gap_convex_closed_shifted_counterexample`,
  `iseg_gap_convex_closed_centered`,
  `iseg_gap_convex_closed_general`.
- Weighted step-size remark (lines 591–596):
  `iseg_gap_convex_closed_weighted_radius`,
  `iseg_gap_convex_closed_weighted`.

## Formalization Notes

- `\label{proposition:I-SEG-gap-convex-closed}` (`arXiv:2608.06182v1`, lines 578–586) omits
  a centering/proximity assumption linking the ball center `y` and the initial point `x0`
  (as well as nonemptiness of `X ∩ Metric.closedBall y D`). Without centering `y = x0`, taking
  `X = Set.Ici (-1 : ℝ)`, `F _ = 2`, `y = 0`, `D = 1`, `x0 = 1`, `N = 1`, and
  `γ = 1 / (2 * √3) > 0` yields an expected ball gap of `4 - √3` strictly exceeding the claimed
  bound `√3 + 7 / (400 * √3)`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2608_06182

/-! ### Shared Rademacher Oracle and 1D Ball-Gap Helpers -/

section CounterexampleHelpers

private lemma integrable_of_abs_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (C : ℝ) (hbd : ∀ ω, |f ω| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hbd ω)

private lemma oracle_const_rademacher_pair (c σ : ℝ) (hσ : 0 ≤ σ)
    (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Fin 2 × Fin 2)))
    (idx : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2) (hidx_m : ∀ k, Measurable (idx k))
    (hce : ∀ k, iidBitPairMeasure[fun ω ↦ signOfIdx (idx k ω) | ℱ k] =ᵐ[iidBitPairMeasure] 0)
    (x : ℕ → (ℕ → Fin 2 × Fin 2) → ℝ) :
    IsUnbiasedOracle iidBitPairMeasure ℱ (fun _ ↦ c) (fun i _ ↦ c + signOfIdx i * σ) x idx ∧
      HasBoundedVariance iidBitPairMeasure ℱ (fun _ ↦ c)
        (fun i _ ↦ c + signOfIdx i * σ) x idx σ := by
  have hs_int : ∀ k, Integrable (fun ω ↦ signOfIdx (idx k ω)) iidBitPairMeasure := fun k ↦
    integrable_of_abs_le ((measurable_of_finite signOfIdx).comp (hidx_m k)) 1 fun ω ↦ by simp
  refine ⟨⟨fun k ↦ (integrable_const c).add ((hs_int k).mul_const σ),
      fun k ↦ integrable_const c, fun k ↦ ?_⟩,
    ⟨hσ, fun k ↦ by
      simp only [sub_add_cancel_left, norm_neg, Real.norm_eq_abs, mul_pow, sq_abs, signOfIdx_sq,
        one_mul, integrable_const], fun k ↦ by
      simp only [sub_add_cancel_left, norm_neg, Real.norm_eq_abs, mul_pow, sq_abs, signOfIdx_sq,
        one_mul]
      rw [condExp_const (ℱ.le k)]⟩⟩
  rw [show (fun ω ↦ c + signOfIdx (idx k ω) * σ) = (fun _ ↦ c) + σ • fun ω ↦ signOfIdx (idx k ω)
    from funext fun ω ↦ by simp [smul_eq_mul, mul_comm]]
  filter_upwards [condExp_add (integrable_const c) ((hs_int k).smul σ) (ℱ k),
    condExp_smul σ (fun ω ↦ signOfIdx (idx k ω)) (ℱ k), hce k] with ω h1 h2 h3
  have hcs : iidBitPairMeasure[(fun _ ↦ c) | ℱ k] = fun _ ↦ c := condExp_const (ℱ.le k) c
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcs] at h1 h2
  have h3' : iidBitPairMeasure[fun ω ↦ signOfIdx (idx k ω) | ℱ k] ω = 0 := h3
  rw [h1, h2, h3', mul_zero, add_zero]

private lemma ballGap_ici_neg_one_const_two (xBar : ℝ) :
    ballGap (Set.Ici (-1 : ℝ)) (fun _ ↦ (2 : ℝ)) 0 1 xBar = 2 * (xBar + 1) := by
  rw [ballGap_def, restrictedGap_def]
  have hne : (Set.Ici (-1 : ℝ) ∩ Metric.closedBall (0 : ℝ) 1).Nonempty :=
    ⟨-1, Set.self_mem_Ici, by simp [Metric.mem_closedBall, dist_zero_right]⟩
  have hbdd : BddAbove ((fun u : ℝ ↦ inner ℝ (2 : ℝ) (xBar - u)) ''
      (Set.Ici (-1 : ℝ) ∩ Metric.closedBall (0 : ℝ) 1)) := by
    refine ⟨2 * (xBar + 1), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hu_mem : |u| ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu.2
    have hu_ge : -1 ≤ u := (abs_le.mp hu_mem).1
    simp only [RCLike.inner_apply, conj_trivial]
    linarith
  refine le_antisymm ?_ ?_
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hu_mem : |u| ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu.2
    have hu_ge : -1 ≤ u := (abs_le.mp hu_mem).1
    simp only [RCLike.inner_apply, conj_trivial]
    linarith
  · have hmem : -1 ∈ Set.Ici (-1 : ℝ) ∩ Metric.closedBall (0 : ℝ) 1 :=
      ⟨Set.self_mem_Ici, by simp [Metric.mem_closedBall, dist_zero_right]⟩
    calc 2 * (xBar + 1) = inner ℝ (2 : ℝ) (xBar - (-1)) := by
          simp only [RCLike.inner_apply, conj_trivial]; ring
      _ ≤ sSup ((fun u : ℝ ↦ inner ℝ (2 : ℝ) (xBar - u)) ''
            (Set.Ici (-1 : ℝ) ∩ Metric.closedBall (0 : ℝ) 1)) :=
          le_csSup hbdd ⟨-1, hmem, rfl⟩

private lemma ici_neg_one_unbounded : ¬ Bornology.IsBounded (Set.Ici (-1 : ℝ)) := by
  intro hb
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  have hmem : max 0 (|R| + 1) ∈ Set.Ici (-1 : ℝ) :=
    Set.mem_Ici.mpr (by linarith [le_max_left 0 (|R| + 1)])
  have hle : dist (max 0 (|R| + 1)) 0 ≤ R := hR hmem
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_left _ _)] at hle
  linarith [le_max_right 0 (|R| + 1), le_abs_self R]

end CounterexampleHelpers

/-! ### Part 1: Errata Counterexamples for Uncentered or Zero-Step Bounds -/

section Counterexamples

/-- Explicit counterexample on the unbounded closed convex domain `X = Set.Ici (-1 : ℝ)` showing
that the closed-convex `I-SEG` ball-gap bound fails when `x0 = 1 ∈ X ∩ Metric.closedBall 0 1` is
not centered at `y = 0`: every stated hypothesis holds with `F _ = 2`, `L = 1`, `σ = 1 / 10`,
`N = 1`, and `γ = 1 / (2 * Real.sqrt 3)`, yet the expected ball gap `4 - Real.sqrt 3` strictly
exceeds `D ^ 2 / (γ * (N + 1)) + 7 * γ * σ ^ 2 / 2`. -/
theorem iseg_gap_convex_closed_shifted_counterexample :
    let X : Set ℝ := Set.Ici (-1)
    let hne : X.Nonempty := ⟨-1, Set.self_mem_Ici⟩
    let hcomp : IsComplete X := isClosed_Ici.isComplete
    let hconv : Convex ℝ X := convex_Ici (-1)
    let y : ℝ := 0
    let D : ℝ := 1
    let x0 : ℝ := 1
    let N : ℕ := 1
    let L : ℝ := 1
    let σ : ℝ := 1 / 10
    let F : ℝ → ℝ := fun _ ↦ 2
    let F_samp : Fin 2 → ℝ → ℝ := fun i _ ↦ 2 + signOfIdx i * σ
    let γ : ℝ := 1 / (2 * Real.sqrt 3 * L)
    let iSeq : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2 := fun k ω ↦ (ω k).1
    let iHatSeq : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2 := fun k ω ↦ (ω k).2
    let x := segIter X hne hcomp hconv F_samp (fun _ ↦ γ) (fun _ ↦ γ) iSeq iHatSeq (fun _ ↦ x0)
    let xHat :=
      segExtrap X hne hcomp hconv F_samp (fun _ ↦ γ) (fun _ ↦ γ) iSeq iHatSeq (fun _ ↦ x0)
    IsClosed X ∧ Convex ℝ X ∧ X.Nonempty ∧ ¬ Bornology.IsBounded X ∧
      IsMintyVIPSol X F (-1) ∧ GameTheory.IsMonotoneOperatorOn X F ∧ IsLipschitzOn X L F ∧
      x0 ∈ X ∩ Metric.closedBall y D ∧ 0 < D ∧ 0 < σ ∧
      0 < γ ∧ γ ≤ 1 / (2 * Real.sqrt 3 * L) ∧
      IsUnbiasedOracle iidBitPairMeasure iidBitPairFiltration F F_samp x iSeq ∧
      IsUnbiasedOracle iidBitPairMeasure iidBitPairHalfFiltration F F_samp xHat iHatSeq ∧
      HasBoundedVariance iidBitPairMeasure iidBitPairFiltration F F_samp x iSeq σ ∧
      HasBoundedVariance iidBitPairMeasure iidBitPairHalfFiltration F F_samp xHat iHatSeq σ ∧
      D ^ 2 / (γ * ((N : ℝ) + 1)) + 7 * γ * σ ^ 2 / 2 <
        ∫ ω, ballGap X F y D (ergodicAvg (fun k ↦ xHat k ω) N) ∂iidBitPairMeasure := by
  intro X hne hcomp hconv y D x0 N L σ F F_samp γ iSeq iHatSeq x xHat
  have hσ_nn : 0 ≤ σ := by norm_num [σ]
  have hγ_pos : 0 < γ := by positivity
  have hminty : IsMintyVIPSol X F (-1) := by
    refine ⟨Set.self_mem_Ici, fun u hu ↦ ?_⟩
    have hu_ge : (-1 : ℝ) ≤ u := hu
    simp only [F, RCLike.inner_apply, conj_trivial]
    linarith
  have hmono : GameTheory.IsMonotoneOperatorOn X F := fun a _ b _ ↦ by
    simp only [F, sub_self, inner_zero_left, le_rfl]
  have hlip : IsLipschitzOn X L F := ⟨by norm_num [L], fun a _ b _ ↦ by
    simp only [F, sub_self, norm_zero, L, one_mul]; exact norm_nonneg _⟩
  have hx0_mem : x0 ∈ X ∩ Metric.closedBall y D :=
    ⟨Set.mem_Ici.mpr (by norm_num [x0]), by simp [x0, y, D, Metric.mem_closedBall, dist_zero_right]⟩
  obtain ⟨hunb1, hvar1⟩ := oracle_const_rademacher_pair 2 σ hσ_nn iidBitPairFiltration iSeq
    (fun k ↦ measurable_fst.comp (measurable_pi_apply k))
    condExp_signOfIdx_fst_iidBitPairFiltration x
  obtain ⟨hunb2, hvar2⟩ := oracle_const_rademacher_pair 2 σ hσ_nn iidBitPairHalfFiltration
    iHatSeq (fun k ↦ measurable_snd.comp (measurable_pi_apply k))
    condExp_signOfIdx_snd_iidBitPairHalfFiltration xHat
  refine ⟨isClosed_Ici, hconv, hne, ici_neg_one_unbounded, hminty, hmono, hlip, hx0_mem,
    by norm_num [D], by norm_num [σ], hγ_pos, le_rfl, hunb1, hunb2, hvar1, hvar2, ?_⟩
  have hsqrt3_lb : (173 / 100 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt3_ub : Real.sqrt 3 < 174 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hγ_lt : γ < 1 / 3 := by
    dsimp only [γ, L]
    rw [one_div, one_div, inv_lt_inv₀ (by positivity) (by norm_num)]
    linarith
  have hFsamp_bd : ∀ i z, F_samp i z ≤ 21 / 10 := fun i z ↦ by
    have hs : signOfIdx i ≤ 1 := (abs_le.mp (by rw [abs_signOfIdx])).2
    dsimp only [F_samp, σ]
    linarith
  have hx0_eq : ∀ ω, x 0 ω = 1 := fun _ ↦ rfl
  have hxHat0_eq : ∀ ω, xHat 0 ω = 1 - γ * (2 + signOfIdx (ω 0).1 * σ) := fun ω ↦ by
    have hmem : x 0 ω - γ • F_samp (iSeq 0 ω) (x 0 ω) ∈ X := by
      have h1 := hFsamp_bd (iSeq 0 ω) (x 0 ω)
      have h2 := mul_le_mul_of_nonneg_left h1 hγ_pos.le
      rw [Set.mem_Ici, hx0_eq ω, smul_eq_mul]
      nlinarith
    dsimp only [xHat]
    rw [segExtrap_eq, GameTheory.hilbertProjection_eq_self hne hcomp hconv hmem, hx0_eq ω,
      smul_eq_mul]
  have hx1_eq : ∀ ω, x 1 ω = 1 - γ * (2 + signOfIdx (ω 0).2 * σ) := fun ω ↦ by
    have hmem : x 0 ω - γ • F_samp (iHatSeq 0 ω) (xHat 0 ω) ∈ X := by
      have h1 := hFsamp_bd (iHatSeq 0 ω) (xHat 0 ω)
      have h2 := mul_le_mul_of_nonneg_left h1 hγ_pos.le
      rw [Set.mem_Ici, hx0_eq ω, smul_eq_mul]
      nlinarith
    dsimp only [x]
    rw [segIter_succ, GameTheory.hilbertProjection_eq_self hne hcomp hconv hmem, hx0_eq ω,
      smul_eq_mul]
  have hxHat1_eq : ∀ ω, xHat 1 ω =
      1 - γ * (2 + signOfIdx (ω 0).2 * σ) - γ * (2 + signOfIdx (ω 1).1 * σ) := fun ω ↦ by
    have hmem : x 1 ω - γ • F_samp (iSeq 1 ω) (x 1 ω) ∈ X := by
      rw [Set.mem_Ici, hx1_eq ω, smul_eq_mul]
      have hgam : γ * (21 / 10) < 7 / 10 :=
        (mul_lt_mul_of_pos_right hγ_lt (by norm_num)).trans_eq (by norm_num)
      have h1 : γ * F_samp (iSeq 1 ω) (1 - γ * (2 + signOfIdx (ω 0).2 * σ)) < 7 / 10 := by
        have h10 := hFsamp_bd (iSeq 1 ω) (1 - γ * (2 + signOfIdx (ω 0).2 * σ))
        exact (mul_le_mul_of_nonneg_left h10 hγ_pos.le).trans_lt hgam
      have h2 : γ * (2 + signOfIdx (ω 0).2 * σ) < 7 / 10 :=
        (mul_le_mul_of_nonneg_left (hFsamp_bd (ω 0).2 0) hγ_pos.le).trans_lt hgam
      have hsum : γ * (2 + signOfIdx (ω 0).2 * σ) +
          γ * F_samp (iSeq 1 ω) (1 - γ * (2 + signOfIdx (ω 0).2 * σ)) < 7 / 5 :=
        (add_lt_add h2 h1).trans_eq (by norm_num)
      rw [sub_sub]
      exact le_trans (by norm_num) (sub_lt_sub_left hsum 1).le
    dsimp only [xHat]
    rw [segExtrap_eq, GameTheory.hilbertProjection_eq_self hne hcomp hconv hmem, hx1_eq ω,
      smul_eq_mul]
  have hgap_eq : ∀ ω, ballGap X F y D (ergodicAvg (fun k ↦ xHat k ω) N) =
      (4 - 6 * γ) - γ * σ * signOfIdx (ω 0).1 - γ * σ * signOfIdx (ω 0).2 -
        γ * σ * signOfIdx (ω 1).1 := fun ω ↦ by
    have havg : ergodicAvg (fun k ↦ xHat k ω) N =
        (1 / 2 : ℝ) * (xHat 0 ω + xHat 1 ω) := by
      rw [ergodicAvg_def]
      simp only [N, Nat.cast_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        smul_eq_mul]
      norm_num
    dsimp only [X, F, y, D]
    rw [ballGap_ici_neg_one_const_two, havg, hxHat0_eq ω, hxHat1_eq ω]
    ring
  have hs0_int : Integrable (fun ω : ℕ → Fin 2 × Fin 2 ↦ signOfIdx (ω 0).1) iidBitPairMeasure :=
    integrable_of_abs_le ((measurable_of_finite signOfIdx).comp
      (measurable_fst.comp (measurable_pi_apply 0))) 1 fun ω ↦ by simp
  have ht0_int : Integrable (fun ω : ℕ → Fin 2 × Fin 2 ↦ signOfIdx (ω 0).2) iidBitPairMeasure :=
    integrable_of_abs_le ((measurable_of_finite signOfIdx).comp
      (measurable_snd.comp (measurable_pi_apply 0))) 1 fun ω ↦ by simp
  have hs1_int : Integrable (fun ω : ℕ → Fin 2 × Fin 2 ↦ signOfIdx (ω 1).1) iidBitPairMeasure :=
    integrable_of_abs_le ((measurable_of_finite signOfIdx).comp
      (measurable_fst.comp (measurable_pi_apply 1))) 1 fun ω ↦ by simp
  have hint_eq : ∫ ω, ballGap X F y D (ergodicAvg (fun k ↦ xHat k ω) N) ∂iidBitPairMeasure =
      4 - 6 * γ := by
    let f0 : (ℕ → Fin 2 × Fin 2) → ℝ := fun _ ↦ 4 - 6 * γ
    let f1 : (ℕ → Fin 2 × Fin 2) → ℝ := fun ω ↦ γ * σ * signOfIdx (ω 0).1
    let f2 : (ℕ → Fin 2 × Fin 2) → ℝ := fun ω ↦ γ * σ * signOfIdx (ω 0).2
    let f3 : (ℕ → Fin 2 × Fin 2) → ℝ := fun ω ↦ γ * σ * signOfIdx (ω 1).1
    have hsplit : (fun ω ↦ ballGap X F y D (ergodicAvg (fun k ↦ xHat k ω) N)) =
        fun ω ↦ f0 ω - (f1 ω + (f2 ω + f3 ω)) := by
      ext ω; dsimp only [f0, f1, f2, f3]; rw [hgap_eq ω]; ring
    rw [hsplit]
    have i0 : Integrable f0 iidBitPairMeasure := integrable_const (4 - 6 * γ)
    have i1 : Integrable f1 iidBitPairMeasure := hs0_int.const_mul (γ * σ)
    have i2 : Integrable f2 iidBitPairMeasure := ht0_int.const_mul (γ * σ)
    have i3 : Integrable f3 iidBitPairMeasure := hs1_int.const_mul (γ * σ)
    have i23 : Integrable (fun ω ↦ f2 ω + f3 ω) iidBitPairMeasure := i2.add i3
    have i123 : Integrable (fun ω ↦ f1 ω + (f2 ω + f3 ω)) iidBitPairMeasure := i1.add i23
    rw [integral_sub i0 i123, integral_add i1 i23, integral_add i2 i3]
    dsimp only [f0, f1, f2, f3]
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_signOfIdx_fst_iidBitPairMeasure 0,
      integral_signOfIdx_snd_iidBitPairMeasure 0,
      integral_signOfIdx_fst_iidBitPairMeasure 1]
    ring
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hlhs_eq : D ^ 2 / (γ * ((N : ℝ) + 1)) + 7 * γ * σ ^ 2 / 2 =
      Real.sqrt 3 + 7 / (400 * Real.sqrt 3) := by
    dsimp only [D, N, γ, L, σ]
    field_simp [hsqrt3_ne]
    rw [hsq3]
    ring
  have hrhs_eq : 4 - 6 * γ = 4 - Real.sqrt 3 := by
    dsimp only [γ, L]
    have h6 : 6 * (1 / (2 * Real.sqrt 3 * 1)) = Real.sqrt 3 := by
      rw [mul_one, one_div, ← div_eq_mul_inv, div_eq_iff (by positivity)]
      linarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    linarith
  have htail_lt : 7 / (400 * Real.sqrt 3) < 1 / 50 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [hint_eq, hlhs_eq, hrhs_eq]
  linarith

end Counterexamples

/-! ### Part 2: Repaired Closed-Convex Ball-Gap Bounds for I-SEG -/

section RepairedBounds

/-- Weighted-average restricted-ball-gap bound for `I-SEG` on a closed convex domain `X` under
mean monotonicity, mean `L`-Lipschitzness, unbiasedness, bounded variance `σ`, nonnegativity and
upper bound `0 ≤ γ k ≤ 1 / (Real.sqrt 3 * L)`, and radius bound
`∀ u ∈ X ∩ Metric.closedBall y D, ‖u - x0‖ ≤ R0`. -/
theorem iseg_gap_convex_closed_weighted_radius
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {ℱ ℱHat : Filtration ℕ mΩ} (hle1 : ∀ k, ℱ k ≤ ℱHat k) (hle2 : ∀ k, ℱHat k ≤ ℱ (k + 1))
    {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    {F : E → E} {F_samp : ι → E → E} {L σ R0 : ℝ} {y : E} {D : ℝ}
    (hmono : GameTheory.IsMonotoneOperatorOn X F)
    (hlip : IsLipschitzOn X L F) (hR0 : 0 ≤ R0) (hF_meas : ∀ i, Measurable (F_samp i))
    {x0 : E} (hx0 : x0 ∈ X) (hxZ_ne : (X ∩ Metric.closedBall y D).Nonempty)
    (hZ_rad : ∀ u ∈ X ∩ Metric.closedBall y D, ‖u - x0‖ ≤ R0)
    {γ : ℕ → ℝ} (hγ_nn : ∀ k, 0 ≤ γ k) (hγ_le : ∀ k, γ k ≤ 1 / (Real.sqrt 3 * L))
    (N : ℕ) (hS_pos : 0 < ∑ k ∈ Finset.range (N + 1), γ k)
    {iSeq iHatSeq : ℕ → Ω → ι} (hi : Adapted ℱHat iSeq)
    (hiHat : ∀ k, Measurable[ℱ (k + 1)] (iHatSeq k))
    (hunb : IsUnbiasedOracle μ ℱ F F_samp
      (segIter X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)) iSeq)
    (hunbHat : IsUnbiasedOracle μ ℱHat F F_samp
      (segExtrap X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)) iHatSeq)
    (hvar : HasBoundedVariance μ ℱ F F_samp
      (segIter X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)) iSeq σ)
    (hvarHat : HasBoundedVariance μ ℱHat F F_samp
      (segExtrap X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0))
      iHatSeq σ) :
    let xHat := segExtrap X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)
    let S := ∑ k ∈ Finset.range (N + 1), γ k
    let S2 := ∑ k ∈ Finset.range (N + 1), (γ k) ^ 2
    ∫ ω, ballGap X F y D (weightedAvg γ (fun k ↦ xHat k ω) N) ∂μ ≤
      R0 ^ 2 / S + 7 * σ ^ 2 * S2 / (2 * S) := by
  intro xHat S S2
  have hLM : ∀ a ∈ X, ∀ b ∈ X, ‖F a - F b‖ ≤ L * ‖a - b‖ + 0 :=
    fun a ha b hb ↦ (hlip.norm_sub_le ha hb).trans_eq (add_zero _).symm
  have hmain := iseg_weighted_restrictedGap_le hle1 hle2 hne hclosed hconv hmono hLM
    hlip.pos le_rfl hR0 hF_meas hx0 hxZ_ne hZ_rad hγ_nn hγ_le N hS_pos hi hiHat
    hunb hunbHat hvar hvarHat
  dsimp only at hmain
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg (γ k)
  have h_amgm : R0 * σ * Real.sqrt S2 ≤ R0 ^ 2 / 2 + σ ^ 2 * S2 / 2 := by
    have hsq : 0 ≤ (R0 - σ * Real.sqrt S2) ^ 2 := sq_nonneg _
    have hrt : (Real.sqrt S2) ^ 2 = S2 := Real.sq_sqrt hS2_nn
    nlinarith
  have h_amgm_div : R0 * σ * Real.sqrt S2 / S ≤ R0 ^ 2 / (2 * S) + σ ^ 2 * S2 / (2 * S) := by
    calc R0 * σ * Real.sqrt S2 / S
        ≤ (R0 ^ 2 / 2 + σ ^ 2 * S2 / 2) / S := div_le_div_of_nonneg_right h_amgm hS_pos.le
      _ = R0 ^ 2 / (2 * S) + σ ^ 2 * S2 / (2 * S) := by ring
  have hM0 : (3 / 2 : ℝ) * (0 ^ 2 + 2 * σ ^ 2) * S2 / S = 3 * σ ^ 2 * S2 / S := by ring
  rw [hM0] at hmain
  calc ∫ ω, ballGap X F y D (weightedAvg γ (fun k ↦ xHat k ω) N) ∂μ
      = ∫ ω, restrictedGap X (Metric.closedBall y D) F (weightedAvg γ (fun k ↦ xHat k ω) N) ∂μ :=
        rfl
    _ ≤ R0 ^ 2 / (2 * S) + 3 * σ ^ 2 * S2 / S + R0 * σ * Real.sqrt S2 / S := hmain
    _ ≤ R0 ^ 2 / (2 * S) + 3 * σ ^ 2 * S2 / S +
          (R0 ^ 2 / (2 * S) + σ ^ 2 * S2 / (2 * S)) := by linarith
    _ = R0 ^ 2 / S + 7 * σ ^ 2 * S2 / (2 * S) := by ring

/-- Centered weighted-average restricted-ball-gap bound for `I-SEG` on a closed convex domain `X`
when `y = x0`, `0 ≤ D`, and `0 ≤ γ k ≤ 1 / (Real.sqrt 3 * L)` with positive weight sum. -/
theorem iseg_gap_convex_closed_weighted
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {ℱ ℱHat : Filtration ℕ mΩ} (hle1 : ∀ k, ℱ k ≤ ℱHat k) (hle2 : ∀ k, ℱHat k ≤ ℱ (k + 1))
    {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    {F : E → E} {F_samp : ι → E → E} {L σ D : ℝ}
    (hmono : GameTheory.IsMonotoneOperatorOn X F)
    (hlip : IsLipschitzOn X L F) (hD : 0 ≤ D) (hF_meas : ∀ i, Measurable (F_samp i))
    {x0 : E} (hx0 : x0 ∈ X)
    {γ : ℕ → ℝ} (hγ_nn : ∀ k, 0 ≤ γ k) (hγ_le : ∀ k, γ k ≤ 1 / (Real.sqrt 3 * L))
    (N : ℕ) (hS_pos : 0 < ∑ k ∈ Finset.range (N + 1), γ k)
    {iSeq iHatSeq : ℕ → Ω → ι} (hi : Adapted ℱHat iSeq)
    (hiHat : ∀ k, Measurable[ℱ (k + 1)] (iHatSeq k))
    (hunb : IsUnbiasedOracle μ ℱ F F_samp
      (segIter X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)) iSeq)
    (hunbHat : IsUnbiasedOracle μ ℱHat F F_samp
      (segExtrap X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)) iHatSeq)
    (hvar : HasBoundedVariance μ ℱ F F_samp
      (segIter X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)) iSeq σ)
    (hvarHat : HasBoundedVariance μ ℱHat F F_samp
      (segExtrap X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0))
      iHatSeq σ) :
    let xHat := segExtrap X hne hclosed.isComplete hconv F_samp γ γ iSeq iHatSeq (fun _ ↦ x0)
    let S := ∑ k ∈ Finset.range (N + 1), γ k
    let S2 := ∑ k ∈ Finset.range (N + 1), (γ k) ^ 2
    ∫ ω, ballGap X F x0 D (weightedAvg γ (fun k ↦ xHat k ω) N) ∂μ ≤
      D ^ 2 / S + 7 * σ ^ 2 * S2 / (2 * S) :=
  iseg_gap_convex_closed_weighted_radius hle1 hle2 hne hclosed hconv hmono hlip hD hF_meas hx0
    ⟨x0, hx0, Metric.mem_closedBall_self hD⟩
    (fun u hu ↦ by simpa only [Metric.mem_closedBall, dist_eq_norm] using hu.2)
    hγ_nn hγ_le N hS_pos hi hiHat hunb hunbHat hvar hvarHat

private lemma iseg_gap_convex_closed_constant_radius
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {ℱ ℱHat : Filtration ℕ mΩ} (hle1 : ∀ k, ℱ k ≤ ℱHat k) (hle2 : ∀ k, ℱHat k ≤ ℱ (k + 1))
    {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    {F : E → E} {F_samp : ι → E → E} {L σ R0 : ℝ} {y : E} {D γ_c : ℝ}
    (hmono : GameTheory.IsMonotoneOperatorOn X F)
    (hlip : IsLipschitzOn X L F) (hR0 : 0 ≤ R0) (hF_meas : ∀ i, Measurable (F_samp i))
    {x0 : E} (hx0 : x0 ∈ X) (hxZ_ne : (X ∩ Metric.closedBall y D).Nonempty)
    (hZ_rad : ∀ u ∈ X ∩ Metric.closedBall y D, ‖u - x0‖ ≤ R0)
    (hγ_pos : 0 < γ_c) (hγ_le : γ_c ≤ 1 / (2 * Real.sqrt 3 * L)) (N : ℕ)
    {iSeq iHatSeq : ℕ → Ω → ι} (hi : Adapted ℱHat iSeq)
    (hiHat : ∀ k, Measurable[ℱ (k + 1)] (iHatSeq k))
    (hunb : IsUnbiasedOracle μ ℱ F F_samp (segIter X hne hclosed.isComplete hconv F_samp
      (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iHatSeq (fun _ ↦ x0)) iSeq)
    (hunbHat : IsUnbiasedOracle μ ℱHat F F_samp (segExtrap X hne hclosed.isComplete hconv
      F_samp (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iHatSeq (fun _ ↦ x0)) iHatSeq)
    (hvar : HasBoundedVariance μ ℱ F F_samp (segIter X hne hclosed.isComplete hconv F_samp
      (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iHatSeq (fun _ ↦ x0)) iSeq σ)
    (hvarHat : HasBoundedVariance μ ℱHat F F_samp (segExtrap X hne hclosed.isComplete hconv
      F_samp (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iHatSeq (fun _ ↦ x0)) iHatSeq σ) :
    let xHat := segExtrap X hne hclosed.isComplete hconv F_samp
      (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iHatSeq (fun _ ↦ x0)
    ∫ ω, ballGap X F y D (ergodicAvg (fun k ↦ xHat k ω) N) ∂μ ≤
      R0 ^ 2 / (γ_c * ((N : ℝ) + 1)) + 7 * γ_c * σ ^ 2 / 2 := by
  intro xHat
  have hS_pos : 0 < ∑ _k ∈ Finset.range (N + 1), γ_c := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; positivity
  have hγ_le' : γ_c ≤ 1 / (Real.sqrt 3 * L) := by
    have hL : 0 < L := hlip.pos
    have hden : Real.sqrt 3 * L ≤ 2 * Real.sqrt 3 * L := by
      have : 0 ≤ Real.sqrt 3 * L := by positivity
      linarith
    exact hγ_le.trans (one_div_le_one_div_of_le (by positivity) hden)
  have hmain := iseg_gap_convex_closed_weighted_radius hle1 hle2 hne hclosed hconv hmono hlip
    hR0 hF_meas hx0 hxZ_ne hZ_rad (fun _ ↦ hγ_pos.le) (fun _ ↦ hγ_le') N hS_pos hi hiHat
    hunb hunbHat hvar hvarHat
  dsimp only at hmain
  have havg_eq : ∀ ω, weightedAvg (fun _ ↦ γ_c) (fun k ↦ xHat k ω) N =
      ergodicAvg (fun k ↦ xHat k ω) N := fun ω ↦ by
    rw [weightedAvg_def, ergodicAvg_def]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      ← Finset.smul_sum, smul_smul]
    congr 1; field_simp [hγ_pos.ne']
  dsimp only [xHat] at havg_eq
  simp_rw [havg_eq] at hmain
  have hS_eq : ∑ _k ∈ Finset.range (N + 1), γ_c = ((N : ℝ) + 1) * γ_c := by
    simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hS2_eq : ∑ _k ∈ Finset.range (N + 1), γ_c ^ 2 = ((N : ℝ) + 1) * γ_c ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [hS_eq, hS2_eq] at hmain
  have hn1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  calc _ ≤ R0 ^ 2 / (((N : ℝ) + 1) * γ_c) +
          7 * σ ^ 2 * (((N : ℝ) + 1) * γ_c ^ 2) / (2 * (((N : ℝ) + 1) * γ_c)) := hmain
    _ = R0 ^ 2 / (γ_c * ((N : ℝ) + 1)) + 7 * γ_c * σ ^ 2 / 2 := by
        field_simp [hn1.ne', hγ_pos.ne']

/-- Repaired centered constant-step restricted-ball-gap bound for `I-SEG` on a closed convex domain
`X`, taking `y = x0`, `0 < D`, and `0 < γ_c ≤ 1 / (2 * Real.sqrt 3 * L)`. -/
theorem iseg_gap_convex_closed_centered
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {ℱ ℱHat : Filtration ℕ mΩ} (hle1 : ∀ k, ℱ k ≤ ℱHat k) (hle2 : ∀ k, ℱHat k ≤ ℱ (k + 1))
    {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    {F : E → E} {F_samp : ι → E → E} {L σ D γ_c : ℝ}
    (hmono : GameTheory.IsMonotoneOperatorOn X F)
    (hlip : IsLipschitzOn X L F) (hD : 0 < D) (hF_meas : ∀ i, Measurable (F_samp i))
    {x0 : E} (hx0 : x0 ∈ X)
    (hγ_pos : 0 < γ_c) (hγ_le : γ_c ≤ 1 / (2 * Real.sqrt 3 * L)) (N : ℕ)
    {iSeq iHatSeq : ℕ → Ω → ι} (hi : Adapted ℱHat iSeq)
    (hiHat : ∀ k, Measurable[ℱ (k + 1)] (iHatSeq k))
    (hunb : IsUnbiasedOracle μ ℱ F F_samp (segIter X hne hclosed.isComplete hconv F_samp
      (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iHatSeq (fun _ ↦ x0)) iSeq)
    (hunbHat : IsUnbiasedOracle μ ℱHat F F_samp (segExtrap X hne hclosed.isComplete hconv
      F_samp (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iHatSeq (fun _ ↦ x0)) iHatSeq)
    (hvar : HasBoundedVariance μ ℱ F F_samp (segIter X hne hclosed.isComplete hconv F_samp
      (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iHatSeq (fun _ ↦ x0)) iSeq σ)
    (hvarHat : HasBoundedVariance μ ℱHat F F_samp (segExtrap X hne hclosed.isComplete hconv
      F_samp (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iHatSeq (fun _ ↦ x0)) iHatSeq σ) :
    let xHat := segExtrap X hne hclosed.isComplete hconv F_samp
      (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iHatSeq (fun _ ↦ x0)
    ∫ ω, ballGap X F x0 D (ergodicAvg (fun k ↦ xHat k ω) N) ∂μ ≤
      D ^ 2 / (γ_c * ((N : ℝ) + 1)) + 7 * γ_c * σ ^ 2 / 2 :=
  iseg_gap_convex_closed_constant_radius hle1 hle2 hne hclosed hconv hmono hlip hD.le hF_meas hx0
    ⟨x0, hx0, Metric.mem_closedBall_self hD.le⟩
    (fun u hu ↦ by simpa only [Metric.mem_closedBall, dist_eq_norm] using hu.2)
    hγ_pos hγ_le N hi hiHat hunb hunbHat hvar hvarHat

/-- General constant-step restricted-ball-gap bound for `I-SEG` on a closed convex domain `X`
when `x0 ∈ X ∩ Metric.closedBall y D`, `0 < D`, and `0 < γ_c ≤ 1 / (2 * Real.sqrt 3 * L)`,
replacing `D ^ 2` by `4 * D ^ 2`. -/
theorem iseg_gap_convex_closed_general
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {ℱ ℱHat : Filtration ℕ mΩ} (hle1 : ∀ k, ℱ k ≤ ℱHat k) (hle2 : ∀ k, ℱHat k ≤ ℱ (k + 1))
    {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    {F : E → E} {F_samp : ι → E → E} {L σ : ℝ} {y : E} {D γ_c : ℝ}
    (hmono : GameTheory.IsMonotoneOperatorOn X F)
    (hlip : IsLipschitzOn X L F) (hD : 0 < D) (hF_meas : ∀ i, Measurable (F_samp i))
    {x0 : E} (hx0 : x0 ∈ X) (hx0_ball : x0 ∈ Metric.closedBall y D)
    (hγ_pos : 0 < γ_c) (hγ_le : γ_c ≤ 1 / (2 * Real.sqrt 3 * L)) (N : ℕ)
    {iSeq iHatSeq : ℕ → Ω → ι} (hi : Adapted ℱHat iSeq)
    (hiHat : ∀ k, Measurable[ℱ (k + 1)] (iHatSeq k))
    (hunb : IsUnbiasedOracle μ ℱ F F_samp (segIter X hne hclosed.isComplete hconv F_samp
      (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iHatSeq (fun _ ↦ x0)) iSeq)
    (hunbHat : IsUnbiasedOracle μ ℱHat F F_samp (segExtrap X hne hclosed.isComplete hconv
      F_samp (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iHatSeq (fun _ ↦ x0)) iHatSeq)
    (hvar : HasBoundedVariance μ ℱ F F_samp (segIter X hne hclosed.isComplete hconv F_samp
      (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iHatSeq (fun _ ↦ x0)) iSeq σ)
    (hvarHat : HasBoundedVariance μ ℱHat F F_samp (segExtrap X hne hclosed.isComplete hconv
      F_samp (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iHatSeq (fun _ ↦ x0)) iHatSeq σ) :
    let xHat := segExtrap X hne hclosed.isComplete hconv F_samp
      (fun _ ↦ γ_c) (fun _ ↦ γ_c) iSeq iHatSeq (fun _ ↦ x0)
    ∫ ω, ballGap X F y D (ergodicAvg (fun k ↦ xHat k ω) N) ∂μ ≤
      4 * D ^ 2 / (γ_c * ((N : ℝ) + 1)) + 7 * γ_c * σ ^ 2 / 2 := by
  have hrad : ∀ u ∈ X ∩ Metric.closedBall y D, ‖u - x0‖ ≤ 2 * D := fun u hu ↦ by
    have hu_le : dist u y ≤ D := Metric.mem_closedBall.mp hu.2
    have hx0_le : dist y x0 ≤ D := dist_comm x0 y ▸ Metric.mem_closedBall.mp hx0_ball
    rw [← dist_eq_norm]
    exact (dist_triangle u y x0).trans (by linarith)
  have hmain := iseg_gap_convex_closed_constant_radius hle1 hle2 hne hclosed hconv hmono hlip
    (by positivity : 0 ≤ 2 * D) hF_meas hx0 ⟨x0, hx0, hx0_ball⟩ hrad hγ_pos hγ_le N hi hiHat
    hunb hunbHat hvar hvarHat
  simpa only [show (2 * D) ^ 2 = 4 * D ^ 2 by ring] using hmain

end RepairedBounds

end Papers.arxiv_2608_06182
