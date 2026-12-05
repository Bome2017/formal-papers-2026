module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harekrushna Sahu, Pratik Jawanpuria, Pranay
   Sharma, "FedSEA: Achieving Benefit of Parallelization in Federated Online Learning",
   arXiv:2604.19336 (v1), https://arxiv.org/abs/2604.19336v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2604_19336.Algorithm

import PaperLib.Optimization.FirstOrder.StrongSmooth
import TauCeti.Analysis.Convex.Strong

/-!
# Formalization Notes Counterexamples

Provides compiling Lean counterexamples on genuine optimization and probability instances
for the four compiled-source discrepancies documented in `README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2604_19336.erratum1_eq10_spatial_drift_counterexample`: deterministic
  2-client `FedSEA` instance (`f_0(x) = x^2/2 + x`, `f_1(x) = x^2/2 - x`, `τ = 2`, `X = [-10, 10]`)
  refuting Equation `(10)` (`main.tex:262`) without the spatial-drift `T^(1/3)` term.
* `Papers.arxiv_2604_19336.erratum2_theorem1_distance_scaling_counterexample`: exact 1-round
  quadratic counterexample at `η = 1 / 8` (satisfying Theorem 1's step-size and iterate-invariance
  bounds) refuting Theorem 1's literal hypothesis `‖x₁ - x^*‖^2 ≤ D` paired with `C * (D^2 / η)`
  for every universal numerical constant `C > 0` (`main.tex:253–259`).
* `Papers.arxiv_2604_19336.erratum3_unshifted_step_violates_drift_hypothesis` and
  `Papers.arxiv_2604_19336.erratum3_lemma5_literal_inequality_counterexample`: counterexamples
  refuting the unshifted step size `η_t = 2 / (μ * t)` against Lemma 5's `4 * L * (τ - 1) * η_t ≤ 1`
  and refuting Lemma 5's literal `12` inequality (with universal horizon iterate membership) when
  that step-size condition fails (`main.tex:523–529, 564`).
* `Papers.arxiv_2604_19336.erratum4_constrained_minimizer_nonzero_grad_counterexample`: genuine
  1-client interior-iterate `FedSEA` counterexample (`X = [0, 1]`, `f(x) = (x + 1)^2 / 2`,
  `x₁ = 1 / 4`, `η = 1 / 8`) showing that Lemma 2's inequality (`main.tex:367, 394`) fails when
  `x_t^*` is taken as the constrained minimizer `0 ∈ X`.

## Source correspondence

Supports the compiled-source discrepancies analysis for `main.tex`
(`arXiv:2604.19336v1`).

## Formalization Notes

Documents all four compiled-source discrepancies formalized in `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2604_19336

section ErrataCounterexamples

/-- Local quadratic-plus-linear loss (`ξ = true ↦ x^2/2 + x`, `ξ = false ↦ x^2/2 - x`) for the
2-client spatial-drift counterexample. -/
def err1Loss (x : ℝ) (ξ : Bool) : ℝ :=
  if ξ then x ^ 2 / 2 + x else x ^ 2 / 2 - x

/-- Local stochastic gradient for `err1Loss`. -/
def err1Grad (x : ℝ) (ξ : Bool) : ℝ :=
  if ξ then x + 1 else x - 1

/-- Deterministic 2-client distribution assigning `true` to client `0` and `false` to
client `1`. -/
def err1Dist (_ : ℕ) (m : Fin 2) : ProbabilityMeasure Bool :=
  ⟨Measure.dirac (m = 0), Measure.dirac.isProbabilityMeasure⟩

private lemma err1_expectedLocalLoss_eq (t : ℕ) (m : Fin 2) :
    expectedLocalLoss err1Loss (err1Dist t m) =
      fun x ↦ x ^ 2 / 2 + (if m = 0 then x else -x) := by
  ext x
  rw [expectedLocalLoss_def]
  simp only [err1Dist, ProbabilityMeasure.coe_mk, integral_dirac, err1Loss]
  by_cases hm : m = 0
  · simp [hm]
  · simp [hm]; ring

private lemma err1_expectedLocalGrad_eq (t : ℕ) (m : Fin 2) :
    expectedLocalGrad err1Grad (err1Dist t m) = fun x ↦ x + (if m = 0 then 1 else -1) := by
  ext x
  rw [expectedLocalGrad_def]
  simp only [err1Dist, ProbabilityMeasure.coe_mk, integral_dirac, err1Grad]
  by_cases hm : m = 0
  · simp [hm]
  · simp [hm]; ring

private lemma err1Loss_smooth (t : ℕ) (m : Fin 2) :
    TauCeti.HasLipschitzGrad 1 (expectedLocalLoss err1Loss (err1Dist t m))
      (expectedLocalGrad err1Grad (err1Dist t m)) := by
  rw [err1_expectedLocalLoss_eq, err1_expectedLocalGrad_eq]
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have h1 := (TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)).hasFDerivAt x
    have h2 : HasFDerivAt (fun z : ℝ ↦ if m = 0 then z else -z)
        (innerSL ℝ (if m = 0 then (1 : ℝ) else (-1 : ℝ))) x := by
      have hd : HasDerivAt (fun z : ℝ ↦ if m = 0 then z else -z)
          (if m = 0 then (1 : ℝ) else (-1 : ℝ)) x := by
        split_ifs
        · exact hasDerivAt_id x
        · exact (hasDerivAt_id x).neg
      exact hd.hasFDerivAt.congr_fderiv (by ext; split_ifs <;> simp)
    have hadd := h1.add h2
    have hfn : ((fun x : ℝ ↦ ‖x‖ ^ 2 / 2) + (fun z : ℝ ↦ if m = 0 then z else -z)) =
        fun x : ℝ ↦ x ^ 2 / 2 + (if m = 0 then x else -x) := by
      funext z
      simp
    rw [hfn] at hadd
    refine hadd.congr_fderiv ?_
    ext
    simp
  · have hdiff :
        (x + if m = 0 then (1 : ℝ) else -1) - (y + if m = 0 then 1 else -1) = x - y := by
      split_ifs <;> ring
    rw [hdiff, one_mul]

private lemma err1Loss_convex (t : ℕ) (m : Fin 2) :
    ConvexOn ℝ (Set.Icc (-10 : ℝ) 10) (expectedLocalLoss err1Loss (err1Dist t m)) := by
  have hsc : StrongConvexOn Set.univ (1 : ℝ) (fun x : ℝ ↦ 1 / 2 * ‖x‖ ^ 2) :=
    TauCeti.strongConvexOn_half_mul_norm_sq 1
  have hcv : ConvexOn ℝ (Set.Icc (-10 : ℝ) 10) (fun x : ℝ ↦ x ^ 2 / 2) := by
    refine ⟨convex_Icc _ _, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hq := (hsc.mono zero_le_one).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [smul_eq_mul, zero_div, zero_mul, Real.norm_eq_abs, sq_abs] at hq ⊢
    linarith
  have hlin : ConvexOn ℝ (Set.Icc (-10 : ℝ) 10) (fun x : ℝ ↦ if m = 0 then x else -x) := by
    split_ifs
    · exact convexOn_id (convex_Icc (-10 : ℝ) 10)
    · exact (concaveOn_id (convex_Icc (-10 : ℝ) 10)).neg
  rw [err1_expectedLocalLoss_eq]
  exact hcv.add hlin

private lemma err1_fGlobal_eq (t : ℕ) :
    expectedGlobalLoss (fun m ↦ expectedLocalLoss err1Loss (err1Dist t m)) =
      fun x ↦ x ^ 2 / 2 := by
  ext x
  rw [expectedGlobalLoss_def, Fin.sum_univ_two]
  simp only [err1_expectedLocalLoss_eq]
  norm_num [Fin.ext_iff]
  ring

private lemma err1_gradGlobal_eq (t : ℕ) :
    expectedGlobalGrad (fun m ↦ expectedLocalGrad err1Grad (err1Dist t m)) = id := by
  ext x
  rw [expectedGlobalGrad_def, Fin.sum_univ_two]
  simp only [err1_expectedLocalGrad_eq]
  norm_num [Fin.ext_iff]
  ring

private lemma err1_spatialHet_eq (t : ℕ) :
    spatialHeterogeneitySq (fun s m ↦ expectedLocalGrad err1Grad (err1Dist s m))
      (fun s ↦ expectedGlobalGrad (fun m ↦ expectedLocalGrad err1Grad (err1Dist s m)))
      (Set.Icc (-10 : ℝ) 10) t = 1 := by
  rw [spatialHeterogeneitySq_def]
  have hpt : ∀ x : ℝ, (2 : ℝ)⁻¹ * ∑ m : Fin 2,
      ‖expectedLocalGrad err1Grad (err1Dist t m) x -
        expectedGlobalGrad (fun j ↦ expectedLocalGrad err1Grad (err1Dist t j)) x‖ ^ 2 = 1 := by
    intro x
    rw [err1_gradGlobal_eq, Fin.sum_univ_two, err1_expectedLocalGrad_eq,
      err1_expectedLocalGrad_eq]
    norm_num [Fin.ext_iff]
  have himg : ((fun z : ℝ ↦ ((2 : ℕ) : ℝ)⁻¹ * ∑ m : Fin 2,
      ‖expectedLocalGrad err1Grad (err1Dist t m) z -
        expectedGlobalGrad (fun j ↦ expectedLocalGrad err1Grad (err1Dist t j)) z‖ ^ 2) ''
      Set.Icc (-10 : ℝ) 10) = {(1 : ℝ)} := by
    ext y
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, _, rfl⟩
      exact hpt x
    · rintro rfl
      exact ⟨0, ⟨by norm_num, by norm_num⟩, hpt 0⟩
  rw [himg, csSup_singleton]

private lemma dirac_bool_coord_ae {M : ℕ} (D : ℕ → Fin M → ProbabilityMeasure Bool)
    (hD : ∀ t m, D t m = ⟨Measure.dirac (m.val = 0), Measure.dirac.isProbabilityMeasure⟩) :
    ∀ᵐ ω ∂(seaProductMeasure M D), ∀ t : ℕ, ∀ m : Fin M, ω (t, m) = decide (m.val = 0) := by
  have hcoord : ∀ t : ℕ, ∀ m : Fin M,
      ∀ᵐ ω ∂(seaProductMeasure M D), ω (t, m) = decide (m.val = 0) := by
    intro t m
    have hmap := seaSample_map_eq M D t m
    have hmeas : Measurable (fun ω : ℕ × Fin M → Bool ↦ ω (t, m)) := measurable_pi_apply (t, m)
    have hdir : ∀ᵐ x ∂((D t m : ProbabilityMeasure Bool) : Measure Bool),
        x = decide (m.val = 0) := by
      rw [hD t m]
      simp
    rw [← hmap] at hdir
    exact (ae_map_iff hmeas.aemeasurable
      (MeasurableSet.of_discrete : MeasurableSet {x : Bool | x = decide (m.val = 0)})).mp hdir
  rw [ae_all_iff]
  intro t
  rw [ae_all_iff]
  exact hcoord t

private lemma err1_xClient_ae_two_step (η : ℝ) :
    let P := seaProductMeasure 2 err1Dist
    let xClient := fedSeaClientIter err1Grad (fun _ ↦ η) 2 (1 : ℝ) (fun t m ω ↦ ω (t, m))
    ∀ᵐ ω ∂P,
      (xClient 0 0 ω = 1 ∧ xClient 0 1 ω = 1) ∧
      ∀ k : ℕ,
        (xClient (2 * k + 1) 0 ω = (1 - η) ^ (2 * k + 1) ∧
          xClient (2 * k + 1) 1 ω = (1 - η) ^ (2 * k + 1)) ∧
        (xClient (2 * k + 2) 0 ω = (1 - η) ^ (2 * k + 2) - η ∧
          xClient (2 * k + 2) 1 ω = (1 - η) ^ (2 * k + 2) + η) := by
  intro P xClient
  have hall := dirac_bool_coord_ae err1Dist fun _ m ↦ by
    cases m using Fin.cases with
    | zero => rfl
    | succ j => fin_cases j; rfl
  filter_upwards [hall] with ω hω
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  intro k
  induction k with
  | zero =>
    have hw00 : ω (0, 0) = true := by simpa using hω 0 0
    have hw01 : ω (0, 1) = false := by simpa using hω 0 1
    have h10 : xClient 1 0 ω = (1 - η) ^ 1 := by
      dsimp only [xClient]
      rw [fedSeaClientIter_succ]
      simp [Fin.sum_univ_two, err1Grad, hw00, hw01]
      ring
    have h11 : xClient 1 1 ω = (1 - η) ^ 1 := by
      dsimp only [xClient]
      rw [fedSeaClientIter_succ]
      simp [Fin.sum_univ_two, err1Grad, hw00, hw01]
      ring
    have hw10 : ω (1, 0) = true := by simpa using hω 1 0
    have hw11 : ω (1, 1) = false := by simpa using hω 1 1
    have h20 : xClient 2 0 ω = (1 - η) ^ 2 - η := by
      change xClient (1 + 1) 0 ω = (1 - η) ^ 2 - η
      dsimp only [xClient]
      rw [fedSeaClientIter_succ]
      simp only [Nat.one_mod, Nat.one_ne_zero, ↓reduceIte, err1Grad, hw10]
      change xClient 1 0 ω - η * (xClient 1 0 ω + 1) = (1 - η) ^ 2 - η
      rw [h10]
      ring
    have h21 : xClient 2 1 ω = (1 - η) ^ 2 + η := by
      change xClient (1 + 1) 1 ω = (1 - η) ^ 2 + η
      dsimp only [xClient]
      rw [fedSeaClientIter_succ]
      simp only [Nat.one_mod, Nat.one_ne_zero, ↓reduceIte, err1Grad, hw11]
      change xClient 1 1 ω - η * (xClient 1 1 ω - 1) = (1 - η) ^ 2 + η
      rw [h11]
      ring
    simpa only [Nat.mul_zero, zero_add] using ⟨⟨h10, h11⟩, ⟨h20, h21⟩⟩
  | succ k ih =>
    rcases ih with ⟨_, h20, h21⟩
    have hmod_ev : (2 * k + 2) % 2 = 0 := by omega
    have hw20 : ω (2 * k + 2, 0) = true := by simpa using hω (2 * k + 2) 0
    have hw21 : ω (2 * k + 2, 1) = false := by simpa using hω (2 * k + 2) 1
    have hw30 : ω (2 * (k + 1) + 1, 0) = true := by simpa using hω (2 * (k + 1) + 1) 0
    have hw31 : ω (2 * (k + 1) + 1, 1) = false := by simpa using hω (2 * (k + 1) + 1) 1
    have h30 : xClient (2 * (k + 1) + 1) 0 ω = (1 - η) ^ (2 * (k + 1) + 1) := by
      change xClient ((2 * k + 2) + 1) 0 ω = (1 - η) ^ (2 * k + 3)
      dsimp only [xClient]
      rw [fedSeaClientIter_succ]
      simp only [hmod_ev, ↓reduceIte, Fin.sum_univ_two, err1Grad, hw20, hw21]
      change (2 : ℝ)⁻¹ • ((xClient (2 * k + 2) 0 ω - η * (xClient (2 * k + 2) 0 ω + 1)) +
        (xClient (2 * k + 2) 1 ω - η * (xClient (2 * k + 2) 1 ω - 1))) = (1 - η) ^ (2 * k + 3)
      rw [h20, h21]
      simp only [smul_eq_mul]
      ring
    have h31 : xClient (2 * (k + 1) + 1) 1 ω = (1 - η) ^ (2 * (k + 1) + 1) := by
      change xClient ((2 * k + 2) + 1) 1 ω = (1 - η) ^ (2 * k + 3)
      dsimp only [xClient]
      rw [fedSeaClientIter_succ]
      simp only [hmod_ev, ↓reduceIte, Fin.sum_univ_two, err1Grad, hw20, hw21]
      change (2 : ℝ)⁻¹ • ((xClient (2 * k + 2) 0 ω - η * (xClient (2 * k + 2) 0 ω + 1)) +
        (xClient (2 * k + 2) 1 ω - η * (xClient (2 * k + 2) 1 ω - 1))) = (1 - η) ^ (2 * k + 3)
      rw [h20, h21]
      simp only [smul_eq_mul]
      ring
    have h40 : xClient (2 * (k + 1) + 2) 0 ω = (1 - η) ^ (2 * (k + 1) + 2) - η := by
      change fedSeaClientIter err1Grad (fun _ ↦ η) 2 (1 : ℝ) (fun t m ω ↦ ω (t, m))
        ((2 * (k + 1) + 1) + 1) 0 ω = (1 - η) ^ (2 * (k + 1) + 2) - η
      rw [fedSeaClientIter_succ]
      simp only [show (2 * (k + 1) + 1) % 2 = 1 by omega, Nat.one_ne_zero, ↓reduceIte,
        err1Grad, hw30]
      change xClient (2 * (k + 1) + 1) 0 ω - η * (xClient (2 * (k + 1) + 1) 0 ω + 1) =
        (1 - η) ^ (2 * (k + 1) + 2) - η
      rw [h30, show 2 * (k + 1) + 2 = (2 * (k + 1) + 1) + 1 by omega]
      ring
    have h41 : xClient (2 * (k + 1) + 2) 1 ω = (1 - η) ^ (2 * (k + 1) + 2) + η := by
      change fedSeaClientIter err1Grad (fun _ ↦ η) 2 (1 : ℝ) (fun t m ω ↦ ω (t, m))
        ((2 * (k + 1) + 1) + 1) 1 ω = (1 - η) ^ (2 * (k + 1) + 2) + η
      rw [fedSeaClientIter_succ]
      simp only [show (2 * (k + 1) + 1) % 2 = 1 by omega, Nat.one_ne_zero, ↓reduceIte,
        err1Grad, hw31]
      change xClient (2 * (k + 1) + 1) 1 ω - η * (xClient (2 * (k + 1) + 1) 1 ω - 1) =
        (1 - η) ^ (2 * (k + 1) + 2) + η
      rw [h31, show 2 * (k + 1) + 2 = (2 * (k + 1) + 1) + 1 by omega]
      ring
    exact ⟨⟨h30, h31⟩, ⟨h40, h41⟩⟩

private lemma err1_xClient_mem_Icc_everywhere {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) :
    ∀ t m (ω : ℕ × Fin 2 → Bool),
      fedSeaClientIter err1Grad (fun _ ↦ η) 2 (1 : ℝ) (fun s j ω' ↦ ω' (s, j)) t m ω ∈
        Set.Icc (-10 : ℝ) 10 := by
  let xC := fedSeaClientIter err1Grad (fun _ ↦ η) 2 (1 : ℝ) (fun s j (ω' : ℕ × Fin 2 → Bool) ↦
    ω' (s, j))
  have hbound : ∀ t m ω, xC t m ω ∈ Set.Icc (-2 : ℝ) 2 := by
    intro t
    induction t with
    | zero =>
      intro m ω
      simp only [xC, fedSeaClientIter_zero, Set.mem_Icc]
      norm_num
    | succ t ih =>
      have hstep : ∀ j ω,
          xC t j ω - η * err1Grad (xC t j ω) (ω (t, j)) ∈ Set.Icc (-2 : ℝ) 2 := by
        intro j ω
        have hxj := ih j ω
        rw [Set.mem_Icc] at hxj ⊢
        dsimp only [err1Grad]
        split_ifs
        · constructor <;> nlinarith
        · constructor <;> nlinarith
      intro m ω
      by_cases hmod : t % 2 = 0
      · dsimp only [xC]
        rw [fedSeaClientIter_succ]
        simp only [hmod, ↓reduceIte, Fin.sum_univ_two, smul_eq_mul]
        have h0 := hstep 0 ω
        have h1 := hstep 1 ω
        rw [Set.mem_Icc] at h0 h1 ⊢
        constructor <;> linarith
      · dsimp only [xC]
        rw [fedSeaClientIter_succ]
        simp only [hmod, ↓reduceIte, smul_eq_mul]
        exact hstep m ω
  intro t m ω
  have hsub : Set.Icc (-2 : ℝ) 2 ⊆ Set.Icc (-10 : ℝ) 10 :=
    Set.Icc_subset_Icc (by norm_num) (by norm_num)
  exact hsub (hbound t m ω)

private lemma err1_fGlobal_sub_zero_nonneg (η : ℝ) (t : ℕ) (m : Fin 2) :
    let P := seaProductMeasure 2 err1Dist
    let xClient := fedSeaClientIter err1Grad (fun _ ↦ η) 2 (1 : ℝ) (fun s j ω ↦ ω (s, j))
    let fGlobal := fun s ↦ expectedGlobalLoss (fun j ↦ expectedLocalLoss err1Loss (err1Dist s j))
    0 ≤ ∫ ω, fGlobal t (xClient t m ω) ∂P - fGlobal t 0 := by
  intro P xClient fGlobal
  have hx_eq : ∫ ω, fGlobal t (xClient t m ω) ∂P - fGlobal t 0 =
      ∫ ω, (xClient t m ω) ^ 2 / 2 ∂P := by
    dsimp only [fGlobal]
    rw [err1_fGlobal_eq t]
    simp
  rw [hx_eq]
  exact integral_nonneg fun _ ↦ by positivity

private lemma err1_expectedRegret_ge_of_nonpos {η : ℝ} (hη0 : η ≤ 0) {T : ℕ} :
    let P := seaProductMeasure 2 err1Dist
    let xClient := fedSeaClientIter err1Grad (fun _ ↦ η) 2 (1 : ℝ) (fun t m ω ↦ ω (t, m))
    let fGlobal := fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss err1Loss (err1Dist t m))
    (T : ℝ) / 4 ≤ expectedRegret P fGlobal xClient 0 T := by
  intro P xClient fGlobal
  have hae := err1_xClient_ae_two_step η
  have h1_le : (1 : ℝ) ≤ 1 - η := by linarith
  have hsub_ge : ∀ t ∈ Finset.range T, ∃ m : Fin 2,
      (1 : ℝ) / 2 ≤ ∫ ω, fGlobal t (xClient t m ω) ∂P - fGlobal t 0 := by
    intro t _
    rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨0, ?_⟩
      cases k with
      | zero =>
        dsimp only [fGlobal]
        rw [err1_fGlobal_eq 0]
        simp [xClient, measureReal_def]
      | succ k =>
        have hf := err1_fGlobal_eq (2 * k + 2)
        have h0_ae : (fun ω ↦ fGlobal (2 * k + 2) (xClient (2 * k + 2) 0 ω)) =ᵐ[P]
            fun _ ↦ ((1 - η) ^ (2 * k + 2) - η) ^ 2 / 2 := by
          filter_upwards [hae] with ω hω
          dsimp only [fGlobal]
          rw [hf]
          have h20 : xClient (2 * k + 2) 0 ω = (1 - η) ^ (2 * k + 2) - η := (hω.2 k).2.1
          rw [h20]
        dsimp only [fGlobal]
        rw [show k + 1 + (k + 1) = 2 * k + 2 by omega, integral_congr_ae h0_ae, hf]
        simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
        norm_num
        have hpow : (1 : ℝ) ≤ (1 - η) ^ (2 * k + 2) := one_le_pow₀ h1_le
        have hge1 : 1 ≤ (1 - η) ^ (2 * k + 2) - η := by linarith
        nlinarith
    · refine ⟨0, ?_⟩
      have hf := err1_fGlobal_eq (2 * k + 1)
      have h0_ae : (fun ω ↦ fGlobal (2 * k + 1) (xClient (2 * k + 1) 0 ω)) =ᵐ[P]
          fun _ ↦ ((1 - η) ^ (2 * k + 1)) ^ 2 / 2 := by
        filter_upwards [hae] with ω hω
        dsimp only [fGlobal]
        rw [hf]
        have h10 : xClient (2 * k + 1) 0 ω = (1 - η) ^ (2 * k + 1) := (hω.2 k).1.1
        rw [h10]
      dsimp only [fGlobal]
      rw [integral_congr_ae h0_ae, hf]
      simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      norm_num
      have hpow : (1 : ℝ) ≤ (1 - η) ^ (2 * k + 1) := one_le_pow₀ h1_le
      nlinarith
  have hsum_t : (T : ℝ) / 2 ≤
      ∑ t ∈ Finset.range T, ∑ m : Fin 2, (∫ ω, fGlobal t (xClient t m ω) ∂P - fGlobal t 0) := by
    calc (T : ℝ) / 2 = ∑ _t ∈ Finset.range T, (1 / 2 : ℝ) := by
          simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ ∑ t ∈ Finset.range T, ∑ m : Fin 2,
            (∫ ω, fGlobal t (xClient t m ω) ∂P - fGlobal t 0) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          obtain ⟨m₀, hm₀⟩ := hsub_ge t ht
          have hle := Finset.single_le_sum
            (f := fun m : Fin 2 ↦ ∫ ω, fGlobal t (xClient t m ω) ∂P - fGlobal t 0)
            (fun m _ ↦ err1_fGlobal_sub_zero_nonneg η t m) (Finset.mem_univ m₀)
          exact hm₀.trans hle
  rw [expectedRegret_def]
  have hm := mul_le_mul_of_nonneg_left hsum_t (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
  linarith

private lemma err1_expectedRegret_ge_drift (η : ℝ) (K : ℕ) :
    let P := seaProductMeasure 2 err1Dist
    let xClient := fedSeaClientIter err1Grad (fun _ ↦ η) 2 (1 : ℝ) (fun t m ω ↦ ω (t, m))
    let fGlobal := fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss err1Loss (err1Dist t m))
    (K : ℝ) * η ^ 2 / 2 ≤ expectedRegret P fGlobal xClient 0 (2 * K + 1) := by
  intro P xClient fGlobal
  have hae := err1_xClient_ae_two_step η
  have heven_term : ∀ k ∈ Finset.range K,
      η ^ 2 ≤ (∫ ω, fGlobal (2 * k + 2) (xClient (2 * k + 2) 0 ω) ∂P - fGlobal (2 * k + 2) 0) +
        (∫ ω, fGlobal (2 * k + 2) (xClient (2 * k + 2) 1 ω) ∂P - fGlobal (2 * k + 2) 0) := by
    intro k _
    have hf := err1_fGlobal_eq (2 * k + 2)
    have h0_ae : (fun ω ↦ fGlobal (2 * k + 2) (xClient (2 * k + 2) 0 ω)) =ᵐ[P]
        fun _ ↦ ((1 - η) ^ (2 * k + 2) - η) ^ 2 / 2 := by
      filter_upwards [hae] with ω hω
      dsimp only [fGlobal]
      rw [hf]
      have h20 : xClient (2 * k + 2) 0 ω = (1 - η) ^ (2 * k + 2) - η := (hω.2 k).2.1
      rw [h20]
    have h1_ae : (fun ω ↦ fGlobal (2 * k + 2) (xClient (2 * k + 2) 1 ω)) =ᵐ[P]
        fun _ ↦ ((1 - η) ^ (2 * k + 2) + η) ^ 2 / 2 := by
      filter_upwards [hae] with ω hω
      dsimp only [fGlobal]
      rw [hf]
      have h21 : xClient (2 * k + 2) 1 ω = (1 - η) ^ (2 * k + 2) + η := (hω.2 k).2.2
      rw [h21]
    dsimp only [fGlobal]
    rw [integral_congr_ae h0_ae, integral_congr_ae h1_ae, hf]
    simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    norm_num
    have hge : η ^ 2 ≤ ((1 - η) ^ (2 * k + 2) - η) ^ 2 / 2 +
        ((1 - η) ^ (2 * k + 2) + η) ^ 2 / 2 := by
      have hid : ((1 - η) ^ (2 * k + 2) - η) ^ 2 / 2 + ((1 - η) ^ (2 * k + 2) + η) ^ 2 / 2 =
          ((1 - η) ^ (2 * k + 2)) ^ 2 + η ^ 2 := by ring
      rw [hid]
      linarith [sq_nonneg ((1 - η) ^ (2 * k + 2))]
    exact hge
  have hsub : Finset.image (fun k ↦ 2 * k + 2) (Finset.range K) ⊆ Finset.range (2 * K + 1) := by
    intro t ht
    rw [Finset.mem_image] at ht
    rcases ht with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk ⊢
    omega
  have hge_sub := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun t ↦ ∑ m : Fin 2, (∫ ω, fGlobal t (xClient t m ω) ∂P - fGlobal t 0))
    fun t _ _ ↦ Finset.sum_nonneg fun m _ ↦ err1_fGlobal_sub_zero_nonneg η t m
  rw [Finset.sum_image (fun a _ b _ hab ↦ by omega)] at hge_sub
  have hsum_k : (K : ℝ) * η ^ 2 ≤
      ∑ k ∈ Finset.range K, ∑ m : Fin 2,
        (∫ ω, fGlobal (2 * k + 2) (xClient (2 * k + 2) m ω) ∂P - fGlobal (2 * k + 2) 0) := by
    calc (K : ℝ) * η ^ 2 = ∑ _k ∈ Finset.range K, η ^ 2 := by
          simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range K, ∑ m : Fin 2,
            (∫ ω, fGlobal (2 * k + 2) (xClient (2 * k + 2) m ω) ∂P - fGlobal (2 * k + 2) 0) :=
          Finset.sum_le_sum fun k hk ↦ by
            rw [Fin.sum_univ_two]
            exact heven_term k hk
  rw [expectedRegret_def]
  have hm := mul_le_mul_of_nonneg_left (hsum_k.trans hge_sub) (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
  linarith

private lemma err1_expectedRegret_one_eq_half (η : ℝ) :
    let P := seaProductMeasure 2 err1Dist
    let xClient := fedSeaClientIter err1Grad (fun _ ↦ η) 2 (1 : ℝ) (fun t m ω ↦ ω (t, m))
    let fGlobal := fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss err1Loss (err1Dist t m))
    expectedRegret P fGlobal xClient 0 1 = 1 / 2 := by
  intro P xClient fGlobal
  rw [expectedRegret_def, Finset.range_one, Finset.sum_singleton, Fin.sum_univ_two]
  dsimp only [fGlobal]
  rw [err1_fGlobal_eq 0]
  simp only [xClient, fedSeaClientIter_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, sub_zero, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
    one_smul]
  norm_num

private lemma err1_expectedRegret_monotone {η : ℝ} {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) :
    let P := seaProductMeasure 2 err1Dist
    let xClient := fedSeaClientIter err1Grad (fun _ ↦ η) 2 (1 : ℝ) (fun t m ω ↦ ω (t, m))
    let fGlobal := fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss err1Loss (err1Dist t m))
    expectedRegret P fGlobal xClient 0 T₁ ≤ expectedRegret P fGlobal xClient 0 T₂ := by
  intro P xClient fGlobal
  rw [expectedRegret_def, expectedRegret_def]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hT) fun t _ _ ↦
      Finset.sum_nonneg fun m _ ↦ err1_fGlobal_sub_zero_nonneg η t m)
    (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)

private lemma err1_expectedRegret_ge_initial {η : ℝ} (hη0 : 0 < η) (K : ℕ) :
    let P := seaProductMeasure 2 err1Dist
    let xClient := fedSeaClientIter err1Grad (fun _ ↦ η) 2 (1 : ℝ) (fun t m ω ↦ ω (t, m))
    let fGlobal := fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss err1Loss (err1Dist t m))
    (if (K : ℝ) < 1 / (8 * η) then (K : ℝ) / 4 else 1 / (64 * η)) ≤
      expectedRegret P fGlobal xClient 0 (2 * K + 1) := by
  intro P xClient fGlobal
  have hae := err1_xClient_ae_two_step η
  have hodd_ge : ∀ k ∈ Finset.range K,
      (1 - η) ^ (4 * k + 2) / 2 ≤ (2 : ℝ)⁻¹ *
        ∑ m : Fin 2, (∫ ω, fGlobal (2 * k + 1) (xClient (2 * k + 1) m ω) ∂P -
          fGlobal (2 * k + 1) 0) := by
    intro k _
    have hf := err1_fGlobal_eq (2 * k + 1)
    have h0_ae : (fun ω ↦ fGlobal (2 * k + 1) (xClient (2 * k + 1) 0 ω)) =ᵐ[P]
        fun _ ↦ ((1 - η) ^ (2 * k + 1)) ^ 2 / 2 := by
      filter_upwards [hae] with ω hω
      dsimp only [fGlobal]
      rw [hf]
      have h10 : xClient (2 * k + 1) 0 ω = (1 - η) ^ (2 * k + 1) := (hω.2 k).1.1
      rw [h10]
    have h1_ae : (fun ω ↦ fGlobal (2 * k + 1) (xClient (2 * k + 1) 1 ω)) =ᵐ[P]
        fun _ ↦ ((1 - η) ^ (2 * k + 1)) ^ 2 / 2 := by
      filter_upwards [hae] with ω hω
      dsimp only [fGlobal]
      rw [hf]
      have h11 : xClient (2 * k + 1) 1 ω = (1 - η) ^ (2 * k + 1) := (hω.2 k).1.2
      rw [h11]
    dsimp only [fGlobal]
    rw [Fin.sum_univ_two, integral_congr_ae h0_ae, integral_congr_ae h1_ae, hf]
    simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    norm_num
    have heq : (1 / 2 : ℝ) * (((1 - η) ^ (2 * k + 1)) ^ 2 / 2 + ((1 - η) ^ (2 * k + 1)) ^ 2 / 2) =
        (1 - η) ^ (4 * k + 2) / 2 := by
      rw [← pow_mul]
      ring
    linarith
  have hsum_odd_n : ∀ N ≤ K,
      (∑ k ∈ Finset.range N, (1 - η) ^ (4 * k + 2) / 2) ≤
        expectedRegret P fGlobal xClient 0 (2 * K + 1) := by
    intro N hNK
    have hsub : Finset.image (fun k ↦ 2 * k + 1) (Finset.range N) ⊆ Finset.range (2 * K + 1) := by
      intro t ht
      rw [Finset.mem_image] at ht
      rcases ht with ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk ⊢
      omega
    have hge_sub := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun t ↦ ∑ m : Fin 2, (∫ ω, fGlobal t (xClient t m ω) ∂P - fGlobal t 0))
      fun t _ _ ↦ Finset.sum_nonneg fun m _ ↦ err1_fGlobal_sub_zero_nonneg η t m
    rw [Finset.sum_image (fun a _ b _ hab ↦ by omega)] at hge_sub
    have hm := mul_le_mul_of_nonneg_left hge_sub (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
    rw [Finset.mul_sum] at hm
    have hs := (Finset.sum_le_sum fun k hk ↦ hodd_ge k
      (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) hNK))).trans hm
    rwa [expectedRegret_def]
  have hbern_bound : ∀ k : ℕ, (4 * k + 2 : ℝ) * η ≤ 1 / 2 → 1 / 4 ≤ (1 - η) ^ (4 * k + 2) / 2 := by
    intro k hkη
    have hneg2 : -2 ≤ -η := by
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h2η : 2 * η ≤ (4 * (k : ℝ) + 2) * η := by nlinarith
      linarith
    have hsub := one_add_mul_le_pow hneg2 (4 * k + 2)
    have h1 : 1 - (4 * k + 2 : ℝ) * η ≤ (1 - η) ^ (4 * k + 2) := by
      simpa [sub_eq_add_neg, mul_neg] using hsub
    linarith
  split_ifs with hlt
  · by_cases hη_big : 1 / 8 < η
    · have hK01 : K = 0 := by
        by_contra hK1
        have hK_ge : (1 : ℝ) ≤ K := by exact_mod_cast Nat.pos_of_ne_zero hK1
        have h8 : (1 : ℝ) < 8 * η := by linarith
        have hlt1 : 1 / (8 * η) < 1 := (div_lt_one (by positivity)).mpr h8
        linarith
      subst hK01
      simp only [Nat.cast_zero, zero_div]
      rw [expectedRegret_def]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun t _ ↦
        Finset.sum_nonneg fun m _ ↦ err1_fGlobal_sub_zero_nonneg η t m)
    · have hK8 : (K : ℝ) * η ≤ 1 / 8 := by
        have hm := mul_le_mul_of_nonneg_right hlt.le (by positivity : 0 ≤ 8 * η)
        have hid : 1 / (8 * η) * (8 * η) = 1 := by field_simp [hη0.ne']
        linarith
      have hall_half : ∀ k ∈ Finset.range K, (4 * k + 2 : ℝ) * η ≤ 1 / 2 := by
        intro k hk
        have hk1 : (k : ℝ) + 1 ≤ K := by exact_mod_cast Finset.mem_range.mp hk
        have h4k : (4 * k + 2 : ℝ) * η ≤ 4 * (k + 1 : ℝ) * η := by nlinarith
        have h4K : 4 * (k + 1 : ℝ) * η ≤ 4 * ((K : ℝ) * η) := by nlinarith
        linarith
      have h1 : (K : ℝ) / 4 ≤ ∑ k ∈ Finset.range K, (1 - η) ^ (4 * k + 2) / 2 := by
        calc (K : ℝ) / 4 = ∑ _k ∈ Finset.range K, (1 / 4 : ℝ) := by
              simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
          _ ≤ ∑ k ∈ Finset.range K, (1 - η) ^ (4 * k + 2) / 2 :=
              Finset.sum_le_sum fun k hk ↦ hbern_bound k (hall_half k hk)
      exact h1.trans (hsum_odd_n K le_rfl)
  · have hge : 1 / (8 * η) ≤ (K : ℝ) := le_of_not_gt hlt
    rcases le_or_gt η (1 / 16) with hη_small | hη_big
    · let N : ℕ := Nat.floor (1 / (8 * η))
      have hN_le : (N : ℝ) ≤ 1 / (8 * η) := Nat.floor_le (by positivity)
      have hN_le_K : N ≤ K := Nat.floor_le_of_le hge
      have hN_gt : 1 / (8 * η) - 1 < (N : ℝ) := Nat.sub_one_lt_floor _
      have h12_div : 1 / (16 * η) ≤ 1 / (8 * η) - 1 := by
        have h8 : 1 ≤ 1 / (16 * η) := by
          rw [one_le_div (by positivity)]
          linarith
        have hid : 1 / (8 * η) - 1 / (16 * η) = 1 / (16 * η) := by
          field_simp [hη0.ne']
          ring
        linarith
      have hN_ge : 1 / (16 * η) ≤ (N : ℝ) := h12_div.trans hN_gt.le
      have hall_half : ∀ k ∈ Finset.range N, (4 * k + 2 : ℝ) * η ≤ 1 / 2 := by
        intro k hk
        have hk1 : (k : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.mp hk
        have h4N : 4 * (N : ℝ) * η ≤ 1 / 2 := by
          have hm := mul_le_mul_of_nonneg_right hN_le (by positivity : 0 ≤ 4 * η)
          have hid : 1 / (8 * η) * (4 * η) = 1 / 2 := by
            field_simp [hη0.ne']
            ring
          linarith
        have h4k : (4 * k + 2 : ℝ) * η ≤ 4 * (k + 1 : ℝ) * η := by nlinarith
        have hstep : 4 * (k + 1 : ℝ) * η ≤ 4 * (N : ℝ) * η := by nlinarith
        linarith
      have h1 : (N : ℝ) / 4 ≤ ∑ k ∈ Finset.range N, (1 - η) ^ (4 * k + 2) / 2 := by
        calc (N : ℝ) / 4 = ∑ _k ∈ Finset.range N, (1 / 4 : ℝ) := by
              simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
          _ ≤ ∑ k ∈ Finset.range N, (1 - η) ^ (4 * k + 2) / 2 :=
              Finset.sum_le_sum fun k hk ↦ hbern_bound k (hall_half k hk)
      have h2 : 1 / (64 * η) ≤ (N : ℝ) / 4 := by
        calc 1 / (64 * η) = (1 / (16 * η)) / 4 := by ring
          _ ≤ (N : ℝ) / 4 := div_le_div_of_nonneg_right hN_ge (by norm_num)
      exact (h2.trans h1).trans (hsum_odd_n N hN_le_K)
    · have hle_half : 1 / (64 * η) ≤ 1 / 2 := by
        have hle32 : (2 : ℝ) ≤ 64 * η := by linarith
        exact one_div_le_one_div_of_le zero_lt_two hle32
      have hreg1 : 1 / 2 ≤ expectedRegret P fGlobal xClient 0 (2 * K + 1) := by
        rw [← err1_expectedRegret_one_eq_half η]
        exact err1_expectedRegret_monotone (by omega)
      exact hle_half.trans hreg1

/-- Deterministic 2-client `FedSEA` instance (`f_0(x) = x^2/2 + x`, `f_1(x) = x^2/2 - x`,
`τ = 2`, `σ = 0`, `X = [-10, 10]`, `x₁ = 1`, `x^* = 0`) satisfying convexity, `1`-smoothness,
zero variance, and zero temporal heterogeneity, yet for every candidate bound `C > 0` without a
`T^(1/3)` spatial-drift term, expected regret exceeds `C` for sufficiently large horizons `T`
under every constant step size `η : ℝ` (with `0 ≤ η ≤ 1 / 2` guaranteeing global iterate
invariance inside `[-10, 10]`). -/
theorem erratum1_eq10_spatial_drift_counterexample (C : ℝ) (hC : 0 < C) :
    ∃ (T : ℕ), 1 ≤ T ∧
      (∀ t m, TauCeti.HasLipschitzGrad 1 (expectedLocalLoss err1Loss (err1Dist t m))
        (expectedLocalGrad err1Grad (err1Dist t m))) ∧
      (∀ t m, ConvexOn ℝ (Set.Icc (-10 : ℝ) 10) (expectedLocalLoss err1Loss (err1Dist t m))) ∧
      (∀ t m x, ∫ y, ‖err1Grad x y - expectedLocalGrad err1Grad (err1Dist t m) x‖ ^ 2
        ∂(err1Dist t m : Measure Bool) ≤ (0 : ℝ) ^ 2) ∧
      (∀ t, IsMinOn (expectedGlobalLoss (fun m ↦ expectedLocalLoss err1Loss (err1Dist t m)))
        Set.univ (0 : ℝ)) ∧
      avgGradVarianceSq (fun (_ : ℕ) (_ : Fin 2) ↦ (0 : ℝ)) T = 0 ∧
      avgTemporalHeterogeneitySq (fun t ↦ expectedGlobalLoss
        (fun m ↦ expectedLocalLoss err1Loss (err1Dist t m))) 0 (fun _ ↦ 0) T = 0 ∧
      avgSpatialHeterogeneitySq (fun t m ↦ expectedLocalGrad err1Grad (err1Dist t m))
        (fun t ↦ expectedGlobalGrad (fun m ↦ expectedLocalGrad err1Grad (err1Dist t m)))
        (Set.Icc (-10 : ℝ) 10) T = 1 ∧
      ∀ η : ℝ,
        (0 ≤ η → η ≤ 1 / 2 → ∀ t m (ω : ℕ × Fin 2 → Bool),
          fedSeaClientIter err1Grad (fun _ ↦ η) 2 (1 : ℝ) (fun s j ω' ↦ ω' (s, j)) t m ω ∈
            Set.Icc (-10 : ℝ) 10) ∧
        C < expectedRegret (seaProductMeasure 2 err1Dist)
          (fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss err1Loss (err1Dist t m)))
          (fedSeaClientIter err1Grad (fun _ ↦ η) 2 (1 : ℝ) fun t m ω ↦ ω (t, m)) 0 T := by
  let K : ℕ := Nat.ceil (1000 * max C 1 + 1000) ^ 3
  let T : ℕ := 2 * K + 1
  have hK1 : 1000 * max C 1 + 1000 ≤ (Nat.ceil (1000 * max C 1 + 1000) : ℝ) := Nat.le_ceil _
  have hK_pos : 0 < K := by
    have hp : 0 < Nat.ceil (1000 * max C 1 + 1000) :=
      Nat.ceil_pos.mpr (by linarith [le_max_right C 1])
    exact pow_pos hp 3
  have hT_pos : 1 ≤ T := by omega
  refine ⟨T, hT_pos, err1Loss_smooth, err1Loss_convex, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t m x
    rw [expectedLocalGrad_def]
    simp [err1Dist, integral_dirac]
  · intro t x _
    rw [err1_fGlobal_eq]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    exact div_nonneg (sq_nonneg x) zero_le_two
  · simp [avgGradVarianceSq_def]
  · simp [avgTemporalHeterogeneitySq_def, temporalHeterogeneitySq_def, err1_fGlobal_eq]
  · rw [avgSpatialHeterogeneitySq_def]
    simp only [err1_spatialHet_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact inv_mul_cancel₀ hT_ne
  · intro η
    refine ⟨fun h0 h12 ↦ err1_xClient_mem_Icc_everywhere h0 h12, ?_⟩
    set n : ℝ := (Nat.ceil (1000 * max C 1 + 1000) : ℝ)
    have hn_ge_C : 1000 * C + 1000 ≤ n := by linarith [le_max_left C 1]
    have hn_ge_1 : 1000 ≤ n := by linarith [le_max_right C 1]
    have hK_eq : (K : ℝ) = n ^ 3 := by push_cast [K]; rfl
    have hC_lt_n64 : C < n / 64 := by linarith
    have hn_le_n3 : n ≤ n ^ 3 := by
      have hsq : n ≤ n * n := le_mul_of_one_le_right (by linarith) (by linarith)
      have hcu : n * n ≤ n * n * n := le_mul_of_one_le_right (by positivity) (by linarith)
      linarith [show n ^ 3 = n * n * n by ring]
    rcases le_or_gt η 0 with hη0 | hη_pos
    · have hle := err1_expectedRegret_ge_of_nonpos (T := T) hη0
      have hT_ge : n ≤ (T : ℝ) := by
        have hK_ge_n : n ≤ (K : ℝ) := by rw [hK_eq]; exact hn_le_n3
        have hTK : (K : ℝ) ≤ T := by exact_mod_cast (by omega : K ≤ T)
        linarith
      have hC_lt : C < (T : ℝ) / 4 := by linarith
      exact lt_of_lt_of_le hC_lt hle
    · have hdrift := err1_expectedRegret_ge_drift η K
      have hinit := err1_expectedRegret_ge_initial hη_pos K
      change _ ≤ expectedRegret _ _ _ _ T at hdrift hinit
      by_cases hη_thresh : η < 1 / n
      · by_cases hsub : (K : ℝ) < 1 / (8 * η)
        · simp only [hsub, ↓reduceIte] at hinit
          have hC_lt : C < (K : ℝ) / 4 := by rw [hK_eq]; linarith
          exact lt_of_lt_of_le hC_lt hinit
        · simp only [hsub, ↓reduceIte] at hinit
          have hinv_gt : n < 1 / η := by
            have hm := mul_lt_mul_of_pos_right hη_thresh (by positivity : 0 < 1 / η)
            have h1 : η * (1 / η) = 1 := by field_simp [hη_pos.ne']
            have h2 : (1 / n) * (1 / η) = (1 / η) / n := by ring
            rw [h1, h2, one_lt_div (by linarith : 0 < n)] at hm
            exact hm
          have hinv64 : n / 64 < 1 / (64 * η) := by
            have heq : 1 / (64 * η) = (1 / η) / 64 := by ring
            rw [heq]
            linarith
          exact lt_of_lt_of_le (hC_lt_n64.trans hinv64) hinit
      · have hη_ge : 1 / n ≤ η := not_lt.mp hη_thresh
        have hη_sq : 1 / n ^ 2 ≤ η ^ 2 := by
          rw [← one_div_pow]
          exact sq_le_sq' (by linarith [show (0 : ℝ) < 1 / n by positivity]) hη_ge
        have hdrift_ge : n / 2 ≤ (K : ℝ) * η ^ 2 / 2 := by
          have hm := mul_le_mul_of_nonneg_left hη_sq (by positivity : 0 ≤ (K : ℝ))
          rw [hK_eq] at hm ⊢
          have hid : n ^ 3 * (1 / n ^ 2) = n := by
            field_simp [show n ≠ 0 by linarith]
          rw [hid] at hm
          linarith
        exact lt_of_lt_of_le (by linarith : C < n / 2) (hdrift_ge.trans hdrift)

/-- Distance-scaling counterexample for any universal numerical constant `C > 0`:
on the convex bounded domain `X = [-1, 1]` with `1`-smooth convex deterministic loss
`f(x) = x^2 / 2`, `M = 1`, `τ = 1`, `T = 1`, and step size `η = 1 / 8` (satisfying
`8 * L * η ≤ 1`, `4 * √6 * L * (τ - 1) * η ≤ 1`, and global iterate invariance inside `X`),
choosing `x₁ = min 1 (1 / (32 * max C 1))` and `D = x₁ ^ 2` satisfies `0 < D` and
`‖x₁ - 0‖ ^ 2 ≤ D`, yet `C * (D ^ 2 / η) < expectedRegret ... 0 1` (`= D / 2`). Thus pairing
`‖x₁ - x^*‖ ^ 2 ≤ D` with a `D ^ 2 / η` upper bound fails for every universal constant `C > 0`. -/
theorem erratum2_theorem1_distance_scaling_counterexample (C : ℝ) (hC : 0 < C) :
    let X : Set ℝ := Set.Icc (-1 : ℝ) 1
    let D0 : ℕ → Fin 1 → ProbabilityMeasure ℝ := fun _ _ ↦
      ⟨Measure.dirac (0 : ℝ), Measure.dirac.isProbabilityMeasure⟩
    let P := seaProductMeasure 1 D0
    let f : ℝ → ℝ → ℝ := fun x _ ↦ x ^ 2 / 2
    let gradF : ℝ → ℝ → ℝ := fun x _ ↦ x
    let fGlobal := fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D0 t m))
    let η : ℝ := 1 / 8
    let x₁ : ℝ := min 1 (1 / (32 * max C 1))
    let D : ℝ := x₁ ^ 2
    let xClient := fedSeaClientIter gradF (fun _ ↦ η) 1 x₁ (fun t m ω ↦ ω (t, m))
    (∀ t m, TauCeti.HasLipschitzGrad 1 (expectedLocalLoss f (D0 t m))
      (expectedLocalGrad gradF (D0 t m))) ∧
    (∀ t m, ConvexOn ℝ X (expectedLocalLoss f (D0 t m))) ∧
    (8 * (1 : ℝ) * η ≤ 1) ∧
    (4 * Real.sqrt 6 * (1 : ℝ) * ((1 : ℝ) - 1) * η ≤ 1) ∧
    (∀ t m (ω : ℕ × Fin 1 → ℝ), xClient t m ω ∈ X) ∧
    (0 < D) ∧
    ‖x₁ - 0‖ ^ 2 ≤ D ∧
    C * (D ^ 2 / η) < expectedRegret P fGlobal xClient 0 1 := by
  intro X D0 P f gradF fGlobal η x₁ D xClient
  have hloc : ∀ t m, expectedLocalLoss f (D0 t m) = fun x : ℝ ↦ x ^ 2 / 2 := fun t m ↦ by
    ext x; rw [expectedLocalLoss_def]; simp [D0, f]
  have hgloc : ∀ t m, expectedLocalGrad gradF (D0 t m) = fun x : ℝ ↦ x := fun t m ↦ by
    ext x; rw [expectedLocalGrad_def]; simp [D0, gradF]
  have hsmooth : ∀ t m, TauCeti.HasLipschitzGrad 1 (expectedLocalLoss f (D0 t m))
      (expectedLocalGrad gradF (D0 t m)) := fun t m ↦ by
    rw [hloc t m, hgloc t m]
    have h := TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ by simp⟩
    have hf : (fun z : ℝ ↦ ‖z‖ ^ 2 / 2) = fun z : ℝ ↦ z ^ 2 / 2 := by
      funext z; simp [Real.norm_eq_abs, sq_abs]
    rw [← hf]
    exact h.hasFDerivAt x
  have hconv : ∀ t m, ConvexOn ℝ X (expectedLocalLoss f (D0 t m)) := fun t m ↦ by
    rw [hloc t m]
    have hsc := TauCeti.strongConvexOn_half_mul_norm_sq (E := ℝ) (1 : ℝ)
    have hfn : (fun x : ℝ ↦ 1 / 2 * ‖x‖ ^ 2) = fun x : ℝ ↦ x ^ 2 / 2 := by
      funext x; simp [Real.norm_eq_abs, sq_abs]; ring
    rw [← hfn]
    exact (hsc.convexOn fun _ ↦ by positivity).subset (Set.subset_univ X) (convex_Icc _ _)
  have hx₁_pos : 0 < x₁ := lt_min zero_lt_one (by positivity)
  have hx₁_le1 : x₁ ≤ 1 := min_le_left _ _
  have hx₁_leC : x₁ ≤ 1 / (32 * max C 1) := min_le_right _ _
  have hmem : ∀ t m (ω : ℕ × Fin 1 → ℝ), xClient t m ω ∈ X := by
    intro t
    induction t with
    | zero =>
      intro m ω
      rw [Set.mem_Icc]
      change -1 ≤ x₁ ∧ x₁ ≤ 1
      exact ⟨by linarith, hx₁_le1⟩
    | succ t ih =>
      intro m ω
      have h0 := ih 0 ω
      rw [Set.mem_Icc] at h0 ⊢
      have hstep : xClient (t + 1) m ω = (7 / 8 : ℝ) * xClient t 0 ω := by
        dsimp only [xClient]
        rw [fedSeaClientIter_succ]
        simp only [Nat.mod_one, ↓reduceIte, Fin.sum_univ_one, Nat.cast_one, inv_one,
          gradF, smul_eq_mul, η]
        ring
      rw [hstep]
      constructor <;> linarith
  have hreg_eq : expectedRegret P fGlobal xClient 0 1 = D / 2 := by
    rw [expectedRegret_def, Finset.range_one, Finset.sum_singleton, Fin.sum_univ_one]
    have hf0 : fGlobal 0 = fun x : ℝ ↦ x ^ 2 / 2 := by
      ext x
      dsimp only [fGlobal]
      rw [expectedGlobalLoss_def, Fin.sum_univ_one, hloc 0 0]
      simp
    rw [hf0]
    have hx0 : ∀ ω, xClient 0 0 ω = x₁ := fun _ ↦ rfl
    simp_rw [hx0]
    let _ : IsProbabilityMeasure P := instIsProbabilityMeasureSeaProductMeasure 1 D0
    have hPunv : P Set.univ = 1 := measure_univ
    simp [measureReal_def, hPunv, D]
  have hC_bound : C * (D ^ 2 / η) ≤ D / 4 := by
    have hCx1 : C * x₁ ≤ 1 / 32 := by
      have h1 : C * x₁ ≤ max C 1 * (1 / (32 * max C 1)) := by
        have hmax : C ≤ max C 1 := le_max_left C 1
        exact mul_le_mul hmax hx₁_leC hx₁_pos.le (by positivity)
      have hne : max C 1 ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_right C 1)).ne'
      have h2 : max C 1 * (1 / (32 * max C 1)) = 1 / 32 := by field_simp [hne]
      linarith
    have hCx1_sq : C * x₁ ^ 2 ≤ 1 / 32 := by
      have hsq : x₁ ^ 2 ≤ x₁ := by nlinarith
      nlinarith
    have hD_pos : 0 < D := sq_pos_of_pos hx₁_pos
    have hrewrite : C * (D ^ 2 / η) = (8 * (C * x₁ ^ 2)) * D := by
      dsimp only [D, η]; ring
    rw [hrewrite]
    nlinarith
  refine ⟨hsmooth, hconv, by norm_num [η], by norm_num [η], hmem, sq_pos_of_pos hx₁_pos, ?_, ?_⟩
  · simp [D]
  · rw [hreg_eq]
    have hD_pos : 0 < D := sq_pos_of_pos hx₁_pos
    linarith

/-- Step-size violation counterexample for unshifted `η_t = 2 / (μ * t)`:
when `L = 1`, `μ = 1`, and `τ = 2`, the initial unshifted step size at `t = 1` violates the
required drift-stability bound `4 * L * (τ - 1) * η_t ≤ 1` (`8 > 1`). -/
theorem erratum3_unshifted_step_violates_drift_hypothesis :
    let L : ℝ := 1
    let μ : ℝ := 1
    let τ : ℕ := 2
    let t : ℕ := 1
    let ηt : ℝ := 2 / (μ * (t : ℝ))
    ¬ (4 * L * ((τ : ℝ) - 1) * ηt ≤ 1) := by
  norm_num

/-- Consensus-drift amplification counterexample under unshifted decaying step sizes:
with `L = 1000`, `μ = 1`, `τ = 3`, `X = [-2000000, 2000000]`, `x₁ = 0`, deterministic `2`-client
quadratic losses `f_0(x) = 500 x^2 + x`, `f_1(x) = 500 x^2 - x` (`ζ_t^2 = 1`, `σ = 0`,
`x_t = 0 = x_t^*`), and the unshifted schedule `η_t = 2 / (t + 1)` (for which
`4 * L * (τ - 1) * η_t ≤ 1` fails at `t = 0, 1, 2`), all horizon iterates stay inside `X` for
every sample path `ω`, yet exponential local-drift amplification gives `E[V_3] = 665^2 = 442225`
over `T = 4` rounds whereas the variable-step drift upper bound evaluates to `< 300`. -/
theorem erratum3_lemma5_literal_inequality_counterexample :
    let X : Set ℝ := Set.Icc (-2000000 : ℝ) 2000000
    let P := seaProductMeasure 2 err1Dist
    let f : ℝ → Bool → ℝ := fun x ξ ↦ if ξ then 500 * x ^ 2 + x else 500 * x ^ 2 - x
    let gradF : ℝ → Bool → ℝ := fun x ξ ↦ if ξ then 1000 * x + 1 else 1000 * x - 1
    let η : ℕ → ℝ := fun t ↦ 2 / ((t : ℝ) + 1)
    let xClient := fedSeaClientIter gradF η 3 (0 : ℝ) (fun t m ω ↦ ω (t, m))
    let xVirtual := fedSeaVirtualIter xClient
    let fGlobal := fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (err1Dist t m))
    let gradLocal := fun t m ↦ expectedLocalGrad gradF (err1Dist t m)
    let gradGlobal := fun t ↦ expectedGlobalGrad (gradLocal t)
    (∀ t m, TauCeti.HasLipschitzGrad 1000 (expectedLocalLoss f (err1Dist t m))
      (gradLocal t m)) ∧
    (∀ t m, StrongConvexOn Set.univ 1 (expectedLocalLoss f (err1Dist t m))) ∧
    (∀ t, IsMinOn (fGlobal t) Set.univ (0 : ℝ)) ∧
    (∀ t < 4, ∀ m (ω : ℕ × Fin 2 → Bool), xClient t m ω ∈ X) ∧
    12 * ((3 : ℝ) - 1) ^ 2 * ∑ t ∈ Finset.range 4, (η t) ^ 2 *
      (spatialHeterogeneitySq gradLocal gradGlobal X t +
        1000 * ∫ ω, (fGlobal t (xVirtual t ω) - fGlobal t 0) ∂P) <
      ∑ t ∈ Finset.range 4, ∫ ω, consensusError xClient xVirtual t ω ∂P := by
  intro X P f gradF η xClient xVirtual fGlobal gradLocal gradGlobal
  have hf_loc : ∀ t m, expectedLocalLoss f (err1Dist t m) =
      fun x ↦ 500 * x ^ 2 + (if m = 0 then x else -x) := by
    intro t m
    ext x
    rw [expectedLocalLoss_def]
    simp only [err1Dist, ProbabilityMeasure.coe_mk, integral_dirac, f]
    by_cases hm : m = 0
    · simp [hm]
    · simp [hm]; ring
  have hg_loc : ∀ t m, gradLocal t m = fun x ↦ 1000 * x + (if m = 0 then 1 else -1) := by
    intro t m
    ext x
    dsimp only [gradLocal]
    rw [expectedLocalGrad_def]
    simp only [err1Dist, ProbabilityMeasure.coe_mk, integral_dirac, gradF]
    by_cases hm : m = 0
    · simp [hm]
    · simp [hm]; ring
  have hf_glob : ∀ t, fGlobal t = fun x ↦ 500 * x ^ 2 := by
    intro t
    ext x
    dsimp only [fGlobal]
    rw [expectedGlobalLoss_def, Fin.sum_univ_two, hf_loc, hf_loc]
    norm_num [Fin.ext_iff]
    ring
  have hg_glob : ∀ t, gradGlobal t = fun x ↦ 1000 * x := by
    intro t
    ext x
    dsimp only [gradGlobal]
    rw [expectedGlobalGrad_def, Fin.sum_univ_two, hg_loc, hg_loc]
    norm_num [Fin.ext_iff]
    ring
  have hsmooth : ∀ t m, TauCeti.HasLipschitzGrad 1000 (expectedLocalLoss f (err1Dist t m))
      (gradLocal t m) := by
    intro t m
    rw [hf_loc, hg_loc]
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have h1 := (TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)).hasFDerivAt x
      have h1000 := h1.const_mul (1000 : ℝ)
      have h2 : HasFDerivAt (fun z : ℝ ↦ if m = 0 then z else -z)
          (innerSL ℝ (if m = 0 then (1 : ℝ) else (-1 : ℝ))) x := by
        have hd : HasDerivAt (fun z : ℝ ↦ if m = 0 then z else -z)
            (if m = 0 then (1 : ℝ) else (-1 : ℝ)) x := by
          split_ifs
          · exact hasDerivAt_id x
          · exact (hasDerivAt_id x).neg
        exact hd.hasFDerivAt.congr_fderiv (by ext; split_ifs <;> simp)
      have hadd := h1000.add h2
      have hfn : ((fun x : ℝ ↦ (1000 : ℝ) * (‖x‖ ^ 2 / 2)) +
            (fun z : ℝ ↦ if m = 0 then z else -z)) =
          fun x : ℝ ↦ 500 * x ^ 2 + (if m = 0 then x else -x) := by
        funext z
        simp
        ring
      rw [hfn] at hadd
      refine hadd.congr_fderiv ?_
      ext
      simp
    · have hdiff : (1000 * x + (if m = 0 then (1 : ℝ) else -1)) -
          (1000 * y + (if m = 0 then 1 else -1)) = 1000 * (x - y) := by
        split_ifs <;> ring
      rw [hdiff, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1000)]
  have hstrong : ∀ t m, StrongConvexOn Set.univ 1 (expectedLocalLoss f (err1Dist t m)) := by
    intro t m
    rw [hf_loc]
    have hsc1 : StrongConvexOn Set.univ (1 : ℝ) (fun x : ℝ ↦ 1 / 2 * ‖x‖ ^ 2) :=
      TauCeti.strongConvexOn_half_mul_norm_sq 1
    have hsc_999 : StrongConvexOn Set.univ (999 : ℝ) (fun x : ℝ ↦ 999 / 2 * ‖x‖ ^ 2) :=
      TauCeti.strongConvexOn_half_mul_norm_sq 999
    have hlin : ConvexOn ℝ Set.univ (fun x : ℝ ↦ if m = 0 then x else -x) := by
      split_ifs
      · exact convexOn_id convex_univ
      · exact (concaveOn_id convex_univ).neg
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h1 := hsc1.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    have h9 := hsc_999.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    have hl := hlin.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    have hab_nn : 0 ≤ a * b * (999 / 2 * (x - y) ^ 2) := by positivity
    simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs] at h1 h9 hl ⊢
    linarith
  have hmin : ∀ t, IsMinOn (fGlobal t) Set.univ (0 : ℝ) := by
    intro t x _
    rw [hf_glob]
    norm_num
    positivity
  have hx_mem : ∀ t < 4, ∀ m (ω : ℕ × Fin 2 → Bool), xClient t m ω ∈ X := by
    intro t ht m ω
    have hstep_abs : ∀ (r x : ℝ) (b : Bool), |x| ≤ r → 0 ≤ r →
        ∀ k : ℕ, |x - η k • gradF x b| ≤ (1000 * η k + 1) * r + η k := by
      intro r x b hxr hr k
      have hηk : 0 ≤ η k := by dsimp only [η]; positivity
      have hgrad_le : |gradF x b| ≤ 1000 * r + 1 := by
        dsimp only [gradF]
        split_ifs
        · exact (abs_add_le _ _).trans (by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1000), abs_one]; linarith)
        · exact (abs_sub _ _).trans (by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1000), abs_one]; linarith)
      rw [smul_eq_mul]
      calc |x - η k * gradF x b| ≤ |x| + |η k * gradF x b| := abs_sub _ _
        _ = |x| + η k * |gradF x b| := by rw [abs_mul, abs_of_nonneg hηk]
        _ ≤ r + η k * (1000 * r + 1) := by nlinarith
        _ = (1000 * η k + 1) * r + η k := by ring
    have hb0 : ∀ j, |xClient 0 j ω| ≤ 0 := fun j ↦ by
      change |(0 : ℝ)| ≤ 0; norm_num
    have hb1 : ∀ j, |xClient 1 j ω| ≤ 2 := fun j ↦ by
      have h00 := hstep_abs 0 (xClient 0 0 ω) (ω (0, 0)) (hb0 0) le_rfl 0
      have h01 := hstep_abs 0 (xClient 0 1 ω) (ω (0, 1)) (hb0 1) le_rfl 0
      have hη0 : η 0 = 2 := by norm_num [η]
      have htri := abs_add_le
        (xClient 0 0 ω - η 0 • gradF (xClient 0 0 ω) (ω (0, 0)))
        (xClient 0 1 ω - η 0 • gradF (xClient 0 1 ω) (ω (0, 1)))
      have hsum_le : |xClient 0 0 ω - η 0 • gradF (xClient 0 0 ω) (ω (0, 0)) +
          (xClient 0 1 ω - η 0 • gradF (xClient 0 1 ω) (ω (0, 1)))| ≤ 4 := by
        rw [hη0] at h00 h01 htri ⊢
        linarith
      dsimp only [xClient] at hsum_le ⊢
      rw [fedSeaClientIter_succ]
      simp only [Nat.zero_mod, ↓reduceIte, Fin.sum_univ_two, Nat.cast_ofNat, smul_eq_mul]
      simp only [smul_eq_mul] at hsum_le
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
      exact (mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 2⁻¹)).trans (by norm_num)
    have hb2 : ∀ j, |xClient 2 j ω| ≤ 2003 := fun j ↦ by
      have hmod1 : 1 % 3 ≠ 0 := by norm_num
      have h1 := hstep_abs 2 (xClient 1 j ω) (ω (1, j)) (hb1 j) (by norm_num) 1
      have hη1 : η 1 = 1 := by norm_num [η]
      have hle : |xClient 1 j ω - η 1 • gradF (xClient 1 j ω) (ω (1, j))| ≤ 2003 := by
        rw [hη1] at h1 ⊢
        linarith
      change |xClient (1 + 1) j ω| ≤ 2003
      dsimp only [xClient] at hle ⊢
      rw [fedSeaClientIter_succ]
      simp only [hmod1, ↓reduceIte]
      exact hle
    have hb3 : ∀ j, |xClient 3 j ω| ≤ 2000000 := fun j ↦ by
      have hmod2 : 2 % 3 ≠ 0 := by norm_num
      have h2 := hstep_abs 2003 (xClient 2 j ω) (ω (2, j)) (hb2 j) (by norm_num) 2
      have hη2 : η 2 = 2 / 3 := by norm_num [η]
      have hle : |xClient 2 j ω - η 2 • gradF (xClient 2 j ω) (ω (2, j))| ≤ 2000000 := by
        rw [hη2] at h2 ⊢
        linarith
      change |xClient (2 + 1) j ω| ≤ 2000000
      dsimp only [xClient] at hle ⊢
      rw [fedSeaClientIter_succ]
      simp only [hmod2, ↓reduceIte]
      exact hle
    rw [Set.mem_Icc, ← abs_le]
    interval_cases t
    · exact (hb0 m).trans (by norm_num)
    · exact (hb1 m).trans (by norm_num)
    · exact (hb2 m).trans (by norm_num)
    · exact hb3 m
  have hspatial : ∀ t, spatialHeterogeneitySq gradLocal gradGlobal X t = 1 := by
    intro t
    rw [spatialHeterogeneitySq_def]
    have hpt : ∀ x : ℝ, (2 : ℝ)⁻¹ * ∑ m : Fin 2, ‖gradLocal t m x - gradGlobal t x‖ ^ 2 = 1 := by
      intro x
      rw [hg_glob, Fin.sum_univ_two, hg_loc, hg_loc]
      norm_num [Fin.ext_iff]
    have himg : ((fun z : ℝ ↦ ((2 : ℕ) : ℝ)⁻¹ * ∑ m : Fin 2,
        ‖gradLocal t m z - gradGlobal t z‖ ^ 2) '' X) = {(1 : ℝ)} := by
      ext y
      simp only [Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, _, rfl⟩
        exact hpt x
      · rintro rfl
        exact ⟨0, ⟨by norm_num, by norm_num⟩, hpt 0⟩
    rw [himg, csSup_singleton]
  have hall := dirac_bool_coord_ae err1Dist fun _ m ↦ by
    cases m using Fin.cases with
    | zero => rfl
    | succ j => fin_cases j; rfl
  have hae_vals : ∀ᵐ ω ∂P,
      (xVirtual 0 ω = 0 ∧ xVirtual 1 ω = 0 ∧ xVirtual 2 ω = 0 ∧ xVirtual 3 ω = 0) ∧
      consensusError xClient xVirtual 3 ω = 442225 := by
    filter_upwards [hall] with ω hω
    have hw00 : ω (0, 0) = true := by simpa using hω 0 0
    have hw01 : ω (0, 1) = false := by simpa using hω 0 1
    have hw10 : ω (1, 0) = true := by simpa using hω 1 0
    have hw11 : ω (1, 1) = false := by simpa using hω 1 1
    have hw20 : ω (2, 0) = true := by simpa using hω 2 0
    have hw21 : ω (2, 1) = false := by simpa using hω 2 1
    have h0 : xClient 0 0 ω = 0 ∧ xClient 0 1 ω = 0 := ⟨rfl, rfl⟩
    have h1 : xClient 1 0 ω = 0 ∧ xClient 1 1 ω = 0 := by
      have ha : xClient 1 0 ω = 0 := by
        dsimp only [xClient]
        rw [fedSeaClientIter_succ]
        simp [Fin.sum_univ_two, gradF, η, hw00, hw01]
      have hb : xClient 1 1 ω = 0 := by
        dsimp only [xClient]
        rw [fedSeaClientIter_succ]
        simp [Fin.sum_univ_two, gradF, η, hw00, hw01]
      exact ⟨ha, hb⟩
    have h2 : xClient 2 0 ω = -1 ∧ xClient 2 1 ω = 1 := by
      have hmod1 : 1 % 3 ≠ 0 := by norm_num
      have ha : xClient 2 0 ω = -1 := by
        change xClient (1 + 1) 0 ω = -1
        dsimp only [xClient]
        rw [fedSeaClientIter_succ]
        simp only [hmod1, ↓reduceIte, gradF, hw10]
        change xClient 1 0 ω - η 1 • (1000 * xClient 1 0 ω + 1) = -1
        rw [h1.1]
        norm_num [η]
      have hb : xClient 2 1 ω = 1 := by
        change xClient (1 + 1) 1 ω = 1
        dsimp only [xClient]
        rw [fedSeaClientIter_succ]
        simp only [hmod1, ↓reduceIte, gradF, hw11]
        change xClient 1 1 ω - η 1 • (1000 * xClient 1 1 ω - 1) = 1
        rw [h1.2]
        norm_num [η]
      exact ⟨ha, hb⟩
    have h3 : xClient 3 0 ω = 665 ∧ xClient 3 1 ω = -665 := by
      have hmod2 : 2 % 3 ≠ 0 := by norm_num
      have ha : xClient 3 0 ω = 665 := by
        change xClient (2 + 1) 0 ω = 665
        dsimp only [xClient]
        rw [fedSeaClientIter_succ]
        simp only [hmod2, ↓reduceIte, gradF, hw20]
        change xClient 2 0 ω - η 2 • (1000 * xClient 2 0 ω + 1) = 665
        rw [h2.1]
        norm_num [η]
      have hb : xClient 3 1 ω = -665 := by
        change xClient (2 + 1) 1 ω = -665
        dsimp only [xClient]
        rw [fedSeaClientIter_succ]
        simp only [hmod2, ↓reduceIte, gradF, hw21]
        change xClient 2 1 ω - η 2 • (1000 * xClient 2 1 ω - 1) = -665
        rw [h2.2]
        norm_num [η]
      exact ⟨ha, hb⟩
    have hv0 : xVirtual 0 ω = 0 := by
      dsimp only [xVirtual]
      rw [fedSeaVirtualIter_def, Fin.sum_univ_two, h0.1, h0.2]
      norm_num
    have hv1 : xVirtual 1 ω = 0 := by
      dsimp only [xVirtual]
      rw [fedSeaVirtualIter_def, Fin.sum_univ_two, h1.1, h1.2]
      norm_num
    have hv2 : xVirtual 2 ω = 0 := by
      dsimp only [xVirtual]
      rw [fedSeaVirtualIter_def, Fin.sum_univ_two, h2.1, h2.2]
      norm_num
    have hv3 : xVirtual 3 ω = 0 := by
      dsimp only [xVirtual]
      rw [fedSeaVirtualIter_def, Fin.sum_univ_two, h3.1, h3.2]
      norm_num
    refine ⟨⟨hv0, hv1, hv2, hv3⟩, ?_⟩
    rw [consensusError_def, Fin.sum_univ_two, hv3, h3.1, h3.2]
    norm_num
  have hinst0 : ∀ t ∈ Finset.range 4, ∫ ω, (fGlobal t (xVirtual t ω) - fGlobal t 0) ∂P = 0 := by
    intro t ht
    rw [Finset.mem_range] at ht
    have hzero : (fun ω ↦ fGlobal t (xVirtual t ω) - fGlobal t 0) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hae_vals] with ω hω
      rw [hf_glob t]
      rcases hω.1 with ⟨hv0, hv1, hv2, hv3⟩
      interval_cases t <;> simp [hv0, hv1, hv2, hv3]
    rw [integral_congr_ae hzero]
    simp
  have hce3 : ∫ ω, consensusError xClient xVirtual 3 ω ∂P = 442225 := by
    have hae3 : (fun ω ↦ consensusError xClient xVirtual 3 ω) =ᵐ[P] fun _ ↦ (442225 : ℝ) := by
      filter_upwards [hae_vals] with ω hω
      exact hω.2
    rw [integral_congr_ae hae3, integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_smul]
  have hce_ge : 442225 ≤ ∑ t ∈ Finset.range 4, ∫ ω, consensusError xClient xVirtual t ω ∂P := by
    have h3 : (3 : ℕ) ∈ Finset.range 4 := by decide
    have hsingle := Finset.single_le_sum
      (f := fun t ↦ ∫ ω, consensusError xClient xVirtual t ω ∂P)
      (fun t _ ↦ integral_nonneg fun ω ↦ consensusError_nonneg xClient xVirtual t ω) h3
    linarith
  have hrhs_lt : 12 * ((3 : ℝ) - 1) ^ 2 * ∑ t ∈ Finset.range 4, (η t) ^ 2 *
      (spatialHeterogeneitySq gradLocal gradGlobal X t +
        1000 * ∫ ω, (fGlobal t (xVirtual t ω) - fGlobal t 0) ∂P) < 300 := by
    have hsum_eq : ∑ t ∈ Finset.range 4, (η t) ^ 2 *
        (spatialHeterogeneitySq gradLocal gradGlobal X t +
          1000 * ∫ ω, (fGlobal t (xVirtual t ω) - fGlobal t 0) ∂P) =
        ∑ t ∈ Finset.range 4, (η t) ^ 2 := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [hspatial t, hinst0 t ht]
      ring
    rw [hsum_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.range_one, Finset.sum_singleton]
    norm_num [η]
  exact ⟨hsmooth, hstrong, hmin, hx_mem, by linarith⟩

/-- Interior-iterate `FedSEA` counterexample for constrained vs. unconstrained round minimizers:
on `X = [0, 1]` with `M = 1`, `τ = 1`, `η = 1 / 8`, deterministic `1`-smooth `1`-strongly convex
loss `f(x) = (x + 1)^2 / 2`, and interior start `x₁ = 1 / 4 ∈ X`, both `xClient 0 0 ω = 1 / 4` and
`xClient 1 0 ω = 3 / 32` remain strictly inside `X` (satisfying unprojected iterate invariance),
yet taking `x_0^* = 0` as the constrained minimizer on `X` violates the second-moment progress
bound `E[‖g_0‖^2] ≤ 4 * L * E[f_0(x_0) - f_0(x_0^*)]` (`9 / 8 < 25 / 16`). Thus the progress
bound requires the unconstrained global minimizer `IsMinOn (fGlobal t) Set.univ (xTimeStar t)`. -/
theorem erratum4_constrained_minimizer_nonzero_grad_counterexample :
    let X : Set ℝ := Set.Icc 0 1
    let D0 : ℕ → Fin 1 → ProbabilityMeasure ℝ := fun _ _ ↦
      ⟨Measure.dirac (0 : ℝ), Measure.dirac.isProbabilityMeasure⟩
    let P := seaProductMeasure 1 D0
    let f : ℝ → ℝ → ℝ := fun x _ ↦ (x + 1) ^ 2 / 2
    let gradF : ℝ → ℝ → ℝ := fun x _ ↦ x + 1
    let fGlobal := fun t ↦ expectedGlobalLoss (fun m ↦ expectedLocalLoss f (D0 t m))
    let xClient := fedSeaClientIter gradF (fun _ ↦ (1 / 8 : ℝ)) 1 (1 / 4 : ℝ)
      (fun t m ω ↦ ω (t, m))
    let xVirtual := fedSeaVirtualIter xClient
    (∀ t m, TauCeti.HasLipschitzGrad 1 (expectedLocalLoss f (D0 t m))
      (expectedLocalGrad gradF (D0 t m))) ∧
    (∀ t m, StrongConvexOn X 1 (expectedLocalLoss f (D0 t m))) ∧
    (∀ t m x, ∫ y, ‖gradF x y - expectedLocalGrad gradF (D0 t m) x‖ ^ 2 ∂(D0 t m : Measure ℝ) ≤
      (0 : ℝ) ^ 2) ∧
    (∀ t, IsMinOn (fGlobal t) X 0) ∧
    (∀ t < 2, ∀ m (ω : ℕ × Fin 1 → ℝ), xClient t m ω ∈ X) ∧
    4 * (1 : ℝ) * ∫ ω, (fGlobal 0 (xVirtual 0 ω) - fGlobal 0 0) ∂P <
      ∫ ω, ‖((1 : ℕ) : ℝ)⁻¹ • ∑ m : Fin 1, gradF (xClient 0 m ω) (ω (0, m))‖ ^ 2 ∂P := by
  intro X D0 P f gradF fGlobal xClient xVirtual
  have hloc : ∀ t m, expectedLocalLoss f (D0 t m) = fun x : ℝ ↦ (x + 1) ^ 2 / 2 := fun t m ↦ by
    ext x; rw [expectedLocalLoss_def]; simp [D0, f]
  have hgloc : ∀ t m, expectedLocalGrad gradF (D0 t m) = fun x : ℝ ↦ x + 1 := fun t m ↦ by
    ext x; rw [expectedLocalGrad_def]; simp [D0, gradF]
  have hglob : ∀ t, fGlobal t = fun x : ℝ ↦ (x + 1) ^ 2 / 2 := fun t ↦ by
    ext x; dsimp only [fGlobal]; rw [expectedGlobalLoss_def, Fin.sum_univ_one, hloc t 0]; simp
  have hsmooth : ∀ t m, TauCeti.HasLipschitzGrad 1 (expectedLocalLoss f (D0 t m))
      (expectedLocalGrad gradF (D0 t m)) := fun t m ↦ by
    rw [hloc t m, hgloc t m]
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ by simp⟩
    have h1 := (TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)).hasFDerivAt x
    have hlin : HasDerivAt (fun z : ℝ ↦ z + 1 / 2) 1 x := (hasDerivAt_id x).add_const (1 / 2)
    have hadd := h1.add hlin.hasFDerivAt
    have hfn : ((fun x : ℝ ↦ ‖x‖ ^ 2 / 2) + fun z : ℝ ↦ z + 1 / 2) =
        fun z : ℝ ↦ (z + 1) ^ 2 / 2 := by
      funext z; simp; ring
    rw [hfn] at hadd
    refine hadd.congr_fderiv ?_
    ext; simp
  have hstrong : ∀ t m, StrongConvexOn X 1 (expectedLocalLoss f (D0 t m)) := fun t m ↦ by
    rw [hloc t m]
    have hsc := TauCeti.strongConvexOn_half_mul_norm_sq (E := ℝ) (1 : ℝ)
    refine ⟨convex_Icc _ _, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h1 := hsc.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs] at h1 ⊢
    nlinarith
  have hvar : ∀ t m x, ∫ y, ‖gradF x y - expectedLocalGrad gradF (D0 t m) x‖ ^ 2
      ∂(D0 t m : Measure ℝ) ≤ (0 : ℝ) ^ 2 := fun t m x ↦ by
    rw [hgloc t m]; simp [D0, gradF]
  have hmin : ∀ t, IsMinOn (fGlobal t) X 0 := fun t x hx ↦ by
    rw [Set.mem_Icc] at hx
    have hx0 : 0 ≤ x := hx.1
    change fGlobal t 0 ≤ fGlobal t x
    rw [hglob t]
    nlinarith [sq_nonneg x]
  have hx_mem : ∀ t < 2, ∀ m (ω : ℕ × Fin 1 → ℝ), xClient t m ω ∈ X := by
    intro t ht m ω
    rw [Set.mem_Icc]
    interval_cases t
    · change 0 ≤ (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) ≤ 1; norm_num
    · have h1 : xClient 1 m ω = 3 / 32 := by
        dsimp only [xClient]
        rw [fedSeaClientIter_succ]
        simp [gradF]
        norm_num
      rw [h1]; norm_num
  have hv0 : ∀ ω, xVirtual 0 ω = 1 / 4 := fun ω ↦ by
    dsimp only [xVirtual]
    rw [fedSeaVirtualIter_def, Fin.sum_univ_one]
    change ((1 : ℕ) : ℝ)⁻¹ • (1 / 4 : ℝ) = 1 / 4
    norm_num
  have hxc0 : ∀ ω, xClient 0 0 ω = 1 / 4 := fun _ ↦ rfl
  let _ : IsProbabilityMeasure P := instIsProbabilityMeasureSeaProductMeasure 1 D0
  have hPunv : P Set.univ = 1 := measure_univ
  refine ⟨hsmooth, hstrong, hvar, hmin, hx_mem, ?_⟩
  rw [hglob 0]
  simp_rw [hv0, Fin.sum_univ_one, hxc0, gradF]
  simp [measureReal_def, hPunv]
  norm_num

end ErrataCounterexamples

end Papers.arxiv_2604_19336
