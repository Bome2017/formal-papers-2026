module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sharma, "Switching Hamiltonian Monte
   Carlo for sampling from mixture distributions", arXiv:2606.13234 (v1),
   https://arxiv.org/abs/2606.13234v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2606_13234.Defs
public import Papers.arxiv_2606_13234.FokkerPlanckOps
public import Papers.arxiv_2606_13234.RegularityClasses

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Gibbs-Polynomial Smooth Decay Class and Adjoint Generator Closure

Gibbs-polynomial smooth decay class `IsGibbsPolySmooth`, closure under the formal $L^2$ adjoint
generators `opSStar`, `opBStar`, `opEStar`, `opAStar`, and `opSStar_cal`, and weighted $L^{1,V}$
membership and gradient integrability for A. Sharma, *Switching Hamiltonian Monte Carlo for
sampling from mixture distributions* (`arXiv:2606.13234v1`).

## Main declarations

* `Papers.arxiv_2606_13234.IsPolyVel`, `IsDerivPolyX`, `IsGibbsPolyTerm`, `IsGibbsPolySmooth`:
  smooth Gibbs-weighted polynomial-velocity / derivative-polynomial-position function classes.
* `Papers.arxiv_2606_13234.opRStar_gaussian_mul`, `IsPolyVel.refresh`,
  `IsGibbsPolySmooth.opSStar`, `IsGibbsPolySmooth.opBStar`, `IsGibbsPolySmooth.opEStar`,
  `IsGibbsPolySmooth.opAStar`, `IsGibbsPolySmooth.opSStar_cal`,
  `IsGibbsPolySmooth.inL1V`, `IsGibbsPolySmooth.contDiff_slice`,
  `IsGibbsPolySmooth.integrable_grad_x_mul_W`.

## Source correspondence

`main.tex` (`arXiv:2606.13234v1`):
* Section 4 (lines 574–590) & Section 5 (lines 1322–1328): smooth Gibbs decay under `IsAssumption3`
  and closure of $L^{1,V}$ under finite compositions of $\mathrm{S}^*$, $\mathrm{E}^*$, and
  $\mathrm{B}^*$.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Finset
open scoped Topology ENNReal BigOperators InnerProductSpace RealInnerProductSpace ContDiff

namespace Papers.arxiv_2606_13234

/-! ### 1. Gibbs-Polynomial Smooth Decay Classes -/

section GibbsPolyClasses

variable {d m : ℕ}
private abbrev Vel (d : ℕ) := EuclideanSpace ℝ (Fin d)

private def IsWeightPoly (W : Vel d → ℝ) (n : ℕ∞) (f : Vel d → ℝ) : Prop :=
  ContDiff ℝ n f ∧ ∀ r : ℕ, (r : ℕ∞) ≤ n → ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
    ∀ x, ‖iteratedFDeriv ℝ r f x‖ ≤ C * W x ^ N

private lemma isWeightPoly_const (W : Vel d → ℝ) (n : ℕ∞) (c : ℝ) :
    IsWeightPoly W n (fun _ ↦ c) :=
  ⟨contDiff_const, fun r _ ↦ match r with
    | 0 => ⟨|c|, 0, abs_nonneg c, fun _ ↦ by simp⟩
    | _ + 1 => ⟨0, 0, le_rfl, fun _ ↦ by simp [iteratedFDeriv_succ_const]⟩⟩

private lemma isWeightPoly_add {W : Vel d → ℝ} (hW : ∀ x, 1 ≤ W x) {n : ℕ∞} {f₁ f₂ : Vel d → ℝ}
    (h₁ : IsWeightPoly W n f₁) (h₂ : IsWeightPoly W n f₂) : IsWeightPoly W n (f₁ + f₂) := by
  refine ⟨h₁.1.add h₂.1, fun r hr ↦ ?_⟩
  obtain ⟨C₁, N₁, hC₁, hb₁⟩ := h₁.2 r hr; obtain ⟨C₂, N₂, hC₂, hb₂⟩ := h₂.2 r hr
  refine ⟨C₁ + C₂, max N₁ N₂, add_nonneg hC₁ hC₂, fun x ↦ ?_⟩
  rw [iteratedFDeriv_add_apply (h₁.1.of_le (by exact_mod_cast hr)).contDiffAt
    (h₂.1.of_le (by exact_mod_cast hr)).contDiffAt]
  have h1 := (hb₁ x).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hW x) (le_max_left N₁ N₂)) hC₁)
  have h2 := (hb₂ x).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hW x) (le_max_right N₁ N₂)) hC₂)
  linarith [norm_add_le (iteratedFDeriv ℝ r f₁ x) (iteratedFDeriv ℝ r f₂ x)]

private lemma isWeightPoly_smul {W : Vel d → ℝ} {n : ℕ∞} (c : ℝ) {f : Vel d → ℝ}
    (hf : IsWeightPoly W n f) : IsWeightPoly W n (c • f) := by
  refine ⟨contDiff_const.smul hf.1, fun r hr ↦ ?_⟩
  obtain ⟨C, N, hC, hb⟩ := hf.2 r hr
  refine ⟨|c| * C, N, mul_nonneg (abs_nonneg c) hC, fun x ↦ ?_⟩
  rw [iteratedFDeriv_const_smul_apply (hf.1.of_le (by exact_mod_cast hr)).contDiffAt,
    norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg c)

private lemma isWeightPoly_mul {W : Vel d → ℝ} (hW : ∀ x, 1 ≤ W x) {n : ℕ∞} {f₁ f₂ : Vel d → ℝ}
    (h₁ : IsWeightPoly W n f₁) (h₂ : IsWeightPoly W n f₂) :
    IsWeightPoly W n (fun x ↦ f₁ x * f₂ x) := by
  refine ⟨h₁.1.mul h₂.1, fun r hr ↦ ?_⟩
  have hle : ∀ i : Fin (r + 1), (i.1 : ℕ∞) ≤ n ∧ ((r - i.1 : ℕ) : ℕ∞) ≤ n := fun i ↦
    ⟨(Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.2)).trans hr,
      (Nat.cast_le.mpr (Nat.sub_le r i.1)).trans hr⟩
  choose C₁ N₁ hC₁ hb₁ using fun i : Fin (r + 1) ↦ h₁.2 i.1 (hle i).1
  choose C₂ N₂ hC₂ hb₂ using fun i : Fin (r + 1) ↦ h₂.2 (r - i.1) (hle i).2
  let Nmax : ℕ := Finset.univ.sup fun i : Fin (r + 1) ↦ N₁ i + N₂ i
  refine ⟨∑ i : Fin (r + 1), (r.choose i.1 : ℝ) * C₁ i * C₂ i, Nmax,
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC₁ i)) (hC₂ i),
    fun x ↦ (norm_iteratedFDeriv_mul_le (h₁.1.of_le (by exact_mod_cast hr))
      (h₂.1.of_le (by exact_mod_cast hr)) x le_rfl).trans ?_⟩
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦
      (r.choose i : ℝ) * ‖iteratedFDeriv ℝ i f₁ x‖ * ‖iteratedFDeriv ℝ (r - i) f₂ x‖) (r + 1),
    Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have hleN : N₁ i + N₂ i ≤ Nmax :=
    Finset.le_sup (f := fun j : Fin (r + 1) ↦ N₁ j + N₂ j) (Finset.mem_univ i)
  have hWx := hW x; have hC₁i := hC₁ i; have hC₂i := hC₂ i
  calc (r.choose i.1 : ℝ) * ‖iteratedFDeriv ℝ i.1 f₁ x‖ * ‖iteratedFDeriv ℝ (r - i.1) f₂ x‖
      ≤ (r.choose i.1 : ℝ) * (C₁ i * W x ^ N₁ i) * (C₂ i * W x ^ N₂ i) := by
        gcongr; exacts [hb₁ i x, hb₂ i x]
    _ = (r.choose i.1 : ℝ) * C₁ i * C₂ i * W x ^ (N₁ i + N₂ i) := by rw [pow_add]; ring
    _ ≤ (r.choose i.1 : ℝ) * C₁ i * C₂ i * W x ^ Nmax := by gcongr

private lemma isWeightPoly_fderiv_const {W : Vel d → ℝ} {n₁ n₂ : ℕ∞} (hn : (n₁ : ℕ∞ω) + 1 ≤ n₂)
    (hn' : ∀ r : ℕ, (r : ℕ∞) ≤ n₁ → ((r + 1 : ℕ) : ℕ∞) ≤ n₂) {f : Vel d → ℝ}
    (hf : IsWeightPoly W n₂ f) (e : Vel d) : IsWeightPoly W n₁ (fun x ↦ fderiv ℝ f x e) := by
  have hfd : ContDiff ℝ n₁ (fderiv ℝ f) := hf.1.fderiv_right hn
  refine ⟨hfd.clm_apply contDiff_const, fun r hr ↦ ?_⟩
  obtain ⟨C, N, hC, hb⟩ := hf.2 (r + 1) (hn' r hr)
  refine ⟨‖e‖ * C, N, mul_nonneg (norm_nonneg e) hC, fun x ↦ ?_⟩
  have h1 := norm_iteratedFDeriv_clm_apply_const
    ((hfd.of_le (by exact_mod_cast hr)).contDiffAt (x := x)) le_rfl (c := e)
  rw [norm_iteratedFDeriv_fderiv] at h1
  exact h1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg e))

/-- Smooth velocity factor with polynomial growth in all derivatives. -/
def IsPolyVel (P : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) P ∧ ∀ r : ℕ, ∃ (C : ℝ) (deg : ℕ), 0 ≤ C ∧
    ∀ v : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ r P v‖ ≤ C * (1 + ‖v‖) ^ deg
/-- Definitional unfolding of `IsPolyVel`. -/
theorem isPolyVel_def (P : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsPolyVel P ↔ ContDiff ℝ (⊤ : ℕ∞) P ∧ ∀ r : ℕ, ∃ (C : ℝ) (deg : ℕ), 0 ≤ C ∧
      ∀ v : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ r P v‖ ≤ C * (1 + ‖v‖) ^ deg := Iff.rfl

private lemma isPolyVel_iff_wp {P : Vel d → ℝ} : IsPolyVel P ↔ IsWeightPoly (fun v ↦ 1 + ‖v‖) ⊤ P :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun r _ ↦ h2 r⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun r ↦ h2 r le_top⟩⟩

/-- Constant velocity functions satisfy `IsPolyVel`. -/
theorem isPolyVel_const (c : ℝ) : IsPolyVel (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) :=
  isPolyVel_iff_wp.mpr (isWeightPoly_const _ ⊤ c)
/-- The zero velocity function satisfies `IsPolyVel`. -/
theorem isPolyVel_zero : IsPolyVel (0 : EuclideanSpace ℝ (Fin d) → ℝ) := isPolyVel_const 0
/-- Coordinate projections `v ↦ v r` satisfy `IsPolyVel`. -/
theorem isPolyVel_coord (r : Fin d) : IsPolyVel (fun v : EuclideanSpace ℝ (Fin d) ↦ v r) := by
  let L : Vel d →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) r
  change IsPolyVel L
  refine ⟨L.contDiff, fun k ↦ match k with
    | 0 => ⟨‖L‖, 1, norm_nonneg L, fun v ↦ by
        rw [norm_iteratedFDeriv_zero, pow_one]
        exact (L.le_opNorm v).trans (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left zero_le_one) (norm_nonneg L))⟩
    | 1 => ⟨‖L‖, 0, norm_nonneg L, fun _ ↦ by
        rw [norm_iteratedFDeriv_one, L.fderiv, pow_zero, mul_one]⟩
    | _ + 2 => ⟨0, 0, le_rfl, fun _ ↦ by
        rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ L = fun _ ↦ L from funext fun _ ↦ L.fderiv,
          iteratedFDeriv_succ_const]; simp⟩⟩
/-- `IsPolyVel` is closed under addition. -/
theorem IsPolyVel.add {P₁ P₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : IsPolyVel P₁) (h₂ : IsPolyVel P₂) : IsPolyVel (P₁ + P₂) :=
  isPolyVel_iff_wp.mpr (isWeightPoly_add (fun v ↦ le_add_of_nonneg_right (norm_nonneg v))
    (isPolyVel_iff_wp.mp h₁) (isPolyVel_iff_wp.mp h₂))
/-- `IsPolyVel` is closed under scalar multiplication. -/
theorem IsPolyVel.smul (c : ℝ) {P : EuclideanSpace ℝ (Fin d) → ℝ} (hP : IsPolyVel P) :
    IsPolyVel (c • P) := isPolyVel_iff_wp.mpr (isWeightPoly_smul c (isPolyVel_iff_wp.mp hP))
/-- `IsPolyVel` is closed under negation. -/
theorem IsPolyVel.neg {P : EuclideanSpace ℝ (Fin d) → ℝ} (hP : IsPolyVel P) : IsPolyVel (-P) := by
  simpa only [neg_one_smul] using hP.smul (-1)
/-- `IsPolyVel` is closed under subtraction. -/
theorem IsPolyVel.sub {P₁ P₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : IsPolyVel P₁) (h₂ : IsPolyVel P₂) : IsPolyVel (P₁ - P₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg
/-- `IsPolyVel` is closed under pointwise multiplication. -/
theorem IsPolyVel.mul {P₁ P₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : IsPolyVel P₁) (h₂ : IsPolyVel P₂) : IsPolyVel (fun v ↦ P₁ v * P₂ v) :=
  isPolyVel_iff_wp.mpr (isWeightPoly_mul (fun v ↦ le_add_of_nonneg_right (norm_nonneg v))
    (isPolyVel_iff_wp.mp h₁) (isPolyVel_iff_wp.mp h₂))
/-- Directional derivatives along a constant vector preserve `IsPolyVel`. -/
theorem IsPolyVel.fderiv_const {P : EuclideanSpace ℝ (Fin d) → ℝ} (hP : IsPolyVel P)
    (v₀ : EuclideanSpace ℝ (Fin d)) : IsPolyVel (fun v ↦ fderiv ℝ P v v₀) :=
  isPolyVel_iff_wp.mpr (isWeightPoly_fderiv_const (by simp) (fun _ _ ↦ le_top)
    (isPolyVel_iff_wp.mp hP) v₀)

private lemma norm_cos_smul_add_sin_smul_le (φ : ℝ) (v w : Vel d) :
    ‖Real.cos φ • v + Real.sin φ • w‖ ≤ ‖v‖ + ‖w‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg v) (abs_cos_le_one φ)
  · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg w) (abs_sin_le_one φ)

private lemma contDiff_and_bound_refreshVel (φ : ℝ) (n deg : ℕ) :
    ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] (F : Vel d → G),
      ContDiff ℝ n F →
      (∀ k ≤ n, ∃ C ≥ 0, ∀ v : Vel d, ‖iteratedFDeriv ℝ k F v‖ ≤ C * (1 + ‖v‖) ^ deg) →
      ContDiff ℝ n (fun v : Vel d ↦
        ∫ w : Vel d, F (Real.cos φ • v + Real.sin φ • w) ∂(stdGaussian (Vel d))) ∧
      (∀ k ≤ n, ∃ C ≥ 0, ∀ v : Vel d, ‖iteratedFDeriv ℝ k (fun v' : Vel d ↦
        ∫ w : Vel d, F (Real.cos φ • v' + Real.sin φ • w) ∂(stdGaussian (Vel d))) v‖ ≤
        C * (1 + ‖v‖) ^ deg) := by
  let μ := stdGaussian (Vel d)
  have hwc : ∀ v : Vel d, Continuous fun w : Vel d ↦ Real.cos φ • v + Real.sin φ • w :=
    fun _ ↦ continuous_const.add (continuous_const_smul (Real.sin φ))
  have hintw : Integrable (fun w : Vel d ↦ (1 + ‖w‖) ^ deg) μ :=
    integrable_const_add_norm_pow_stdGaussian d deg zero_le_one
  have hbd0 : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      (F : Vel d → G) {C₀ : ℝ} (hC₀ : 0 ≤ C₀), (∀ v : Vel d, ‖F v‖ ≤ C₀ * (1 + ‖v‖) ^ deg) →
      ∀ v : Vel d, ‖∫ w, F (Real.cos φ • v + Real.sin φ • w) ∂μ‖ ≤
        (C₀ * ∫ w, (1 + ‖w‖) ^ deg ∂μ) * (1 + ‖v‖) ^ deg := by
    intro G _ _ _ F C₀ hC₀ hb₀ v
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ norm_nonneg _) (hintw.const_mul (C₀ * (1 + ‖v‖) ^ deg))
      (ae_of_all _ fun w ↦ (hb₀ _).trans (by
        dsimp only; rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hC₀
        rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ deg
        nlinarith [norm_cos_smul_add_sin_smul_le φ v w, norm_nonneg v, norm_nonneg w]))).trans
      (by rw [integral_const_mul]; exact le_of_eq (by ring)))
  induction n with
  | zero =>
    intro G _ _ _ F hF hbd; obtain ⟨C₀, hC₀, hb₀⟩ := hbd 0 le_rfl
    have hb₀' : ∀ v, ‖F v‖ ≤ C₀ * (1 + ‖v‖) ^ deg := fun v ↦ by simpa using hb₀ v
    refine ⟨contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun v₀ ↦ continuousAt_of_dominated
        (Eventually.of_forall fun v' ↦ (hF.continuous.comp (hwc v')).aestronglyMeasurable)
        (by filter_upwards [Metric.ball_mem_nhds v₀ zero_lt_one] with v' hv'
            filter_upwards with w
            have hd : ‖v' - v₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hv'
            have hv'n : ‖v'‖ ≤ 1 + ‖v₀‖ := by linarith [norm_sub_norm_le v' v₀]
            exact (hb₀' _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
              (by linarith [norm_cos_smul_add_sin_smul_le φ v' w]) _) hC₀))
        ((integrable_const_add_norm_pow_stdGaussian d deg (c := 2 + ‖v₀‖)
          (by positivity)).const_mul C₀)
        (ae_of_all _ fun w ↦ (hF.continuous.comp
          ((continuous_const_smul (Real.cos φ)).add continuous_const)).continuousAt)),
      fun k hk ↦ by
        obtain rfl : k = 0 := Nat.le_zero.mp hk
        exact ⟨C₀ * ∫ w, (1 + ‖w‖) ^ deg ∂μ, mul_nonneg hC₀ (integral_nonneg fun _ ↦ by positivity),
          fun v ↦ by rw [norm_iteratedFDeriv_zero]; exact hbd0 F hC₀ hb₀' v⟩⟩
  | succ n ih =>
    intro G _ _ _ F hF hbd
    have hF1 : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast Nat.le_add_left 1 n)
    obtain ⟨C₀, hC₀, hb₀⟩ := hbd 0 (Nat.zero_le _)
    obtain ⟨C₁, hC₁, hb₁⟩ := hbd 1 (Nat.succ_le_succ (Nat.zero_le n))
    have hb₀' : ∀ v, ‖F v‖ ≤ C₀ * (1 + ‖v‖) ^ deg := fun v ↦ by simpa using hb₀ v
    have hb₁' : ∀ v, ‖fderiv ℝ F v‖ ≤ C₁ * (1 + ‖v‖) ^ deg := fun v ↦ by
      simpa only [norm_iteratedFDeriv_one] using hb₁ v
    let cId : Vel d →L[ℝ] Vel d := (Real.cos φ) • ContinuousLinearMap.id ℝ (Vel d)
    let preL := (ContinuousLinearMap.compL ℝ (Vel d) (Vel d) G).flip cId
    have hderiv : ∀ v₀ : Vel d, HasFDerivAt (fun v ↦ ∫ w, F (Real.cos φ • v + Real.sin φ • w) ∂μ)
        (∫ w, preL (fderiv ℝ F (Real.cos φ • v₀ + Real.sin φ • w)) ∂μ) v₀ := fun v₀ ↦
      hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F' := fun v' w ↦ preL (fderiv ℝ F (Real.cos φ • v' + Real.sin φ • w)))
        (Metric.ball_mem_nhds v₀ zero_lt_one)
        (Eventually.of_forall fun v' ↦ (hF1.continuous.comp (hwc v')).aestronglyMeasurable)
        (((integrable_const_add_norm_pow_stdGaussian d deg (c := 1 + ‖v₀‖)
            (by positivity)).const_mul C₀).mono'
          (hF1.continuous.comp (hwc v₀)).aestronglyMeasurable (ae_of_all _ fun w ↦
            (hb₀' _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
              (by linarith [norm_cos_smul_add_sin_smul_le φ v₀ w]) _) hC₀)))
        ((preL.continuous.comp (hF1.continuous_fderiv one_ne_zero)).comp
          (hwc v₀)).aestronglyMeasurable
        (ae_of_all _ fun w v' hv' ↦ by
          have hd : ‖v' - v₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hv'
          have hv'n : ‖v'‖ ≤ 1 + ‖v₀‖ := by linarith [norm_sub_norm_le v' v₀]
          exact (preL.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (hb₁' _) (norm_nonneg _)).trans
            (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
              (by linarith [norm_cos_smul_add_sin_smul_le φ v' w]) _) (mul_nonneg (norm_nonneg _)
                hC₁))))
        ((integrable_const_add_norm_pow_stdGaussian d deg (c := 2 + ‖v₀‖)
          (by positivity)).const_mul (‖preL‖ * C₁))
        (ae_of_all _ fun w v' _ ↦ (hF1.differentiable one_ne_zero _).hasFDerivAt.comp v'
          (cId.hasFDerivAt.add_const (Real.sin φ • w)))
    have hF_fd : ContDiff ℝ n (fderiv ℝ F) :=
      hF.fderiv_right (by norm_cast : (n : ℕ∞ω) + 1 ≤ ((n + 1 : ℕ) : ℕ∞ω))
    obtain ⟨ih_cd, ih_bd⟩ := ih (fun q ↦ preL (fderiv ℝ F q))
      ((preL.contDiff : ContDiff ℝ n preL).comp hF_fd) (fun k hk ↦ by
        obtain ⟨C, hC, hb⟩ := hbd (k + 1) (Nat.add_le_add_right hk 1)
        refine ⟨‖preL‖ * C, mul_nonneg (norm_nonneg preL) hC, fun v ↦ ?_⟩
        have hc := preL.norm_iteratedFDeriv_comp_left
          (hF_fd.contDiffAt (x := v)) (n := k) (by exact_mod_cast hk)
        rw [norm_iteratedFDeriv_fderiv] at hc
        exact hc.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hb v) (norm_nonneg _)))
    have hfd_eq : fderiv ℝ (fun v ↦ ∫ w, F (Real.cos φ • v + Real.sin φ • w) ∂μ) =
        fun v ↦ ∫ w, preL (fderiv ℝ F (Real.cos φ • v + Real.sin φ • w)) ∂μ :=
      funext fun v ↦ (hderiv v).fderiv
    refine ⟨by rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]; exact
        ⟨fun v ↦ (hderiv v).differentiableAt, fun h ↦ absurd h (by simp), hfd_eq ▸ ih_cd⟩,
      fun k hk ↦ match k with
      | 0 => ⟨C₀ * ∫ w, (1 + ‖w‖) ^ deg ∂μ, mul_nonneg hC₀ (integral_nonneg fun _ ↦ by positivity),
          fun v ↦ by rw [norm_iteratedFDeriv_zero]; exact hbd0 F hC₀ hb₀' v⟩
      | k + 1 => by
          obtain ⟨C, hC, hb⟩ := ih_bd k (Nat.succ_le_succ_iff.mp hk)
          exact ⟨C, hC, fun v ↦ by rw [← norm_iteratedFDeriv_fderiv, hfd_eq]; exact hb v⟩⟩

/-- Velocity refreshment preserves `IsPolyVel`. -/
theorem IsPolyVel.refresh (φ : ℝ) {P : EuclideanSpace ℝ (Fin d) → ℝ} (hP : IsPolyVel P) :
    IsPolyVel (fun v : EuclideanSpace ℝ (Fin d) ↦ ∫ w : EuclideanSpace ℝ (Fin d),
      P (Real.cos φ • v + Real.sin φ • w) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
  choose C deg hC hb using hP.2
  have hstep : ∀ n : ℕ, ContDiff ℝ n (fun v : Vel d ↦ ∫ w : Vel d,
      P (Real.cos φ • v + Real.sin φ • w) ∂(stdGaussian (Vel d))) ∧
      ∃ (K : ℝ) (D : ℕ), 0 ≤ K ∧ ∀ v : Vel d, ‖iteratedFDeriv ℝ n (fun v' : Vel d ↦
        ∫ w : Vel d, P (Real.cos φ • v' + Real.sin φ • w) ∂(stdGaussian (Vel d))) v‖ ≤
        K * (1 + ‖v‖) ^ D := fun n ↦ by
    let D : ℕ := (Finset.range (n + 1)).sup deg
    obtain ⟨hcd, hbd'⟩ := contDiff_and_bound_refreshVel φ n D P
      (hP.1.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))) fun k hk ↦
        ⟨C k, hC k, fun v ↦ (hb k v).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg v))
            (Finset.le_sup (f := deg) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))) (hC k))⟩
    obtain ⟨K, hK, hKn⟩ := hbd' n le_rfl; exact ⟨hcd, K, D, hK, hKn⟩
  exact ⟨contDiff_iff_forall_nat_le.mpr fun n _ ↦ (hstep n).1, fun r ↦ (hstep r).2⟩

/-- Position factor of regularity `C^{nx}` whose derivatives are bounded by powers of
`derivPolyFactor U Q (x, 0)`. -/
def IsDerivPolyX (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (nx : ℕ)
    (a : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ nx a ∧ ∀ r ≤ nx, ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
    ∀ x : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ r a x‖ ≤ C * derivPolyFactor U Q (x, 0) ^ N
/-- Definitional unfolding of `IsDerivPolyX`. -/
theorem isDerivPolyX_def (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (nx : ℕ)
    (a : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsDerivPolyX U Q nx a ↔ ContDiff ℝ nx a ∧ ∀ r ≤ nx, ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
      ∀ x : EuclideanSpace ℝ (Fin d),
        ‖iteratedFDeriv ℝ r a x‖ ≤ C * derivPolyFactor U Q (x, 0) ^ N := Iff.rfl

private lemma isDerivPolyX_iff_wp {U : Fin m → Vel d → ℝ} {Q : Vel d → Matrix (Fin m) (Fin m) ℝ}
    {nx : ℕ} {a : Vel d → ℝ} :
    IsDerivPolyX U Q nx a ↔ IsWeightPoly (fun x ↦ derivPolyFactor U Q (x, 0)) nx a :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun r hr ↦ h2 r (Nat.cast_le.mp hr)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun r hr ↦ h2 r (Nat.cast_le.mpr hr)⟩⟩

/-- Constant position functions satisfy `IsDerivPolyX`. -/
theorem isDerivPolyX_const (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (nx : ℕ) (c : ℝ) :
    IsDerivPolyX U Q nx (fun _ ↦ c) := isDerivPolyX_iff_wp.mpr (isWeightPoly_const _ nx c)

section WithUQ
variable {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}

/-- Monotonicity of `IsDerivPolyX` in the regularity order `nx`. -/
theorem IsDerivPolyX.mono {nx₁ nx₂ : ℕ} (h : nx₁ ≤ nx₂) {a : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha : IsDerivPolyX U Q nx₂ a) : IsDerivPolyX U Q nx₁ a :=
  ⟨ha.1.of_le (by exact_mod_cast h), fun r hr ↦ ha.2 r (hr.trans h)⟩
/-- `IsDerivPolyX` is closed under addition. -/
theorem IsDerivPolyX.add {nx : ℕ} {a₁ a₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : IsDerivPolyX U Q nx a₁) (h₂ : IsDerivPolyX U Q nx a₂) :
    IsDerivPolyX U Q nx (a₁ + a₂) :=
  isDerivPolyX_iff_wp.mpr (isWeightPoly_add (fun x ↦ one_le_derivPolyFactor U Q (x, 0))
    (isDerivPolyX_iff_wp.mp h₁) (isDerivPolyX_iff_wp.mp h₂))
/-- `IsDerivPolyX` is closed under scalar multiplication. -/
theorem IsDerivPolyX.smul {nx : ℕ} (c : ℝ) {a : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha : IsDerivPolyX U Q nx a) : IsDerivPolyX U Q nx (c • a) :=
  isDerivPolyX_iff_wp.mpr (isWeightPoly_smul c (isDerivPolyX_iff_wp.mp ha))
/-- `IsDerivPolyX` is closed under negation. -/
theorem IsDerivPolyX.neg {nx : ℕ} {a : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha : IsDerivPolyX U Q nx a) : IsDerivPolyX U Q nx (-a) := by
  simpa only [neg_one_smul] using ha.smul (-1)
/-- `IsDerivPolyX` is closed under subtraction. -/
theorem IsDerivPolyX.sub {nx : ℕ} {a₁ a₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : IsDerivPolyX U Q nx a₁) (h₂ : IsDerivPolyX U Q nx a₂) :
    IsDerivPolyX U Q nx (a₁ - a₂) := by rw [sub_eq_add_neg]; exact h₁.add h₂.neg
/-- `IsDerivPolyX` is closed under pointwise multiplication. -/
theorem IsDerivPolyX.mul {nx : ℕ} {a₁ a₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : IsDerivPolyX U Q nx a₁) (h₂ : IsDerivPolyX U Q nx a₂) :
    IsDerivPolyX U Q nx (fun x ↦ a₁ x * a₂ x) :=
  isDerivPolyX_iff_wp.mpr (isWeightPoly_mul (fun x ↦ one_le_derivPolyFactor U Q (x, 0))
    (isDerivPolyX_iff_wp.mp h₁) (isDerivPolyX_iff_wp.mp h₂))
/-- Directional derivative along a constant vector maps `IsDerivPolyX U Q (nx + 1)` to
`IsDerivPolyX U Q nx`. -/
theorem IsDerivPolyX.fderiv_const {nx : ℕ} {a : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha : IsDerivPolyX U Q (nx + 1) a) (e : EuclideanSpace ℝ (Fin d)) :
    IsDerivPolyX U Q nx (fun x ↦ fderiv ℝ a x e) :=
  isDerivPolyX_iff_wp.mpr (isWeightPoly_fderiv_const
    (by norm_cast : ((nx : ℕ∞) : ℕ∞ω) + 1 ≤ ((nx + 1 : ℕ) : ℕ∞ω))
    (fun r hr ↦ Nat.cast_le.mpr (Nat.add_le_add_right (Nat.cast_le.mp hr) 1))
    (isDerivPolyX_iff_wp.mp ha) e)
/-- Each switching matrix entry `x ↦ Q x i j` lies in `IsDerivPolyX U Q nx` for `nx ≤ 8`. -/
theorem isDerivPolyX_Q {nx : ℕ} (hnx : nx ≤ 8) {i j : Fin m}
    (hQ : ContDiff ℝ 8 (fun x ↦ Q x i j)) : IsDerivPolyX U Q nx (fun x ↦ Q x i j) :=
  ⟨hQ.of_le (by exact_mod_cast hnx), fun r hr ↦ ⟨1, 1, zero_le_one, fun x ↦ by
    simpa only [one_mul, pow_one] using
      norm_iteratedFDeriv_Q_le_derivPolyFactor U Q (x, 0) (hr.trans hnx) i j⟩⟩
/-- Each potential `U j` lies in `IsDerivPolyX U Q 8` when `U j` is `C⁸`. -/
theorem isDerivPolyX_U (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) {j : Fin m}
    (hU : ContDiff ℝ 8 (U j)) : IsDerivPolyX U Q 8 (U j) :=
  ⟨hU, fun r hr ↦ ⟨1, 1, zero_le_one, fun x ↦ by
    simpa only [one_mul, pow_one] using norm_iteratedFDeriv_U_le_derivPolyFactor U Q (x, 0) hr j⟩⟩

private lemma gradient_apply_eq_fderiv_single {f : Vel d → ℝ} (x : Vel d) (r : Fin d) :
    gradient f x r = fderiv ℝ f x (EuclideanSpace.single r (1 : ℝ)) := by
  rw [show gradient f x r = ⟪EuclideanSpace.single r (1 : ℝ), gradient f x⟫_ℝ by
    rw [← EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_inner],
    real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]

/-- Each coordinate `x ↦ gradient (U j) x r` lies in `IsDerivPolyX U Q 7` when `U j` is `C⁸`. -/
theorem isDerivPolyX_grad_U_coord (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    {j : Fin m} (hU : ContDiff ℝ 8 (U j)) (r : Fin d) :
    IsDerivPolyX U Q 7 (fun x ↦ gradient (U j) x r) := by
  rw [show (fun x ↦ gradient (U j) x r) = fun x ↦ fderiv ℝ (U j) x (EuclideanSpace.single r 1) from
    funext fun x ↦ gradient_apply_eq_fderiv_single x r]
  exact (isDerivPolyX_U Q hU).fderiv_const (EuclideanSpace.single r (1 : ℝ))

end WithUQ

/-- Single Gibbs-weighted polynomial-velocity / derivative-polynomial-position term. -/
def IsGibbsPolyTerm (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (nx : ℕ)
    (f : PhaseSpace d → ℝ) : Prop :=
  ∃ (a P : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin m), IsDerivPolyX U Q nx a ∧ IsPolyVel P ∧
    ∀ p : PhaseSpace d, f p = a p.1 * P p.2 * Real.exp (-U j p.1 - ‖p.2‖ ^ 2 / 2)
/-- Definitional unfolding of `IsGibbsPolyTerm`. -/
theorem isGibbsPolyTerm_def (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (nx : ℕ) (f : PhaseSpace d → ℝ) :
    IsGibbsPolyTerm U Q nx f ↔ ∃ (a P : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin m),
      IsDerivPolyX U Q nx a ∧ IsPolyVel P ∧
        ∀ p : PhaseSpace d, f p = a p.1 * P p.2 * Real.exp (-U j p.1 - ‖p.2‖ ^ 2 / 2) := Iff.rfl

/-- Gibbs-polynomial smooth decay class on `RegimeState d m`: each regime slice is a finite sum
of `IsGibbsPolyTerm` terms. -/
def IsGibbsPolySmooth (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (nx : ℕ)
    (g : RegimeState d m → ℝ) : Prop :=
  ∀ i : Fin m, ∃ L : List (PhaseSpace d → ℝ),
    (∀ f ∈ L, IsGibbsPolyTerm U Q nx f) ∧ ∀ p : PhaseSpace d, g (p, i) = (L.map fun f ↦ f p).sum
/-- Definitional unfolding of `IsGibbsPolySmooth`. -/
theorem isGibbsPolySmooth_def (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (nx : ℕ) (g : RegimeState d m → ℝ) :
    IsGibbsPolySmooth U Q nx g ↔ ∀ i : Fin m, ∃ L : List (PhaseSpace d → ℝ),
      (∀ f ∈ L, IsGibbsPolyTerm U Q nx f) ∧
        ∀ p : PhaseSpace d, g (p, i) = (L.map fun f ↦ f p).sum := Iff.rfl
/-- The zero density belongs to `IsGibbsPolySmooth U Q nx`. -/
theorem isGibbsPolySmooth_zero (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (nx : ℕ) :
    IsGibbsPolySmooth U Q nx 0 := fun _ ↦ ⟨[], by simp, fun _ ↦ by simp⟩

section SmoothClosure
variable {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}

/-- Monotonicity of `IsGibbsPolyTerm` in the regularity order `nx`. -/
theorem IsGibbsPolyTerm.mono {nx₁ nx₂ : ℕ} (h : nx₁ ≤ nx₂) {f : PhaseSpace d → ℝ}
    (hf : IsGibbsPolyTerm U Q nx₂ f) : IsGibbsPolyTerm U Q nx₁ f := by
  obtain ⟨a, P, j, ha, hP, hfeq⟩ := hf; exact ⟨a, P, j, ha.mono h, hP, hfeq⟩
/-- `IsGibbsPolyTerm` is closed under scalar multiplication. -/
theorem IsGibbsPolyTerm.smul {nx : ℕ} (c : ℝ) {f : PhaseSpace d → ℝ}
    (hf : IsGibbsPolyTerm U Q nx f) : IsGibbsPolyTerm U Q nx (fun p ↦ c * f p) := by
  obtain ⟨a, P, j, ha, hP, hfeq⟩ := hf
  exact ⟨c • a, P, j, ha.smul c, hP, fun p ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, hfeq p]; ring⟩
/-- `IsGibbsPolySmooth` is closed under addition. -/
theorem IsGibbsPolySmooth.add {nx : ℕ} {g₁ g₂ : RegimeState d m → ℝ}
    (h₁ : IsGibbsPolySmooth U Q nx g₁) (h₂ : IsGibbsPolySmooth U Q nx g₂) :
    IsGibbsPolySmooth U Q nx (g₁ + g₂) := fun i ↦ by
  obtain ⟨L₁, hL₁, hg₁⟩ := h₁ i; obtain ⟨L₂, hL₂, hg₂⟩ := h₂ i
  exact ⟨L₁ ++ L₂, fun f hf ↦ (List.mem_append.mp hf).elim (hL₁ f) (hL₂ f),
    fun p ↦ by simp [Pi.add_apply, hg₁ p, hg₂ p, List.map_append, List.sum_append]⟩
/-- `IsGibbsPolySmooth` is closed under scalar multiplication. -/
theorem IsGibbsPolySmooth.smul {nx : ℕ} (c : ℝ) {g : RegimeState d m → ℝ}
    (hg : IsGibbsPolySmooth U Q nx g) : IsGibbsPolySmooth U Q nx (c • g) := fun i ↦ by
  obtain ⟨L, hL, hge⟩ := hg i
  refine ⟨L.map (fun f p ↦ c * f p), fun f hf ↦ ?_, fun p ↦ ?_⟩
  · obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf; exact (hL f₀ hf₀).smul c
  · simp only [Pi.smul_apply, smul_eq_mul, hge p, List.map_map, Function.comp_def]
    clear hL hge; induction L with | nil => simp | cons h t ih => simp [mul_add, ih]
/-- `IsGibbsPolySmooth` is closed under negation. -/
theorem IsGibbsPolySmooth.neg {nx : ℕ} {g : RegimeState d m → ℝ}
    (hg : IsGibbsPolySmooth U Q nx g) : IsGibbsPolySmooth U Q nx (-g) := by
  simpa only [neg_one_smul] using hg.smul (-1)
/-- `IsGibbsPolySmooth` is closed under subtraction. -/
theorem IsGibbsPolySmooth.sub {nx : ℕ} {g₁ g₂ : RegimeState d m → ℝ}
    (h₁ : IsGibbsPolySmooth U Q nx g₁) (h₂ : IsGibbsPolySmooth U Q nx g₂) :
    IsGibbsPolySmooth U Q nx (g₁ - g₂) := by rw [sub_eq_add_neg]; exact h₁.add h₂.neg
/-- Monotonicity of `IsGibbsPolySmooth` in the regularity order `nx`. -/
theorem IsGibbsPolySmooth.mono {nx₁ nx₂ : ℕ} (h : nx₁ ≤ nx₂) {g : RegimeState d m → ℝ}
    (hg : IsGibbsPolySmooth U Q nx₂ g) : IsGibbsPolySmooth U Q nx₁ g := fun i ↦ by
  obtain ⟨L, hL, hge⟩ := hg i; exact ⟨L, fun f hf ↦ (hL f hf).mono h, hge⟩
/-- Finite sums preserve `IsGibbsPolySmooth`. -/
theorem isGibbsPolySmooth_finset_sum {ι : Type*} (s : Finset ι) {nx : ℕ}
    {g : ι → RegimeState d m → ℝ} (hg : ∀ r ∈ s, IsGibbsPolySmooth U Q nx (g r)) :
    IsGibbsPolySmooth U Q nx (fun z ↦ ∑ r ∈ s, g r z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [show (fun _ : RegimeState d m ↦ (0 : ℝ)) = 0 from rfl] using
      isGibbsPolySmooth_zero U Q nx
  | insert r s hrs ih =>
    rw [show (fun z ↦ ∑ k ∈ insert r s, g k z) = g r + fun z ↦ ∑ k ∈ s, g k z from
      funext fun z ↦ Finset.sum_insert hrs]
    exact (hg r (Finset.mem_insert_self r s)).add (ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk))

end SmoothClosure

/-- The normalized Boltzmann density `boltzmannDensity U α` belongs to `IsGibbsPolySmooth U Q nx`
for every `nx`. -/
theorem isGibbsPolySmooth_boltzmannDensity (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (α : Fin m → ℝ) (nx : ℕ) :
    IsGibbsPolySmooth U Q nx (boltzmannDensity U α) := fun i ↦
  ⟨[fun p : PhaseSpace d ↦ boltzmannDensity U α (p, i)], fun f hf ↦ by
      rw [List.mem_singleton.mp hf]
      exact ⟨fun _ ↦ α i / partitionZ U α, fun _ ↦ 1, i, isDerivPolyX_const U Q nx _,
        isPolyVel_const 1, fun p ↦ by
          simp [boltzmannDensity_apply, boltzmannUnnorm_apply, div_eq_mul_inv]; ring⟩,
    fun p ↦ by simp⟩

end GibbsPolyClasses

/-! ### 2. Operator Closure, Smoothness, Weighted `L^{1,V}`, and Gradient Integrability -/

section OperatorClosure

variable {d m : ℕ}

private lemma stdGaussian_eq_withDensity_fin :
    stdGaussian (Vel d) = volume.withDensity fun u : Vel d ↦
      ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / 2)) := by
  simpa only [Fintype.card_fin] using (TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin d))

private lemma gaussian_exponent_swap {φ : ℝ} (hsn : Real.sin φ ≠ 0) (v w : Vel d) :
    -‖w‖ ^ 2 / 2 + -‖v - Real.cos φ • w‖ ^ 2 / (2 * Real.sin φ ^ 2) =
      -‖v‖ ^ 2 / 2 + -‖w - Real.cos φ • v‖ ^ 2 / (2 * Real.sin φ ^ 2) := by
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, mul_pow,
    mul_pow, sq_abs, real_inner_smul_right, real_inner_smul_right, real_inner_comm w v]
  have hs2 : 2 * Real.sin φ ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hsn)
  field_simp [hs2]; linear_combination -(‖w‖ ^ 2 - ‖v‖ ^ 2) * Real.sin_sq_add_cos_sq φ

private lemma opRStar_integrand_swap {φ : ℝ} (hsn : Real.sin φ ≠ 0) (u₀ a₀ : ℝ)
    (P : Vel d → ℝ) (v : Vel d) :
    (fun w : Vel d ↦ a₀ * P w * Real.exp (-u₀ - ‖w‖ ^ 2 / 2) *
        Real.exp (-‖v - Real.cos φ • w‖ ^ 2 / (2 * Real.sin φ ^ 2))) =
      fun w ↦ (a₀ * Real.exp (-u₀ - ‖v‖ ^ 2 / 2)) *
        (P w * Real.exp (-‖w - Real.cos φ • v‖ ^ 2 / (2 * Real.sin φ ^ 2))) := funext fun w ↦ by
  have hexp : Real.exp (-u₀ - ‖w‖ ^ 2 / 2) *
      Real.exp (-‖v - Real.cos φ • w‖ ^ 2 / (2 * Real.sin φ ^ 2)) =
      Real.exp (-u₀ - ‖v‖ ^ 2 / 2) *
        Real.exp (-‖w - Real.cos φ • v‖ ^ 2 / (2 * Real.sin φ ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; linarith [gaussian_exponent_swap hsn v w]
  linear_combination (a₀ * P w) * hexp

/-- Exact action of `opRStar` on a Gibbs-weighted velocity function. -/
theorem opRStar_gaussian_mul {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ ≤ Real.pi / 2)
    (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (a P : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin m)
    (p : PhaseSpace d) (i : Fin m) :
    opRStar φ (fun z ↦ a z.1.1 * P z.1.2 * Real.exp (-U j z.1.1 - ‖z.1.2‖ ^ 2 / 2)) (p, i) =
      a p.1 * (∫ w : EuclideanSpace ℝ (Fin d), P (Real.cos φ • p.2 + Real.sin φ • w)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) * Real.exp (-U j p.1 - ‖p.2‖ ^ 2 / 2) := by
  have hsp : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi hφ0 (lt_of_le_of_lt hφpi (by linarith [Real.pi_pos]))
  have hsn : Real.sin φ ≠ 0 := hsp.ne'
  have hshift : ∫ w : Vel d, P w * Real.exp (-‖w - Real.cos φ • p.2‖ ^ 2 / (2 * Real.sin φ ^ 2)) =
      (Real.sin φ) ^ d * ∫ u : Vel d,
        P (Real.cos φ • p.2 + Real.sin φ • u) * Real.exp (-‖u‖ ^ 2 / 2) := by
    have htr := integral_add_right_eq_self (μ := (volume : Measure (Vel d)))
      (fun w ↦ P w * Real.exp (-‖w - Real.cos φ • p.2‖ ^ 2 / (2 * Real.sin φ ^ 2)))
      (Real.cos φ • p.2)
    simp only [add_sub_cancel_right] at htr; rw [← htr]
    have hs := Measure.integral_comp_smul (volume : Measure (Vel d))
      (fun y ↦ P (y + Real.cos φ • p.2) * Real.exp (-‖y‖ ^ 2 / (2 * Real.sin φ ^ 2))) (Real.sin φ)
    rw [finrank_euclideanSpace_fin, smul_eq_mul, abs_inv, abs_of_pos (pow_pos hsp d),
      show (fun u : Vel d ↦ P (Real.sin φ • u + Real.cos φ • p.2) *
          Real.exp (-‖Real.sin φ • u‖ ^ 2 / (2 * Real.sin φ ^ 2))) =
        fun u ↦ P (Real.cos φ • p.2 + Real.sin φ • u) * Real.exp (-‖u‖ ^ 2 / 2) from
        funext fun u ↦ by
          rw [add_comm (Real.sin φ • u), norm_smul, Real.norm_of_nonneg hsp.le, mul_pow,
            show -(Real.sin φ ^ 2 * ‖u‖ ^ 2) / (2 * Real.sin φ ^ 2) = -‖u‖ ^ 2 / 2 by
              field_simp [hsn]]] at hs
    rw [← one_mul (∫ y : Vel d, _), ← mul_inv_cancel₀ (pow_pos hsp d).ne', mul_assoc, ← hs]
  have hstd : (2 * Real.pi) ^ (-(d : ℝ) / 2) * ∫ u : Vel d,
      P (Real.cos φ • p.2 + Real.sin φ • u) * Real.exp (-‖u‖ ^ 2 / 2) =
      ∫ u : Vel d, P (Real.cos φ • p.2 + Real.sin φ • u) ∂(stdGaussian (Vel d)) := by
    rw [stdGaussian_eq_withDensity_fin,
      TauCeti.Probability.integral_withDensity_ofReal
        (by fun_prop : Continuous fun u : Vel d ↦ _).aemeasurable
        (ae_of_all _ fun _ ↦ by positivity), ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by dsimp only; rw [smul_eq_mul]; ring)
  have hsin_cancel : (Real.sin φ) ^ (-(d : ℝ)) * (Real.sin φ) ^ d = 1 := by
    rw [← Real.rpow_natCast (Real.sin φ) d, ← Real.rpow_add hsp, neg_add_cancel, Real.rpow_zero]
  rw [opRStar_apply, opRStar_integrand_swap hsn (U j p.1) (a p.1) P p.2, integral_const_mul, hshift]
  have hr : (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.sin φ ^ (-(d : ℝ)) *
      (a p.1 * Real.exp (-U j p.1 - ‖p.2‖ ^ 2 / 2) * (Real.sin φ ^ d *
        ∫ u : Vel d, P (Real.cos φ • p.2 + Real.sin φ • u) * Real.exp (-‖u‖ ^ 2 / 2))) =
      a p.1 * ((Real.sin φ ^ (-(d : ℝ)) * Real.sin φ ^ d) * ((2 * Real.pi) ^ (-(d : ℝ) / 2) *
        ∫ u : Vel d, P (Real.cos φ • p.2 + Real.sin φ • u) * Real.exp (-‖u‖ ^ 2 / 2))) *
        Real.exp (-U j p.1 - ‖p.2‖ ^ 2 / 2) := by ring
  rw [hr, hsin_cancel, one_mul, hstd]

private lemma list_sum_mul_left {α : Type*} (c : ℝ) (L : List α) (g : α → ℝ) :
    c * (L.map g).sum = (L.map fun a ↦ c * g a).sum := by
  induction L with | nil => simp | cons h t ih => simp [mul_add, ih]
private lemma list_sum_mul_right {α : Type*} (L : List α) (g : α → ℝ) (c : ℝ) :
    (L.map g).sum * c = (L.map fun a ↦ g a * c).sum := by
  induction L with | nil => simp | cons h t ih => simp [add_mul, ih]
private lemma integrable_list_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (L : List (α → ℝ)) (hL : ∀ f ∈ L, Integrable f μ) :
    Integrable (fun x ↦ (L.map fun f ↦ f x).sum) μ := by
  induction L with
  | nil => simp
  | cons h t ih => exact show Integrable (h + fun x ↦ (t.map fun f ↦ f x).sum) μ from
      (hL h List.mem_cons_self).add (ih fun f hf ↦ hL f (List.mem_cons_of_mem h hf))
private lemma integral_list_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (L : List (α → ℝ)) (hL : ∀ f ∈ L, Integrable f μ) :
    ∫ x, (L.map fun f ↦ f x).sum ∂μ = (L.map fun f ↦ ∫ x, f x ∂μ).sum := by
  induction L with
  | nil => simp
  | cons h t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (integral_add (hL h List.mem_cons_self)
      (integrable_list_sum t fun f hf ↦ hL f (List.mem_cons_of_mem h hf))).trans
      (congrArg ((∫ x, h x ∂μ) + ·) (ih fun f hf ↦ hL f (List.mem_cons_of_mem h hf)))
private lemma differentiableAt_list_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : List (E → ℝ)) {x : E} (hL : ∀ f ∈ L, DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y ↦ (L.map fun f ↦ f y).sum) x := by
  induction L with
  | nil => simp
  | cons h t ih => exact show DifferentiableAt ℝ (h + fun y ↦ (t.map fun f ↦ f y).sum) x from
      (hL h List.mem_cons_self).add (ih fun f hf ↦ hL f (List.mem_cons_of_mem h hf))
private lemma gradient_list_sum (L : List (Vel d → ℝ)) {x : Vel d}
    (hL : ∀ f ∈ L, DifferentiableAt ℝ f x) :
    gradient (fun y ↦ (L.map fun f ↦ f y).sum) x = (L.map fun f ↦ gradient f x).sum := by
  induction L with
  | nil => exact congrFun (gradient_fun_const' (F := Vel d) (0 : ℝ)) x
  | cons h t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (TauCeti.gradient_add (hL h List.mem_cons_self)
      (differentiableAt_list_sum t fun f hf ↦ hL f (List.mem_cons_of_mem h hf))).trans
      (congrArg (gradient h x + ·) (ih fun f hf ↦ hL f (List.mem_cons_of_mem h hf)))
private lemma list_sum_coord (xs : List (Vel d)) (r : Fin d) :
    xs.sum r = (xs.map fun v ↦ v r).sum := by
  induction xs with | nil => simp | cons x xs ih => simp [ih]
private lemma euclideanSpace_inner_eq_sum (x y : Vel d) : ⟪x, y⟫_ℝ = ∑ r : Fin d, x r * y r := by
  have hx : x = ∑ r : Fin d, x r • EuclideanSpace.single r (1 : ℝ) :=
    ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' x).symm.trans (Finset.sum_congr rfl fun r _ ↦ by
      rw [EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_apply])
  conv_lhs => rw [hx]
  rw [sum_inner]; exact Finset.sum_congr rfl fun r _ ↦ by
    rw [real_inner_smul_left, ← EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_inner]

variable {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}

private lemma integrable_opRStar_kernel_term {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ ≤ Real.pi / 2)
    {nx : ℕ} {f : PhaseSpace d → ℝ} (hf : IsGibbsPolyTerm U Q nx f) (p : PhaseSpace d) :
    Integrable (fun w : Vel d ↦
      f (p.1, w) * Real.exp (-‖p.2 - Real.cos φ • w‖ ^ 2 / (2 * Real.sin φ ^ 2))) volume := by
  obtain ⟨a, P, j, _, hP, hfeq⟩ := hf; obtain ⟨C, deg, hC, hb⟩ := hP.2 0
  have hsp : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi hφ0 (lt_of_le_of_lt hφpi (by linarith [Real.pi_pos]))
  rw [show (fun w : Vel d ↦ f (p.1, w) *
        Real.exp (-‖p.2 - Real.cos φ • w‖ ^ 2 / (2 * Real.sin φ ^ 2))) =
      fun w ↦ a p.1 * P w * Real.exp (-U j p.1 - ‖w‖ ^ 2 / 2) *
        Real.exp (-‖p.2 - Real.cos φ • w‖ ^ 2 / (2 * Real.sin φ ^ 2)) from
      funext fun w ↦ by rw [hfeq (p.1, w)],
    opRStar_integrand_swap hsp.ne' (U j p.1) (a p.1) P p.2]
  refine Integrable.const_mul ?_ _
  have hstd_int : Integrable (fun u : Vel d ↦ P (Real.cos φ • p.2 + Real.sin φ • u))
      (stdGaussian (Vel d)) :=
    ((integrable_const_add_norm_pow_stdGaussian d deg (c := 1 + ‖p.2‖)
      (by positivity)).const_mul C).mono'
      (hP.1.continuous.comp
        (continuous_const.add (continuous_const_smul (Real.sin φ)))).aestronglyMeasurable
      (ae_of_all _ fun u ↦ by
        have h0 := hb (Real.cos φ • p.2 + Real.sin φ • u); rw [norm_iteratedFDeriv_zero] at h0
        exact h0.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (by linarith [norm_cos_smul_add_sin_smul_le φ p.2 u]) deg) hC))
  have hvol_u : Integrable (fun u : Vel d ↦
      P (Real.cos φ • p.2 + Real.sin φ • u) * Real.exp (-‖u‖ ^ 2 / 2)) volume := by
    rw [stdGaussian_eq_withDensity_fin] at hstd_int
    have hwd := (integrable_withDensity_iff_integrable_smul₀'
      (ENNReal.continuous_ofReal.comp (continuous_const.mul
        (Real.continuous_exp.comp (((continuous_norm.pow 2).neg).div_const 2)))).aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp hstd_int
    exact (hwd.smul ((2 * Real.pi) ^ ((d : ℝ) / 2))).congr (ae_of_all _ fun u ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, Pi.mul_apply, Pi.neg_apply,
        Pi.pow_apply, ENNReal.toReal_ofReal (show 0 ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) *
          Real.exp (-‖u‖ ^ 2 / 2) by positivity)]
      have h2pi : (2 * Real.pi) ^ ((d : ℝ) / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add (by positivity), show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring,
          Real.rpow_zero]
      linear_combination (P (Real.cos φ • p.2 + Real.sin φ • u) * Real.exp (-‖u‖ ^ 2 / 2)) * h2pi)
  have hvol_y : Integrable (fun y : Vel d ↦
      P (Real.cos φ • p.2 + y) * Real.exp (-‖y‖ ^ 2 / (2 * Real.sin φ ^ 2))) volume :=
    (hvol_u.comp_smul (inv_ne_zero hsp.ne')).congr (ae_of_all _ fun y ↦ by
      dsimp only
      rw [smul_smul, mul_inv_cancel₀ hsp.ne', one_smul, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hsp, mul_pow, inv_pow]; congr 2; field_simp [hsp.ne'])
  exact (hvol_y.comp_sub_right (Real.cos φ • p.2)).congr (ae_of_all _ fun w ↦ by
    dsimp only; rw [add_sub_cancel])

/-- Integrability of the `opRStar` Gaussian kernel slice for `g ∈ IsGibbsPolySmooth`. -/
theorem integrable_opRStar_kernel_of_isGibbsPolySmooth {φ : ℝ} (hφ0 : 0 < φ)
    (hφpi : φ ≤ Real.pi / 2) {nx : ℕ} {g : RegimeState d m → ℝ}
    (hg : IsGibbsPolySmooth U Q nx g) (p : PhaseSpace d) (i : Fin m) :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      g ((p.1, w), i) * Real.exp (-‖p.2 - Real.cos φ • w‖ ^ 2 / (2 * Real.sin φ ^ 2))) volume := by
  obtain ⟨L, hL, hge⟩ := hg i
  rw [show (fun w : Vel d ↦ g ((p.1, w), i) *
        Real.exp (-‖p.2 - Real.cos φ • w‖ ^ 2 / (2 * Real.sin φ ^ 2))) =
      fun w ↦ ((L.map fun f w' ↦ f (p.1, w') *
        Real.exp (-‖p.2 - Real.cos φ • w'‖ ^ 2 / (2 * Real.sin φ ^ 2))).map fun h ↦ h w).sum from
    funext fun w ↦ by rw [hge (p.1, w), list_sum_mul_right, List.map_map]; rfl]
  exact integrable_list_sum _ fun h hh ↦ by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hh
    exact integrable_opRStar_kernel_term hφ0 hφpi (hL f hf) p

/-- `opSStar` preserves `IsGibbsPolySmooth U Q nx` when `nx ≤ 8` and `Q` is `C⁸`. -/
theorem IsGibbsPolySmooth.opSStar {nx : ℕ} {g : RegimeState d m → ℝ}
    (hg : IsGibbsPolySmooth U Q nx g) (hnx : nx ≤ 8)
    (hQ : ∀ i j, ContDiff ℝ 8 (fun x ↦ Q x i j)) :
    IsGibbsPolySmooth U Q nx (Papers.arxiv_2606_13234.opSStar Q g) := by
  rw [show Papers.arxiv_2606_13234.opSStar Q g =
      fun z ↦ ∑ j : Fin m, Q z.1.1 j z.2 * g (z.1, j) from funext fun z ↦ opSStar_def Q g z]
  refine isGibbsPolySmooth_finset_sum Finset.univ fun j _ i ↦ ?_
  obtain ⟨L, hL, hge⟩ := hg j
  refine ⟨L.map (fun f p ↦ Q p.1 j i * f p), fun f hf ↦ ?_,
    fun p ↦ by dsimp only; rw [hge p, list_sum_mul_left, List.map_map]; rfl⟩
  obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf; obtain ⟨a, P, k, ha, hP, hfeq⟩ := hL f₀ hf₀
  exact ⟨fun x ↦ Q x j i * a x, P, k, (isDerivPolyX_Q hnx (hQ j i)).mul ha, hP,
    fun p ↦ by dsimp only; rw [hfeq p]; ring⟩

private lemma differentiableAt_vel_term {nx : ℕ} {f : PhaseSpace d → ℝ}
    (hf : IsGibbsPolyTerm U Q nx f) (p : PhaseSpace d) :
    DifferentiableAt ℝ (fun w ↦ f (p.1, w)) p.2 := by
  obtain ⟨a, P, j, _, hP, hfeq⟩ := hf
  rw [show (fun w ↦ f (p.1, w)) = fun w ↦ (a p.1 * P w) * Real.exp (-U j p.1 - ‖w‖ ^ 2 / 2) from
    funext fun w ↦ hfeq (p.1, w)]
  exact ((hP.1.differentiable (by simp) p.2).const_mul (a p.1)).mul
    (((contDiff_const.sub ((contDiff_norm_sq ℝ).div_const 2)).exp :
      ContDiff ℝ 1 _).differentiable one_ne_zero p.2)

/-- Velocity-slice differentiability for `g ∈ IsGibbsPolySmooth`. -/
theorem differentiableAt_vel_of_isGibbsPolySmooth {nx : ℕ} {g : RegimeState d m → ℝ}
    (hg : IsGibbsPolySmooth U Q nx g) (p : PhaseSpace d) (i : Fin m) :
    DifferentiableAt ℝ (fun w ↦ g ((p.1, w), i)) p.2 := by
  obtain ⟨L, hL, hge⟩ := hg i
  rw [show (fun w ↦ g ((p.1, w), i)) =
      fun w ↦ ((L.map fun f w' ↦ f (p.1, w')).map fun h ↦ h w).sum from
    funext fun w ↦ by rw [hge (p.1, w), List.map_map]; rfl]
  exact differentiableAt_list_sum _ fun h hh ↦ by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hh; exact differentiableAt_vel_term (hL f hf) p

private lemma gradient_vel_term_coord {a P : Vel d → ℝ} (hP : IsPolyVel P) (u₀ : ℝ)
    (x v : Vel d) (r : Fin d) :
    gradient (fun w ↦ a x * P w * Real.exp (-u₀ - ‖w‖ ^ 2 / 2)) v r =
      a x * (fderiv ℝ P v (EuclideanSpace.single r 1) - v r * P v) *
        Real.exp (-u₀ - ‖v‖ ^ 2 / 2) := by
  have hdE : HasFDerivAt (fun w : Vel d ↦ Real.exp (-u₀ - ‖w‖ ^ 2 / 2))
      (InnerProductSpace.toDual ℝ (Vel d) ((-Real.exp (-u₀ - ‖v‖ ^ 2 / 2)) • v)) v := by
    have hg2 := ((Real.hasDerivAt_exp _).comp_hasGradientAt
      (TauCeti.hasGradientAt_mul_norm_sq_add (-1 : ℝ) (-u₀) v)).hasFDerivAt
    rwa [show (Real.exp ∘ fun w : Vel d ↦ (-1 : ℝ) / 2 * ‖w‖ ^ 2 + -u₀) =
          fun w ↦ Real.exp (-u₀ - ‖w‖ ^ 2 / 2) from
        funext fun w ↦ by dsimp only [Function.comp_apply]; congr 1; ring,
      show Real.exp ((-1 : ℝ) / 2 * ‖v‖ ^ 2 + -u₀) • (-1 : ℝ) • v =
          (-Real.exp (-u₀ - ‖v‖ ^ 2 / 2)) • v from by
        rw [smul_smul]; congr 1
        rw [show (-1 : ℝ) / 2 * ‖v‖ ^ 2 + -u₀ = -u₀ - ‖v‖ ^ 2 / 2 by ring]; ring] at hg2
  rw [gradient_apply_eq_fderiv_single,
    show (fun w ↦ a x * P w * Real.exp (-u₀ - ‖w‖ ^ 2 / 2)) =
      (fun w ↦ a x * P w) * fun w ↦ Real.exp (-u₀ - ‖w‖ ^ 2 / 2) from rfl,
    (((hP.1.differentiable (by simp) v).hasFDerivAt.const_mul (a x)).mul hdE).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
    show ⟪v, EuclideanSpace.single r (1 : ℝ)⟫_ℝ = v r by
      rw [real_inner_comm, ← EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_inner]]; ring

/-- `opBStar` maps `IsGibbsPolySmooth U Q nx` into `IsGibbsPolySmooth U Q (min nx 7)` when all
potentials `U i` are `C⁸`. -/
theorem IsGibbsPolySmooth.opBStar {nx : ℕ} {g : RegimeState d m → ℝ}
    (hg : IsGibbsPolySmooth U Q nx g) (hU : ∀ i, ContDiff ℝ 8 (U i)) :
    IsGibbsPolySmooth U Q (min nx 7) (Papers.arxiv_2606_13234.opBStar U g) := by
  rw [show Papers.arxiv_2606_13234.opBStar U g = fun z ↦ ∑ r : Fin d,
      gradient (U z.2) z.1.1 r * gradient (fun w ↦ g ((z.1.1, w), z.2)) z.1.2 r from
    funext fun ⟨p, i⟩ ↦ by rw [opBStar_apply, euclideanSpace_inner_eq_sum]]
  refine isGibbsPolySmooth_finset_sum Finset.univ fun r _ i ↦ ?_
  obtain ⟨L, hL, hge⟩ := hg i
  refine ⟨L.map (fun f p ↦ gradient (U i) p.1 r * gradient (fun w ↦ f (p.1, w)) p.2 r),
    fun f hf ↦ ?_, fun p ↦ ?_⟩
  · obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf; obtain ⟨a, P, j, ha, hP, hfeq⟩ := hL f₀ hf₀
    refine ⟨fun x ↦ gradient (U i) x r * a x,
      fun v ↦ fderiv ℝ P v (EuclideanSpace.single r 1) - v r * P v, j,
      ((isDerivPolyX_grad_U_coord Q (hU i) r).mono (min_le_right nx 7)).mul
        (ha.mono (min_le_left nx 7)),
      (hP.fderiv_const (EuclideanSpace.single r 1)).sub ((isPolyVel_coord r).mul hP), fun p ↦ by
        dsimp only
        rw [show (fun w ↦ f₀ (p.1, w)) = fun w ↦ a p.1 * P w * Real.exp (-U j p.1 - ‖w‖ ^ 2 / 2)
            from funext fun w ↦ hfeq (p.1, w), gradient_vel_term_coord hP (U j p.1) p.1 p.2 r]
        ring⟩
  · dsimp only
    rw [show gradient (fun w ↦ g ((p.1, w), i)) p.2 =
        (L.map fun f ↦ gradient (fun w ↦ f (p.1, w)) p.2).sum from by
      rw [show (fun w ↦ g ((p.1, w), i)) =
          fun w ↦ ((L.map fun f w' ↦ f (p.1, w')).map fun h ↦ h w).sum from
        funext fun w ↦ by rw [hge (p.1, w), List.map_map]; rfl,
        gradient_list_sum _ fun h hh ↦ by
          obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hh; exact differentiableAt_vel_term (hL f hf) p,
        List.map_map]; rfl, list_sum_coord, list_sum_mul_left, List.map_map, List.map_map]; rfl

private lemma differentiableAt_pos_term {nx : ℕ} (hU : ∀ j, ContDiff ℝ 8 (U j))
    {f : PhaseSpace d → ℝ} (hf : IsGibbsPolyTerm U Q (nx + 1) f) (p : PhaseSpace d) :
    DifferentiableAt ℝ (fun y ↦ f (y, p.2)) p.1 := by
  obtain ⟨a, P, j, ha, _, hfeq⟩ := hf
  rw [show (fun y ↦ f (y, p.2)) =
      fun y ↦ (a y * P p.2) * Real.exp (-U j y - ‖p.2‖ ^ 2 / 2) from funext fun y ↦ hfeq (y, p.2)]
  exact ((ha.1.differentiable (by simp) p.1).mul_const (P p.2)).mul
    ((((hU j).differentiable (by simp) p.1).neg).sub_const _).exp

/-- Position-slice differentiability for `g ∈ IsGibbsPolySmooth U Q (nx + 1)`. -/
theorem differentiableAt_pos_of_isGibbsPolySmooth {nx : ℕ} (hU : ∀ j, ContDiff ℝ 8 (U j))
    {g : RegimeState d m → ℝ} (hg : IsGibbsPolySmooth U Q (nx + 1) g) (p : PhaseSpace d)
    (i : Fin m) : DifferentiableAt ℝ (fun y ↦ g ((y, p.2), i)) p.1 := by
  obtain ⟨L, hL, hge⟩ := hg i
  rw [show (fun y ↦ g ((y, p.2), i)) =
      fun y ↦ ((L.map fun f y' ↦ f (y', p.2)).map fun h ↦ h y).sum from
    funext fun y ↦ by rw [hge (y, p.2), List.map_map]; rfl]
  exact differentiableAt_list_sum _ fun h hh ↦ by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hh; exact differentiableAt_pos_term hU (hL f hf) p

private lemma gradient_pos_term_coord {U₀ a P : Vel d → ℝ}
    (hU₀ : Differentiable ℝ U₀) (ha : Differentiable ℝ a) (x v : Vel d) (r : Fin d) :
    gradient (fun y ↦ a y * P v * Real.exp (-U₀ y - ‖v‖ ^ 2 / 2)) x r =
      (fderiv ℝ a x (EuclideanSpace.single r 1) - a x * gradient U₀ x r) *
        P v * Real.exp (-U₀ x - ‖v‖ ^ 2 / 2) := by
  have hdU : HasFDerivAt (fun y ↦ -U₀ y - ‖v‖ ^ 2 / 2) (-(fderiv ℝ U₀ x)) x :=
    (hU₀ x).hasFDerivAt.neg.sub_const _
  rw [gradient_apply_eq_fderiv_single,
    show (fun y ↦ a y * P v * Real.exp (-U₀ y - ‖v‖ ^ 2 / 2)) =
      (fun y ↦ a y * P v) * fun y ↦ Real.exp (-U₀ y - ‖v‖ ^ 2 / 2) from rfl,
    (((ha x).hasFDerivAt.mul_const (P v)).mul hdU.exp).fderiv]
  simp only [add_apply, smul_apply, neg_apply, smul_eq_mul]
  rw [← gradient_apply_eq_fderiv_single x r]; ring

/-- Position partial derivatives map `IsGibbsPolySmooth U Q (nx + 1)` into
`IsGibbsPolySmooth U Q nx` when `nx ≤ 7` and `U` is `C⁸`. -/
theorem IsGibbsPolySmooth.grad_x_coord {nx : ℕ} {g : RegimeState d m → ℝ}
    (hg : IsGibbsPolySmooth U Q (nx + 1) g) (hnx : nx ≤ 7) (hU : ∀ i, ContDiff ℝ 8 (U i))
    (r : Fin d) :
    IsGibbsPolySmooth U Q nx (fun z ↦ gradient (fun y ↦ g ((y, z.1.2), z.2)) z.1.1 r) := by
  intro i; obtain ⟨L, hL, hge⟩ := hg i
  refine ⟨L.map (fun f p ↦ gradient (fun y ↦ f (y, p.2)) p.1 r), fun f hf ↦ ?_, fun p ↦ ?_⟩
  · obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf; obtain ⟨a, P, j, ha, hP, hfeq⟩ := hL f₀ hf₀
    refine ⟨fun x ↦ fderiv ℝ a x (EuclideanSpace.single r 1) - a x * gradient (U j) x r, P, j,
      (ha.fderiv_const (EuclideanSpace.single r 1)).sub
        ((ha.mono (Nat.le_succ nx)).mul ((isDerivPolyX_grad_U_coord Q (hU j) r).mono hnx)),
      hP, fun p ↦ by
        dsimp only
        rw [show (fun y ↦ f₀ (y, p.2)) = fun y ↦ a y * P p.2 * Real.exp (-U j y - ‖p.2‖ ^ 2 / 2)
            from funext fun y ↦ hfeq (y, p.2),
          gradient_pos_term_coord ((hU j).differentiable (by simp))
            (ha.1.differentiable (by simp)) p.1 p.2 r]⟩
  · dsimp only
    rw [show gradient (fun y ↦ g ((y, p.2), i)) p.1 =
        (L.map fun f ↦ gradient (fun y ↦ f (y, p.2)) p.1).sum from by
      rw [show (fun y ↦ g ((y, p.2), i)) =
          fun y ↦ ((L.map fun f y' ↦ f (y', p.2)).map fun h ↦ h y).sum from
        funext fun y ↦ by rw [hge (y, p.2), List.map_map]; rfl,
        gradient_list_sum _ fun h hh ↦ by
          obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hh; exact differentiableAt_pos_term hU (hL f hf) p,
        List.map_map]; rfl, list_sum_coord, List.map_map, List.map_map]; rfl

/-- `opRStar` preserves `IsGibbsPolySmooth U Q nx` for `0 < φ ≤ π / 2`. -/
theorem IsGibbsPolySmooth.opRStar {nx : ℕ} {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ ≤ Real.pi / 2)
    {g : RegimeState d m → ℝ} (hg : IsGibbsPolySmooth U Q nx g) :
    IsGibbsPolySmooth U Q nx (Papers.arxiv_2606_13234.opRStar φ g) := by
  intro i; obtain ⟨L, hL, hge⟩ := hg i
  refine ⟨L.map (fun f p ↦ Papers.arxiv_2606_13234.opRStar φ (fun z ↦ f z.1) (p, i)),
    fun f hf ↦ ?_, fun p ↦ ?_⟩
  · obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf; obtain ⟨a, P, j, ha, hP, hfeq⟩ := hL f₀ hf₀
    refine ⟨a, fun v ↦ ∫ w : Vel d, P (Real.cos φ • v + Real.sin φ • w) ∂(stdGaussian (Vel d)),
      j, ha, hP.refresh φ, fun p ↦ by
        dsimp only
        rw [show (fun z : RegimeState d m ↦ f₀ z.1) =
            fun z ↦ a z.1.1 * P z.1.2 * Real.exp (-U j z.1.1 - ‖z.1.2‖ ^ 2 / 2) from
          funext fun z ↦ hfeq z.1]
        exact opRStar_gaussian_mul hφ0 hφpi U a P j p i⟩
  · rw [opRStar_apply, show ∫ w : Vel d, g ((p.1, w), i) *
        Real.exp (-‖p.2 - Real.cos φ • w‖ ^ 2 / (2 * Real.sin φ ^ 2)) =
        (L.map fun f ↦ ∫ w : Vel d, f (p.1, w) *
          Real.exp (-‖p.2 - Real.cos φ • w‖ ^ 2 / (2 * Real.sin φ ^ 2))).sum from by
      rw [show (fun w : Vel d ↦ g ((p.1, w), i) *
            Real.exp (-‖p.2 - Real.cos φ • w‖ ^ 2 / (2 * Real.sin φ ^ 2))) =
          fun w ↦ ((L.map fun f w' ↦ f (p.1, w') *
            Real.exp (-‖p.2 - Real.cos φ • w'‖ ^ 2 / (2 * Real.sin φ ^ 2))).map fun h ↦ h w).sum
        from funext fun w ↦ by rw [hge (p.1, w), list_sum_mul_right, List.map_map]; rfl,
        integral_list_sum _ fun h hh ↦ by
          obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hh
          exact integrable_opRStar_kernel_term hφ0 hφpi (hL f hf) p, List.map_map]; rfl,
      list_sum_mul_left, List.map_map]; rfl

/-- `opEStar` maps `IsGibbsPolySmooth U Q (nx + 1)` into `IsGibbsPolySmooth U Q nx` for `nx ≤ 7`,
`C⁸` potentials `U`, and `0 < φ ≤ π / 2`. -/
theorem IsGibbsPolySmooth.opEStar {nx : ℕ} {φ lam : ℝ} {g : RegimeState d m → ℝ}
    (hg : IsGibbsPolySmooth U Q (nx + 1) g) (hnx : nx ≤ 7) (hU : ∀ i, ContDiff ℝ 8 (U i))
    (hφ0 : 0 < φ) (hφpi : φ ≤ Real.pi / 2) :
    IsGibbsPolySmooth U Q nx (Papers.arxiv_2606_13234.opEStar φ lam g) := by
  rw [show Papers.arxiv_2606_13234.opEStar φ lam g =
      (fun z ↦ ∑ r : Fin d, (-(z.1.2 r)) * gradient (fun y ↦ g ((y, z.1.2), z.2)) z.1.1 r) +
      lam • (Papers.arxiv_2606_13234.opRStar φ g - g) from funext fun ⟨p, i⟩ ↦ by
    simp only [opEStar_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      euclideanSpace_inner_eq_sum, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun r _ ↦ by ring]
  refine (isGibbsPolySmooth_finset_sum Finset.univ fun r _ i ↦ ?_).add
    (((hg.mono (Nat.le_succ nx)).opRStar hφ0 hφpi).sub (hg.mono (Nat.le_succ nx)) |>.smul lam)
  obtain ⟨L, hL, hge⟩ := hg.grad_x_coord hnx hU r i
  refine ⟨L.map (fun f p ↦ (-(p.2 r)) * f p), fun f hf ↦ ?_, fun p ↦ by
    have hgep := hge p; dsimp only at hgep ⊢; rw [hgep, list_sum_mul_left, List.map_map]; rfl⟩
  obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf; obtain ⟨a, P, j, ha, hP, hfeq⟩ := hL f₀ hf₀
  exact ⟨a, fun v ↦ (-(v r)) * P v, j, ha, (isPolyVel_coord r).neg.mul hP,
    fun p ↦ by dsimp only; rw [hfeq p]; ring⟩

/-- `opAStar` maps `IsGibbsPolySmooth U Q (nx + 1)` into `IsGibbsPolySmooth U Q nx` for `nx ≤ 7`,
`C⁸` potentials `U` and switching rates `Q`, and `0 < φ ≤ π / 2`. -/
theorem IsGibbsPolySmooth.opAStar {nx : ℕ} {φ lam : ℝ} {g : RegimeState d m → ℝ}
    (hg : IsGibbsPolySmooth U Q (nx + 1) g) (hnx : nx ≤ 7) (hU : ∀ i, ContDiff ℝ 8 (U i))
    (hQ : ∀ i j, ContDiff ℝ 8 (fun x ↦ Q x i j)) (hφ0 : 0 < φ) (hφpi : φ ≤ Real.pi / 2) :
    IsGibbsPolySmooth U Q nx (Papers.arxiv_2606_13234.opAStar U Q φ lam g) := by
  rw [show Papers.arxiv_2606_13234.opAStar U Q φ lam g = Papers.arxiv_2606_13234.opBStar U g +
      Papers.arxiv_2606_13234.opEStar φ lam g + Papers.arxiv_2606_13234.opSStar Q g from
    funext fun z ↦ opAStar_def U Q φ lam g z]
  exact (((hg.opBStar hU).mono (le_min (Nat.le_succ nx) hnx)).add
    (hg.opEStar hnx hU hφ0 hφpi)).add ((hg.mono (Nat.le_succ nx)).opSStar (by omega) hQ)

/-- `opSStar_cal` maps `IsGibbsPolySmooth U Q (nx + 2)` into `IsGibbsPolySmooth U Q nx` when
`nx ≤ 5`, `U` and `Q` are `C⁸`, and `0 < φ ≤ π / 2`. -/
theorem IsGibbsPolySmooth.opSStar_cal {nx : ℕ} {φ lam : ℝ} {g : RegimeState d m → ℝ}
    (hg : IsGibbsPolySmooth U Q (nx + 2) g) (hnx : nx ≤ 5) (hU : ∀ i, ContDiff ℝ 8 (U i))
    (hQ : ∀ i j, ContDiff ℝ 8 (fun x ↦ Q x i j)) (hφ0 : 0 < φ) (hφpi : φ ≤ Real.pi / 2) :
    IsGibbsPolySmooth U Q nx (Papers.arxiv_2606_13234.opSStar_cal U Q φ lam g) := by
  let B := Papers.arxiv_2606_13234.opBStar U
  let E := Papers.arxiv_2606_13234.opEStar (d := d) (m := m) φ lam
  have hB : ∀ {k f}, k ≤ 7 → IsGibbsPolySmooth U Q k f → IsGibbsPolySmooth U Q k (B f) :=
    fun hk hf ↦ (hf.opBStar hU).mono (le_min le_rfl hk)
  have hE : ∀ {k f}, k ≤ 7 → IsGibbsPolySmooth U Q (k + 1) f → IsGibbsPolySmooth U Q k (E f) :=
    fun hk hf ↦ hf.opEStar hk hU hφ0 hφpi
  have hcomm01 : ∀ {X Y : (RegimeState d m → ℝ) → (RegimeState d m → ℝ)} {k f}, k ≤ 5 →
      (∀ {j h}, j ≤ 7 → IsGibbsPolySmooth U Q j h → IsGibbsPolySmooth U Q j (X h)) →
      (∀ {j h}, j ≤ 7 → IsGibbsPolySmooth U Q (j + 1) h → IsGibbsPolySmooth U Q j (Y h)) →
      IsGibbsPolySmooth U Q (k + 2) f →
      IsGibbsPolySmooth U Q k (commOp X (commOp X Y) f) ∧
        IsGibbsPolySmooth U Q k (commOp Y (commOp Y X) f) := fun {X Y k f} hk hX hY hf ↦
    have hf1 := hf.mono (Nat.le_succ (k + 1))
    ⟨(hX (by omega) ((hX (by omega) (hY (by omega) hf1)).sub
        (hY (by omega) (hX (by omega) hf1)))).sub
      ((hX (by omega) (hY (by omega) (hX (by omega) hf1))).sub
        (hY (by omega) (hX (by omega) (hX (by omega) hf1)))),
      (hY (by omega) ((hY (by omega) (hX (by omega) hf)).sub
        (hX (by omega) (hY (by omega) hf)))).sub
      ((hY (by omega) (hX (by omega) (hY (by omega) hf))).sub
        (hX (by omega) (hY (by omega) (hY (by omega) hf))))⟩
  have ⟨h1, h2⟩ := hcomm01 hnx hB hE hg
  have ⟨h4, h3⟩ := hcomm01 hnx (fun hk hf ↦ hf.opSStar (by omega) hQ)
    (fun hk hf ↦ (hB hk (hf.mono (Nat.le_succ _))).add (hE hk hf)) hg
  rw [opSStar_cal_def]; exact (((h1.smul _).sub (h2.smul _)).add (h3.smul _)).sub (h4.smul _)

/-- Every slice of a function in `IsGibbsPolySmooth U Q nx` is `C^{nx}` when `nx ≤ 8` and `U` is
`C⁸`. -/
theorem IsGibbsPolySmooth.contDiff_slice {nx : ℕ} {g : RegimeState d m → ℝ}
    (hg : IsGibbsPolySmooth U Q nx g) (hnx : nx ≤ 8) (hU : ∀ i, ContDiff ℝ 8 (U i)) (i : Fin m) :
    ContDiff ℝ nx (fun p : PhaseSpace d ↦ g (p, i)) := by
  obtain ⟨L, hL, hge⟩ := hg i
  rw [show (fun p : PhaseSpace d ↦ g (p, i)) = fun p ↦ (L.map fun f ↦ f p).sum from
    funext fun p ↦ hge p]; clear hge
  induction L with
  | nil => simpa using (contDiff_const : ContDiff ℝ nx (fun _ : PhaseSpace d ↦ (0 : ℝ)))
  | cons h t ih =>
    simp only [List.map_cons, List.sum_cons]
    refine ContDiff.add ?_ (ih fun f hf ↦ hL f (List.mem_cons_of_mem h hf))
    obtain ⟨a, P, j, ha, hP, hfeq⟩ := hL h List.mem_cons_self
    rw [show h = fun p : PhaseSpace d ↦ a p.1 * P p.2 * Real.exp (-U j p.1 - ‖p.2‖ ^ 2 / 2) from
      funext hfeq]
    exact ((ha.1.comp contDiff_fst).mul
      ((hP.1.of_le (by exact_mod_cast (le_top : (nx : ℕ∞) ≤ ⊤))).comp contDiff_snd)).mul
      ((((((hU j).of_le (by exact_mod_cast hnx)).comp contDiff_fst).neg).sub
        (((contDiff_norm_sq ℝ).comp contDiff_snd).div_const 2)).exp)

private lemma derivPolyFactor_fst_zero_le (p : PhaseSpace d) :
    derivPolyFactor U Q (p.1, 0) ≤ derivPolyFactor U Q p := by
  rw [derivPolyFactor_def, derivPolyFactor_def]; simp only [norm_zero, add_zero]
  linarith [norm_nonneg p.2]
private lemma one_add_norm_snd_le_derivPolyFactor (p : PhaseSpace d) :
    1 + ‖p.2‖ ≤ derivPolyFactor U Q p := by
  rw [derivPolyFactor_def]
  have hsum : 0 ≤ ∑ k ∈ Finset.range 9,
      ((∑ j : Fin m, ‖iteratedFDeriv ℝ k (U j) p.1‖) +
        ∑ a : Fin m, ∑ b : Fin m, ‖iteratedFDeriv ℝ k (fun x ↦ Q x a b) p.1‖) :=
    Finset.sum_nonneg fun _ _ ↦ add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  linarith [norm_nonneg p.1]

/-- Every function in `IsGibbsPolySmooth U Q nx` belongs to `InL1V (lyapunovQuad a b c)` under
`IsAssumption3 U Q a b c` and positive-definiteness of `lyapunovQuad a b c`. -/
theorem IsGibbsPolySmooth.inL1V {nx : ℕ} {a b c : ℝ} {g : RegimeState d m → ℝ}
    (hg : IsGibbsPolySmooth U Q nx g) (h3 : IsAssumption3 U Q a b c) (ha : 0 < a) (hb : 0 < b)
    (hdisc : c ^ 2 / 4 < a * b) : InL1V (lyapunovQuad a b c) g := by
  rw [inL1V_iff]; intro i; obtain ⟨L, hL, hge⟩ := hg i
  have hdom : Integrable (fun p : PhaseSpace d ↦
      ((L.map fun f q ↦ |f q| * (1 + lyapunovQuad a b c q)).map fun h ↦ h p).sum) volume := by
    refine integrable_list_sum _ fun h hh ↦ ?_
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hh; obtain ⟨a₀, P, j, ha₀, hP, hfeq⟩ := hL f hf
    obtain ⟨C_a, N_a, hCa, hba⟩ := ha₀.2 0 (Nat.zero_le nx); obtain ⟨C_P, deg, hCP, hbP⟩ := hP.2 0
    have hfcont : Continuous f := by
      rw [show f = fun p ↦ a₀ p.1 * P p.2 * Real.exp (-U j p.1 - ‖p.2‖ ^ 2 / 2) from funext hfeq]
      exact ((ha₀.1.continuous.comp continuous_fst).mul (hP.1.continuous.comp continuous_snd)).mul
        (Real.continuous_exp.comp (((h3.contDiff_U j).continuous.comp continuous_fst).neg.sub
          (((continuous_norm.comp continuous_snd).pow 2).div_const 2)))
    refine ((h3.integrable_derivPolyFactor_pow (N_a + deg) j).const_mul (C_a * C_P)).mono'
      (hfcont.abs.mul (continuous_lyapunovW a b c)).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    have hW := (lyapunovW_pos ha hb hdisc p).le
    rw [← lyapunovW_apply, Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hW), hfeq p, abs_mul,
      abs_mul, abs_of_pos (Real.exp_pos _)]
    have ha_bd : |a₀ p.1| ≤ C_a * derivPolyFactor U Q p ^ N_a := by
      have h0 := hba p.1; rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
      exact h0.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (derivPolyFactor_pos U Q (p.1, 0)).le (derivPolyFactor_fst_zero_le p) N_a) hCa)
    have hP_bd : |P p.2| ≤ C_P * derivPolyFactor U Q p ^ deg := by
      have h0 := hbP p.2; rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
      exact h0.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (one_add_norm_snd_le_derivPolyFactor p) deg) hCP)
    have hD := (derivPolyFactor_pos U Q p).le
    have hexp := (Real.exp_pos (-U j p.1 - ‖p.2‖ ^ 2 / 2)).le
    calc |a₀ p.1| * |P p.2| * Real.exp (-U j p.1 - ‖p.2‖ ^ 2 / 2) * lyapunovW a b c p
        ≤ (C_a * derivPolyFactor U Q p ^ N_a) * (C_P * derivPolyFactor U Q p ^ deg) *
            Real.exp (-U j p.1 - ‖p.2‖ ^ 2 / 2) * lyapunovW a b c p := by gcongr
      _ = C_a * C_P * (derivPolyFactor U Q p ^ (N_a + deg) * lyapunovW a b c p *
            Real.exp (-U j p.1 - ‖p.2‖ ^ 2 / 2)) := by rw [pow_add]; ring
  refine hdom.mono'
    ((((hg.mono (Nat.zero_le nx)).contDiff_slice (by omega) h3.contDiff_U i).continuous.abs.mul
      (continuous_lyapunovW a b c)).aestronglyMeasurable) (ae_of_all _ fun p ↦ ?_)
  have hW : 0 ≤ 1 + lyapunovQuad a b c p := (lyapunovW_pos ha hb hdisc p).le
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hW), hge p]
  simp only [List.map_map, Function.comp_def]; clear hdom hL hge
  induction L with
  | nil => simp
  | cons h t ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [mul_le_mul_of_nonneg_right (abs_add_le (h p) (t.map fun f ↦ f p).sum) hW]

/-- For `nx ≥ 1`, the `x`-gradient norm of a function in `IsGibbsPolySmooth U Q nx` multiplied by
`lyapunovW a b c` is Lebesgue integrable on every regime slice. -/
theorem IsGibbsPolySmooth.integrable_grad_x_mul_W {nx : ℕ} {a b c : ℝ} (hnx : 1 ≤ nx)
    {g : RegimeState d m → ℝ} (hg : IsGibbsPolySmooth U Q nx g) (h3 : IsAssumption3 U Q a b c)
    (ha : 0 < a) (hb : 0 < b) (hdisc : c ^ 2 / 4 < a * b) (i : Fin m) :
    Integrable (fun p : PhaseSpace d ↦
      ‖gradient (fun y ↦ g ((y, p.2), i)) p.1‖ * lyapunovW a b c p) volume := by
  have hg1 : IsGibbsPolySmooth U Q 1 g := hg.mono hnx
  have hcd1 : ContDiff ℝ 1 (fun p : PhaseSpace d ↦ g (p, i)) :=
    hg1.contDiff_slice (by omega) h3.contDiff_U i
  have hgrad_cont : Continuous (fun p : PhaseSpace d ↦ gradient (fun y ↦ g ((y, p.2), i)) p.1) := by
    rw [show (fun p : PhaseSpace d ↦ gradient (fun y ↦ g ((y, p.2), i)) p.1) =
        fun p ↦ (InnerProductSpace.toDual ℝ (Vel d)).symm
          (((ContinuousLinearMap.compL ℝ (Vel d) (PhaseSpace d) ℝ).flip
            (ContinuousLinearMap.inl ℝ _ _)) (fderiv ℝ (fun q ↦ g (q, i)) p)) from funext fun p ↦ by
      rw [gradient]; congr 1
      exact (((hcd1.differentiable one_ne_zero p).hasFDerivAt).comp p.1
        ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) p.2 p.1))).fderiv]
    exact ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
      (((ContinuousLinearMap.compL ℝ (Vel d) (PhaseSpace d) ℝ).flip
        (ContinuousLinearMap.inl ℝ _ _)).continuous)).comp (hcd1.continuous_fderiv one_ne_zero)
  refine (integrable_finsetSum Finset.univ fun r _ ↦ by
      simpa only [lyapunovW_apply] using
        inL1V_iff.mp ((hg1.grad_x_coord (by omega) h3.contDiff_U r).inL1V h3 ha hb hdisc) i).mono'
    (hgrad_cont.norm.mul (continuous_lyapunovW a b c)).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  have hW := (lyapunovW_pos ha hb hdisc p).le
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hW), ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ hW
  conv_lhs =>
    rw [((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr'
      (gradient (fun y ↦ g ((y, p.2), i)) p.1)).symm]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ by
    rw [EuclideanSpace.basisFun_inner, norm_smul, Real.norm_eq_abs,
      (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 r, mul_one])

/-- Weighted `L^{1,V}` integrability of `opBStar U g` for `g ∈ IsGibbsPolySmooth U Q nx`. -/
theorem IsGibbsPolySmooth.integrable_opBStar_mul_W {nx : ℕ} {a b c : ℝ}
    {g : RegimeState d m → ℝ} (hg : IsGibbsPolySmooth U Q nx g) (h3 : IsAssumption3 U Q a b c)
    (ha : 0 < a) (hb : 0 < b) (hdisc : c ^ 2 / 4 < a * b) (i : Fin m) :
    Integrable (fun p : PhaseSpace d ↦
      |Papers.arxiv_2606_13234.opBStar U g (p, i)| * lyapunovW a b c p) volume := by
  simpa only [lyapunovW_apply] using
    inL1V_iff.mp ((hg.opBStar h3.contDiff_U).inL1V h3 ha hb hdisc) i

end OperatorClosure

end Papers.arxiv_2606_13234
