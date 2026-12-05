module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanay Kumar Karmakar, Durga Charan Dalal,
   "Generalised projective integration scheme in equation-free multiscale modelling",
   arXiv:2608.02419, https://arxiv.org/abs/2608.02419. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02419.LinearStability
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Topology.Order.IntermediateValue

/-!
# Non-Uniform Projective Extrapolation and Outside-Interval Root Bounds

Formalization of the general non-uniform-ratio theory in Section 3.1.2 of `GPI_Scheme.tex`:
real macroscopic amplification factors for non-uniform extrapolation ratios `R : Fin l → ℝ`,
logarithmic-derivative critical equations, negative-axis root existence and uniqueness, and the
at-most-4 boundary-root bound outside `[rhoHatMin, rhoHatMax]`.

## Main declarations

  - `nonUniformMacroAmp`, `nonUniformRealStabilityRegion`, `rhoHat`, `rhoHatMin`, `rhoHatMax`:
    real non-uniform macroscopic amplification and extrapolation root interval.
  - `nonUniformMacroAmpDeriv`, `nonUniformCritSum`, `nonUniformLogDeriv`,
    `hasDerivAt_nonUniformMacroAmp`, `deriv_nonUniformMacroAmp_eq_zero_iff`,
    `tangent_eq_iff_deriv_eq_zero`, `nonUniformCritSum_uniform`: critical-point equations and
    uniform specialization.
  - `existsUnique_neg_root_nonUniformMacroAmp`, `nonUniformMacroAmp_roots_neg_le_one`,
    `nonUniformMacroAmp_roots_Ioo_le_two`, `nonUniformMacroAmp_roots_gt_rhoHatMax_eq`,
    `nonUniformMacroAmp_roots_outside_Icc_le_four`: interval root counts and outside-interval bound
    of at most 4 real boundary roots.

## Source correspondence

- `GPI_Scheme.tex`:
  - `\label{eqn:Stability_Gap_Vari_R}`--`\label{eqn:Stability_General_Polynomial}`.

## Formalization Notes

None for the general outside-interval bounds in this module; see `NonUniformTwoStep.lean` for
the intermediate `l = 2` discriminant discrepancy and its repair.
-/

@[expose] public section

namespace Papers.arxiv_2608_02419

/-! ### Non-Uniform Amplification Factor and Boundary Equations -/

section NonUniformAmplification

/-- Real constant-`ρ` macroscopic amplification factor for non-uniform extrapolation ratios `R`. -/
noncomputable def nonUniformMacroAmp (l M : ℕ) (R : Fin l → ℝ) (ρ : ℝ) : ℝ :=
  (∏ m : Fin l, ((R m + 1) * ρ - R m)) * ρ ^ M
lemma nonUniformMacroAmp_def (l M : ℕ) (R : Fin l → ℝ) (ρ : ℝ) :
    nonUniformMacroAmp l M R ρ = (∏ m : Fin l, ((R m + 1) * ρ - R m)) * ρ ^ M := rfl
@[simp, grind =] lemma nonUniformMacroAmp_apply (l M : ℕ) (R : Fin l → ℝ) (ρ : ℝ) :
    nonUniformMacroAmp l M R ρ = (∏ m : Fin l, ((R m + 1) * ρ - R m)) * ρ ^ M := rfl

lemma nonUniformMacroAmp_zero_of_pos {l M : ℕ} (hM : 1 ≤ M) (R : Fin l → ℝ) :
    nonUniformMacroAmp l M R 0 = 0 := by
  have hne : M ≠ 0 := by omega
  simp [hne]

@[grind =] lemma nonUniformMacroAmp_one (l M : ℕ) (R : Fin l → ℝ) :
    nonUniformMacroAmp l M R 1 = 1 := by
  simp [nonUniformMacroAmp_apply, add_sub_cancel_left]

lemma continuous_nonUniformMacroAmp (l M : ℕ) (R : Fin l → ℝ) :
    Continuous (nonUniformMacroAmp l M R) := by
  change Continuous fun ρ ↦ (∏ m : Fin l, ((R m + 1) * ρ - R m)) * ρ ^ M
  fun_prop

/-- Exact bridge from `nonUniformMacroAmp` to `constRhoMacroAmplification` at real `ρ`. -/
theorem nonUniformMacroAmp_eq_constRhoMacroAmplification (l : ℕ) (M_vec : Fin l → ℕ)
    (R : Fin l → ℝ) (ρ : ℝ) :
    (nonUniformMacroAmp l (∑ m : Fin l, M_vec m) R ρ : ℂ) =
      constRhoMacroAmplification l M_vec R (ρ : ℂ) := by
  rw [nonUniformMacroAmp_apply, constRhoMacroAmplification_apply]; push_cast; rfl

/-- Modulus bridge between `nonUniformMacroAmp` and `constRhoMacroAmplification`. -/
theorem abs_nonUniformMacroAmp_eq_norm_constRho (l : ℕ) (M_vec : Fin l → ℕ)
    (R : Fin l → ℝ) (ρ : ℝ) :
    |nonUniformMacroAmp l (∑ m : Fin l, M_vec m) R ρ| =
      ‖constRhoMacroAmplification l M_vec R (ρ : ℂ)‖ := by
  rw [← nonUniformMacroAmp_eq_constRhoMacroAmplification, Complex.norm_real, Real.norm_eq_abs]

/-- Real stability region `{ρ ∈ ℝ | |nonUniformMacroAmp l M R ρ| ≤ 1}`. -/
def nonUniformRealStabilityRegion (l M : ℕ) (R : Fin l → ℝ) : Set ℝ :=
  {ρ : ℝ | |nonUniformMacroAmp l M R ρ| ≤ 1}
lemma nonUniformRealStabilityRegion_def (l M : ℕ) (R : Fin l → ℝ) :
    nonUniformRealStabilityRegion l M R = {ρ : ℝ | |nonUniformMacroAmp l M R ρ| ≤ 1} := rfl
@[simp, grind =] lemma mem_nonUniformRealStabilityRegion_iff {l M : ℕ} {R : Fin l → ℝ} {ρ : ℝ} :
    ρ ∈ nonUniformRealStabilityRegion l M R ↔ |nonUniformMacroAmp l M R ρ| ≤ 1 := Iff.rfl

/-- Real trace characterization of `gpiStabilityRegion` via `nonUniformRealStabilityRegion`. -/
theorem mem_nonUniformRealStabilityRegion_iff_complex (l : ℕ) (M_vec : Fin l → ℕ)
    (R : Fin l → ℝ) (ρ : ℝ) :
    ρ ∈ nonUniformRealStabilityRegion l (∑ m : Fin l, M_vec m) R ↔
      (ρ : ℂ) ∈ gpiStabilityRegion l M_vec R := by
  rw [mem_nonUniformRealStabilityRegion_iff, mem_gpiStabilityRegion_iff,
    abs_nonUniformMacroAmp_eq_norm_constRho]

/-- Extrapolation root `r / (r + 1)` of a single linear factor `(r + 1) ρ - r`. -/
noncomputable def rhoHat (r : ℝ) : ℝ := r / (r + 1)
lemma rhoHat_def (r : ℝ) : rhoHat r = r / (r + 1) := rfl
@[simp, grind =] lemma rhoHat_apply (r : ℝ) : rhoHat r = r / (r + 1) := rfl

lemma rhoHat_pos {r : ℝ} (hr : 0 < r) : 0 < rhoHat r := by rw [rhoHat_apply]; positivity
lemma rhoHat_lt_one {r : ℝ} (hr : -1 < r) : rhoHat r < 1 := by
  rw [rhoHat_apply, div_lt_one (by linarith)]; linarith

lemma rhoHat_strictMonoOn : StrictMonoOn rhoHat (Set.Ioi (-1)) := by
  intro x hx y hy hxy
  rw [Set.mem_Ioi] at hx hy
  rw [rhoHat_apply, rhoHat_apply, div_lt_div_iff₀ (by linarith) (by linarith)]; linarith

/-- Minimum extrapolation root `min_m rhoHat (R m)` for `0 < l`. -/
noncomputable def rhoHatMin {l : ℕ} (hl : 0 < l) (R : Fin l → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hl⟩, Finset.mem_univ _⟩ fun m ↦ rhoHat (R m)
lemma rhoHatMin_def {l : ℕ} (hl : 0 < l) (R : Fin l → ℝ) :
    rhoHatMin hl R = Finset.univ.inf' ⟨⟨0, hl⟩, Finset.mem_univ _⟩ fun m ↦ rhoHat (R m) := rfl

/-- Maximum extrapolation root `max_m rhoHat (R m)` for `0 < l`. -/
noncomputable def rhoHatMax {l : ℕ} (hl : 0 < l) (R : Fin l → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hl⟩, Finset.mem_univ _⟩ fun m ↦ rhoHat (R m)
lemma rhoHatMax_def {l : ℕ} (hl : 0 < l) (R : Fin l → ℝ) :
    rhoHatMax hl R = Finset.univ.sup' ⟨⟨0, hl⟩, Finset.mem_univ _⟩ fun m ↦ rhoHat (R m) := rfl

lemma rhoHatMin_le {l : ℕ} (hl : 0 < l) (R : Fin l → ℝ) (m : Fin l) :
    rhoHatMin hl R ≤ rhoHat (R m) := Finset.inf'_le (fun k ↦ rhoHat (R k)) (Finset.mem_univ m)
lemma le_rhoHatMax {l : ℕ} (hl : 0 < l) (R : Fin l → ℝ) (m : Fin l) :
    rhoHat (R m) ≤ rhoHatMax hl R := Finset.le_sup' (fun k ↦ rhoHat (R k)) (Finset.mem_univ m)

lemma rhoHatMin_pos {l : ℕ} (hl : 0 < l) {R : Fin l → ℝ} (hR : ∀ m, 0 < R m) :
    0 < rhoHatMin hl R := by
  obtain ⟨m, _, hm⟩ :=
    Finset.exists_mem_eq_inf' ⟨⟨0, hl⟩, Finset.mem_univ _⟩ fun m ↦ rhoHat (R m)
  rw [rhoHatMin_def, hm]; exact rhoHat_pos (hR m)

lemma rhoHatMax_lt_one {l : ℕ} (hl : 0 < l) {R : Fin l → ℝ} (hR : ∀ m, -1 < R m) :
    rhoHatMax hl R < 1 := by
  obtain ⟨m, _, hm⟩ :=
    Finset.exists_mem_eq_sup' ⟨⟨0, hl⟩, Finset.mem_univ _⟩ fun m ↦ rhoHat (R m)
  rw [rhoHatMax_def, hm]; exact rhoHat_lt_one (hR m)

lemma rhoHatMin_le_rhoHatMax {l : ℕ} (hl : 0 < l) (R : Fin l → ℝ) :
    rhoHatMin hl R ≤ rhoHatMax hl R :=
  le_trans (rhoHatMin_le hl R ⟨0, hl⟩) (le_rhoHatMax hl R ⟨0, hl⟩)

lemma rhoHatMin_two (R₀ R₁ : ℝ) :
    rhoHatMin (by omega : 0 < 2) ![R₀, R₁] = min (rhoHat R₀) (rhoHat R₁) := by
  apply le_antisymm
  · exact le_min (rhoHatMin_le _ _ 0) (rhoHatMin_le _ _ 1)
  · obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      fun m ↦ rhoHat (![R₀, R₁] m)
    rw [rhoHatMin_def, hm]; fin_cases m <;> simp

lemma rhoHatMax_two (R₀ R₁ : ℝ) :
    rhoHatMax (by omega : 0 < 2) ![R₀, R₁] = max (rhoHat R₀) (rhoHat R₁) := by
  apply le_antisymm
  · obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      fun m ↦ rhoHat (![R₀, R₁] m)
    rw [rhoHatMax_def, hm]; fin_cases m <;> simp
  · exact max_le (le_rhoHatMax (by omega : 0 < 2) ![R₀, R₁] 0)
      (le_rhoHatMax (by omega : 0 < 2) ![R₀, R₁] 1)

/-- Boundary dichotomy `|σ| = 1 ↔ σ = (-1)^l ∨ σ = (-1)^(l + 1)`. -/
theorem abs_nonUniformMacroAmp_eq_one_iff (l M : ℕ) (R : Fin l → ℝ) (ρ : ℝ) :
    |nonUniformMacroAmp l M R ρ| = 1 ↔
      nonUniformMacroAmp l M R ρ = (-1 : ℝ) ^ l ∨
        nonUniformMacroAmp l M R ρ = (-1 : ℝ) ^ (l + 1) := by
  rw [abs_eq zero_le_one]
  rcases neg_one_pow_eq_or ℝ l with h | h <;> simp [pow_succ, h, or_comm]

/-- Equivalence between `nonUniformMacroAmp l M R ρ = (-1)^k` and the reciprocal power equation
for `ρ ≠ 0` (covering both `k = l` and `k = l + 1`). -/
theorem nonUniformMacroAmp_eq_neg_one_pow_iff_inv (l M k : ℕ) (R : Fin l → ℝ) {ρ : ℝ}
    (hρ : ρ ≠ 0) :
    nonUniformMacroAmp l M R ρ = (-1 : ℝ) ^ k ↔
      1 / ρ ^ M = (-1 : ℝ) ^ k * ∏ m : Fin l, ((R m + 1) * ρ - R m) := by
  have hpow : ρ ^ M ≠ 0 := pow_ne_zero M hρ
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← pow_add, ← two_mul]; simp
  rw [nonUniformMacroAmp_apply, one_div]
  constructor
  · intro h
    calc (ρ ^ M)⁻¹ = (-1 : ℝ) ^ k * (((-1 : ℝ) ^ k) * (ρ ^ M)⁻¹) := by
          rw [← mul_assoc, hsign, one_mul]
      _ = (-1 : ℝ) ^ k * (((∏ m : Fin l, ((R m + 1) * ρ - R m)) * ρ ^ M) * (ρ ^ M)⁻¹) := by
          rw [h]
      _ = (-1 : ℝ) ^ k * ∏ m : Fin l, ((R m + 1) * ρ - R m) := by
          rw [mul_assoc, mul_inv_cancel₀ hpow, mul_one]
  · intro h
    calc (∏ m : Fin l, ((R m + 1) * ρ - R m)) * ρ ^ M
        = (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * ∏ m : Fin l, ((R m + 1) * ρ - R m)) * ρ ^ M := by
          rw [← mul_assoc, hsign, one_mul]
      _ = (-1 : ℝ) ^ k * ((ρ ^ M)⁻¹ * ρ ^ M) := by rw [← h, mul_assoc]
      _ = (-1 : ℝ) ^ k := by rw [inv_mul_cancel₀ hpow, mul_one]

end NonUniformAmplification

/-! ### Derivatives, Logarithmic Critical Equations, and Outside-Interval Root Bound -/

section CriticalEquationsAndOutsideBound

/-- Explicit product-rule derivative of `nonUniformMacroAmp l M R` at `ρ`. -/
noncomputable def nonUniformMacroAmpDeriv (l M : ℕ) (R : Fin l → ℝ) (ρ : ℝ) : ℝ :=
  (∑ j : Fin l, (R j + 1) * ∏ m ∈ Finset.univ.erase j, ((R m + 1) * ρ - R m)) * ρ ^ M +
    (∏ m : Fin l, ((R m + 1) * ρ - R m)) * ((M : ℝ) * ρ ^ (M - 1))
lemma nonUniformMacroAmpDeriv_def (l M : ℕ) (R : Fin l → ℝ) (ρ : ℝ) :
    nonUniformMacroAmpDeriv l M R ρ =
      (∑ j : Fin l, (R j + 1) * ∏ m ∈ Finset.univ.erase j, ((R m + 1) * ρ - R m)) * ρ ^ M +
        (∏ m : Fin l, ((R m + 1) * ρ - R m)) * ((M : ℝ) * ρ ^ (M - 1)) := rfl

/-- Product-rule `HasDerivAt` theorem for `nonUniformMacroAmp l M R`. -/
theorem hasDerivAt_nonUniformMacroAmp (l M : ℕ) (R : Fin l → ℝ) (ρ : ℝ) :
    HasDerivAt (nonUniformMacroAmp l M R) (nonUniformMacroAmpDeriv l M R ρ) ρ := by
  have hlin : ∀ m ∈ (Finset.univ : Finset (Fin l)),
      HasDerivAt (fun x : ℝ ↦ (R m + 1) * x - R m) (R m + 1) ρ := fun m _ ↦ by
    simpa using ((hasDerivAt_id ρ).const_mul (R m + 1)).sub_const (R m)
  have hprod : HasDerivAt (fun x : ℝ ↦ ∏ m : Fin l, ((R m + 1) * x - R m))
      (∑ j : Fin l, (R j + 1) * ∏ m ∈ Finset.univ.erase j, ((R m + 1) * ρ - R m)) ρ := by
    convert HasDerivAt.fun_finsetProd hlin using 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [smul_eq_mul, mul_comm]
  have hmul : HasDerivAt ((fun x : ℝ ↦ ∏ m : Fin l, ((R m + 1) * x - R m)) * fun x : ℝ ↦ x ^ M)
      (nonUniformMacroAmpDeriv l M R ρ) ρ := by
    simpa [nonUniformMacroAmpDeriv_def] using hprod.mul (hasDerivAt_pow M ρ)
  change HasDerivAt (fun x : ℝ ↦ (∏ m : Fin l, ((R m + 1) * x - R m)) * x ^ M)
    (nonUniformMacroAmpDeriv l M R ρ) ρ
  simpa only [Pi.mul_def] using hmul

lemma deriv_nonUniformMacroAmp (l M : ℕ) (R : Fin l → ℝ) (ρ : ℝ) :
    deriv (nonUniformMacroAmp l M R) ρ = nonUniformMacroAmpDeriv l M R ρ :=
  (hasDerivAt_nonUniformMacroAmp l M R ρ).deriv

/-- Critical logarithmic sum `M / ρ + ∑ m, (R m + 1) / ((R m + 1) ρ - R m)`. -/
noncomputable def nonUniformCritSum (l M : ℕ) (R : Fin l → ℝ) (ρ : ℝ) : ℝ :=
  (M : ℝ) / ρ + ∑ m : Fin l, (R m + 1) / ((R m + 1) * ρ - R m)
lemma nonUniformCritSum_def (l M : ℕ) (R : Fin l → ℝ) (ρ : ℝ) :
    nonUniformCritSum l M R ρ =
      (M : ℝ) / ρ + ∑ m : Fin l, (R m + 1) / ((R m + 1) * ρ - R m) := rfl

/-- Pole-form logarithmic derivative `M / ρ + ∑ m, 1 / (ρ - rhoHat (R m))`. -/
noncomputable def nonUniformLogDeriv (l M : ℕ) (R : Fin l → ℝ) (ρ : ℝ) : ℝ :=
  (M : ℝ) / ρ + ∑ m : Fin l, 1 / (ρ - rhoHat (R m))
lemma nonUniformLogDeriv_def (l M : ℕ) (R : Fin l → ℝ) (ρ : ℝ) :
    nonUniformLogDeriv l M R ρ = (M : ℝ) / ρ + ∑ m : Fin l, 1 / (ρ - rhoHat (R m)) := rfl

private lemma lin_factor_eq_mul_sub {r ρ : ℝ} (hr : r + 1 ≠ 0) :
    (r + 1) * ρ - r = (r + 1) * (ρ - rhoHat r) := by
  rw [rhoHat_apply, mul_sub, mul_div_cancel₀ _ hr]

/-- Equivalence between `nonUniformCritSum` and `nonUniformLogDeriv` whenever `∀ m, R m ≠ -1`. -/
theorem nonUniformCritSum_eq_nonUniformLogDeriv (l M : ℕ) {R : Fin l → ℝ}
    (hR : ∀ m : Fin l, R m ≠ -1) (ρ : ℝ) :
    nonUniformCritSum l M R ρ = nonUniformLogDeriv l M R ρ := by
  rw [nonUniformCritSum_def, nonUniformLogDeriv_def]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hr : R m + 1 ≠ 0 := fun h0 ↦ hR m (by linarith)
  calc (R m + 1) / ((R m + 1) * ρ - R m)
      = ((R m + 1) * 1) / ((R m + 1) * (ρ - rhoHat (R m))) := by
        rw [mul_one, lin_factor_eq_mul_sub hr]
    _ = 1 / (ρ - rhoHat (R m)) := mul_div_mul_left 1 _ hr

/-- Factorization `nonUniformMacroAmpDeriv = nonUniformMacroAmp * nonUniformLogDeriv`. -/
theorem nonUniformMacroAmpDeriv_eq_mul_logDeriv (l M : ℕ) {R : Fin l → ℝ}
    (hR : ∀ m : Fin l, R m ≠ -1) {ρ : ℝ} (hρ0 : ρ ≠ 0) (hρ : ∀ m : Fin l, ρ ≠ rhoHat (R m)) :
    nonUniformMacroAmpDeriv l M R ρ = nonUniformMacroAmp l M R ρ * nonUniformLogDeriv l M R ρ := by
  have hprod_sum :
      (∏ m : Fin l, ((R m + 1) * ρ - R m)) * (∑ j : Fin l, 1 / (ρ - rhoHat (R j))) =
      ∑ j : Fin l, (R j + 1) * ∏ m ∈ Finset.univ.erase j, ((R m + 1) * ρ - R m) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrj : R j + 1 ≠ 0 := fun h0 ↦ hR j (by linarith)
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), lin_factor_eq_mul_sub hrj]
    have hsub_ne : ρ - rhoHat (R j) ≠ 0 := sub_ne_zero.mpr (hρ j)
    field_simp [hsub_ne]
  have hpow_term : ((M : ℝ) / ρ) * ρ ^ M = (M : ℝ) * ρ ^ (M - 1) := by
    cases M with
    | zero => simp
    | succ k => simp [pow_succ]; field_simp [hρ0]
  rw [nonUniformMacroAmpDeriv_def, nonUniformMacroAmp_apply, nonUniformLogDeriv_def, mul_add,
    ← hpow_term, ← hprod_sum]
  ring

/-- Equivalence between `deriv (nonUniformMacroAmp l M R) ρ = 0` and the critical equations. -/
theorem deriv_nonUniformMacroAmp_eq_zero_iff (l M : ℕ) {R : Fin l → ℝ}
    (hR : ∀ m : Fin l, R m ≠ -1) {ρ : ℝ} (hρ0 : ρ ≠ 0) (hρ : ∀ m : Fin l, ρ ≠ rhoHat (R m)) :
    (deriv (nonUniformMacroAmp l M R) ρ = 0 ↔ nonUniformCritSum l M R ρ = 0) ∧
      (nonUniformCritSum l M R ρ = 0 ↔ nonUniformLogDeriv l M R ρ = 0) := by
  have hamp_ne : nonUniformMacroAmp l M R ρ ≠ 0 := by
    rw [nonUniformMacroAmp_apply]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ hm ↦ ?_) (pow_ne_zero M hρ0)
    have hr : R m + 1 ≠ 0 := fun h0 ↦ hR m (by linarith)
    rw [lin_factor_eq_mul_sub hr, mul_eq_zero] at hm
    exact hρ m (sub_eq_zero.mp (hm.resolve_left hr))
  rw [deriv_nonUniformMacroAmp, nonUniformMacroAmpDeriv_eq_mul_logDeriv l M hR hρ0 hρ,
    mul_eq_zero, or_iff_right hamp_ne, nonUniformCritSum_eq_nonUniformLogDeriv l M hR ρ]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- Tangent equation along `nonUniformMacroAmp l M R ρ = (-1)^l` for `ρ ≠ 0` and `1 ≤ M`. -/
theorem tangent_eq_iff_deriv_eq_zero (l M : ℕ) (hM : 1 ≤ M) (R : Fin l → ℝ) {ρ : ℝ}
    (hρ0 : ρ ≠ 0) (hb : nonUniformMacroAmp l M R ρ = (-1 : ℝ) ^ l) :
    deriv (nonUniformMacroAmp l M R) ρ = 0 ↔
      -(M : ℝ) / ρ ^ (M + 1) =
        (-1 : ℝ) ^ l *
          ∑ j : Fin l, (R j + 1) * ∏ m ∈ Finset.univ.erase j, ((R m + 1) * ρ - R m) := by
  have hpow : ρ ^ M ≠ 0 := pow_ne_zero M hρ0
  have hpow1 : ρ ^ (M + 1) ≠ 0 := pow_ne_zero (M + 1) hρ0
  have hsign : (-1 : ℝ) ^ l * (-1 : ℝ) ^ l = 1 := by rw [← pow_add, ← two_mul]; simp
  have hprod : ∏ m : Fin l, ((R m + 1) * ρ - R m) = (-1 : ℝ) ^ l / ρ ^ M :=
    eq_div_of_mul_eq hpow (by simpa [nonUniformMacroAmp_apply] using hb)
  have hpow_succ : ρ ^ (M + 1) = ρ * ρ ^ M := by rw [pow_succ, mul_comm]
  have hpow_sub : ρ * ρ ^ (M - 1) = ρ ^ M := by rw [← pow_succ', Nat.sub_add_cancel hM]
  let S := ∑ j : Fin l, (R j + 1) * ∏ m ∈ Finset.univ.erase j, ((R m + 1) * ρ - R m)
  rw [deriv_nonUniformMacroAmp, nonUniformMacroAmpDeriv_def, hprod]
  have hkey : (-1 : ℝ) ^ l * ρ *
      (S * ρ ^ M + ((-1 : ℝ) ^ l / ρ ^ M) * ((M : ℝ) * ρ ^ (M - 1))) =
      (-1 : ℝ) ^ l * S * ρ ^ (M + 1) + (M : ℝ) := by
    calc (-1 : ℝ) ^ l * ρ * (S * ρ ^ M + ((-1 : ℝ) ^ l / ρ ^ M) * ((M : ℝ) * ρ ^ (M - 1)))
        = (-1 : ℝ) ^ l * S * (ρ * ρ ^ M) +
            ((-1 : ℝ) ^ l * (-1 : ℝ) ^ l) * ((M : ℝ) * (ρ * ρ ^ (M - 1)) / ρ ^ M) := by ring
      _ = (-1 : ℝ) ^ l * S * ρ ^ (M + 1) + (M : ℝ) := by
          rw [hpow_succ, hsign, hpow_sub, mul_div_cancel_right₀ _ hpow, one_mul]
  have hne : (-1 : ℝ) ^ l * ρ ≠ 0 := mul_ne_zero (pow_ne_zero l (by norm_num)) hρ0
  constructor
  · intro h
    have h1 : (-1 : ℝ) ^ l * S * ρ ^ (M + 1) + (M : ℝ) = 0 := by rw [← hkey, h, mul_zero]
    symm; exact eq_div_of_mul_eq hpow1 (by linarith)
  · intro h
    have h1 : (-1 : ℝ) ^ l * S * ρ ^ (M + 1) + (M : ℝ) = 0 := by
      have h2 : (-1 : ℝ) ^ l * S * ρ ^ (M + 1) = -(M : ℝ) := by rw [← h]; field_simp [hpow1]
      linarith
    exact (mul_eq_zero.mp (hkey.trans h1)).resolve_left hne

/-- Reduction of `nonUniformCritSum` to the uniform critical equation when `∀ m, R m = R₀`. -/
theorem nonUniformCritSum_uniform (l M : ℕ) {R : Fin l → ℝ} {R₀ : ℝ}
    (huni : ∀ m : Fin l, R m = R₀) (ρ : ℝ) :
    nonUniformCritSum l M R ρ = (M : ℝ) / ρ + (l : ℝ) * (R₀ + 1) / ((R₀ + 1) * ρ - R₀) := by
  rw [nonUniformCritSum_def]; congr 1
  simp only [huni, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_assoc]

/-- Solution equivalence for the uniform reduction of `nonUniformCritSum`. -/
theorem nonUniformCritSum_uniform_eq_zero_iff (l M : ℕ) {R : Fin l → ℝ} {R₀ : ℝ}
    (huni : ∀ m : Fin l, R m = R₀) (hR₀ : R₀ ≠ -1) {ρ : ℝ} (hρ0 : ρ ≠ 0)
    (hρhat : ρ ≠ rhoHat R₀) :
    nonUniformCritSum l M R ρ = 0 ↔ ((M : ℝ) + l) * (R₀ + 1) * ρ = (M : ℝ) * R₀ := by
  have hr : R₀ + 1 ≠ 0 := fun h0 ↦ hR₀ (by linarith)
  have hfac : (R₀ + 1) * ρ - R₀ ≠ 0 := by
    rw [lin_factor_eq_mul_sub hr, mul_ne_zero_iff]; exact ⟨hr, sub_ne_zero.mpr hρhat⟩
  rw [nonUniformCritSum_uniform l M huni ρ, div_add_div _ _ hρ0 hfac,
    div_eq_zero_iff, or_iff_left (mul_ne_zero hρ0 hfac)]
  constructor <;> intro h <;> linarith

/-- Specialization of `nonUniformCritSum` to `l = 1` (single mesoscopic step). -/
theorem nonUniformCritSum_one (M : ℕ) (R : Fin 1 → ℝ) (ρ : ℝ) :
    nonUniformCritSum 1 M R ρ = (M : ℝ) / ρ + (R 0 + 1) / ((R 0 + 1) * ρ - R 0) := by
  rw [nonUniformCritSum_def, Fin.sum_univ_one]

lemma nonUniformLogDeriv_neg_of_neg {l M : ℕ} (hM : 1 ≤ M) {R : Fin l → ℝ}
    (hR : ∀ m, 0 < R m) {ρ : ℝ} (hρ : ρ < 0) : nonUniformLogDeriv l M R ρ < 0 := by
  rw [nonUniformLogDeriv_def]
  have h1 : (M : ℝ) / ρ < 0 := div_neg_of_pos_of_neg (Nat.cast_pos.mpr hM) hρ
  have h2 : ∑ m : Fin l, 1 / (ρ - rhoHat (R m)) ≤ 0 := Finset.sum_nonpos fun m _ ↦
    (div_neg_of_pos_of_neg one_pos (by linarith [rhoHat_pos (hR m)])).le
  linarith

lemma nonUniformLogDeriv_pos_of_gt_rhoHatMax {l M : ℕ} (hl : 0 < l) {R : Fin l → ℝ}
    (hR : ∀ m, 0 < R m) {ρ : ℝ} (hρ : rhoHatMax hl R < ρ) :
    0 < nonUniformLogDeriv l M R ρ := by
  rw [nonUniformLogDeriv_def]
  have hρpos : 0 < ρ :=
    lt_trans (lt_of_lt_of_le (rhoHatMin_pos hl hR) (rhoHatMin_le_rhoHatMax hl R)) hρ
  have h1 : 0 ≤ (M : ℝ) / ρ := div_nonneg (Nat.cast_nonneg M) hρpos.le
  have h2 : 0 < ∑ m : Fin l, 1 / (ρ - rhoHat (R m)) :=
    Finset.sum_pos (fun m _ ↦ div_pos one_pos
      (sub_pos.mpr (lt_of_le_of_lt (le_rhoHatMax hl R m) hρ))) ⟨⟨0, hl⟩, Finset.mem_univ _⟩
  linarith

lemma nonUniformLogDeriv_strictAntiOn_Ioo {l M : ℕ} (hM : 1 ≤ M) (hl : 0 < l) (R : Fin l → ℝ) :
    StrictAntiOn (nonUniformLogDeriv l M R) (Set.Ioo 0 (rhoHatMin hl R)) := by
  intro x hx y hy hxy
  rw [Set.mem_Ioo] at hx hy; rw [nonUniformLogDeriv_def, nonUniformLogDeriv_def]
  have h1 : (M : ℝ) / y < (M : ℝ) / x := div_lt_div_of_pos_left (Nat.cast_pos.mpr hM) hx.1 hxy
  have h2 : ∑ m : Fin l, 1 / (y - rhoHat (R m)) ≤ ∑ m : Fin l, 1 / (x - rhoHat (R m)) := by
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hym : y < rhoHat (R m) := lt_of_lt_of_le hy.2 (rhoHatMin_le hl R m)
    have hlt : 1 / (rhoHat (R m) - x) < 1 / (rhoHat (R m) - y) :=
      div_lt_div_of_pos_left one_pos (sub_pos.mpr hym) (sub_lt_sub_left hxy _)
    rw [show 1 / (x - rhoHat (R m)) = -(1 / (rhoHat (R m) - x)) from by
        rw [← neg_sub (rhoHat (R m)) x, div_neg],
      show 1 / (y - rhoHat (R m)) = -(1 / (rhoHat (R m) - y)) from by
        rw [← neg_sub (rhoHat (R m)) y, div_neg]]
    linarith
  linarith

lemma nonUniformMacroAmp_strictMonoOn_gt_rhoHatMax {l M : ℕ} (hl : 0 < l) {R : Fin l → ℝ}
    (hR : ∀ m, 0 < R m) :
    StrictMonoOn (nonUniformMacroAmp l M R) (Set.Ici (rhoHatMax hl R)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    (continuous_nonUniformMacroAmp l M R).continuousOn fun x hx ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hx
  have hRne : ∀ m, R m ≠ -1 := fun m hm ↦ by linarith [hR m]
  have hxpos : 0 < x :=
    lt_trans (lt_of_lt_of_le (rhoHatMin_pos hl hR) (rhoHatMin_le_rhoHatMax hl R)) hx
  have hxhat : ∀ m, x ≠ rhoHat (R m) := fun m hm ↦ by have := le_rhoHatMax hl R m; linarith
  rw [deriv_nonUniformMacroAmp, nonUniformMacroAmpDeriv_eq_mul_logDeriv l M hRne hxpos.ne' hxhat]
  have hpos_amp : 0 < nonUniformMacroAmp l M R x := by
    rw [nonUniformMacroAmp_apply]
    refine mul_pos (Finset.prod_pos fun m _ ↦ ?_) (pow_pos hxpos M)
    rw [lin_factor_eq_mul_sub (by linarith [hR m])]
    exact mul_pos (by linarith [hR m]) (sub_pos.mpr (lt_of_le_of_lt (le_rhoHatMax hl R m) hx))
  exact mul_pos hpos_amp (nonUniformLogDeriv_pos_of_gt_rhoHatMax hl hR hx)

private lemma neg_prod_eq_neg_one_pow (l : ℕ) (R : Fin l → ℝ) (ρ : ℝ) :
    (∏ m : Fin l, ((R m + 1) * ρ - R m)) = (-1 : ℝ) ^ l * ∏ m : Fin l, (R m - (R m + 1) * ρ) := by
  have : ∀ m : Fin l, (R m + 1) * ρ - R m = (-1 : ℝ) * (R m - (R m + 1) * ρ) :=
    fun m ↦ by ring
  simp_rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma abs_nonUniformMacroAmp_strictAntiOn_Iic_zero (l : ℕ) {M : ℕ} (hM : 1 ≤ M)
    {R : Fin l → ℝ} (hR : ∀ m, 0 < R m) :
    StrictAntiOn (fun ρ ↦ |nonUniformMacroAmp l M R ρ|) (Set.Iic 0) := by
  intro x hx y hy hxy
  rw [Set.mem_Iic] at hx hy
  have hfac : ∀ z ≤ 0, |nonUniformMacroAmp l M R z| =
      (∏ m : Fin l, (R m - (R m + 1) * z)) * (-z) ^ M := fun z hz ↦ by
    have hpow : z ^ M = (-1 : ℝ) ^ M * (-z) ^ M := by rw [← mul_pow, neg_one_mul, neg_neg]
    rw [nonUniformMacroAmp_apply, neg_prod_eq_neg_one_pow, hpow, abs_mul, abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, one_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Finset.prod_nonneg fun m _ ↦ by
        nlinarith [hR m]), abs_of_nonneg (pow_nonneg (neg_nonneg.mpr hz) M)]
  dsimp only; rw [hfac x hx, hfac y hy]
  have hprod_le : ∏ m : Fin l, (R m - (R m + 1) * y) ≤ ∏ m : Fin l, (R m - (R m + 1) * x) :=
    Finset.prod_le_prod₀ (fun m _ ↦ by nlinarith [hR m]) fun m _ ↦ by nlinarith [hR m]
  have hprod_pos : 0 < ∏ m : Fin l, (R m - (R m + 1) * x) := Finset.prod_pos fun m _ ↦ by
    have : (R m + 1) * x < 0 := mul_neg_of_pos_of_neg (by linarith [hR m]) (lt_of_lt_of_le hxy hy)
    linarith [hR m]
  exact mul_lt_mul' hprod_le
    (pow_lt_pow_left₀ (neg_lt_neg hxy) (neg_nonneg.mpr hy) (Nat.ne_of_gt hM))
    (pow_nonneg (neg_nonneg.mpr hy) M) hprod_pos

/-- Existence and uniqueness of a negative boundary root `ρ < 0` with `|σ(ρ)| = 1`. -/
theorem existsUnique_neg_root_nonUniformMacroAmp (l : ℕ) {M : ℕ} (hM : 1 ≤ M)
    {R : Fin l → ℝ} (hR : ∀ m, 0 < R m) :
    ∃! ρ : ℝ, ρ < 0 ∧ |nonUniformMacroAmp l M R ρ| = 1 := by
  let g : ℝ → ℝ := fun ρ ↦ |nonUniformMacroAmp l M R ρ|
  have hg0 : g 0 = 0 := by
    rw [show g 0 = |nonUniformMacroAmp l M R 0| from rfl,
      nonUniformMacroAmp_zero_of_pos hM R, abs_zero]
  have hg_neg1 : 1 ≤ g (-1) := by
    have hprod_ge : 1 ≤ ∏ m : Fin l, (R m - (R m + 1) * (-1 : ℝ)) :=
      Finset.one_le_prod₀ fun m _ ↦ by linarith [hR m]
    dsimp only [g]
    rw [nonUniformMacroAmp_apply, neg_prod_eq_neg_one_pow, abs_mul, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_of_nonneg (Finset.prod_nonneg fun m _ ↦ by linarith [hR m])]
    exact hprod_ge
  have hcont : Continuous g := (continuous_nonUniformMacroAmp l M R).abs
  obtain ⟨ρ, hρmem, hρeq⟩ := intermediate_value_Icc' (a := -1) (b := 0) (by norm_num)
    hcont.continuousOn ⟨by rw [hg0]; norm_num, hg_neg1⟩
  have hρneg : ρ < 0 := lt_of_le_of_ne hρmem.2 fun h0 ↦ by rw [h0, hg0] at hρeq; norm_num at hρeq
  refine ⟨ρ, ⟨hρneg, hρeq⟩, fun y ⟨hyneg, hyeq⟩ ↦ ?_⟩
  exact (abs_nonUniformMacroAmp_strictAntiOn_Iic_zero l hM hR).injOn hyneg.le hρneg.le
    (hyeq.trans hρeq.symm)

private lemma set_finite_ncard_le_of_finset {S : Set ℝ} {n : ℕ}
    (h : ∀ T : Finset ℝ, (↑T ⊆ S) → T.card ≤ n) : S.Finite ∧ S.ncard ≤ n := by
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨T, hTsub, hTcard⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 1)
    have := h T hTsub; omega
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card S hfin]
  exact h hfin.toFinset (by simp)

/-- On `(-∞, 0)`, `|nonUniformMacroAmp l M R ρ| = 1` admits at most 1 real root. -/
theorem nonUniformMacroAmp_roots_neg_le_one (l : ℕ) {M : ℕ} (hM : 1 ≤ M)
    {R : Fin l → ℝ} (hR : ∀ m, 0 < R m) :
    let S := {ρ : ℝ | ρ < 0 ∧ |nonUniformMacroAmp l M R ρ| = 1}
    S.Finite ∧ S.ncard ≤ 1 := by
  intro S
  refine set_finite_ncard_le_of_finset fun T hT ↦ ?_
  by_contra hgt; rw [not_le] at hgt
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
  exact hab ((abs_nonUniformMacroAmp_strictAntiOn_Iic_zero l hM hR).injOn (hT ha).1.le
    (hT hb).1.le ((hT ha).2.trans (hT hb).2.symm))

/-- On `(0, rhoHatMin hl R)`, `|nonUniformMacroAmp l M R ρ| = 1` admits at most 2 real roots. -/
theorem nonUniformMacroAmp_roots_Ioo_le_two {l M : ℕ} (hl : 0 < l) (hM : 1 ≤ M)
    {R : Fin l → ℝ} (hR : ∀ m, 0 < R m) :
    let S := {ρ : ℝ | ρ ∈ Set.Ioo 0 (rhoHatMin hl R) ∧ |nonUniformMacroAmp l M R ρ| = 1}
    S.Finite ∧ S.ncard ≤ 2 := by
  intro S
  have hRne : ∀ m, R m ≠ -1 := fun m hm ↦ by linarith [hR m]
  let g : ℝ → ℝ := fun ρ ↦ (-1 : ℝ) ^ l * nonUniformMacroAmp l M R ρ
  have hsub : ∀ ρ ∈ S, ρ ∈ Set.Ioo 0 (rhoHatMin hl R) ∧ g ρ = 1 := fun ρ ⟨hρIoo, hρabs⟩ ↦ by
    refine ⟨hρIoo, ?_⟩
    have hsign : (-1 : ℝ) ^ l * (-1 : ℝ) ^ l = 1 := by rw [← pow_add, ← two_mul]; simp
    have hpos : 0 < g ρ := by
      dsimp only [g]
      rw [nonUniformMacroAmp_apply, neg_prod_eq_neg_one_pow]
      calc (-1 : ℝ) ^ l * ((-1 : ℝ) ^ l * (∏ m : Fin l, (R m - (R m + 1) * ρ)) * ρ ^ M)
          = ((-1 : ℝ) ^ l * (-1 : ℝ) ^ l) * ((∏ m : Fin l, (R m - (R m + 1) * ρ)) * ρ ^ M) := by
            ring
        _ = (∏ m : Fin l, (R m - (R m + 1) * ρ)) * ρ ^ M := by rw [hsign, one_mul]
        _ > 0 := by
            refine mul_pos (Finset.prod_pos fun m _ ↦ ?_) (pow_pos hρIoo.1 M)
            have hlt : ρ < rhoHat (R m) := lt_of_lt_of_le hρIoo.2 (rhoHatMin_le hl R m)
            rw [rhoHat_apply, lt_div_iff₀ (by linarith [hR m])] at hlt; linarith
    have hge : |g ρ| = 1 := by
      dsimp only [g]; rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hρabs]
    rwa [abs_of_pos hpos] at hge
  refine set_finite_ncard_le_of_finset fun T hT ↦ ?_
  have hderiv : ∀ x ∈ Set.Ioo 0 (rhoHatMin hl R),
      HasDerivAt g (g x * nonUniformLogDeriv l M R x) x := fun x hx ↦ by
    have hxhat : ∀ m, x ≠ rhoHat (R m) := fun m hm ↦ by
      have := rhoHatMin_le hl R m; linarith [hx.2]
    have h0 := (hasDerivAt_nonUniformMacroAmp l M R x).const_mul ((-1 : ℝ) ^ l)
    rw [nonUniformMacroAmpDeriv_eq_mul_logDeriv l M hRne hx.1.ne' hxhat] at h0
    simpa [g, mul_assoc] using h0
  by_contra hgt; rw [not_le] at hgt
  have hlen : 3 ≤ (T.sort (· ≤ ·)).length := by rw [Finset.length_sort]; omega
  let x₀ := (T.sort (· ≤ ·))[0]; let x₁ := (T.sort (· ≤ ·))[1]
  let x₂ := (T.sort (· ≤ ·))[2]
  have hpw := List.pairwise_iff_getElem.mp T.sortedLT_sort.pairwise
  have hx01 : x₀ < x₁ := hpw 0 1 (by omega) (by omega) (by omega)
  have hx12 : x₁ < x₂ := hpw 1 2 (by omega) (by omega) (by omega)
  have hm0 : x₀ ∈ S := hT ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))
  have hm1 : x₁ ∈ S := hT ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))
  have hm2 : x₂ ∈ S := hT ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))
  have h01 : Set.Icc x₀ x₁ ⊆ Set.Ioo 0 (rhoHatMin hl R) := fun z hz ↦
    ⟨lt_of_lt_of_le hm0.1.1 hz.1, lt_of_le_of_lt hz.2 hm1.1.2⟩
  have h12 : Set.Icc x₁ x₂ ⊆ Set.Ioo 0 (rhoHatMin hl R) := fun z hz ↦
    ⟨lt_of_lt_of_le hm1.1.1 hz.1, lt_of_le_of_lt hz.2 hm2.1.2⟩
  obtain ⟨c₁, hc₁, hgc₁⟩ := exists_hasDerivAt_eq_zero hx01
    (fun z hz ↦ (hderiv z (h01 hz)).continuousAt.continuousWithinAt)
    ((hsub x₀ hm0).2.trans (hsub x₁ hm1).2.symm) fun z hz ↦ hderiv z (h01 ⟨hz.1.le, hz.2.le⟩)
  obtain ⟨c₂, hc₂, hgc₂⟩ := exists_hasDerivAt_eq_zero hx12
    (fun z hz ↦ (hderiv z (h12 hz)).continuousAt.continuousWithinAt)
    ((hsub x₁ hm1).2.trans (hsub x₂ hm2).2.symm) fun z hz ↦ hderiv z (h12 ⟨hz.1.le, hz.2.le⟩)
  have hc₁_Ioo : c₁ ∈ Set.Ioo 0 (rhoHatMin hl R) := h01 ⟨hc₁.1.le, hc₁.2.le⟩
  have hc₂_Ioo : c₂ ∈ Set.Ioo 0 (rhoHatMin hl R) := h12 ⟨hc₂.1.le, hc₂.2.le⟩
  have hgne : ∀ z ∈ Set.Ioo 0 (rhoHatMin hl R), g z ≠ 0 := fun z hz ↦ by
    dsimp only [g]; rw [nonUniformMacroAmp_apply]
    refine mul_ne_zero (pow_ne_zero l (by norm_num))
      (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ hm ↦ ?_) (pow_ne_zero M hz.1.ne'))
    rw [lin_factor_eq_mul_sub (by linarith [hR m]), mul_eq_zero] at hm
    linarith [hm.resolve_left (by linarith [hR m]), lt_of_lt_of_le hz.2 (rhoHatMin_le hl R m)]
  have hlt := nonUniformLogDeriv_strictAntiOn_Ioo hM hl R hc₁_Ioo hc₂_Ioo (lt_trans hc₁.2 hc₂.1)
  linarith [(mul_eq_zero.mp hgc₁).resolve_left (hgne c₁ hc₁_Ioo),
    (mul_eq_zero.mp hgc₂).resolve_left (hgne c₂ hc₂_Ioo)]

/-- On `(rhoHatMax hl R, ∞)`, `|nonUniformMacroAmp l M R ρ| = 1` holds uniquely at `ρ = 1`. -/
theorem nonUniformMacroAmp_roots_gt_rhoHatMax_eq {l : ℕ} (hl : 0 < l) (M : ℕ)
    {R : Fin l → ℝ} (hR : ∀ m, 0 < R m) :
    {ρ : ℝ | rhoHatMax hl R < ρ ∧ |nonUniformMacroAmp l M R ρ| = 1} = {1} := by
  ext ρ; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  have h1 : rhoHatMax hl R < 1 := rhoHatMax_lt_one hl fun m ↦ by linarith [hR m]
  constructor
  · rintro ⟨hρgt, hρabs⟩
    have hρpos : 0 < ρ :=
      lt_trans (lt_of_lt_of_le (rhoHatMin_pos hl hR) (rhoHatMin_le_rhoHatMax hl R)) hρgt
    have hpos : 0 < nonUniformMacroAmp l M R ρ := by
      rw [nonUniformMacroAmp_apply]
      refine mul_pos (Finset.prod_pos fun m _ ↦ ?_) (pow_pos hρpos M)
      rw [lin_factor_eq_mul_sub (by linarith [hR m])]
      exact mul_pos (by linarith [hR m]) (sub_pos.mpr (lt_of_le_of_lt (le_rhoHatMax hl R m) hρgt))
    rw [abs_of_pos hpos] at hρabs
    exact (nonUniformMacroAmp_strictMonoOn_gt_rhoHatMax hl hR).injOn
      hρgt.le h1.le (hρabs.trans (nonUniformMacroAmp_one l M R).symm)
  · rintro rfl; exact ⟨h1, by simp⟩

/-- Outside `[rhoHatMin hl R, rhoHatMax hl R]`, `|nonUniformMacroAmp l M R ρ| = 1` admits at most
4 distinct real roots whenever `0 < l`, `1 ≤ M`, and `∀ m, 0 < R m`. -/
theorem nonUniformMacroAmp_roots_outside_Icc_le_four {l M : ℕ} (hl : 0 < l) (hM : 1 ≤ M)
    {R : Fin l → ℝ} (hR : ∀ m, 0 < R m) :
    let S := {ρ : ℝ | ρ ∉ Set.Icc (rhoHatMin hl R) (rhoHatMax hl R) ∧
      |nonUniformMacroAmp l M R ρ| = 1}
    S.Finite ∧ S.ncard ≤ 4 := by
  intro S
  let S₁ := {ρ : ℝ | ρ < 0 ∧ |nonUniformMacroAmp l M R ρ| = 1}
  let S₂ := {ρ : ℝ | ρ ∈ Set.Ioo 0 (rhoHatMin hl R) ∧ |nonUniformMacroAmp l M R ρ| = 1}
  let S₃ := {ρ : ℝ | rhoHatMax hl R < ρ ∧ |nonUniformMacroAmp l M R ρ| = 1}
  have h1 := nonUniformMacroAmp_roots_neg_le_one l hM hR
  have h2 := nonUniformMacroAmp_roots_Ioo_le_two hl hM hR
  have h3 : S₃.Finite ∧ S₃.ncard ≤ 1 := by
    rw [show S₃ = {1} from nonUniformMacroAmp_roots_gt_rhoHatMax_eq hl M hR]; simp
  have hsub : S ⊆ S₁ ∪ (S₂ ∪ S₃) := fun ρ ⟨hnotIcc, hamp⟩ ↦ by
    rcases lt_trichotomy ρ 0 with hlt0 | rfl | hgt0
    · exact Or.inl ⟨hlt0, hamp⟩
    · rw [nonUniformMacroAmp_zero_of_pos hM R, abs_zero] at hamp; norm_num at hamp
    · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnotIcc
      rcases hnotIcc with hltmin | hgtmax
      · exact Or.inr (Or.inl ⟨⟨hgt0, hltmin⟩, hamp⟩)
      · exact Or.inr (Or.inr ⟨hgtmax, hamp⟩)
  have hU : (S₁ ∪ (S₂ ∪ S₃)).Finite := h1.1.union (h2.1.union h3.1)
  refine ⟨hU.subset hsub, ?_⟩
  calc S.ncard ≤ (S₁ ∪ (S₂ ∪ S₃)).ncard := Set.ncard_le_ncard hsub hU
    _ ≤ S₁.ncard + (S₂ ∪ S₃).ncard := Set.ncard_union_le _ _
    _ ≤ S₁.ncard + (S₂.ncard + S₃.ncard) := by linarith [Set.ncard_union_le S₂ S₃]
    _ ≤ 1 + (2 + 1) := by linarith [h1.2, h2.2, h3.2]
    _ = 4 := by norm_num

end CriticalEquationsAndOutsideBound

end Papers.arxiv_2608_02419
