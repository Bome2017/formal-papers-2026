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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2606_13234.Defs
public import Papers.arxiv_2606_13234.FokkerPlanckOps

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.Gradient

/-!
# Fourth-Order Taylor Formulas and Smooth Compact-`x` / Polynomial-`v` Regularity Classes

Fourth-order integral-remainder Taylor formulas via right and two-sided derivatives, together
with the smooth compact-position / polynomial-velocity test-function classes
`IsSmoothCompactXPolySlice`, `IsSmoothCompactXPoly`, `InMixedSlice`, and `InMixedClass` and
their closure under `opB`, `opR`, `opE`, and `opS` for A. Sharma, *Switching Hamiltonian Monte
Carlo for sampling from mixture distributions* (`arXiv:2606.13234v1`).

## Main declarations

* `Papers.arxiv_2606_13234.fourth_order_ftc_taylor_right`, `fourth_order_ftc_taylor`:
  fourth-order integral-remainder Taylor formulas via right and two-sided derivatives.
* `Papers.arxiv_2606_13234.IsSmoothCompactXPolySlice`, `IsSmoothCompactXPoly`:
  smoothness, compact position support, and polynomial velocity derivative growth classes.
* `Papers.arxiv_2606_13234.InMixedSlice`, `InMixedClass`:
  mixed test-function classes combining `C^{n_x}` position multipliers with smooth compact-`x`
  factors, preserved by `opB`, `opS`, `opR`, and shifted `n_x + 1 → n_x` by `opE`.
* `Papers.arxiv_2606_13234.refreshMap`, `integrable_const_add_norm_pow_stdGaussian`,
  `fin_sum_nonneg_pow_le`, `add_pow_le_two_pow`: Gaussian refresh map and moment helpers.

## Source correspondence

`main.tex` (`arXiv:2606.13234v1`):
* Section 5 (lines 1212–1265): regularity classes and Taylor-expansion setup.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped Topology ENNReal NNReal BigOperators InnerProductSpace RealInnerProductSpace ContDiff

namespace Papers.arxiv_2606_13234

/-! ### 1. Abstract Fourth-Order Right-Derivative FTC Taylor Formula -/

section AbstractTaylor

private lemma ftc_right_power_step (k : ℕ) {s : ℝ} (hs : 0 ≤ s) {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 s)) (hf' : ContinuousOn f' (Icc 0 s))
    (hd : ∀ r ∈ Ioo 0 s, HasDerivWithinAt f (f' r) (Ioi r) r) :
    ∫ r in (0 : ℝ)..s, ((s - r) ^ k / (k.factorial : ℝ)) * f r =
      (s ^ (k + 1) / ((k + 1).factorial : ℝ)) * f 0 +
        ∫ r in (0 : ℝ)..s, ((s - r) ^ (k + 1) / ((k + 1).factorial : ℝ)) * f' r := by
  let F : ℝ → ℝ := fun r ↦ -((s - r) ^ (k + 1) / ((k + 1).factorial : ℝ)) * f r
  let F' : ℝ → ℝ := fun r ↦ ((s - r) ^ k / (k.factorial : ℝ)) * f r -
    ((s - r) ^ (k + 1) / ((k + 1).factorial : ℝ)) * f' r
  have hF_cont : ContinuousOn F (Icc 0 s) :=
    (((continuousOn_const.sub continuousOn_id).pow (k + 1)).div_const _).neg.mul hf
  have hF'_cont : ContinuousOn F' (Icc 0 s) :=
    ((((continuousOn_const.sub continuousOn_id).pow k).div_const _).mul hf).sub
      ((((continuousOn_const.sub continuousOn_id).pow (k + 1)).div_const _).mul hf')
  have hF_deriv : ∀ r ∈ Ioo 0 s, HasDerivWithinAt F (F' r) (Ioi r) r := fun r hr ↦ by
    have hsr : HasDerivWithinAt (fun u ↦ s - u) (-1) (Ioi r) r :=
      ((hasDerivAt_const r s).sub (hasDerivAt_id r)).hasDerivWithinAt.congr_deriv (by ring)
    have hpow : HasDerivWithinAt (fun u ↦ -((s - u) ^ (k + 1) / ((k + 1).factorial : ℝ)))
        ((s - r) ^ k / (k.factorial : ℝ)) (Ioi r) r := by
      refine (((hsr.pow (k + 1)).div_const ((k + 1).factorial : ℝ)).neg).congr_deriv ?_
      have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [show k + 1 - 1 = k by omega, hfac]; field_simp
    exact (hpow.mul (hd r hr)).congr_deriv (by dsimp only [F']; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs hF_cont hF_deriv
    (hF'_cont.intervalIntegrable_of_Icc hs)
  have h1 : IntervalIntegrable (fun r ↦ ((s - r) ^ k / (k.factorial : ℝ)) * f r) volume 0 s :=
    ((((continuousOn_const.sub continuousOn_id).pow k).div_const _).mul
      hf).intervalIntegrable_of_Icc hs
  have h2 : IntervalIntegrable
      (fun r ↦ ((s - r) ^ (k + 1) / ((k + 1).factorial : ℝ)) * f' r) volume 0 s :=
    ((((continuousOn_const.sub continuousOn_id).pow (k + 1)).div_const _).mul
      hf').intervalIntegrable_of_Icc hs
  have hsub := intervalIntegral.integral_sub h1 h2
  have hFs : F s = 0 := by simp [F]
  have hF0 : F 0 = -(s ^ (k + 1) / ((k + 1).factorial : ℝ)) * f 0 := by simp [F]
  linarith

/-- Fourth-order integral-remainder Taylor expansion for functions continuous on `[0, s]` with
continuous right derivatives up to order `4`. -/
theorem fourth_order_ftc_taylor_right {s : ℝ} (hs : 0 ≤ s) (g₀ g₁ g₂ g₃ g₄ : ℝ → ℝ)
    (hc0 : ContinuousOn g₀ (Icc 0 s)) (hc1 : ContinuousOn g₁ (Icc 0 s))
    (hc2 : ContinuousOn g₂ (Icc 0 s)) (hc3 : ContinuousOn g₃ (Icc 0 s))
    (hc4 : ContinuousOn g₄ (Icc 0 s))
    (hd0 : ∀ r ∈ Ioo 0 s, HasDerivWithinAt g₀ (g₁ r) (Ioi r) r)
    (hd1 : ∀ r ∈ Ioo 0 s, HasDerivWithinAt g₁ (g₂ r) (Ioi r) r)
    (hd2 : ∀ r ∈ Ioo 0 s, HasDerivWithinAt g₂ (g₃ r) (Ioi r) r)
    (hd3 : ∀ r ∈ Ioo 0 s, HasDerivWithinAt g₃ (g₄ r) (Ioi r) r) :
    g₀ s = g₀ 0 + s * g₁ 0 + (s ^ 2 / 2) * g₂ 0 + (s ^ 3 / 6) * g₃ 0 +
      ∫ r in (0 : ℝ)..s, ((s - r) ^ 3 / 6) * g₄ r := by
  have h0 := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs hc0 hd0
    (hc1.intervalIntegrable_of_Icc hs)
  have hstep0 : ∫ r in (0 : ℝ)..s, g₁ r =
      s * g₁ 0 + ∫ r in (0 : ℝ)..s, ((s - r) ^ 1 / ((1 : ℕ).factorial : ℝ)) * g₂ r := by
    simpa using ftc_right_power_step 0 hs hc1 hc2 hd1
  have hstep1 := ftc_right_power_step 1 hs hc2 hc3 hd2
  have hstep2 := ftc_right_power_step 2 hs hc3 hc4 hd3
  norm_num at hstep0 hstep1 hstep2
  linarith

/-- Two-sided derivative corollary of `fourth_order_ftc_taylor_right`. -/
theorem fourth_order_ftc_taylor {s : ℝ} (hs : 0 ≤ s) (g₀ g₁ g₂ g₃ g₄ : ℝ → ℝ)
    (hc4 : ContinuousOn g₄ (Icc 0 s))
    (hd0 : ∀ r ∈ Icc 0 s, HasDerivAt g₀ (g₁ r) r)
    (hd1 : ∀ r ∈ Icc 0 s, HasDerivAt g₁ (g₂ r) r)
    (hd2 : ∀ r ∈ Icc 0 s, HasDerivAt g₂ (g₃ r) r)
    (hd3 : ∀ r ∈ Icc 0 s, HasDerivAt g₃ (g₄ r) r) :
    g₀ s = g₀ 0 + s * g₁ 0 + (s ^ 2 / 2) * g₂ 0 + (s ^ 3 / 6) * g₃ 0 +
      ∫ r in (0 : ℝ)..s, ((s - r) ^ 3 / 6) * g₄ r :=
  fourth_order_ftc_taylor_right hs g₀ g₁ g₂ g₃ g₄
    (fun r hr ↦ (hd0 r hr).continuousAt.continuousWithinAt)
    (fun r hr ↦ (hd1 r hr).continuousAt.continuousWithinAt)
    (fun r hr ↦ (hd2 r hr).continuousAt.continuousWithinAt)
    (fun r hr ↦ (hd3 r hr).continuousAt.continuousWithinAt) hc4
    (fun r hr ↦ (hd0 r (Ioo_subset_Icc_self hr)).hasDerivWithinAt)
    (fun r hr ↦ (hd1 r (Ioo_subset_Icc_self hr)).hasDerivWithinAt)
    (fun r hr ↦ (hd2 r (Ioo_subset_Icc_self hr)).hasDerivWithinAt)
    (fun r hr ↦ (hd3 r (Ioo_subset_Icc_self hr)).hasDerivWithinAt)

end AbstractTaylor

/-! ### 2. Smooth Compact-Position / Polynomial-Velocity Function Classes -/

section RegularityClasses

variable {d m : ℕ}

/-- Slicewise smooth compact-`x` / polynomial-`v` regularity class on `PhaseSpace d`. -/
def IsSmoothCompactXPolySlice (n deg : ℕ) (ψ : PhaseSpace d → ℝ) : Prop :=
  ContDiff ℝ n ψ ∧
  (∃ R_x : ℝ, 0 ≤ R_x ∧ ∀ p : PhaseSpace d, R_x < ‖p.1‖ → ψ p = 0) ∧
  (∀ k ≤ n, ∃ C : ℝ, 0 ≤ C ∧
    ∀ p : PhaseSpace d, ‖iteratedFDeriv ℝ k ψ p‖ ≤ C * (1 + ‖p‖) ^ deg)

/-- Definitional unfolding of `IsSmoothCompactXPolySlice`. -/
theorem isSmoothCompactXPolySlice_def (n deg : ℕ) (ψ : PhaseSpace d → ℝ) :
    IsSmoothCompactXPolySlice n deg ψ ↔
      ContDiff ℝ n ψ ∧
      (∃ R_x : ℝ, 0 ≤ R_x ∧ ∀ p : PhaseSpace d, R_x < ‖p.1‖ → ψ p = 0) ∧
      (∀ k ≤ n, ∃ C : ℝ, 0 ≤ C ∧
        ∀ p : PhaseSpace d, ‖iteratedFDeriv ℝ k ψ p‖ ≤ C * (1 + ‖p‖) ^ deg) :=
  Iff.rfl

/-- Smooth compact-`x` / polynomial-`v` regularity class on `RegimeState d m`. -/
def IsSmoothCompactXPoly (n deg : ℕ) (g : RegimeState d m → ℝ) : Prop :=
  (∀ i, ContDiff ℝ n (fun p : PhaseSpace d ↦ g (p, i))) ∧
  (∃ R_x : ℝ, 0 ≤ R_x ∧ ∀ (p : PhaseSpace d) (i : Fin m), R_x < ‖p.1‖ → g (p, i) = 0) ∧
  (∀ k ≤ n, ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : PhaseSpace d) (i : Fin m),
    ‖iteratedFDeriv ℝ k (fun q : PhaseSpace d ↦ g (q, i)) p‖ ≤ C * (1 + ‖p‖) ^ deg)

/-- Definitional unfolding of `IsSmoothCompactXPoly`. -/
theorem isSmoothCompactXPoly_def (n deg : ℕ) (g : RegimeState d m → ℝ) :
    IsSmoothCompactXPoly n deg g ↔
      (∀ i, ContDiff ℝ n (fun p : PhaseSpace d ↦ g (p, i))) ∧
      (∃ R_x : ℝ, 0 ≤ R_x ∧ ∀ (p : PhaseSpace d) (i : Fin m), R_x < ‖p.1‖ → g (p, i) = 0) ∧
      (∀ k ≤ n, ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : PhaseSpace d) (i : Fin m),
        ‖iteratedFDeriv ℝ k (fun q : PhaseSpace d ↦ g (q, i)) p‖ ≤ C * (1 + ‖p‖) ^ deg) :=
  Iff.rfl

/-- `IsSmoothCompactXPoly` holds iff every regime slice satisfies `IsSmoothCompactXPolySlice`. -/
theorem isSmoothCompactXPoly_iff_slice {n deg : ℕ} {g : RegimeState d m → ℝ} :
    IsSmoothCompactXPoly n deg g ↔
      ∀ i : Fin m, IsSmoothCompactXPolySlice n deg (fun p ↦ g (p, i)) := by
  refine ⟨fun ⟨hcd, ⟨R, hR0, hR⟩, hbd⟩ i ↦ ⟨hcd i, ⟨R, hR0, fun p hp ↦ hR p i hp⟩,
    fun k hk ↦ let ⟨C, hC0, hC⟩ := hbd k hk; ⟨C, hC0, fun p ↦ hC p i⟩⟩, fun h ↦ ?_⟩
  rcases isEmpty_or_nonempty (Fin m) with hem | hne
  · exact ⟨fun i ↦ (IsEmpty.false i).elim, ⟨0, le_rfl, fun _ i ↦ (IsEmpty.false i).elim⟩,
      fun _ _ ↦ ⟨0, le_rfl, fun _ i ↦ (IsEmpty.false i).elim⟩⟩
  · choose R hR0 hR using fun i ↦ (h i).2.1
    refine ⟨fun i ↦ (h i).1, ⟨Finset.univ.sup' Finset.univ_nonempty R,
      (hR0 hne.some).trans (Finset.le_sup' R (Finset.mem_univ _)), fun p i hp ↦
        hR i p ((Finset.le_sup' R (Finset.mem_univ i)).trans_lt hp)⟩, fun k hk ↦ ?_⟩
    choose C hC0 hC using fun i ↦ (h i).2.2 k hk
    exact ⟨Finset.univ.sup' Finset.univ_nonempty C,
      (hC0 hne.some).trans (Finset.le_sup' C (Finset.mem_univ _)), fun p i ↦
        (hC i p).trans (mul_le_mul_of_nonneg_right
          (Finset.le_sup' C (Finset.mem_univ i)) (by positivity))⟩

/-- If `ψ` vanishes for `R_x < ‖p.1‖`, then all iterated derivatives vanish there. -/
theorem iteratedFDeriv_eq_zero_of_ball_x {ψ : PhaseSpace d → ℝ} {R_x : ℝ}
    (hR : ∀ p : PhaseSpace d, R_x < ‖p.1‖ → ψ p = 0) {p : PhaseSpace d} (hp : R_x < ‖p.1‖)
    (k : ℕ) : iteratedFDeriv ℝ k ψ p = 0 := by
  have hopen : IsOpen {q : PhaseSpace d | R_x < ‖q.1‖} :=
    isOpen_lt continuous_const (continuous_norm.comp continuous_fst)
  have hev : ψ =ᶠ[𝓝 p] (fun _ : PhaseSpace d ↦ (0 : ℝ)) :=
    Filter.eventually_of_mem (hopen.mem_nhds hp) fun q hq ↦ hR q hq
  rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply]

private lemma norm_iteratedFDeriv_clm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (j : ℕ) (p : E) :
    ‖iteratedFDeriv ℝ j L p‖ ≤ ‖L‖ * (1 + ‖p‖) := by
  match j with
  | 0 =>
    rw [norm_iteratedFDeriv_zero]
    exact (L.le_opNorm p).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) (norm_nonneg L))
  | 1 =>
    rw [norm_iteratedFDeriv_one, L.fderiv]
    exact le_mul_of_one_le_right (norm_nonneg L) (by linarith [norm_nonneg p])
  | k + 2 =>
    rw [← norm_iteratedFDeriv_fderiv]
    have hf : fderiv ℝ L = fun _ ↦ L := funext fun x ↦ L.fderiv
    rw [hf, iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
    positivity

/-- Monotonicity of `IsSmoothCompactXPolySlice` in regularity order and polynomial degree. -/
theorem isSmoothCompactXPolySlice_mono {n₁ n₂ deg₁ deg₂ : ℕ} (hn : n₁ ≤ n₂)
    (hdeg : deg₁ ≤ deg₂) {ψ : PhaseSpace d → ℝ} (hψ : IsSmoothCompactXPolySlice n₂ deg₁ ψ) :
    IsSmoothCompactXPolySlice n₁ deg₂ ψ := by
  refine ⟨hψ.1.of_le (by exact_mod_cast hn), hψ.2.1, fun k hk ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := hψ.2.2 k (hk.trans hn)
  exact ⟨C, hC0, fun p ↦ (hC p).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith [norm_nonneg p]) hdeg) hC0)⟩

/-- The zero slice function belongs to `IsSmoothCompactXPolySlice n deg`. -/
theorem isSmoothCompactXPolySlice_zero (n deg : ℕ) :
    IsSmoothCompactXPolySlice (d := d) n deg 0 :=
  ⟨contDiff_zero_fun, ⟨0, le_rfl, fun _ _ ↦ rfl⟩,
    fun k _ ↦ ⟨0, le_rfl, fun p ↦ by simp⟩⟩

/-- `IsSmoothCompactXPolySlice` is closed under addition. -/
theorem isSmoothCompactXPolySlice_add {n deg : ℕ} {ψ₁ ψ₂ : PhaseSpace d → ℝ}
    (h₁ : IsSmoothCompactXPolySlice n deg ψ₁) (h₂ : IsSmoothCompactXPolySlice n deg ψ₂) :
    IsSmoothCompactXPolySlice n deg (ψ₁ + ψ₂) := by
  obtain ⟨hcd₁, ⟨R₁, hR₁0, hR₁⟩, hb₁⟩ := h₁
  obtain ⟨hcd₂, ⟨R₂, hR₂0, hR₂⟩, hb₂⟩ := h₂
  refine ⟨hcd₁.add hcd₂, ⟨max R₁ R₂, le_max_of_le_left hR₁0, fun p hp ↦ ?_⟩, fun k hk ↦ ?_⟩
  · simp [hR₁ p ((le_max_left R₁ R₂).trans_lt hp), hR₂ p ((le_max_right R₁ R₂).trans_lt hp)]
  · obtain ⟨C₁, hC₁0, hC₁⟩ := hb₁ k hk
    obtain ⟨C₂, hC₂0, hC₂⟩ := hb₂ k hk
    refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun p ↦ ?_⟩
    have hid : iteratedFDeriv ℝ k (ψ₁ + ψ₂) p =
        iteratedFDeriv ℝ k ψ₁ p + iteratedFDeriv ℝ k ψ₂ p := by
      have h1 : ContDiffAt ℝ k ψ₁ p := (hcd₁.of_le (by exact_mod_cast hk)).contDiffAt
      have h2 : ContDiffAt ℝ k ψ₂ p := (hcd₂.of_le (by exact_mod_cast hk)).contDiffAt
      exact iteratedFDeriv_add_apply h1 h2
    rw [hid]
    calc ‖iteratedFDeriv ℝ k ψ₁ p + iteratedFDeriv ℝ k ψ₂ p‖
        ≤ ‖iteratedFDeriv ℝ k ψ₁ p‖ + ‖iteratedFDeriv ℝ k ψ₂ p‖ := norm_add_le _ _
      _ ≤ C₁ * (1 + ‖p‖) ^ deg + C₂ * (1 + ‖p‖) ^ deg := add_le_add (hC₁ p) (hC₂ p)
      _ = (C₁ + C₂) * (1 + ‖p‖) ^ deg := by ring

/-- `IsSmoothCompactXPolySlice` is closed under scalar multiplication. -/
theorem isSmoothCompactXPolySlice_smul {n deg : ℕ} (c : ℝ) {ψ : PhaseSpace d → ℝ}
    (hψ : IsSmoothCompactXPolySlice n deg ψ) :
    IsSmoothCompactXPolySlice n deg (c • ψ) := by
  obtain ⟨hcd, ⟨R, hR0, hR⟩, hb⟩ := hψ
  refine ⟨contDiff_const.smul hcd, ⟨R, hR0, fun p hp ↦ by simp [hR p hp]⟩, fun k hk ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := hb k hk
  refine ⟨|c| * C, mul_nonneg (abs_nonneg c) hC0, fun p ↦ ?_⟩
  have hid : iteratedFDeriv ℝ k (c • ψ) p = c • iteratedFDeriv ℝ k ψ p :=
    iteratedFDeriv_const_smul_apply (hcd.of_le (by exact_mod_cast hk)).contDiffAt
  rw [hid, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC p) (abs_nonneg c)

/-- Compactly supported `C^∞` slice functions belong to `IsSmoothCompactXPolySlice n 0`. -/
theorem isSmoothCompactXPolySlice_of_contDiff_hasCompactSupport (n : ℕ)
    {ψ : PhaseSpace d → ℝ} (hcd : ContDiff ℝ (⊤ : ℕ∞) ψ) (hsupp : HasCompactSupport ψ) :
    IsSmoothCompactXPolySlice n 0 ψ := by
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall 0
  refine ⟨hcd.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)),
    ⟨max R 0, le_max_right R 0, fun p hp ↦ ?_⟩, fun k _ ↦ ?_⟩
  · apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hnorm : ‖p‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
    linarith [norm_fst_le_phase p, le_max_left R 0]
  · have hksupp : HasCompactSupport (iteratedFDeriv ℝ k ψ) :=
      hsupp.mono' fun p hp ↦ by
        by_contra hnot
        have hev : ψ =ᶠ[𝓝 p] (fun _ : PhaseSpace d ↦ (0 : ℝ)) :=
          Filter.eventually_of_mem ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot)
            fun q hq ↦ image_eq_zero_of_notMem_tsupport hq
        rw [Function.mem_support, (hev.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_fun_zero,
          Pi.zero_apply] at hp
        exact hp rfl
    have hkcont : Continuous (iteratedFDeriv ℝ k ψ) :=
      hcd.continuous_iteratedFDeriv (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
    obtain ⟨C, hC⟩ := hksupp.exists_bound_of_continuous hkcont
    refine ⟨max C 0, le_max_right C 0, fun p ↦ ?_⟩
    simpa only [pow_zero, mul_one] using (hC p).trans (le_max_left C 0)

/-- Compactly supported `C^∞` functions belong to `IsSmoothCompactXPoly n 0` for all `n`. -/
theorem isSmoothCompactXPoly_of_contDiff_hasCompactSupport (n : ℕ) {f : RegimeState d m → ℝ}
    (hf_cd : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun p : PhaseSpace d ↦ f (p, i)))
    (hf_supp : ∀ i, HasCompactSupport (fun p : PhaseSpace d ↦ f (p, i))) :
    IsSmoothCompactXPoly n 0 f :=
  isSmoothCompactXPoly_iff_slice.mpr fun i ↦
    isSmoothCompactXPolySlice_of_contDiff_hasCompactSupport n (hf_cd i) (hf_supp i)

/-- Monotonicity of `IsSmoothCompactXPoly` in regularity order and velocity polynomial degree. -/
theorem IsSmoothCompactXPoly.mono {n₁ n₂ deg₁ deg₂ : ℕ} (hn : n₁ ≤ n₂) (hdeg : deg₁ ≤ deg₂)
    {g : RegimeState d m → ℝ} (hg : IsSmoothCompactXPoly n₂ deg₁ g) :
    IsSmoothCompactXPoly n₁ deg₂ g :=
  isSmoothCompactXPoly_iff_slice.mpr fun i ↦
    isSmoothCompactXPolySlice_mono hn hdeg (isSmoothCompactXPoly_iff_slice.mp hg i)

/-- The zero observable belongs to `IsSmoothCompactXPoly n deg`. -/
theorem isSmoothCompactXPoly_zero (n deg : ℕ) :
    IsSmoothCompactXPoly (d := d) (m := m) n deg 0 :=
  isSmoothCompactXPoly_iff_slice.mpr fun _ ↦ isSmoothCompactXPolySlice_zero n deg

/-- `IsSmoothCompactXPoly` is closed under addition. -/
theorem IsSmoothCompactXPoly.add {n deg : ℕ} {g₁ g₂ : RegimeState d m → ℝ}
    (h₁ : IsSmoothCompactXPoly n deg g₁) (h₂ : IsSmoothCompactXPoly n deg g₂) :
    IsSmoothCompactXPoly n deg (g₁ + g₂) :=
  isSmoothCompactXPoly_iff_slice.mpr fun i ↦
    isSmoothCompactXPolySlice_add (isSmoothCompactXPoly_iff_slice.mp h₁ i)
      (isSmoothCompactXPoly_iff_slice.mp h₂ i)

/-- `IsSmoothCompactXPoly` is closed under scalar multiplication. -/
theorem IsSmoothCompactXPoly.smul {n deg : ℕ} (c : ℝ) {g : RegimeState d m → ℝ}
    (hg : IsSmoothCompactXPoly n deg g) : IsSmoothCompactXPoly n deg (c • g) :=
  isSmoothCompactXPoly_iff_slice.mpr fun i ↦
    isSmoothCompactXPolySlice_smul c (isSmoothCompactXPoly_iff_slice.mp hg i)

/-- Multiplication by a `C^n` position-only function preserves `IsSmoothCompactXPolySlice`. -/
theorem isSmoothCompactXPolySlice_mul_fst {n deg : ℕ}
    {a : EuclideanSpace ℝ (Fin d) → ℝ} (ha : ContDiff ℝ n a) {ψ : PhaseSpace d → ℝ}
    (hψ : IsSmoothCompactXPolySlice n deg ψ) :
    IsSmoothCompactXPolySlice n deg (fun p ↦ a p.1 * ψ p) := by
  obtain ⟨hcd, ⟨R, hR0, hR⟩, hb⟩ := hψ
  refine ⟨(ha.comp contDiff_fst).mul hcd, ⟨R, hR0, fun p hp ↦ by simp [hR p hp]⟩, fun k hk ↦ ?_⟩
  have hM : ∀ i : Fin (k + 1), ∃ M ≥ 0,
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        ‖iteratedFDeriv ℝ i.1 a x‖ ≤ M := fun i ↦ by
    have hik : i.1 ≤ k := Nat.lt_succ_iff.mp i.isLt
    have hcont : Continuous (iteratedFDeriv ℝ i.1 a) :=
      ha.continuous_iteratedFDeriv (by exact_mod_cast (hik.trans hk))
    obtain ⟨M, hM⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).exists_bound_of_continuousOn
        hcont.continuousOn
    exact ⟨max M 0, le_max_right M 0, fun x hx ↦ (hM x hx).trans (le_max_left M 0)⟩
  choose M hM0 hM_bd using hM
  have hC : ∀ i : Fin (k + 1), ∃ C ≥ 0,
      ∀ p : PhaseSpace d, ‖iteratedFDeriv ℝ i.1 ψ p‖ ≤ C * (1 + ‖p‖) ^ deg := fun i ↦
    hb i.1 ((Nat.lt_succ_iff.mp i.isLt).trans hk)
  choose C hC0 hC_bd using hC
  let K : ℝ := ∑ i : Fin (k + 1),
    (k.choose i.1 : ℝ) * M i * C ⟨k - i.1, Nat.lt_succ_of_le (Nat.sub_le k i.1)⟩
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hM0 i)) (hC0 _)
  refine ⟨K, hK0, fun p ↦ ?_⟩
  by_cases hp : R < ‖p.1‖
  · have hzero : (fun q : PhaseSpace d ↦ a q.1 * ψ q) =ᶠ[𝓝 p] 0 := by
      have hopen : IsOpen {q : PhaseSpace d | R < ‖q.1‖} :=
        isOpen_lt continuous_const (continuous_norm.comp continuous_fst)
      filter_upwards [hopen.mem_nhds hp] with q hq
      simp [hR q hq]
    rw [(hzero.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    exact mul_nonneg hK0 (by positivity)
  · have hpball : p.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using not_lt.mp hp
    have hmul := norm_iteratedFDeriv_mul_le (ha.comp contDiff_fst) hcd p (by exact_mod_cast hk)
    refine hmul.trans ?_
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦
        (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (a ∘ Prod.fst) p‖ *
          ‖iteratedFDeriv ℝ (k - i) ψ p‖) (k + 1),
      Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hik : i.1 ≤ k := Nat.lt_succ_iff.mp i.isLt
    let fstCLM : PhaseSpace d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
    have hfst : ‖fstCLM‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ ?_
      simpa [fstCLM] using norm_fst_le_phase q
    have hcomp : ‖iteratedFDeriv ℝ i.1 (a ∘ Prod.fst) p‖ ≤ M i := by
      have hcd_i : ContDiff ℝ i.1 a := ha.of_le (by exact_mod_cast (hik.trans hk))
      rw [show (a ∘ Prod.fst : PhaseSpace d → ℝ) = a ∘ fstCLM from rfl,
        fstCLM.iteratedFDeriv_comp_right hcd_i p le_rfl]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      have hprod : ∏ _j : Fin i.1, ‖fstCLM‖ ≤ 1 := by
        simpa using pow_le_pow_left₀ (norm_nonneg _) hfst i.1
      calc ‖iteratedFDeriv ℝ i.1 a (fstCLM p)‖ * ∏ _j : Fin i.1, ‖fstCLM‖
          ≤ M i * 1 := mul_le_mul (hM_bd i p.1 hpball) hprod
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (hM0 i)
        _ = M i := mul_one _
    have hψ_i : ‖iteratedFDeriv ℝ (k - i.1) ψ p‖ ≤
        C ⟨k - i.1, Nat.lt_succ_of_le (Nat.sub_le k i.1)⟩ * (1 + ‖p‖) ^ deg :=
      hC_bd ⟨k - i.1, Nat.lt_succ_of_le (Nat.sub_le k i.1)⟩ p
    have hMi0 : 0 ≤ M i := hM0 i
    calc (k.choose i.1 : ℝ) * ‖iteratedFDeriv ℝ i.1 (a ∘ Prod.fst) p‖ *
          ‖iteratedFDeriv ℝ (k - i.1) ψ p‖
        ≤ (k.choose i.1 : ℝ) * M i *
            (C ⟨k - i.1, Nat.lt_succ_of_le (Nat.sub_le k i.1)⟩ * (1 + ‖p‖) ^ deg) := by gcongr
      _ = (k.choose i.1 : ℝ) * M i * C ⟨k - i.1, Nat.lt_succ_of_le (Nat.sub_le k i.1)⟩ *
            (1 + ‖p‖) ^ deg := by ring

/-- Directional derivative along a constant vector `v₀` maps `IsSmoothCompactXPolySlice (n + 1) deg`
into `IsSmoothCompactXPolySlice n deg`. -/
theorem isSmoothCompactXPolySlice_fderiv_const {n deg : ℕ} {ψ : PhaseSpace d → ℝ}
    (hψ : IsSmoothCompactXPolySlice (n + 1) deg ψ) (v₀ : PhaseSpace d) :
    IsSmoothCompactXPolySlice n deg (fun p ↦ fderiv ℝ ψ p v₀) := by
  obtain ⟨hcd, ⟨R, hR0, hR⟩, hb⟩ := hψ
  have hfd : ContDiff ℝ n (fderiv ℝ ψ) :=
    hcd.fderiv_right (by norm_cast : (n : ℕ∞ω) + 1 ≤ ((n + 1 : ℕ) : ℕ∞ω))
  refine ⟨hfd.clm_apply contDiff_const, ⟨R, hR0, fun p hp ↦ ?_⟩, fun k hk ↦ ?_⟩
  · have hev : ψ =ᶠ[𝓝 p] (fun _ : PhaseSpace d ↦ (0 : ℝ)) := by
      have hopen : IsOpen {q : PhaseSpace d | R < ‖q.1‖} :=
        isOpen_lt continuous_const (continuous_norm.comp continuous_fst)
      filter_upwards [hopen.mem_nhds hp] with q hq using hR q hq
    dsimp only; rw [hev.fderiv_eq, fderiv_fun_const]; simp
  · obtain ⟨C, hC0, hC⟩ := hb (k + 1) (Nat.add_le_add_right hk 1)
    refine ⟨‖v₀‖ * C, mul_nonneg (norm_nonneg v₀) hC0, fun p ↦ ?_⟩
    have h1 := norm_iteratedFDeriv_clm_apply_const
      (hfd.contDiffAt (x := p)) (by exact_mod_cast hk) (c := v₀)
    rw [norm_iteratedFDeriv_fderiv] at h1
    exact h1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hC p) (norm_nonneg v₀))

/-- Directional derivative along a continuous linear map `L` maps
`IsSmoothCompactXPolySlice (n + 1) deg` into `IsSmoothCompactXPolySlice n (deg + 1)`. -/
theorem isSmoothCompactXPolySlice_fderiv_clm {n deg : ℕ} {ψ : PhaseSpace d → ℝ}
    (hψ : IsSmoothCompactXPolySlice (n + 1) deg ψ) (L : PhaseSpace d →L[ℝ] PhaseSpace d) :
    IsSmoothCompactXPolySlice n (deg + 1) (fun p ↦ fderiv ℝ ψ p (L p)) := by
  obtain ⟨hcd, ⟨R, hR0, hR⟩, hb⟩ := hψ
  have hfd : ContDiff ℝ n (fderiv ℝ ψ) :=
    hcd.fderiv_right (by norm_cast : (n : ℕ∞ω) + 1 ≤ ((n + 1 : ℕ) : ℕ∞ω))
  refine ⟨hfd.clm_apply (L.contDiff : ContDiff ℝ n L), ⟨R, hR0, fun p hp ↦ ?_⟩, fun k hk ↦ ?_⟩
  · have hev : ψ =ᶠ[𝓝 p] (fun _ : PhaseSpace d ↦ (0 : ℝ)) := by
      have hopen : IsOpen {q : PhaseSpace d | R < ‖q.1‖} :=
        isOpen_lt continuous_const (continuous_norm.comp continuous_fst)
      filter_upwards [hopen.mem_nhds hp] with q hq using hR q hq
    dsimp only; rw [hev.fderiv_eq, fderiv_fun_const]; simp
  · have hC : ∀ i : Fin (k + 1), ∃ C ≥ 0,
        ∀ p : PhaseSpace d, ‖iteratedFDeriv ℝ (i.1 + 1) ψ p‖ ≤ C * (1 + ‖p‖) ^ deg := fun i ↦
      hb (i.1 + 1) (Nat.add_le_add_right ((Nat.lt_succ_iff.mp i.isLt).trans hk) 1)
    choose C hC0 hC_bd using hC
    let K : ℝ := ∑ i : Fin (k + 1), (k.choose i.1 : ℝ) * C i * ‖L‖
    refine ⟨K, Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC0 i)) (norm_nonneg L), fun p ↦ ?_⟩
    have hclm := norm_iteratedFDeriv_clm_apply hfd (L.contDiff : ContDiff ℝ n L) p
      (by exact_mod_cast hk)
    refine hclm.trans ?_
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦
        (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fderiv ℝ ψ) p‖ *
          ‖iteratedFDeriv ℝ (k - i) L p‖) (k + 1),
      Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hCi : ‖iteratedFDeriv ℝ i.1 (fderiv ℝ ψ) p‖ ≤ C i * (1 + ‖p‖) ^ deg := by
      rw [norm_iteratedFDeriv_fderiv]; exact hC_bd i p
    have hLi : ‖iteratedFDeriv ℝ (k - i.1) L p‖ ≤ ‖L‖ * (1 + ‖p‖) :=
      norm_iteratedFDeriv_clm_le L (k - i.1) p
    have hCi0 : 0 ≤ C i := hC0 i
    calc (k.choose i.1 : ℝ) * ‖iteratedFDeriv ℝ i.1 (fderiv ℝ ψ) p‖ *
          ‖iteratedFDeriv ℝ (k - i.1) L p‖
        ≤ (k.choose i.1 : ℝ) * (C i * (1 + ‖p‖) ^ deg) * (‖L‖ * (1 + ‖p‖)) := by gcongr
      _ = (k.choose i.1 : ℝ) * C i * ‖L‖ * (1 + ‖p‖) ^ (deg + 1) := by rw [pow_succ]; ring

/-- Multiplication by a continuous linear functional `L : PhaseSpace d →L[ℝ] ℝ` maps
`IsSmoothCompactXPolySlice n deg` into `IsSmoothCompactXPolySlice n (deg + 1)`. -/
theorem isSmoothCompactXPolySlice_clm_mul {n deg : ℕ}
    (L : PhaseSpace d →L[ℝ] ℝ) {ψ : PhaseSpace d → ℝ}
    (hψ : IsSmoothCompactXPolySlice n deg ψ) :
    IsSmoothCompactXPolySlice n (deg + 1) (fun p ↦ L p * ψ p) := by
  obtain ⟨hcd, ⟨R, hR0, hR⟩, hb⟩ := hψ
  refine ⟨(L.contDiff : ContDiff ℝ n L).mul hcd,
    ⟨R, hR0, fun p hp ↦ by simp [hR p hp]⟩, fun k hk ↦ ?_⟩
  have hC : ∀ i : Fin (k + 1), ∃ C ≥ 0,
      ∀ p : PhaseSpace d, ‖iteratedFDeriv ℝ i.1 ψ p‖ ≤ C * (1 + ‖p‖) ^ deg := fun i ↦
    hb i.1 ((Nat.lt_succ_iff.mp i.isLt).trans hk)
  choose C hC0 hC_bd using hC
  let K : ℝ := ∑ i : Fin (k + 1),
    (k.choose i.1 : ℝ) * ‖L‖ * C ⟨k - i.1, Nat.lt_succ_of_le (Nat.sub_le k i.1)⟩
  refine ⟨K, Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg L)) (hC0 _), fun p ↦ ?_⟩
  refine (norm_iteratedFDeriv_mul_le (L.contDiff : ContDiff ℝ n L) hcd p
    (by exact_mod_cast hk)).trans ?_
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦
      (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i L p‖ * ‖iteratedFDeriv ℝ (k - i) ψ p‖) (k + 1),
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hLi := norm_iteratedFDeriv_clm_le L i.1 p
  have hCi : ‖iteratedFDeriv ℝ (k - i.1) ψ p‖ ≤
      C ⟨k - i.1, Nat.lt_succ_of_le (Nat.sub_le k i.1)⟩ * (1 + ‖p‖) ^ deg :=
    hC_bd ⟨k - i.1, Nat.lt_succ_of_le (Nat.sub_le k i.1)⟩ p
  calc (k.choose i.1 : ℝ) * ‖iteratedFDeriv ℝ i.1 L p‖ * ‖iteratedFDeriv ℝ (k - i.1) ψ p‖
      ≤ (k.choose i.1 : ℝ) * (‖L‖ * (1 + ‖p‖)) *
          (C ⟨k - i.1, Nat.lt_succ_of_le (Nat.sub_le k i.1)⟩ * (1 + ‖p‖) ^ deg) := by gcongr
    _ = (k.choose i.1 : ℝ) * ‖L‖ * C ⟨k - i.1, Nat.lt_succ_of_le (Nat.sub_le k i.1)⟩ *
          (1 + ‖p‖) ^ (deg + 1) := by rw [pow_succ]; ring

/-- Polynomial moments `(c + ‖w‖) ^ deg` are integrable under `stdGaussian` for `0 ≤ c`. -/
theorem integrable_const_add_norm_pow_stdGaussian (d deg : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ (c + ‖w‖) ^ deg)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  rcases eq_or_ne deg 0 with rfl | hdeg0
  · simp
  · have hmem := (memLp_const c).add (IsGaussian.memLp_id μ deg (by simp)).norm
    simpa [Real.norm_of_nonneg (add_nonneg hc (norm_nonneg _))] using
      hmem.integrable_norm_pow (mod_cast hdeg0)

/-- Power bound `(∑ j : Fin n, x j) ^ deg ≤ n ^ deg * ∑ j : Fin n, x j ^ deg` for `0 < n` and
nonnegative `x`. -/
theorem fin_sum_nonneg_pow_le {n : ℕ} (hn : 0 < n) (deg : ℕ) (x : Fin n → ℝ)
    (hx : ∀ j, 0 ≤ x j) :
    (∑ j : Fin n, x j) ^ deg ≤ (n : ℝ) ^ deg * ∑ j : Fin n, x j ^ deg := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image Finset.univ x hne
  have hsum : ∑ j : Fin n, x j ≤ (n : ℝ) * x j₀ := by
    calc ∑ j : Fin n, x j ≤ ∑ _j : Fin n, x j₀ :=
          Finset.sum_le_sum fun j _ ↦ hj₀ j (Finset.mem_univ j)
      _ = (n : ℝ) * x j₀ := by simp
  have hpow : (∑ j : Fin n, x j) ^ deg ≤ ((n : ℝ) * x j₀) ^ deg :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun j _ ↦ hx j) hsum deg
  have hj_le : x j₀ ^ deg ≤ ∑ j : Fin n, x j ^ deg :=
    Finset.single_le_sum (fun j _ ↦ pow_nonneg (hx j) deg) (Finset.mem_univ j₀)
  calc (∑ j : Fin n, x j) ^ deg ≤ ((n : ℝ) * x j₀) ^ deg := hpow
    _ = (n : ℝ) ^ deg * x j₀ ^ deg := by rw [mul_pow]
    _ ≤ (n : ℝ) ^ deg * ∑ j : Fin n, x j ^ deg := by gcongr

/-- Elementary power bound `(a + b) ^ deg ≤ 2 ^ deg * (a ^ deg + b ^ deg)` for `0 ≤ a`, `0 ≤ b`. -/
theorem add_pow_le_two_pow (deg : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ deg ≤ (2 : ℝ) ^ deg * (a ^ deg + b ^ deg) := by
  have h1 : (a + b) ^ deg ≤ (2 * max a b) ^ deg :=
    pow_le_pow_left₀ (add_nonneg ha hb) (by linarith [le_max_left a b, le_max_right a b]) deg
  have h2 : (max a b) ^ deg ≤ a ^ deg + b ^ deg := by
    rcases le_total a b with hab | hab
    · rw [max_eq_right hab]; linarith [pow_nonneg ha deg]
    · rw [max_eq_left hab]; linarith [pow_nonneg hb deg]
  calc (a + b) ^ deg ≤ (2 * max a b) ^ deg := h1
    _ = (2 : ℝ) ^ deg * (max a b) ^ deg := by rw [mul_pow]
    _ ≤ (2 : ℝ) ^ deg * (a ^ deg + b ^ deg) := by gcongr

/-- Linear velocity-refreshment map `(x, v) ↦ (x, cos φ • v)` on `PhaseSpace d`. -/
def refreshMap (φ : ℝ) : PhaseSpace d →L[ℝ] PhaseSpace d :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).prod
    ((Real.cos φ) • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)))

/-- Definitional unfolding of `refreshMap`. -/
theorem refreshMap_def (φ : ℝ) :
    refreshMap (d := d) φ =
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).prod
        ((Real.cos φ) • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d))) := by
  rw [refreshMap]

/-- First coordinate of `refreshMap φ p` is `p.1`. -/
@[simp] theorem refreshMap_fst (φ : ℝ) (p : PhaseSpace d) : (refreshMap φ p).1 = p.1 := by
  rw [refreshMap]; rfl

/-- Second coordinate of `refreshMap φ p` is `Real.cos φ • p.2`. -/
@[simp] theorem refreshMap_snd (φ : ℝ) (p : PhaseSpace d) :
    (refreshMap φ p).2 = Real.cos φ • p.2 := by
  rw [refreshMap]; rfl

/-- `refreshMap φ` is non-expansive on `PhaseSpace d`. -/
theorem norm_refreshMap_le (φ : ℝ) (p : PhaseSpace d) : ‖refreshMap φ p‖ ≤ ‖p‖ := by
  rw [norm_phase_eq_max, norm_phase_eq_max, refreshMap_fst, refreshMap_snd, norm_smul,
    Real.norm_eq_abs]
  exact max_le (le_max_left _ _) ((mul_le_of_le_one_left (norm_nonneg _)
    (Real.abs_cos_le_one φ)).trans (le_max_right _ _))

/-- Operator norm of `refreshMap φ` is at most `1`. -/
theorem opNorm_refreshMap_le (φ : ℝ) :
    ‖(refreshMap φ : PhaseSpace d →L[ℝ] PhaseSpace d)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦
    (norm_refreshMap_le φ p).trans (one_mul _).symm.le

/-- Triangle-type bound `‖refreshMap φ p + (0, sin φ • w)‖ ≤ ‖p‖ + ‖w‖`. -/
theorem norm_refreshMap_add_le (φ : ℝ) (p : PhaseSpace d)
    (w : EuclideanSpace ℝ (Fin d)) : ‖refreshMap φ p + (0, Real.sin φ • w)‖ ≤ ‖p‖ + ‖w‖ := by
  refine (norm_add_le _ _).trans (add_le_add (norm_refreshMap_le φ p) ?_)
  rw [norm_phase_eq_max, norm_zero, max_eq_right (norm_nonneg _), norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one φ)

private lemma hasFDerivAt_integral_refreshMap_poly (φ : ℝ) (deg : ℕ)
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : PhaseSpace d → G) (hF1 : ContDiff ℝ 1 F)
    {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hb₀ : ∀ q : PhaseSpace d, ‖F q‖ ≤ C₀ * (1 + ‖q‖) ^ deg)
    (hb₁ : ∀ q : PhaseSpace d, ‖fderiv ℝ F q‖ ≤ C₁ * (1 + ‖q‖) ^ deg) (p₀ : PhaseSpace d) :
    HasFDerivAt (fun p : PhaseSpace d ↦ ∫ w : EuclideanSpace ℝ (Fin d),
        F (refreshMap φ p + (0, Real.sin φ • w)) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))))
      (∫ w : EuclideanSpace ℝ (Fin d),
        ((ContinuousLinearMap.compL ℝ (PhaseSpace d) (PhaseSpace d) G).flip (refreshMap φ))
          (fderiv ℝ F (refreshMap φ p₀ + (0, Real.sin φ • w)))
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) p₀ := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  let preL := (ContinuousLinearMap.compL ℝ (PhaseSpace d) (PhaseSpace d) G).flip (refreshMap φ)
  let DF := fun q ↦ preL (fderiv ℝ F q)
  have hwc : ∀ p, Continuous fun w : EuclideanSpace ℝ (Fin d) ↦
      refreshMap φ p + (0, Real.sin φ • w) :=
    fun _ ↦ continuous_const.add (continuous_const.prodMk (continuous_const_smul (Real.sin φ)))
  have hdom0 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      C₀ * ((1 + ‖p₀‖) + ‖w‖) ^ deg) μ :=
    (integrable_const_add_norm_pow_stdGaussian d deg (by positivity)).const_mul C₀
  have hdom1 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      (‖preL‖ * C₁) * ((2 + ‖p₀‖) + ‖w‖) ^ deg) μ :=
    (integrable_const_add_norm_pow_stdGaussian d deg (by positivity)).const_mul _
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun p' w ↦ DF (refreshMap φ p' + (0, Real.sin φ • w)))
    (Metric.ball_mem_nhds p₀ zero_lt_one)
    (Eventually.of_forall fun p' ↦ (hF1.continuous.comp (hwc p')).aestronglyMeasurable)
    (hdom0.mono' (hF1.continuous.comp (hwc p₀)).aestronglyMeasurable (ae_of_all _ fun w ↦ by
      refine (hb₀ _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hC₀)
      linarith [norm_refreshMap_add_le φ p₀ w]))
    ((preL.continuous.comp (hF1.continuous_fderiv one_ne_zero)).comp (hwc p₀)).aestronglyMeasurable
    (ae_of_all _ fun w p' hp' ↦ by
      have hp'n : ‖p'‖ ≤ 1 + ‖p₀‖ := by
        have hd : ‖p' - p₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hp'
        linarith [norm_sub_norm_le p' p₀]
      calc ‖DF (refreshMap φ p' + (0, Real.sin φ • w))‖
          ≤ ‖preL‖ * ‖fderiv ℝ F (refreshMap φ p' + (0, Real.sin φ • w))‖ := preL.le_opNorm _
        _ ≤ ‖preL‖ * (C₁ * (1 + ‖refreshMap φ p' + (0, Real.sin φ • w)‖) ^ deg) :=
            mul_le_mul_of_nonneg_left (hb₁ _) (norm_nonneg _)
        _ ≤ ‖preL‖ * C₁ * ((2 + ‖p₀‖) + ‖w‖) ^ deg := by
            rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _)
              (mul_nonneg (norm_nonneg _) hC₁)
            linarith [norm_refreshMap_add_le φ p' w])
    hdom1 (ae_of_all _ fun w p' _ ↦ (hF1.differentiable one_ne_zero _).hasFDerivAt.comp p'
      ((refreshMap φ).hasFDerivAt.add_const (0, Real.sin φ • w)))

private lemma contDiff_and_bound_integral_refreshMap_poly (φ : ℝ) (n deg : ℕ) :
    ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      (F : PhaseSpace d → G), ContDiff ℝ n F →
      (∀ k ≤ n, ∃ C ≥ 0, ∀ q : PhaseSpace d,
        ‖iteratedFDeriv ℝ k F q‖ ≤ C * (1 + ‖q‖) ^ deg) →
      ContDiff ℝ n (fun p : PhaseSpace d ↦ ∫ w : EuclideanSpace ℝ (Fin d),
        F (refreshMap φ p + (0, Real.sin φ • w)) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) ∧
      (∀ k ≤ n, ∃ C ≥ 0, ∀ p : PhaseSpace d,
        ‖iteratedFDeriv ℝ k (fun p' : PhaseSpace d ↦ ∫ w : EuclideanSpace ℝ (Fin d),
          F (refreshMap φ p' + (0, Real.sin φ • w))
            ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) p‖ ≤ C * (1 + ‖p‖) ^ deg) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hwc : ∀ p, Continuous fun w : EuclideanSpace ℝ (Fin d) ↦
      refreshMap φ p + (0, Real.sin φ • w) :=
    fun _ ↦ continuous_const.add (continuous_const.prodMk (continuous_const_smul (Real.sin φ)))
  have hintw : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖w‖) ^ deg) μ :=
    integrable_const_add_norm_pow_stdGaussian d deg zero_le_one
  have hbd0 : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      (F : PhaseSpace d → G) {C₀ : ℝ} (hC₀ : 0 ≤ C₀),
      (∀ q : PhaseSpace d, ‖F q‖ ≤ C₀ * (1 + ‖q‖) ^ deg) →
      ∀ p : PhaseSpace d, ‖∫ w, F (refreshMap φ p + (0, Real.sin φ • w)) ∂μ‖ ≤
        (C₀ * ∫ w, (1 + ‖w‖) ^ deg ∂μ) * (1 + ‖p‖) ^ deg := by
    intro G _ _ _ F C₀ hC₀ hb₀ p
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ w, ‖F (refreshMap φ p + (0, Real.sin φ • w))‖ ∂μ
        ≤ ∫ w, (C₀ * (1 + ‖p‖) ^ deg) * (1 + ‖w‖) ^ deg ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (hintw.const_mul _) (ae_of_all _ fun w ↦ (hb₀ _).trans ?_)
          dsimp only
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hC₀
          rw [← mul_pow]
          refine pow_le_pow_left₀ (by positivity) ?_ deg
          have h1 : 1 + ‖refreshMap φ p + (0, Real.sin φ • w)‖ ≤ 1 + ‖p‖ + ‖w‖ := by
            linarith [norm_refreshMap_add_le φ p w]
          nlinarith [norm_nonneg p, norm_nonneg w]
      _ = (C₀ * ∫ w, (1 + ‖w‖) ^ deg ∂μ) * (1 + ‖p‖) ^ deg := by
          rw [integral_const_mul]; ring
  induction n with
  | zero =>
    intro G _ _ _ F hF hbd
    obtain ⟨C₀, hC₀, hb₀⟩ := hbd 0 le_rfl
    have hb₀' : ∀ q, ‖F q‖ ≤ C₀ * (1 + ‖q‖) ^ deg := fun q ↦ by
      simpa only [norm_iteratedFDeriv_zero] using hb₀ q
    have hcont : Continuous (fun p : PhaseSpace d ↦
        ∫ w, F (refreshMap φ p + (0, Real.sin φ • w)) ∂μ) := by
      rw [continuous_iff_continuousAt]; intro p₀
      have hdom : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
          C₀ * ((2 + ‖p₀‖) + ‖w‖) ^ deg) μ :=
        (integrable_const_add_norm_pow_stdGaussian d deg (by positivity)).const_mul C₀
      refine continuousAt_of_dominated
        (Eventually.of_forall fun p' ↦ (hF.continuous.comp (hwc p')).aestronglyMeasurable)
        ?_ hdom (ae_of_all _ fun w ↦
          (hF.continuous.comp ((refreshMap φ).continuous.add continuous_const)).continuousAt)
      filter_upwards [Metric.ball_mem_nhds p₀ zero_lt_one] with p' hp'
      filter_upwards with w
      refine (hb₀' _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hC₀)
      have hp'n : ‖p'‖ ≤ 1 + ‖p₀‖ := by
        have hd : ‖p' - p₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hp'
        linarith [norm_sub_norm_le p' p₀]
      linarith [norm_refreshMap_add_le φ p' w]
    refine ⟨contDiff_zero.mpr hcont, fun k hk ↦ ?_⟩
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    refine ⟨C₀ * ∫ w, (1 + ‖w‖) ^ deg ∂μ, mul_nonneg hC₀ (integral_nonneg fun _ ↦ by positivity),
      fun p ↦ ?_⟩
    rw [norm_iteratedFDeriv_zero]; exact hbd0 F hC₀ hb₀' p
  | succ n ih =>
    intro G _ _ _ F hF hbd
    have hF1 : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast Nat.le_add_left 1 n)
    obtain ⟨C₀, hC₀, hb₀⟩ := hbd 0 (Nat.zero_le _)
    obtain ⟨C₁, hC₁, hb₁⟩ := hbd 1 (Nat.succ_le_succ (Nat.zero_le n))
    have hb₀' : ∀ q, ‖F q‖ ≤ C₀ * (1 + ‖q‖) ^ deg := fun q ↦ by
      simpa only [norm_iteratedFDeriv_zero] using hb₀ q
    have hb₁' : ∀ q, ‖fderiv ℝ F q‖ ≤ C₁ * (1 + ‖q‖) ^ deg := fun q ↦ by
      simpa only [norm_iteratedFDeriv_one] using hb₁ q
    let preL := (ContinuousLinearMap.compL ℝ (PhaseSpace d) (PhaseSpace d) G).flip (refreshMap φ)
    let DF := fun q ↦ preL (fderiv ℝ F q)
    have hderiv : ∀ p, HasFDerivAt (fun p' ↦ ∫ w, F (refreshMap φ p' + (0, Real.sin φ • w)) ∂μ)
        (∫ w, DF (refreshMap φ p + (0, Real.sin φ • w)) ∂μ) p :=
      fun p ↦ hasFDerivAt_integral_refreshMap_poly φ deg F hF1 hC₀ hC₁ hb₀' hb₁' p
    have hF_fd : ContDiff ℝ n (fderiv ℝ F) :=
      hF.fderiv_right (by norm_cast : (n : ℕ∞ω) + 1 ≤ ((n + 1 : ℕ) : ℕ∞ω))
    have hDF_cd : ContDiff ℝ n DF :=
      (preL.contDiff : ContDiff ℝ n preL).comp hF_fd
    have hDF_bd : ∀ k ≤ n, ∃ C ≥ 0, ∀ q : PhaseSpace d,
        ‖iteratedFDeriv ℝ k DF q‖ ≤ C * (1 + ‖q‖) ^ deg := by
      intro k hk
      obtain ⟨C, hC, hb⟩ := hbd (k + 1) (Nat.add_le_add_right hk 1)
      refine ⟨‖preL‖ * C, mul_nonneg (norm_nonneg _) hC, fun q ↦ ?_⟩
      have hcomp := preL.norm_iteratedFDeriv_comp_left
        (hF_fd.contDiffAt (x := q)) (n := k) (by exact_mod_cast hk)
      rw [norm_iteratedFDeriv_fderiv] at hcomp
      exact hcomp.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hb q) (norm_nonneg _))
    obtain ⟨ih_cd, ih_bd⟩ := ih DF hDF_cd hDF_bd
    have hfderiv_eq : fderiv ℝ (fun p ↦ ∫ w, F (refreshMap φ p + (0, Real.sin φ • w)) ∂μ) =
        fun p ↦ ∫ w, DF (refreshMap φ p + (0, Real.sin φ • w)) ∂μ :=
      funext fun p ↦ (hderiv p).fderiv
    refine ⟨?_, fun k hk ↦ ?_⟩
    · rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
      exact ⟨fun p ↦ (hderiv p).differentiableAt, fun h ↦ absurd h (by simp),
        hfderiv_eq ▸ ih_cd⟩
    · cases k with
      | zero =>
        refine ⟨C₀ * ∫ w, (1 + ‖w‖) ^ deg ∂μ, mul_nonneg hC₀ (integral_nonneg fun _ ↦ by
          positivity), fun p ↦ ?_⟩
        rw [norm_iteratedFDeriv_zero]; exact hbd0 F hC₀ hb₀' p
      | succ k =>
        obtain ⟨C, hC, hb⟩ := ih_bd k (Nat.succ_le_succ_iff.mp hk)
        refine ⟨C, hC, fun p ↦ ?_⟩
        rw [← norm_iteratedFDeriv_fderiv, hfderiv_eq]
        exact hb p

/-- Slicewise velocity refreshment preserves `IsSmoothCompactXPolySlice n deg`. -/
theorem isSmoothCompactXPolySlice_opR (φ : ℝ) {n deg : ℕ} {ψ : PhaseSpace d → ℝ}
    (hψ : IsSmoothCompactXPolySlice n deg ψ) :
    IsSmoothCompactXPolySlice n deg (fun p ↦ ∫ w : EuclideanSpace ℝ (Fin d),
      ψ (p.1, Real.cos φ • p.2 + Real.sin φ • w) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
  have heq : (fun p : PhaseSpace d ↦ ∫ w : EuclideanSpace ℝ (Fin d),
      ψ (p.1, Real.cos φ • p.2 + Real.sin φ • w) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) =
      fun p ↦ ∫ w : EuclideanSpace ℝ (Fin d),
        ψ (refreshMap φ p + (0, Real.sin φ • w)) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    funext fun p ↦ integral_congr_ae (ae_of_all _ fun w ↦
      congrArg ψ (Prod.ext (by simp [refreshMap_fst]) (by simp [refreshMap_snd])))
  rw [heq]
  obtain ⟨hcd, hbd⟩ := contDiff_and_bound_integral_refreshMap_poly φ n deg ψ hψ.1 hψ.2.2
  obtain ⟨R, hR0, hR⟩ := hψ.2.1
  refine ⟨hcd, ⟨R, hR0, fun p hp ↦ ?_⟩, hbd⟩
  have hzero : ∀ w, ψ (refreshMap φ p + (0, Real.sin φ • w)) = 0 := fun w ↦
    hR _ (by simpa [refreshMap_fst] using hp)
  simp [hzero]

/-- `opR` preserves `IsSmoothCompactXPoly n deg`. -/
theorem IsSmoothCompactXPoly.opR (φ : ℝ) {n deg : ℕ} {g : RegimeState d m → ℝ}
    (hg : IsSmoothCompactXPoly n deg g) :
    IsSmoothCompactXPoly n deg (Papers.arxiv_2606_13234.opR φ g) :=
  isSmoothCompactXPoly_iff_slice.mpr fun i ↦ by
    simpa only [opR_apply] using
      isSmoothCompactXPolySlice_opR φ (isSmoothCompactXPoly_iff_slice.mp hg i)

/-- `opE` maps `IsSmoothCompactXPoly (n + 1) deg` into `IsSmoothCompactXPoly n (deg + 1)`. -/
theorem IsSmoothCompactXPoly.opE (φ lam : ℝ) {n deg : ℕ} {g : RegimeState d m → ℝ}
    (hg : IsSmoothCompactXPoly (n + 1) deg g) :
    IsSmoothCompactXPoly n (deg + 1) (Papers.arxiv_2606_13234.opE φ lam g) := by
  have hdrift : IsSmoothCompactXPoly n (deg + 1)
      (fun z ↦ ⟪z.1.2, gradient (fun y ↦ g ((y, z.1.2), z.2)) z.1.1⟫_ℝ) := by
    refine isSmoothCompactXPoly_iff_slice.mpr fun i ↦ ?_
    have hsi := isSmoothCompactXPoly_iff_slice.mp hg i
    have heq : (fun p : PhaseSpace d ↦ ⟪p.2, gradient (fun y ↦ g ((y, p.2), i)) p.1⟫_ℝ) =
        fun p ↦ fderiv ℝ (fun q ↦ g (q, i)) p (p.2, 0) :=
      funext fun p ↦ inner_gradient_fst_slice_eq_fderiv
        ((hsi.1.differentiable (by simp)) p) p.2
    rw [heq]
    let L : PhaseSpace d →L[ℝ] PhaseSpace d :=
      (ContinuousLinearMap.inl ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
    exact isSmoothCompactXPolySlice_fderiv_clm hsi L
  have hjump : IsSmoothCompactXPoly n (deg + 1)
      (fun z ↦ lam * (Papers.arxiv_2606_13234.opR φ g z - g z)) := by
    have hr := (hg.mono (Nat.le_succ n) (Nat.le_succ deg)).opR φ
    have hg' := hg.mono (Nat.le_succ n) (Nat.le_succ deg)
    have hsub := hr.add (hg'.smul (-1))
    have heq_j : (fun z ↦ lam * (Papers.arxiv_2606_13234.opR φ g z - g z)) =
        lam • (Papers.arxiv_2606_13234.opR φ g + (-1 : ℝ) • g) := by
      ext z; simp [sub_eq_add_neg]
    rw [heq_j]; exact hsub.smul lam
  have heq : Papers.arxiv_2606_13234.opE φ lam g =
      (fun z ↦ ⟪z.1.2, gradient (fun y ↦ g ((y, z.1.2), z.2)) z.1.1⟫_ℝ) +
      (fun z ↦ lam * (Papers.arxiv_2606_13234.opR φ g z - g z)) :=
    funext fun z ↦ opE_def φ lam g z
  rw [heq]; exact hdrift.add hjump

private lemma euclideanSpace_eq_sum_single (x : EuclideanSpace ℝ (Fin d)) :
    x = ∑ r : Fin d, x r • EuclideanSpace.single r (1 : ℝ) := by
  calc x
      = ∑ r : Fin d, ⟪(EuclideanSpace.basisFun (Fin d) ℝ) r, x⟫_ℝ •
          (EuclideanSpace.basisFun (Fin d) ℝ) r :=
        ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' x).symm
    _ = ∑ r : Fin d, x r • EuclideanSpace.single r (1 : ℝ) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_apply]

private lemma opB_slice_eq_sum (U₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    {ψ : PhaseSpace d → ℝ} (hψ : Differentiable ℝ ψ) (p : PhaseSpace d) :
    -⟪gradient U₀ p.1, gradient (fun w ↦ ψ (p.1, w)) p.2⟫_ℝ =
      ∑ r : Fin d, (-(gradient U₀ p.1 r)) *
        fderiv ℝ ψ p (0, EuclideanSpace.single r (1 : ℝ)) := by
  conv_lhs => rw [euclideanSpace_eq_sum_single (gradient U₀ p.1)]
  rw [sum_inner, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [inner_smul_left, RCLike.conj_to_real]
  have hfd : ⟪EuclideanSpace.single r (1 : ℝ), gradient (fun w ↦ ψ (p.1, w)) p.2⟫_ℝ =
      fderiv ℝ ψ p (0, EuclideanSpace.single r (1 : ℝ)) :=
    inner_gradient_snd_slice_eq_fderiv (f := fun z : RegimeState d 1 ↦ ψ z.1) (i := 0)
      (hψ p) (EuclideanSpace.single r (1 : ℝ))
  rw [hfd]; ring

/-- `opB` maps `IsSmoothCompactXPoly (n + 1) deg` into `IsSmoothCompactXPoly n deg` when all
potentials `U i` are `C^(n + 1)`. -/
theorem IsSmoothCompactXPoly.opB {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {n deg : ℕ}
    (hU : ∀ i, ContDiff ℝ (n + 1) (U i)) {g : RegimeState d m → ℝ}
    (hg : IsSmoothCompactXPoly (n + 1) deg g) :
    IsSmoothCompactXPoly n deg (Papers.arxiv_2606_13234.opB U g) := by
  refine isSmoothCompactXPoly_iff_slice.mpr fun i ↦ ?_
  have hsi := isSmoothCompactXPoly_iff_slice.mp hg i
  have heq : (fun p : PhaseSpace d ↦ Papers.arxiv_2606_13234.opB U g (p, i)) =
      fun p ↦ ∑ r : Fin d, (-(gradient (U i) p.1 r)) *
        fderiv ℝ (fun q ↦ g (q, i)) p (0, EuclideanSpace.single r (1 : ℝ)) :=
    funext fun p ↦ by
      rw [opB_apply]
      exact opB_slice_eq_sum (U i) (hsi.1.differentiable (by simp)) p
  rw [heq]
  clear heq
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact isSmoothCompactXPolySlice_zero n deg
  | insert r s hrs ih =>
    have heq' : (fun p : PhaseSpace d ↦ ∑ j ∈ insert r s, (-(gradient (U i) p.1 j)) *
          fderiv ℝ (fun q ↦ g (q, i)) p (0, EuclideanSpace.single j (1 : ℝ))) =
        (fun p ↦ (-(gradient (U i) p.1 r)) *
          fderiv ℝ (fun q ↦ g (q, i)) p (0, EuclideanSpace.single r (1 : ℝ))) +
        (fun p ↦ ∑ j ∈ s, (-(gradient (U i) p.1 j)) *
          fderiv ℝ (fun q ↦ g (q, i)) p (0, EuclideanSpace.single j (1 : ℝ))) :=
      funext fun p ↦ Finset.sum_insert hrs
    rw [heq']
    have ha : ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin d) ↦ -(gradient (U i) x r)) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) r).contDiff : ContDiff ℝ n _).comp
        ((hU i).gradient_right
          (by norm_cast : (n : ℕ∞ω) + 1 ≤ ((n + 1 : ℕ) : ℕ∞ω)))).neg
    exact isSmoothCompactXPolySlice_add (isSmoothCompactXPolySlice_mul_fst ha
      (isSmoothCompactXPolySlice_fderiv_const hsi (0, EuclideanSpace.single r 1))) ih

/-- `opS` preserves `IsSmoothCompactXPoly n deg` when `Q` is `C^n`. -/
theorem IsSmoothCompactXPoly.opS {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    {n deg : ℕ} (hQ : ∀ i j, ContDiff ℝ n (fun x ↦ Q x i j)) {g : RegimeState d m → ℝ}
    (hg : IsSmoothCompactXPoly n deg g) :
    IsSmoothCompactXPoly n deg (Papers.arxiv_2606_13234.opS Q g) := by
  refine isSmoothCompactXPoly_iff_slice.mpr fun i ↦ ?_
  have heq : (fun p : PhaseSpace d ↦ Papers.arxiv_2606_13234.opS Q g (p, i)) =
      fun p ↦ ∑ j : Fin m, Q p.1 i j * g (p, j) := funext fun p ↦ opS_apply Q g p i
  rw [heq]
  clear heq
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact isSmoothCompactXPolySlice_zero n deg
  | insert j s hjs ih =>
    have heq' : (fun p : PhaseSpace d ↦ ∑ k ∈ insert j s, Q p.1 i k * g (p, k)) =
        (fun p ↦ Q p.1 i j * g (p, j)) + (fun p ↦ ∑ k ∈ s, Q p.1 i k * g (p, k)) :=
      funext fun p ↦ Finset.sum_insert hjs
    rw [heq']
    exact isSmoothCompactXPolySlice_add (isSmoothCompactXPolySlice_mul_fst (hQ i j)
      (isSmoothCompactXPoly_iff_slice.mp hg j)) ih

/-- Slicewise mixed regularity class: finite linear combinations of `a(x) * ψ(x, v)` with
`a ∈ C^nx` and `ψ` smooth of compact `x`-support and polynomial growth `deg` in all
derivatives. -/
inductive InMixedSlice {d : ℕ} (nx deg : ℕ) : (PhaseSpace d → ℝ) → Prop
  | atom (a : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : PhaseSpace d → ℝ) :
      ContDiff ℝ nx a → (∀ n : ℕ, IsSmoothCompactXPolySlice n deg ψ) →
      InMixedSlice nx deg (fun p ↦ a p.1 * ψ p)
  | zero : InMixedSlice nx deg 0
  | add {f g : PhaseSpace d → ℝ} :
      InMixedSlice nx deg f → InMixedSlice nx deg g → InMixedSlice nx deg (f + g)
  | smul (c : ℝ) {f : PhaseSpace d → ℝ} :
      InMixedSlice nx deg f → InMixedSlice nx deg (c • f)

/-- Mixed regularity class on `RegimeState d m`: every regime slice belongs to `InMixedSlice`. -/
def InMixedClass (nx deg : ℕ) (g : RegimeState d m → ℝ) : Prop :=
  ∀ i : Fin m, InMixedSlice nx deg (fun p ↦ g (p, i))

/-- Definitional unfolding of `InMixedClass`. -/
theorem inMixedClass_def (nx deg : ℕ) (g : RegimeState d m → ℝ) :
    InMixedClass nx deg g ↔ ∀ i : Fin m, InMixedSlice nx deg (fun p ↦ g (p, i)) := Iff.rfl

/-- Finite sums of elements in `InMixedSlice nx deg` belong to `InMixedSlice nx deg`. -/
theorem inMixedSlice_finset_sum {ι : Type*} (s : Finset ι) (nx deg : ℕ)
    {f : ι → PhaseSpace d → ℝ} (hf : ∀ r ∈ s, InMixedSlice nx deg (f r)) :
    InMixedSlice nx deg (fun p ↦ ∑ r ∈ s, f r p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have heq : (fun p : PhaseSpace d ↦ ∑ r ∈ (∅ : Finset ι), f r p) = 0 :=
      funext fun _ ↦ by simp
    rw [heq]; exact InMixedSlice.zero
  | insert r s hrs ih =>
    have heq : (fun p ↦ ∑ j ∈ insert r s, f j p) = f r + fun p ↦ ∑ j ∈ s, f j p :=
      funext fun p ↦ Finset.sum_insert hrs
    rw [heq]
    exact InMixedSlice.add (hf r (Finset.mem_insert_self r s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Monotonicity of `InMixedSlice` in `x`-regularity and velocity polynomial degree. -/
theorem inMixedSlice_mono {nx₁ nx₂ deg₁ deg₂ : ℕ} (hnx : nx₁ ≤ nx₂)
    (hdeg : deg₁ ≤ deg₂) {f : PhaseSpace d → ℝ} (hf : InMixedSlice nx₂ deg₁ f) :
    InMixedSlice nx₁ deg₂ f := by
  induction hf with
  | atom a ψ ha hψ =>
    exact InMixedSlice.atom a ψ (ha.of_le (by exact_mod_cast hnx))
      fun n ↦ isSmoothCompactXPolySlice_mono le_rfl hdeg (hψ n)
  | zero => exact InMixedSlice.zero
  | add _ _ ih₁ ih₂ => exact InMixedSlice.add ih₁ ih₂
  | smul c _ ih => exact InMixedSlice.smul c ih

/-- Every slice function in `InMixedSlice nx deg` belongs to `IsSmoothCompactXPolySlice nx deg`. -/
theorem inMixedSlice_isSmoothCompactXPolySlice {nx deg : ℕ} {f : PhaseSpace d → ℝ}
    (hf : InMixedSlice nx deg f) : IsSmoothCompactXPolySlice nx deg f := by
  induction hf with
  | atom a ψ ha hψ => exact isSmoothCompactXPolySlice_mul_fst ha (hψ nx)
  | zero => exact isSmoothCompactXPolySlice_zero nx deg
  | add _ _ ih₁ ih₂ => exact isSmoothCompactXPolySlice_add ih₁ ih₂
  | smul c _ ih => exact isSmoothCompactXPolySlice_smul c ih

/-- Every slice function in `InMixedSlice nx deg` is differentiable in velocity at every point. -/
theorem inMixedSlice_differentiableAt_snd {nx deg : ℕ} {f : PhaseSpace d → ℝ}
    (hf : InMixedSlice nx deg f) (p : PhaseSpace d) :
    DifferentiableAt ℝ (fun w ↦ f (p.1, w)) p.2 := by
  induction hf with
  | atom a ψ _ hψ =>
    have hcd : DifferentiableAt ℝ (fun w ↦ ψ (p.1, w)) p.2 :=
      (((hψ 1).1.differentiable one_ne_zero).comp
        (differentiable_const p.1 |>.prodMk differentiable_id)) p.2
    exact hcd.const_mul (a p.1)
  | zero => exact differentiableAt_const 0
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | smul c _ ih => exact ih.const_smul c

/-- Multiplication by a `C^nx` position-only function preserves `InMixedSlice nx deg`. -/
theorem inMixedSlice_mul_fst {nx deg : ℕ} {b : EuclideanSpace ℝ (Fin d) → ℝ}
    (hb : ContDiff ℝ nx b) {f : PhaseSpace d → ℝ} (hf : InMixedSlice nx deg f) :
    InMixedSlice nx deg (fun p ↦ b p.1 * f p) := by
  induction hf with
  | atom a ψ ha hψ =>
    have heq : (fun p : PhaseSpace d ↦ b p.1 * (a p.1 * ψ p)) =
        fun p ↦ (b p.1 * a p.1) * ψ p := funext fun _ ↦ by ring
    rw [heq]; exact InMixedSlice.atom (fun x ↦ b x * a x) ψ (hb.mul ha) hψ
  | zero =>
    have heq : (fun p : PhaseSpace d ↦ b p.1 * (0 : PhaseSpace d → ℝ) p) = 0 :=
      funext fun _ ↦ by simp
    rw [heq]; exact InMixedSlice.zero
  | @add f₁ f₂ _ _ ih₁ ih₂ =>
    have heq : (fun p : PhaseSpace d ↦ b p.1 * (f₁ + f₂) p) =
        (fun p ↦ b p.1 * f₁ p) + (fun p ↦ b p.1 * f₂ p) :=
      funext fun p ↦ by simp [mul_add]
    rw [heq]; exact InMixedSlice.add ih₁ ih₂
  | @smul c f₁ _ ih =>
    have heq : (fun p : PhaseSpace d ↦ b p.1 * (c • f₁) p) = c • (fun p ↦ b p.1 * f₁ p) :=
      funext fun p ↦ by simp [smul_eq_mul]; ring
    rw [heq]; exact InMixedSlice.smul c ih

/-- Slice functions in `InMixedSlice nx deg` are integrable under Gaussian velocity refreshment. -/
theorem inMixedSlice_integrable_refresh (φ : ℝ) {nx deg : ℕ} {f : PhaseSpace d → ℝ}
    (hf : InMixedSlice nx deg f) (p : PhaseSpace d) :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      f (p.1, Real.cos φ • p.2 + Real.sin φ • w)) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hsi := inMixedSlice_isSmoothCompactXPolySlice hf
  obtain ⟨C, hC0, hC⟩ := hsi.2.2 0 (Nat.zero_le nx)
  have hdom : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ C * ((1 + ‖p‖) + ‖w‖) ^ deg)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (integrable_const_add_norm_pow_stdGaussian d deg (by positivity)).const_mul C
  have hm : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦
      f (p.1, Real.cos φ • p.2 + Real.sin φ • w)) :=
    hsi.1.continuous.comp
      (continuous_const.prodMk (continuous_const.add (continuous_const_smul _)))
  refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
  have h0 : |f (p.1, Real.cos φ • p.2 + Real.sin φ • w)| ≤
      C * (1 + ‖(p.1, Real.cos φ • p.2 + Real.sin φ • w)‖) ^ deg := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
      hC (p.1, Real.cos φ • p.2 + Real.sin φ • w)
  refine h0.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ deg) hC0)
  have hq : (p.1, Real.cos φ • p.2 + Real.sin φ • w) =
      refreshMap φ p + (0, Real.sin φ • w) := by
    ext <;> simp [refreshMap_fst, refreshMap_snd]
  rw [hq]; linarith [norm_refreshMap_add_le φ p w]

/-- Slicewise velocity refreshment preserves `InMixedSlice nx deg`. -/
theorem inMixedSlice_opR (φ : ℝ) {nx deg : ℕ} {f : PhaseSpace d → ℝ}
    (hf : InMixedSlice nx deg f) :
    InMixedSlice nx deg (fun p ↦ ∫ w : EuclideanSpace ℝ (Fin d),
      f (p.1, Real.cos φ • p.2 + Real.sin φ • w) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
  induction hf with
  | atom a ψ ha hψ =>
    have heq : (fun p : PhaseSpace d ↦ ∫ w : EuclideanSpace ℝ (Fin d),
        a p.1 * ψ (p.1, Real.cos φ • p.2 + Real.sin φ • w)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) =
        fun p ↦ a p.1 * ∫ w : EuclideanSpace ℝ (Fin d),
          ψ (p.1, Real.cos φ • p.2 + Real.sin φ • w)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) :=
      funext fun p ↦ integral_const_mul (a p.1) _
    rw [heq]
    exact InMixedSlice.atom a _ ha fun n ↦ isSmoothCompactXPolySlice_opR φ (hψ n)
  | zero =>
    have heq : (fun p : PhaseSpace d ↦ ∫ w : EuclideanSpace ℝ (Fin d),
        (0 : PhaseSpace d → ℝ) (p.1, Real.cos φ • p.2 + Real.sin φ • w)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) = 0 :=
      funext fun _ ↦ by simp
    rw [heq]; exact InMixedSlice.zero
  | @add f₁ f₂ h₁ h₂ ih₁ ih₂ =>
    have heq : (fun p : PhaseSpace d ↦ ∫ w : EuclideanSpace ℝ (Fin d),
        (f₁ + f₂) (p.1, Real.cos φ • p.2 + Real.sin φ • w)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) =
        (fun p ↦ ∫ w, f₁ (p.1, Real.cos φ • p.2 + Real.sin φ • w)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) +
        (fun p ↦ ∫ w, f₂ (p.1, Real.cos φ • p.2 + Real.sin φ • w)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) :=
      funext fun p ↦ integral_add (inMixedSlice_integrable_refresh φ h₁ p)
        (inMixedSlice_integrable_refresh φ h₂ p)
    rw [heq]; exact InMixedSlice.add ih₁ ih₂
  | @smul c f₁ h₁ ih =>
    have heq : (fun p : PhaseSpace d ↦ ∫ w : EuclideanSpace ℝ (Fin d),
        (c • f₁) (p.1, Real.cos φ • p.2 + Real.sin φ • w)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) =
        c • (fun p ↦ ∫ w, f₁ (p.1, Real.cos φ • p.2 + Real.sin φ • w)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) :=
      funext fun p ↦ integral_const_mul c _
    rw [heq]; exact InMixedSlice.smul c ih

/-- Slicewise `B`-generator action preserves `InMixedSlice nx deg` when `U₀` is `C^(nx + 1)`. -/
theorem inMixedSlice_opB {U₀ : EuclideanSpace ℝ (Fin d) → ℝ} {nx deg : ℕ}
    (hU : ContDiff ℝ (nx + 1) U₀) {f : PhaseSpace d → ℝ} (hf : InMixedSlice nx deg f) :
    InMixedSlice nx deg (fun p ↦
      -⟪gradient U₀ p.1, gradient (fun w ↦ f (p.1, w)) p.2⟫_ℝ) := by
  induction hf with
  | atom a ψ ha hψ =>
    have heq : (fun p : PhaseSpace d ↦
        -⟪gradient U₀ p.1, gradient (fun w ↦ a p.1 * ψ (p.1, w)) p.2⟫_ℝ) =
        fun p ↦ ∑ r : Fin d, (-(a p.1 * gradient U₀ p.1 r)) *
          fderiv ℝ ψ p (0, EuclideanSpace.single r (1 : ℝ)) := by
      ext p
      rw [show (fun w ↦ a p.1 * ψ (p.1, w)) = a p.1 • (fun w ↦ ψ (p.1, w)) from rfl,
        TauCeti.gradient_const_smul, RCLike.conj_to_real, inner_smul_right,
        show -(a p.1 * ⟪gradient U₀ p.1, gradient (fun w ↦ ψ (p.1, w)) p.2⟫_ℝ) =
          a p.1 * (-⟪gradient U₀ p.1, gradient (fun w ↦ ψ (p.1, w)) p.2⟫_ℝ) by ring,
        opB_slice_eq_sum U₀ ((hψ 1).1.differentiable one_ne_zero) p, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [heq]
    refine inMixedSlice_finset_sum Finset.univ nx deg fun r _ ↦ ?_
    have har : ContDiff ℝ nx (fun x : EuclideanSpace ℝ (Fin d) ↦ -(a x * gradient U₀ x r)) :=
      (ha.mul (((EuclideanSpace.proj (𝕜 := ℝ) r).contDiff : ContDiff ℝ nx _).comp
        (hU.gradient_right
          (by norm_cast : (nx : ℕ∞ω) + 1 ≤ ((nx + 1 : ℕ) : ℕ∞ω))))).neg
    exact InMixedSlice.atom _ _ har fun n ↦
      isSmoothCompactXPolySlice_fderiv_const (hψ (n + 1)) (0, EuclideanSpace.single r 1)
  | zero =>
    have heq : (fun p : PhaseSpace d ↦
        -⟪gradient U₀ p.1, gradient (fun w ↦ (0 : PhaseSpace d → ℝ) (p.1, w)) p.2⟫_ℝ) = 0 :=
      funext fun _ ↦ by simp
    rw [heq]; exact InMixedSlice.zero
  | @add f₁ f₂ h₁ h₂ ih₁ ih₂ =>
    have heq : (fun p : PhaseSpace d ↦
        -⟪gradient U₀ p.1, gradient (fun w ↦ (f₁ + f₂) (p.1, w)) p.2⟫_ℝ) =
        (fun p ↦ -⟪gradient U₀ p.1, gradient (fun w ↦ f₁ (p.1, w)) p.2⟫_ℝ) +
        (fun p ↦ -⟪gradient U₀ p.1, gradient (fun w ↦ f₂ (p.1, w)) p.2⟫_ℝ) := by
      ext p
      have hga : gradient (fun w ↦ (f₁ + f₂) (p.1, w)) p.2 =
          gradient (fun w ↦ f₁ (p.1, w)) p.2 + gradient (fun w ↦ f₂ (p.1, w)) p.2 :=
        TauCeti.gradient_add (inMixedSlice_differentiableAt_snd h₁ p)
          (inMixedSlice_differentiableAt_snd h₂ p)
      rw [hga, inner_add_right, neg_add]; rfl
    rw [heq]; exact InMixedSlice.add ih₁ ih₂
  | @smul c f₁ h₁ ih =>
    have heq : (fun p : PhaseSpace d ↦
        -⟪gradient U₀ p.1, gradient (fun w ↦ (c • f₁) (p.1, w)) p.2⟫_ℝ) =
        c • (fun p ↦ -⟪gradient U₀ p.1, gradient (fun w ↦ f₁ (p.1, w)) p.2⟫_ℝ) := by
      ext p
      rw [show (fun w ↦ (c • f₁) (p.1, w)) = c • (fun w ↦ f₁ (p.1, w)) from rfl,
        TauCeti.gradient_const_smul, RCLike.conj_to_real, inner_smul_right]
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [heq]; exact InMixedSlice.smul c ih

/-- Slicewise free-transport drift maps `InMixedSlice (nx + 1) deg` into
`InMixedSlice nx (deg + 1)`. -/
theorem inMixedSlice_drift {nx deg : ℕ} {f : PhaseSpace d → ℝ}
    (hf : InMixedSlice (nx + 1) deg f) :
    InMixedSlice nx (deg + 1) (fun p ↦ ⟪p.2, gradient (fun y ↦ f (y, p.2)) p.1⟫_ℝ) := by
  induction hf with
  | atom a ψ ha hψ =>
    have hheq : (fun p : PhaseSpace d ↦ ⟪p.2, gradient (fun y ↦ a y * ψ (y, p.2)) p.1⟫_ℝ) =
        (fun p ↦ ∑ r : Fin d, (fderiv ℝ a p.1 (EuclideanSpace.single r (1 : ℝ))) *
          (p.2 r * ψ p)) +
        (fun p ↦ a p.1 * fderiv ℝ ψ p (p.2, 0)) := by
      ext p
      have hd1 : HasFDerivAt (fun q : PhaseSpace d ↦ a q.1)
          ((fderiv ℝ a p.1).comp (ContinuousLinearMap.fst ℝ _ _)) p :=
        ((ha.differentiable (by simp) p.1).hasFDerivAt).comp p (hasFDerivAt_fst)
      have hd2 : HasFDerivAt ψ (fderiv ℝ ψ p) p :=
        ((hψ 1).1.differentiable one_ne_zero p).hasFDerivAt
      have hd : HasFDerivAt (fun q : PhaseSpace d ↦ a q.1 * ψ q) _ p := hd1.mul hd2
      have hgr : ⟪p.2, gradient (fun y ↦ a y * ψ (y, p.2)) p.1⟫_ℝ =
          fderiv ℝ (fun q : PhaseSpace d ↦ a q.1 * ψ q) p (p.2, 0) :=
        inner_gradient_fst_slice_eq_fderiv (f := fun z : RegimeState d 1 ↦ a z.1.1 * ψ z.1)
          (i := 0) hd.differentiableAt p.2
      rw [hgr, hd.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', smul_eq_mul]
      have hfd_sum : fderiv ℝ a p.1 p.2 =
          ∑ r : Fin d, p.2 r * fderiv ℝ a p.1 (EuclideanSpace.single r (1 : ℝ)) := by
        conv_lhs => rw [euclideanSpace_eq_sum_single p.2]
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, smul_eq_mul]
      rw [Pi.add_apply, hfd_sum, Finset.mul_sum,
        add_comm (a p.1 * fderiv ℝ ψ p (p.2, 0))]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hheq]
    refine InMixedSlice.add (inMixedSlice_finset_sum Finset.univ nx (deg + 1) fun r _ ↦ ?_) ?_
    · have har : ContDiff ℝ nx (fun x : EuclideanSpace ℝ (Fin d) ↦
          fderiv ℝ a x (EuclideanSpace.single r (1 : ℝ))) :=
        (ha.fderiv_right
          (by norm_cast : (nx : ℕ∞ω) + 1 ≤ ((nx + 1 : ℕ) : ℕ∞ω))).clm_apply contDiff_const
      let Lr : PhaseSpace d →L[ℝ] ℝ :=
        (EuclideanSpace.proj (𝕜 := ℝ) r).comp (ContinuousLinearMap.snd ℝ _ _)
      exact InMixedSlice.atom _ _ har fun n ↦ isSmoothCompactXPolySlice_clm_mul Lr (hψ n)
    · let L : PhaseSpace d →L[ℝ] PhaseSpace d :=
        (ContinuousLinearMap.inl ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
      exact InMixedSlice.atom a _ (ha.of_le (by exact_mod_cast Nat.le_succ nx))
        fun n ↦ isSmoothCompactXPolySlice_fderiv_clm (hψ (n + 1)) L
  | zero =>
    have heq : (fun p : PhaseSpace d ↦
        ⟪p.2, gradient (fun y ↦ (0 : PhaseSpace d → ℝ) (y, p.2)) p.1⟫_ℝ) = 0 :=
      funext fun _ ↦ by simp
    rw [heq]; exact InMixedSlice.zero
  | @add f₁ f₂ h₁ h₂ ih₁ ih₂ =>
    have hs1 := inMixedSlice_isSmoothCompactXPolySlice h₁
    have hs2 := inMixedSlice_isSmoothCompactXPolySlice h₂
    have heq : (fun p : PhaseSpace d ↦ ⟪p.2, gradient (fun y ↦ (f₁ + f₂) (y, p.2)) p.1⟫_ℝ) =
        (fun p ↦ ⟪p.2, gradient (fun y ↦ f₁ (y, p.2)) p.1⟫_ℝ) +
        (fun p ↦ ⟪p.2, gradient (fun y ↦ f₂ (y, p.2)) p.1⟫_ℝ) := by
      ext p
      have hd1 : DifferentiableAt ℝ (fun y ↦ f₁ (y, p.2)) p.1 :=
        ((hs1.1.differentiable (by simp)) (p.1, p.2)).comp p.1
          (differentiableAt_id.prodMk (differentiableAt_const p.2))
      have hd2 : DifferentiableAt ℝ (fun y ↦ f₂ (y, p.2)) p.1 :=
        ((hs2.1.differentiable (by simp)) (p.1, p.2)).comp p.1
          (differentiableAt_id.prodMk (differentiableAt_const p.2))
      rw [show (fun y ↦ (f₁ + f₂) (y, p.2)) = (fun y ↦ f₁ (y, p.2)) + (fun y ↦ f₂ (y, p.2))
        from rfl, TauCeti.gradient_add hd1 hd2, inner_add_right]; rfl
    rw [heq]; exact InMixedSlice.add ih₁ ih₂
  | @smul c f₁ _ ih =>
    have heq : (fun p : PhaseSpace d ↦ ⟪p.2, gradient (fun y ↦ (c • f₁) (y, p.2)) p.1⟫_ℝ) =
        c • (fun p ↦ ⟪p.2, gradient (fun y ↦ f₁ (y, p.2)) p.1⟫_ℝ) := by
      ext p
      rw [show (fun y ↦ (c • f₁) (y, p.2)) = c • (fun y ↦ f₁ (y, p.2)) from rfl,
        TauCeti.gradient_const_smul, RCLike.conj_to_real, inner_smul_right]; rfl
    rw [heq]; exact InMixedSlice.smul c ih

/-- Compactly supported `C^∞` observables belong to `InMixedClass nx 0` for all `nx`. -/
theorem inMixedClass_of_contDiff_hasCompactSupport (nx : ℕ) {f : RegimeState d m → ℝ}
    (hf_cd : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun p : PhaseSpace d ↦ f (p, i)))
    (hf_supp : ∀ i, HasCompactSupport (fun p : PhaseSpace d ↦ f (p, i))) :
    InMixedClass nx 0 f := fun i ↦ by
  have heq : (fun p : PhaseSpace d ↦ f (p, i)) = fun p ↦ (1 : EuclideanSpace ℝ (Fin d) → ℝ) p.1 *
      f (p, i) := funext fun _ ↦ by simp
  rw [heq]
  exact InMixedSlice.atom (fun _ ↦ 1) (fun p ↦ f (p, i)) contDiff_const fun n ↦
    isSmoothCompactXPolySlice_of_contDiff_hasCompactSupport n (hf_cd i) (hf_supp i)

/-- Every observable in `InMixedClass nx deg` belongs to `IsSmoothCompactXPoly nx deg`. -/
theorem InMixedClass.isSmoothCompactXPoly {nx deg : ℕ} {g : RegimeState d m → ℝ}
    (hg : InMixedClass nx deg g) : IsSmoothCompactXPoly nx deg g :=
  isSmoothCompactXPoly_iff_slice.mpr fun i ↦ inMixedSlice_isSmoothCompactXPolySlice (hg i)

/-- Monotonicity of `InMixedClass` in `x`-regularity and velocity polynomial degree. -/
theorem InMixedClass.mono {nx₁ nx₂ deg₁ deg₂ : ℕ} (hnx : nx₁ ≤ nx₂) (hdeg : deg₁ ≤ deg₂)
    {g : RegimeState d m → ℝ} (hg : InMixedClass nx₂ deg₁ g) :
    InMixedClass nx₁ deg₂ g := fun i ↦ inMixedSlice_mono hnx hdeg (hg i)

/-- The zero observable belongs to `InMixedClass nx deg`. -/
theorem inMixedClass_zero (nx deg : ℕ) : InMixedClass (d := d) (m := m) nx deg 0 :=
  fun _ ↦ InMixedSlice.zero

/-- `InMixedClass` is closed under addition. -/
theorem InMixedClass.add {nx deg : ℕ} {g₁ g₂ : RegimeState d m → ℝ}
    (h₁ : InMixedClass nx deg g₁) (h₂ : InMixedClass nx deg g₂) :
    InMixedClass nx deg (g₁ + g₂) := fun i ↦ InMixedSlice.add (h₁ i) (h₂ i)

/-- `InMixedClass` is closed under scalar multiplication. -/
theorem InMixedClass.smul {nx deg : ℕ} (c : ℝ) {g : RegimeState d m → ℝ}
    (hg : InMixedClass nx deg g) : InMixedClass nx deg (c • g) :=
  fun i ↦ InMixedSlice.smul c (hg i)

/-- `opS` preserves `InMixedClass nx deg` whenever `Q` is `C^nx`. -/
theorem InMixedClass.opS {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ} {nx deg : ℕ}
    (hQ : ∀ i j, ContDiff ℝ nx (fun x ↦ Q x i j)) {g : RegimeState d m → ℝ}
    (hg : InMixedClass nx deg g) :
    InMixedClass nx deg (Papers.arxiv_2606_13234.opS Q g) := fun i ↦ by
  have heq : (fun p : PhaseSpace d ↦ Papers.arxiv_2606_13234.opS Q g (p, i)) =
      fun p ↦ ∑ j : Fin m, Q p.1 i j * g (p, j) := funext fun p ↦ opS_apply Q g p i
  rw [heq]
  exact inMixedSlice_finset_sum Finset.univ nx deg fun j _ ↦
    inMixedSlice_mul_fst (hQ i j) (hg j)

/-- `opR` preserves `InMixedClass nx deg` with no loss in `nx` or `deg`. -/
theorem InMixedClass.opR (φ : ℝ) {nx deg : ℕ} {g : RegimeState d m → ℝ}
    (hg : InMixedClass nx deg g) :
    InMixedClass nx deg (Papers.arxiv_2606_13234.opR φ g) := fun i ↦ by
  simpa only [opR_apply] using inMixedSlice_opR φ (hg i)

/-- `opB` preserves `InMixedClass nx deg` with no loss in `nx` or `deg` when `U i ∈ C^(nx+1)`. -/
theorem InMixedClass.opB {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {nx deg : ℕ}
    (hU : ∀ i, ContDiff ℝ (nx + 1) (U i)) {g : RegimeState d m → ℝ}
    (hg : InMixedClass nx deg g) :
    InMixedClass nx deg (Papers.arxiv_2606_13234.opB U g) := fun i ↦ by
  simpa only [opB_apply] using inMixedSlice_opB (hU i) (hg i)

/-- `opE` maps `InMixedClass (nx + 1) deg` into `InMixedClass nx (deg + 1)`. -/
theorem InMixedClass.opE (φ lam : ℝ) {nx deg : ℕ} {g : RegimeState d m → ℝ}
    (hg : InMixedClass (nx + 1) deg g) :
    InMixedClass nx (deg + 1) (Papers.arxiv_2606_13234.opE φ lam g) := fun i ↦ by
  have heq : (fun p : PhaseSpace d ↦ Papers.arxiv_2606_13234.opE φ lam g (p, i)) =
      (fun p ↦ ⟪p.2, gradient (fun y ↦ g ((y, p.2), i)) p.1⟫_ℝ) +
        lam • ((fun p ↦ Papers.arxiv_2606_13234.opR φ g (p, i)) +
          (-1 : ℝ) • fun p ↦ g (p, i)) :=
    funext fun p ↦ by rw [opE_apply]; simp [sub_eq_add_neg]; ring
  rw [heq]
  exact InMixedSlice.add (inMixedSlice_drift (hg i))
    (InMixedSlice.smul lam (InMixedSlice.add
      (inMixedSlice_mono (Nat.le_succ nx) (Nat.le_succ deg) (hg.opR φ i))
      (InMixedSlice.smul (-1) (inMixedSlice_mono (Nat.le_succ nx) (Nat.le_succ deg) (hg i)))))

end RegularityClasses

end Papers.arxiv_2606_13234
