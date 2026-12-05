module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swagat S. Mishra, Edmund J. Copeland, Anne
   M. Green, "Eigenvalue formulation of Stochastic Inflation and application to large
   perturbation generating inflationary features", arXiv:2606.00176 (v3),
   https://arxiv.org/abs/2606.00176. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_00176.NarrowWellSpectrum
public import Papers.arxiv_2606_00176.NarrowWellEigenfunctions
public import Papers.arxiv_2606_00176.NarrowWellNormalization

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Narrow-Well Constant-Drift PDF and Mean E-Folds ($\alpha \ll 1$)

Formalizes the narrow-well ($\alpha \ll 1$) probability density function, mean e-folds, and
shifted $\delta\mathcal{N}$ distribution of Section 4.3.1 and Appendix D.2 of
`arXiv:2606.00176v3` (`SI_EigenTech_arXiv3.tex`), re-exporting `NarrowWellSpectrum`,
`NarrowWellEigenfunctions`, and `NarrowWellNormalization`:

1. **Narrow-well PDF** (`eq:CD_diff_dom_PDF_NW_red_final`, noting that the source
   TeX omits outer brackets around the $\sin$ and $(\alpha f / 2)\{\cdots\}$ prefactor):
   `cdPDFNW`, summability, boundary/limit reduction to `driftFreePDF`, and termwise
   $\mathcal{O}((2n+1)\alpha^2)$ prefactor proximity to `cdExactPDF`.
2. **Narrow-well mean e-folds and shifted PDF** (`eq:CD_NW_PDF_N_avg`):
   `cdMeanNNW`, exact Fourier series derivation from `tsum_sin_odd_cube`,
   `tsum_cos_odd_pow_four`, and `tsum_sin_odd_pow_five`, $\mathcal{O}(\varepsilon \alpha^2)$
   error relative to `cdMeanNClosed`, strict comparison against `cdClassicalEfolds`,
   `deltaNPDF_cdPDFNW`, and a joint non-vacuity witness.
-/

namespace Papers.arxiv_2606_00176

open MeasureTheory Set Filter

public section

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hf0 : 0 ≤ f 0)
    (hd : ∀ t, HasDerivAt f (f' t) t) (hnn : ∀ t, 0 ≤ t → 0 ≤ f' t)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  rcases eq_or_lt_of_le hx with rfl | hxp
  · exact hf0
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hxp
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt) (fun t _ ↦ hd t)
  have hmul := mul_nonneg (hslope ▸ hnn c hc.1.le) hx
  rw [sub_zero, div_mul_cancel₀ _ hxp.ne'] at hmul
  linarith

private lemma exp_sub_linear_bounds {x : ℝ} (hx1 : x ≤ 1 / 2) :
    0 ≤ Real.exp x - (1 + x) ∧ Real.exp x - (1 + x) ≤ 2 * x ^ 2 := by
  have hlo : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hneg : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hprod : (1 - x) * Real.exp x ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right hneg (Real.exp_pos x).le
    rwa [Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero x)] at hmul
  exact ⟨sub_nonneg.mpr hlo, by nlinarith⟩

private lemma exp_le_two_of_le_half {x : ℝ} (hx : x ≤ 1 / 2) : Real.exp x ≤ 2 := by
  have h1 : 1 / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2)).le
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero _)] at hm
    linarith
  exact (Real.exp_le_exp.mpr hx).trans h2

private lemma exp_neg_taylor3 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6) ∧
      Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6) ≤ x ^ 4 / 24 := by
  let d2 : ℝ → ℝ := fun t ↦ Real.exp (-t) - (1 - t)
  let d1 : ℝ → ℝ := fun t ↦ -Real.exp (-t) + (1 - t + t ^ 2 / 2)
  let d0 : ℝ → ℝ := fun t ↦ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)
  let u : ℝ → ℝ := fun t ↦ t ^ 4 / 24 - d0 t
  have hd2_nn : ∀ t, 0 ≤ d2 t := fun t ↦ by dsimp [d2]; linarith [Real.add_one_le_exp (-t)]
  have hexp_neg : ∀ t, HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := fun t ↦ by
    simpa using ((hasDerivAt_id t).neg).exp
  have hd1_deriv : ∀ t, HasDerivAt d1 (d2 t) t := fun t ↦
    (((hexp_neg t).neg).add (((hasDerivAt_const t 1).sub (hasDerivAt_id t)).add
      (((hasDerivAt_id t).pow 2).div_const 2))).congr_deriv (by dsimp [d2]; ring)
  have hd1_nn : ∀ t, 0 ≤ t → 0 ≤ d1 t := fun t ht ↦
    nonneg_of_hasDerivAt_nonneg (by simp [d1]) hd1_deriv (fun s _ ↦ hd2_nn s) ht
  have hd0_deriv : ∀ t, HasDerivAt d0 (d1 t) t := fun t ↦
    ((hexp_neg t).sub ((((hasDerivAt_const t 1).sub (hasDerivAt_id t)).add
      (((hasDerivAt_id t).pow 2).div_const 2)).sub
      (((hasDerivAt_id t).pow 3).div_const 6))).congr_deriv (by dsimp [d1]; ring)
  have hd0_nn : ∀ t, 0 ≤ t → 0 ≤ d0 t := fun t ht ↦
    nonneg_of_hasDerivAt_nonneg (by simp [d0]) hd0_deriv hd1_nn ht
  have hu_deriv : ∀ t, HasDerivAt u (d0 t) t := fun t ↦
    ((((hasDerivAt_id t).pow 4).div_const 24).sub (hd0_deriv t)).congr_deriv
      (by dsimp [d0, d1]; ring)
  have hu_nn : 0 ≤ u x :=
    nonneg_of_hasDerivAt_nonneg (by simp [u, d0]) hu_deriv hd0_nn hx
  exact ⟨hd0_nn x hx, by dsimp [u, d0] at hu_nn; linarith⟩

private lemma summable_one_div_odd_pow {p : ℕ} (hp : 1 < p) :
    Summable (fun n : ℕ ↦ (1 : ℝ) / (2 * n + 1 : ℝ) ^ p) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((Real.summable_one_div_nat_pow.mpr hp).comp_injective Nat.succ_injective)
  have hle : ((n + 1 : ℕ) : ℝ) ≤ (2 * n + 1 : ℝ) := by push_cast; linarith
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hle p)

private lemma summable_sin_odd_div_pow {p : ℕ} (hp : 1 < p) (f : ℝ) :
    Summable (fun n : ℕ ↦
      Real.sin ((2 * n + 1 : ℕ) * (Real.pi / 2) * f) / ((2 * n + 1 : ℕ) : ℝ) ^ p) := by
  refine Summable.of_norm_bounded (summable_one_div_odd_pow hp) fun n ↦ ?_
  have hpos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) ^ p := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
  push_cast
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)

private lemma summable_cos_odd_div_pow {p : ℕ} (hp : 1 < p) (f : ℝ) :
    Summable (fun n : ℕ ↦
      Real.cos ((2 * n + 1 : ℕ) * (Real.pi / 2) * f) / ((2 * n + 1 : ℕ) : ℝ) ^ p) := by
  refine Summable.of_norm_bounded (summable_one_div_odd_pow hp) fun n ↦ ?_
  have hpos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) ^ p := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
  push_cast
  exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)

private lemma summable_odd_pow_mul_exp (p : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ ↦ (2 * n + 1 : ℝ) ^ p * Real.exp (-c * (2 * n + 1 : ℝ) ^ 2)) := by
  let m : ℕ := p + 1
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_pos p)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_one_div_odd_pow (p := 2) one_lt_two).mul_left ((m / c) ^ m))
  let x : ℝ := c * (2 * n + 1 : ℝ) ^ 2
  have hexp_ge : (x / m) ^ m ≤ Real.exp x :=
    (pow_le_pow_left₀ (by positivity)
      (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)) m).trans_eq
      (by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hm.ne'])
  have hexp_le : Real.exp (-x) ≤ (m / x) ^ m := by
    rw [Real.exp_neg, show ((m : ℝ) / x) ^ m = ((x / m) ^ m)⁻¹ by rw [← inv_pow, inv_div]]
    exact inv_anti₀ (by positivity) hexp_ge
  have hodd1 : (1 : ℝ) ≤ (2 * n + 1 : ℝ) := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hpow_le : (2 * n + 1 : ℝ) ^ 2 ≤ (2 * n + 1 : ℝ) ^ (p + 2) :=
    pow_le_pow_right₀ hodd1 (Nat.le_add_left 2 p)
  have hmul_le : (2 * n + 1 : ℝ) ^ p * Real.exp (-c * (2 * n + 1 : ℝ) ^ 2) ≤
      (m / c) ^ m * (1 / (2 * n + 1 : ℝ) ^ (p + 2)) := by
    rw [show -c * (2 * n + 1 : ℝ) ^ 2 = -x by dsimp [x]; ring]
    refine (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq ?_
    rw [show (m : ℝ) / x = ((m : ℝ) / c) / (2 * n + 1 : ℝ) ^ 2 by dsimp [x]; rw [div_div],
      div_pow, ← pow_mul, show 2 * m = p + (p + 2) by dsimp [m]; omega, pow_add]
    have hne : (2 * n + 1 : ℝ) ^ p ≠ 0 := by positivity
    field_simp [hne]; ring
  exact hmul_le.trans (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hpow_le)
    (by positivity))

/-! ### Narrow-Well Probability Density Function -/
section NarrowWellPDF

/-- Narrow-well PDF $P^{\mathrm{NW}}(\mathcal{N}; f)$ (`eq:CD_diff_dom_PDF_NW_red_final`,
restoring the visual outer square brackets enclosing the $\sin$ and
$(\alpha f / 2)\{\cdots\}$ prefactor inside the sum). -/
noncomputable def cdPDFNW (eps alpha N f : ℝ) : ℝ :=
  (1 / eps) * (Real.pi / 2) * ∑' n : ℕ,
    ((2 * n + 1 : ℝ) * Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) +
      (alpha * f / 2) *
        ((2 * n + 1 : ℝ) * Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) +
          (2 / Real.pi) * Real.cos ((2 * n + 1 : ℝ) * (Real.pi / 2) * f))) *
      Real.exp (-cdLambdaNW eps alpha n * N)

/-- Definitional equality for `cdPDFNW`. -/
lemma cdPDFNW_def (eps alpha : ℝ) : cdPDFNW eps alpha = fun N f ↦
    (1 / eps) * (Real.pi / 2) * ∑' n : ℕ,
      ((2 * n + 1 : ℝ) * Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) +
        (alpha * f / 2) *
          ((2 * n + 1 : ℝ) * Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) +
            (2 / Real.pi) * Real.cos ((2 * n + 1 : ℝ) * (Real.pi / 2) * f))) *
        Real.exp (-cdLambdaNW eps alpha n * N) := by
  ext N f; rw [cdPDFNW]

/-- Pointwise evaluation of `cdPDFNW`. -/
@[simp] lemma cdPDFNW_apply (eps alpha N f : ℝ) : cdPDFNW eps alpha N f =
    (1 / eps) * (Real.pi / 2) * ∑' n : ℕ,
      ((2 * n + 1 : ℝ) * Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) +
        (alpha * f / 2) *
          ((2 * n + 1 : ℝ) * Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) +
            (2 / Real.pi) * Real.cos ((2 * n + 1 : ℝ) * (Real.pi / 2) * f))) *
        Real.exp (-cdLambdaNW eps alpha n * N) := by
  rw [cdPDFNW]

/-- Summability of the narrow-well PDF series for $\varepsilon > 0$, $\alpha \ge 0$,
$\mathcal{N} > 0$. -/
theorem summable_cdPDFNW {eps alpha N : ℝ} (heps : 0 < eps) (halpha : 0 ≤ alpha) (hN : 0 < N)
    (f : ℝ) : Summable (fun n : ℕ ↦
      ((2 * n + 1 : ℝ) * Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) +
        (alpha * f / 2) *
          ((2 * n + 1 : ℝ) * Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) +
            (2 / Real.pi) * Real.cos ((2 * n + 1 : ℝ) * (Real.pi / 2) * f))) *
        Real.exp (-cdLambdaNW eps alpha n * N)) := by
  let c : ℝ := (Real.pi ^ 2 / 8) * (N / eps)
  have hc : 0 < c := by positivity
  let M : ℝ := 1 + |alpha * f / 2| * (1 + 2 / Real.pi)
  refine Summable.of_norm_bounded ((summable_odd_pow_mul_exp 1 hc).mul_left M) fun n ↦ ?_
  have hodd1 : (1 : ℝ) ≤ 2 * n + 1 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hexp_le : Real.exp (-cdLambdaNW eps alpha n * N) ≤
      Real.exp (-c * (2 * n + 1 : ℝ) ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    rw [cdLambdaNW_apply, driftFreeLambda_apply]
    have hnonneg : 0 ≤ (alpha / (2 * eps)) * N := by positivity
    have hbase : -((2 * n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8 / eps) * N =
        -c * (2 * n + 1 : ℝ) ^ 2 := by dsimp [c]; ring
    linarith
  have hpre : |((2 * n + 1 : ℝ) * Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) +
      (alpha * f / 2) *
        ((2 * n + 1 : ℝ) * Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) +
          (2 / Real.pi) * Real.cos ((2 * n + 1 : ℝ) * (Real.pi / 2) * f)))| ≤
      M * (2 * n + 1 : ℝ) := by
    let s := Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f)
    let cs := Real.cos ((2 * n + 1 : ℝ) * (Real.pi / 2) * f)
    have hs : |s| ≤ 1 := Real.abs_sin_le_one _
    have hcos : |cs| ≤ 1 := Real.abs_cos_le_one _
    have hinner : |(2 * n + 1 : ℝ) * s + (2 / Real.pi) * cs| ≤
        (1 + 2 / Real.pi) * (2 * n + 1 : ℝ) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * n + 1),
        abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi)]
      have h1 : (2 * n + 1 : ℝ) * |s| ≤ (2 * n + 1 : ℝ) := by nlinarith
      have h2 : (2 / Real.pi) * |cs| ≤ (2 / Real.pi) * (2 * n + 1 : ℝ) := by
        nlinarith [div_pos two_pos Real.pi_pos]
      linarith
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * n + 1)]
    have h1 : (2 * n + 1 : ℝ) * |s| ≤ 1 * (2 * n + 1 : ℝ) := by nlinarith
    have h2 : |alpha * f / 2| * |(2 * n + 1 : ℝ) * s + (2 / Real.pi) * cs| ≤
        |alpha * f / 2| * ((1 + 2 / Real.pi) * (2 * n + 1 : ℝ)) :=
      mul_le_mul_of_nonneg_left hinner (abs_nonneg _)
    dsimp [M]; nlinarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc _ ≤ (M * (2 * n + 1 : ℝ)) * Real.exp (-c * (2 * n + 1 : ℝ) ^ 2) :=
        mul_le_mul hpre hexp_le (Real.exp_pos _).le (by positivity)
    _ = M * ((2 * n + 1 : ℝ) ^ 1 * Real.exp (-c * (2 * n + 1 : ℝ) ^ 2)) := by ring

/-- Absorbing boundary condition $P^{\mathrm{NW}}(\mathcal{N}; 0) = 0$. -/
lemma cdPDFNW_zero_right (eps alpha N : ℝ) : cdPDFNW eps alpha N 0 = 0 := by
  simp [cdPDFNW_apply]

/-- Reduction of `cdPDFNW` to `driftFreePDF` at $\alpha = 0$ (Section 4.3.1). -/
lemma cdPDFNW_alpha_zero (eps N f : ℝ) : cdPDFNW eps 0 N f = driftFreePDF eps N f := by
  simp [cdPDFNW_apply, driftFreePDF_apply, cdLambdaNW_apply]

/-- Termwise $\mathcal{O}((2n+1)\alpha^2)$ proximity between the `cdExactPDF` summand prefactor and
the narrow-well prefactor in `cdPDFNW` (`eq:CD_diff_dom_PDF_NW_red_final`) for $f \in [0, 1]$ and
$0 < \alpha \le 1$;
the $(2n+1)$ factor matches the scaling of the $n$-th mode itself, giving uniform
$\mathcal{O}(\alpha^2)$ relative error. -/
theorem cdExactPDF_prefactor_sub_cdPDFNW_abs_le {alpha : ℝ} (halpha : 0 < alpha)
    (hle : alpha ≤ 1) (n : ℕ) {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) :
    |((alpha ^ 2 + 4 * cdZ alpha n ^ 2) / (alpha ^ 2 + 2 * alpha + 4 * cdZ alpha n ^ 2)) *
        cdZ alpha n * Real.exp (alpha / 2 * f) * Real.sin (cdZ alpha n * f) -
      (Real.pi / 2) *
        ((2 * n + 1 : ℝ) * Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) +
          (alpha * f / 2) *
            ((2 * n + 1 : ℝ) * Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) +
              (2 / Real.pi) * Real.cos ((2 * n + 1 : ℝ) * (Real.pi / 2) * f)))| ≤
      4 * (2 * n + 1 : ℝ) * alpha ^ 2 := by
  let P : ℝ := (2 * n + 1 : ℝ) * Real.pi
  let K : ℝ := (2 * n + 1 : ℝ) * (Real.pi / 2)
  let Z : ℝ := cdZ alpha n
  let Q : ℝ := (alpha ^ 2 + 4 * Z ^ 2) / (alpha ^ 2 + 2 * alpha + 4 * Z ^ 2)
  have hP_pos : 0 < P := by positivity
  have hK_pos : 0 < K := by positivity
  have hP_ge3 : 3 ≤ P := Real.pi_gt_three.le.trans (le_mul_of_one_le_left Real.pi_pos.le (by
    linarith only [Nat.cast_nonneg (α := ℝ) n]))
  have hP2_ge9 : 9 ≤ P ^ 2 :=
    (by norm_num : (9 : ℝ) = 3 ^ 2).symm ▸ pow_le_pow_left₀ (by norm_num) hP_ge3 2
  have hP_eq : P = 2 * K := by dsimp [P, K]; ring
  have hf0 : 0 ≤ f := hf.1
  have hf1 : f ≤ 1 := hf.2
  have hQZ_sub : |Q * Z - K| ≤ 5 * alpha ^ 2 / (2 * P) := cdQZ_sub_abs_le halpha hle n
  let E2 := Real.exp (alpha / 2 * f)
  let L2 := 1 + alpha / 2 * f
  let E3 := Real.sin (Z * f)
  let L3 := Real.sin (K * f) + (alpha * f / P) * Real.cos (K * f)
  have half_prod_le : alpha / 2 * f ≤ 1 / 2 :=
    (mul_le_mul (div_le_div_of_nonneg_right hle (by norm_num)) hf1 hf0 (by norm_num)).trans_eq
      (mul_one _)
  have hf2 : f ^ 2 ≤ 1 := pow_le_one₀ hf0 hf1
  have hexp_err : |E2 - L2| ≤ alpha ^ 2 / 2 := by
    have hb := exp_sub_linear_bounds half_prod_le
    rw [abs_of_nonneg hb.1]
    calc E2 - L2
        ≤ 2 * (alpha / 2 * f) ^ 2 := hb.2
      _ = alpha ^ 2 * f ^ 2 / 2 := by ring
      _ ≤ alpha ^ 2 * 1 / 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf2 (sq_nonneg alpha)) (by norm_num)
      _ = alpha ^ 2 / 2 := by ring
  have hL2_abs : |L2| ≤ 3 / 2 := by
    have hL2_lo : 0 ≤ L2 := by dsimp [L2]; positivity
    have hL2_hi : L2 ≤ 3 / 2 := by dsimp [L2]; linarith only [half_prod_le]
    exact abs_le.mpr ⟨by linarith only [hL2_lo], hL2_hi⟩
  have hE2_le : |E2| ≤ 2 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact exp_le_two_of_le_half half_prod_le
  have hsin_err : |E3 - L3| ≤ 2 * alpha ^ 2 / P ^ 2 := cdSin_sub_linear_abs_le halpha hle n hf
  have htarget_eq : (Real.pi / 2) *
      ((2 * n + 1 : ℝ) * Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) +
        (alpha * f / 2) *
          ((2 * n + 1 : ℝ) * Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) +
            (2 / Real.pi) * Real.cos ((2 * n + 1 : ℝ) * (Real.pi / 2) * f))) =
      K * L2 * L3 - (alpha ^ 2 * f ^ 2 / 4) * Real.cos (K * f) := by
    have hK_fold : (2 * n + 1 : ℝ) * (Real.pi / 2) = K := rfl
    have hS : Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) = Real.sin (K * f) := by rw [hK_fold]
    have hC : Real.cos ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) = Real.cos (K * f) := by rw [hK_fold]
    rw [hS, hC]
    dsimp [K, P, L2, L3]
    have hodd : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero, hodd]
    ring
  have hsplit :
      (Q * Z) * E2 * E3 - (K * L2 * L3 - (alpha ^ 2 * f ^ 2 / 4) * Real.cos (K * f)) =
      (Q * Z - K) * E2 * E3 + K * (E2 - L2) * E3 + K * L2 * (E3 - L3) +
        (alpha ^ 2 * f ^ 2 / 4) * Real.cos (K * f) := by ring
  have hB1 : |(Q * Z - K) * E2 * E3| ≤ 5 * alpha ^ 2 / P := by
    rw [abs_mul, abs_mul]
    calc |Q * Z - K| * |E2| * |E3|
        ≤ (5 * alpha ^ 2 / (2 * P)) * 2 * 1 :=
          mul_le_mul (mul_le_mul hQZ_sub hE2_le (abs_nonneg _) (by positivity))
            (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
      _ = 5 * alpha ^ 2 / P := by field_simp
  have hB2 : |K * (E2 - L2) * E3| ≤ (1 / 2) * K * alpha ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos hK_pos]
    calc K * |E2 - L2| * |E3| ≤ K * (alpha ^ 2 / 2) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_err hK_pos.le)
            (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
      _ = (1 / 2) * K * alpha ^ 2 := by ring
  have hB3 : |K * L2 * (E3 - L3)| ≤ 3 * alpha ^ 2 / (2 * P) := by
    rw [abs_mul, abs_mul, abs_of_pos hK_pos]
    have hK_P : K = P / 2 := by rw [hP_eq]; ring
    calc K * |L2| * |E3 - L3|
        ≤ (P / 2) * (3 / 2) * (2 * alpha ^ 2 / P ^ 2) := by
          rw [hK_P]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hL2_abs (by positivity)) hsin_err
            (abs_nonneg _) (by positivity)
      _ = 3 * alpha ^ 2 / (2 * P) := by field_simp [hP_pos.ne']
  have hB4 : |(alpha ^ 2 * f ^ 2 / 4) * Real.cos (K * f)| ≤ alpha ^ 2 / 4 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ alpha ^ 2 * f ^ 2 / 4)]
    have hnum : alpha ^ 2 * f ^ 2 / 4 ≤ alpha ^ 2 / 4 :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg alpha) hf2) (by positivity)
    exact (mul_le_mul hnum (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans_eq
      (mul_one _)
  have ha2 : 0 ≤ alpha ^ 2 := sq_nonneg alpha
  have hn1 : (1 : ℝ) ≤ 2 * n + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hB134 : 5 * alpha ^ 2 / P + 3 * alpha ^ 2 / (2 * P) + alpha ^ 2 / 4 ≤
      3 * (2 * n + 1 : ℝ) * alpha ^ 2 := by
    have hsum13 : 5 * alpha ^ 2 / P + 3 * alpha ^ 2 / (2 * P) = 13 * alpha ^ 2 / (2 * P) := by
      field_simp; ring
    have hdiv52 : 13 * alpha ^ 2 / (2 * P) ≤ (5 / 2 : ℝ) * alpha ^ 2 := by
      rw [div_le_iff₀ (by positivity : 0 < 2 * P)]
      have h13 : (13 : ℝ) ≤ 5 * P := by linarith only [hP_ge3]
      exact (mul_le_mul_of_nonneg_right h13 ha2).trans_eq (by ring)
    have hmul_n : 3 * alpha ^ 2 ≤ 3 * (2 * n + 1 : ℝ) * alpha ^ 2 :=
      (mul_le_mul_of_nonneg_right (by linarith only [hn1] : (3 : ℝ) ≤ 3 * (2 * n + 1))
        ha2).trans_eq (by ring)
    calc 5 * alpha ^ 2 / P + 3 * alpha ^ 2 / (2 * P) + alpha ^ 2 / 4
        = 13 * alpha ^ 2 / (2 * P) + alpha ^ 2 / 4 := by rw [hsum13]
      _ ≤ (5 / 2 : ℝ) * alpha ^ 2 + alpha ^ 2 / 4 := add_le_add hdiv52 le_rfl
      _ ≤ 3 * alpha ^ 2 := by linarith only [ha2]
      _ ≤ 3 * (2 * n + 1 : ℝ) * alpha ^ 2 := hmul_n
  have hB2_ub : (1 / 2) * K * alpha ^ 2 ≤ (2 * n + 1 : ℝ) * alpha ^ 2 := by
    have hK_le : (1 / 2) * K ≤ 2 * n + 1 := by
      dsimp [K]
      calc (1 / 2 : ℝ) * ((2 * n + 1 : ℝ) * (Real.pi / 2))
          = (2 * n + 1 : ℝ) * (Real.pi / 4) := by ring
        _ ≤ (2 * n + 1 : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (by linarith only [Real.pi_lt_four]) (by positivity)
        _ = 2 * n + 1 := mul_one _
    exact (mul_le_mul_of_nonneg_right hK_le ha2).trans_eq (by ring)
  rw [htarget_eq]
  change |(Q * Z) * E2 * E3 - (K * L2 * L3 - (alpha ^ 2 * f ^ 2 / 4) * Real.cos (K * f))| ≤ _
  rw [hsplit]
  calc |(Q * Z - K) * E2 * E3 + K * (E2 - L2) * E3 + K * L2 * (E3 - L3) +
          (alpha ^ 2 * f ^ 2 / 4) * Real.cos (K * f)|
      ≤ (5 * alpha ^ 2 / P + (1 / 2) * K * alpha ^ 2 + 3 * alpha ^ 2 / (2 * P)) + alpha ^ 2 / 4 :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add hB1 hB2)) hB3)) hB4)
    _ = (5 * alpha ^ 2 / P + 3 * alpha ^ 2 / (2 * P) + alpha ^ 2 / 4) +
          (1 / 2) * K * alpha ^ 2 := by ring
    _ ≤ 3 * (2 * n + 1 : ℝ) * alpha ^ 2 + (2 * n + 1 : ℝ) * alpha ^ 2 :=
        add_le_add hB134 hB2_ub
    _ = 4 * (2 * n + 1 : ℝ) * alpha ^ 2 := by ring

end NarrowWellPDF

/-! ### Narrow-Well Mean E-Folds and Shifted PDF -/
section MeanEfoldsAndComparison

/-- Narrow-well mean number of e-folds $\langle \mathcal{N} \rangle^{\mathrm{NW}} =
\varepsilon f \bigl[(2 - f) + \frac{\alpha}{3}(-3 + 3f - f^2)\bigr]$
(`eq:CD_NW_PDF_N_avg`). -/
noncomputable def cdMeanNNW (eps alpha f : ℝ) : ℝ :=
  eps * f * ((2 - f) + (alpha / 3) * (-3 + 3 * f - f ^ 2))

/-- Definitional equality for `cdMeanNNW`. -/
lemma cdMeanNNW_def (eps alpha : ℝ) : cdMeanNNW eps alpha =
    fun f ↦ eps * f * ((2 - f) + (alpha / 3) * (-3 + 3 * f - f ^ 2)) := by
  ext f; rw [cdMeanNNW]

/-- Pointwise evaluation of `cdMeanNNW`. -/
@[simp] lemma cdMeanNNW_apply (eps alpha f : ℝ) : cdMeanNNW eps alpha f =
    eps * f * ((2 - f) + (alpha / 3) * (-3 + 3 * f - f ^ 2)) := by
  rw [cdMeanNNW]

/-- Reduction of `cdMeanNNW` to `driftFreeMeanN` at $\alpha = 0$ (Section 4.3.1). -/
lemma cdMeanNNW_alpha_zero (eps f : ℝ) : cdMeanNNW eps 0 f = driftFreeMeanN eps f := by
  rw [cdMeanNNW_apply, driftFreeMeanN_apply]; ring

/-- Algebraic $\mathcal{O}(\alpha)$-linearization of a mode's contribution to `eq:N_avg_f`:
multiplying the `cdPDFNW` prefactor by the $\mathcal{O}(\alpha)$-truncated inverse square of
`cdLambdaNW` and dropping the $\mathcal{O}(\alpha^2)$ cross-term yields the four Fourier terms in
`cdMeanNNW_fourier_derivation`. -/
lemma cdMeanNNW_fourier_term_identity (eps alpha f : ℝ) (n : ℕ) :
    (1 / eps) * (Real.pi / 2) * (64 * eps ^ 2 / ((2 * n + 1 : ℝ) ^ 4 * Real.pi ^ 4)) *
        ((2 * n + 1 : ℝ) * Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) +
          (alpha * f / 2) *
            ((2 * n + 1 : ℝ) * Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f) +
              (2 / Real.pi) * Real.cos ((2 * n + 1 : ℝ) * (Real.pi / 2) * f)) -
          (8 * alpha / ((2 * n + 1 : ℝ) ^ 2 * Real.pi ^ 2)) *
            ((2 * n + 1 : ℝ) * Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * f))) =
      (32 * eps / Real.pi ^ 3) *
          (Real.sin ((2 * n + 1 : ℕ) * (Real.pi / 2) * f) / ((2 * n + 1 : ℕ) : ℝ) ^ 3) +
        (16 * eps * alpha * f / Real.pi ^ 3) *
          (Real.sin ((2 * n + 1 : ℕ) * (Real.pi / 2) * f) / ((2 * n + 1 : ℕ) : ℝ) ^ 3) +
        (32 * eps * alpha * f / Real.pi ^ 4) *
          (Real.cos ((2 * n + 1 : ℕ) * (Real.pi / 2) * f) / ((2 * n + 1 : ℕ) : ℝ) ^ 4) -
        (256 * eps * alpha / Real.pi ^ 5) *
          (Real.sin ((2 * n + 1 : ℕ) * (Real.pi / 2) * f) / ((2 * n + 1 : ℕ) : ℝ) ^ 5) := by
  by_cases he : eps = 0
  · simp [he]
  have hodd : (2 * n + 1 : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [he, Real.pi_ne_zero, hodd]; ring

/-- Appendix D.2 Fourier series derivation of `cdMeanNNW` (Section 4.3.1 and Appendix D.2) on
$f \in [0, 2]$
combining `tsum_sin_odd_cube`, `tsum_cos_odd_pow_four`, and `tsum_sin_odd_pow_five`. -/
theorem cdMeanNNW_fourier_derivation (eps alpha : ℝ) {f : ℝ} (hf0 : 0 ≤ f) (hf2 : f ≤ 2) :
    ∑' n : ℕ,
      ((32 * eps / Real.pi ^ 3) *
          (Real.sin ((2 * n + 1 : ℕ) * (Real.pi / 2) * f) / ((2 * n + 1 : ℕ) : ℝ) ^ 3) +
        (16 * eps * alpha * f / Real.pi ^ 3) *
          (Real.sin ((2 * n + 1 : ℕ) * (Real.pi / 2) * f) / ((2 * n + 1 : ℕ) : ℝ) ^ 3) +
        (32 * eps * alpha * f / Real.pi ^ 4) *
          (Real.cos ((2 * n + 1 : ℕ) * (Real.pi / 2) * f) / ((2 * n + 1 : ℕ) : ℝ) ^ 4) -
        (256 * eps * alpha / Real.pi ^ 5) *
          (Real.sin ((2 * n + 1 : ℕ) * (Real.pi / 2) * f) / ((2 * n + 1 : ℕ) : ℝ) ^ 5)) =
      cdMeanNNW eps alpha f := by
  have hs1 := (summable_sin_odd_div_pow (by norm_num : 1 < 3) f).mul_left (32 * eps / Real.pi ^ 3)
  have hs2 := (summable_sin_odd_div_pow (by norm_num : 1 < 3) f).mul_left
    (16 * eps * alpha * f / Real.pi ^ 3)
  have hs3 := (summable_cos_odd_div_pow (by norm_num : 1 < 4) f).mul_left
    (32 * eps * alpha * f / Real.pi ^ 4)
  have hs4 := (summable_sin_odd_div_pow (by norm_num : 1 < 5) f).mul_left
    (256 * eps * alpha / Real.pi ^ 5)
  rw [Summable.tsum_sub ((hs1.add hs2).add hs3) hs4, Summable.tsum_add (hs1.add hs2) hs3,
    Summable.tsum_add hs1 hs2, tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left,
    tsum_sin_odd_cube hf0 hf2, tsum_cos_odd_pow_four hf0 hf2, tsum_sin_odd_pow_five hf0 hf2,
    cdMeanNNW_apply]
  field_simp [Real.pi_ne_zero]; ring

/-- Quadratic Taylor error bound $| \langle \mathcal{N} \rangle_{\mathrm{exact}} -
\langle \mathcal{N} \rangle^{\mathrm{NW}} | \le \frac{1}{12}\varepsilon \alpha^2$ on
$f \in [0, 1]$ for $\varepsilon > 0$ and $\alpha > 0$. -/
theorem cdMeanNClosed_sub_cdMeanNNW_le {eps alpha : ℝ} (heps : 0 < eps) (halpha : 0 < alpha)
    {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) :
    |cdMeanNClosed eps alpha f - cdMeanNNW eps alpha f| ≤ (1 / 12 : ℝ) * eps * alpha ^ 2 := by
  let R : ℝ → ℝ := fun x ↦ Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6)
  have h1 : 0 ≤ R (alpha * (1 - f)) ∧ R (alpha * (1 - f)) ≤ (alpha * (1 - f)) ^ 4 / 24 :=
    exp_neg_taylor3 (mul_nonneg halpha.le (sub_nonneg.mpr hf.2))
  have h2 : 0 ≤ R alpha ∧ R alpha ≤ alpha ^ 4 / 24 := exp_neg_taylor3 halpha.le
  have h1_ub : (alpha * (1 - f)) ^ 4 / 24 ≤ alpha ^ 4 / 24 := by
    have hpow : (alpha * (1 - f)) ^ 4 ≤ alpha ^ 4 :=
      pow_le_pow_left₀ (mul_nonneg halpha.le (sub_nonneg.mpr hf.2))
        (mul_le_of_le_one_right halpha.le (by linarith [hf.1])) 4
    linarith
  have hR_abs : |R (alpha * (1 - f)) - R alpha| ≤ alpha ^ 4 / 24 :=
    abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h1_ub, h2.1]⟩
  have hid : cdMeanNClosed eps alpha f - cdMeanNNW eps alpha f =
      -(2 * eps / alpha ^ 2) * (R (alpha * (1 - f)) - R alpha) := by
    rw [cdMeanNClosed_apply, cdMeanNNW_apply]
    dsimp [R]; field_simp [halpha.ne']; ring
  rw [hid, abs_mul, abs_neg, abs_of_pos (div_pos (mul_pos two_pos heps) (sq_pos_of_pos halpha))]
  calc (2 * eps / alpha ^ 2) * |R (alpha * (1 - f)) - R alpha|
      ≤ (2 * eps / alpha ^ 2) * (alpha ^ 4 / 24) :=
        mul_le_mul_of_nonneg_left hR_abs (by positivity)
    _ = (1 / 12 : ℝ) * eps * alpha ^ 2 := by field_simp [halpha.ne']; ring

/-- Exact stochastic mean e-folds are strictly smaller than the classical drift estimate
$N_{\mathrm{cl}}$ for all $\varepsilon > 0$, $\alpha > 0$, and $f > 0$. -/
theorem cdMeanNClosed_lt_cdClassicalEfolds {eps alpha f : ℝ} (heps : 0 < eps) (halpha : 0 < alpha)
    (hf : 0 < f) : cdMeanNClosed eps alpha f < cdClassicalEfolds eps alpha f := by
  rw [cdMeanNClosed_apply, cdClassicalEfolds_apply]
  have hexp : Real.exp (-alpha) < Real.exp (-alpha * (1 - f)) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have hpos : 0 < (Real.exp (-alpha * (1 - f)) - Real.exp (-alpha)) / alpha :=
    div_pos (sub_pos.mpr hexp) halpha
  exact mul_lt_mul_of_pos_left (sub_lt_self f hpos) (div_pos (mul_pos two_pos heps) halpha)

/-- Narrow-well mean e-folds are strictly smaller than $N_{\mathrm{cl}}$ for $\varepsilon > 0$,
$0 < \alpha \le 1$, and $f \in (0, 1]$ (`fig:CD_NW_Navg_SI_Ncl`). -/
theorem cdMeanNNW_lt_cdClassicalEfolds {eps alpha : ℝ} (heps : 0 < eps) (halpha : 0 < alpha)
    (hle : alpha ≤ 1) {f : ℝ} (hf : f ∈ Ioc (0 : ℝ) 1) :
    cdMeanNNW eps alpha f < cdClassicalEfolds eps alpha f := by
  rw [cdMeanNNW_apply, cdClassicalEfolds_apply]
  have hquad : 0 < 3 - 3 * f + f ^ 2 := by nlinarith [sq_nonneg (f - 3 / 2)]
  have h1 : eps * f * ((2 - f) + (alpha / 3) * (-3 + 3 * f - f ^ 2)) < eps * f * (2 - f) := by
    refine mul_lt_mul_of_pos_left ?_ (mul_pos heps hf.1)
    nlinarith [div_pos halpha (by norm_num : (0 : ℝ) < 3)]
  have h2 : eps * f * (2 - f) < 2 * eps * f := by
    have : 0 < eps * f ^ 2 := mul_pos heps (sq_pos_of_pos hf.1)
    linarith
  have h3 : 2 * eps * f ≤ (2 * eps / alpha) * f := by
    have hdiv : 2 ≤ 2 / alpha := (le_div_iff₀ halpha).mpr (by linarith)
    have hmul := mul_le_mul_of_nonneg_right hdiv (mul_pos heps hf.1).le
    have heq1 : 2 * (eps * f) = 2 * eps * f := by ring
    have heq2 : (2 / alpha) * (eps * f) = (2 * eps / alpha) * f := by ring
    linarith
  linarith

/-- Shifted narrow-well $\delta\mathcal{N}$ PDF (Section 4.3.1). -/
theorem deltaNPDF_cdPDFNW (eps alpha f deltaN : ℝ) :
    deltaNPDF (fun N ↦ cdPDFNW eps alpha N f) (cdMeanNNW eps alpha f) deltaN =
      cdPDFNW eps alpha (deltaN + cdMeanNNW eps alpha f) f := by
  simp [deltaNPDF_apply]

/-- Joint non-vacuity witness for the narrow-well approximation (`eps = 1, alpha = 1 / 10,
w0 = 1, deltaPhi = 1, N = 1, f = 1 / 2`). -/
theorem nonvacuity_narrow_well :
    cdDelta (1 / 10) 0 ∈ Ioo (0 : ℝ) (Real.pi / 2) ∧
      cdDelta (1 / 10) 0 < cdDeltaNW (1 / 10) 0 ∧
      cdDeltaNW (1 / 10) 0 - cdDelta (1 / 10) 0 ≤ 2 * cdDeltaNW (1 / 10) 0 ^ 2 ∧
      |cdLambda 1 (1 / 10) 0 - cdLambdaNW 1 (1 / 10) 0| ≤ (1 / 10 : ℝ) ^ 2 / 2 ∧
      Summable (fun n : ℕ ↦
        ((2 * n + 1 : ℝ) * Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * (1 / 2)) +
          ((1 / 10 : ℝ) * (1 / 2) / 2) *
            ((2 * n + 1 : ℝ) * Real.sin ((2 * n + 1 : ℝ) * (Real.pi / 2) * (1 / 2)) +
              (2 / Real.pi) * Real.cos ((2 * n + 1 : ℝ) * (Real.pi / 2) * (1 / 2)))) *
          Real.exp (-cdLambdaNW 1 (1 / 10) n * 1)) ∧
      0 < cdMeanNNW 1 (1 / 10) (1 / 2) ∧
      cdMeanNClosed 1 (1 / 10) (1 / 2) < cdClassicalEfolds 1 (1 / 10) (1 / 2) ∧
      cdMeanNNW 1 (1 / 10) (1 / 2) < cdClassicalEfolds 1 (1 / 10) (1 / 2) := by
  have ha : (0 : ℝ) < 1 / 10 := by norm_num
  have hale1 : (1 / 10 : ℝ) ≤ 1 := by norm_num
  have halepi : (1 / 10 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  have hf_mem : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨cdDelta_mem_Ioo ha 0, (cdDelta_lt_cdDeltaNW ha 0).2,
    (cdDeltaNW_sub_cdDelta_le ha 0 (cdDeltaNW_le_one_of_le_pi halepi 0)).2, ?_,
    summable_cdPDFNW one_pos ha.le one_pos (1 / 2), ?_,
    cdMeanNClosed_lt_cdClassicalEfolds one_pos ha (by norm_num),
    cdMeanNNW_lt_cdClassicalEfolds one_pos ha hale1 hf_mem⟩
  · simpa using cdLambda_sub_cdLambdaNW_abs_le one_pos ha halepi 0
  · rw [cdMeanNNW_apply]; norm_num

end MeanEfoldsAndComparison

end

end Papers.arxiv_2606_00176
