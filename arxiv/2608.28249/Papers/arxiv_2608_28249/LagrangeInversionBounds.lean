module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Dymowski, "Lattice points in
   high-dimensional $\ell^q$ balls with small radii", arXiv:2608.28249,
   https://arxiv.org/abs/2608.28249. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Papers.arxiv_2608_28249.Defs

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.Contour.Residue.Theorem
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Quantitative Lagrange Inversion Bounds for $H_q(z) = z h'_q(z) / h_q(z)$

Uniform complex-analytic bounds on $h_q$, $h'_q$, and $H_q(z) = z h'_q(z) / h_q(z)$ on
$|z| \le 1/16$, existence and uniqueness of the inverse $r_q(\alpha)$ via Rouché's theorem on
$|\alpha| < 1/32$, Cauchy-integral and Taylor-coefficient bounds $|a_{k,q}| < 3^k 16^{k-1}/k$,
convergence of the power series $r_q(\alpha)$ on $|\alpha| < 1/32$, and real-axis positivity on
$(0, 1/32)$.

## Main declarations

- `Papers.arxiv_2608_28249.Hq`, `Papers.arxiv_2608_28249.norm_hq_sub_one_le`,
  `Papers.arxiv_2608_28249.one_lt_norm_deriv_hq`,
  `Papers.arxiv_2608_28249.Hq_analyticOnNhd`,
  `Papers.arxiv_2608_28249.norm_Hq_sphere_gt`: uniform bounds on $h_q, h'_q, H_q$.
- `Papers.arxiv_2608_28249.existsUnique_ball_Hq_eq`, `Papers.arxiv_2608_28249.invHq`:
  unique inverse $r_q(\alpha)$ in $|r| < 1/16$ for $|\alpha| < 1/32$.
- `Papers.arxiv_2608_28249.rCoeff`, `Papers.arxiv_2608_28249.rSeries`,
  `Papers.arxiv_2608_28249.rCoeff_eq_circleIntegral`,
  `Papers.arxiv_2608_28249.abs_rCoeff_le_inv_mul`,
  `Papers.arxiv_2608_28249.norm_rCoeff_le`,
  `Papers.arxiv_2608_28249.invHq_analyticOnNhd`,
  `Papers.arxiv_2608_28249.hasSum_rCoeff_mul_pow_invHq`,
  `Papers.arxiv_2608_28249.tiltedMean_invHq_re_eq`:
  Lagrange–Bürmann coefficients, repaired Cauchy integral, analytic expansion, and real saddle
  compatibility.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.28249`, Section 3):
- `\label{thm:3.6}` (lines 291–314): `existsUnique_ball_Hq_eq`, `rCoeff`, `rSeries`,
  `hasSum_rCoeff_mul_pow_invHq`.
- `\label{rem_r_function}` (lines 316–333): `norm_hq_sub_one_le`, `one_lt_norm_deriv_hq`,
  `norm_Hq_sphere_gt`, `rCoeff_eq_circleIntegral`, `norm_rCoeff_le`, `invHq_analyticOnNhd`.

## Formalization Notes

Remark `\label{rem_r_function}` (`main.tex:328`) writes `z^{-(k+1)}` in the Cauchy integral for
the `(k-1)`-th derivative; repaired to `z^{-k}` in `rCoeff_eq_circleIntegral`. Counterexamples
for both this typo and nonpositive `\alpha` in `thm:3.6` live in `LagrangeCoefficients.lean`.
-/

public section

open Filter Finset Metric Set Topology
open scoped BigOperators ENNReal PowerSeries Real

namespace Papers.arxiv_2608_28249

/-! ### 1. The Function $H_q(z) = z h'_q(z) / h_q(z)$ and Bounds on $|z| \le 1/16$ -/

section HqBounds

/-- The logarithmic-derivative ratio $H_q(z) = z h'_q(z) / h_q(z)$ on $\mathbb{C}$. -/
noncomputable def Hq (q : ℕ) (z : ℂ) : ℂ :=
  z * deriv (hq q) z / hq q z

/-- Definitional unfolding of `Hq`. -/
theorem Hq_def (q : ℕ) (z : ℂ) : Hq q z = z * deriv (hq q) z / hq q z := by rfl

/-- Evaluation of `Hq` at zero. -/
@[simp, grind =]
theorem Hq_zero (q : ℕ) : Hq q 0 = 0 := by simp [Hq_def]

/-- Real evaluation compatibility for `Hq` on `|r| < 1`. -/
theorem Hq_ofReal {q : ℕ} {r : ℝ} (hr : |r| < 1) :
    Hq q (r : ℂ) =
      ((r * (d⁄dX (hqSeries q)).evalAt r / (hqSeries q).evalAt r : ℝ) : ℂ) := by
  have hrc : ‖(r : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hd : deriv (hq q) (r : ℂ) = (((d⁄dX (hqSeries q)).evalAt r : ℝ) : ℂ) := by
    rw [(hasDerivAt_hq q hrc).deriv, PowerSeries.evalAt_complex_ofReal]
  have hval : hq q (r : ℂ) = (((hqSeries q).evalAt r : ℝ) : ℂ) := by
    rw [hq_def, PowerSeries.evalAt_complex_ofReal]
  rw [Hq_def, hd, hval]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_div]

/-- Real evaluation of `Hq` agrees with Hayman's `PowerSeries.tiltedMean` on `|r| < 1`. -/
theorem Hq_ofReal_eq_tiltedMean {q : ℕ} {r : ℝ} (hr : |r| < 1) :
    Hq q (r : ℂ) = (((hqSeries q).tiltedMean r : ℝ) : ℂ) := by
  rw [Hq_ofReal hr, PowerSeries.tiltedMean_def]

private lemma injective_pow_sub_one {q : ℕ} (hq1 : 1 ≤ q) :
    Function.Injective (fun k : ℕ ↦ (k + 1) ^ q - 1) := by
  intro a b hab
  dsimp only at hab
  have ha1 : 1 ≤ (a + 1) ^ q := Nat.one_le_pow q (a + 1) (Nat.succ_pos a)
  have hb1 : 1 ≤ (b + 1) ^ q := Nat.one_le_pow q (b + 1) (Nat.succ_pos b)
  have hpow : (a + 1) ^ q = (b + 1) ^ q := by
    rw [← Nat.sub_add_cancel ha1, hab, Nat.sub_add_cancel hb1]
  exact Nat.succ_injective (Nat.pow_left_injective (by omega : q ≠ 0) hpow)

private lemma injective_add_two_pow_sub_one {q : ℕ} (hq1 : 1 ≤ q) :
    Function.Injective (fun k : ℕ ↦ (k + 2) ^ q - 1) :=
  fun _ _ h ↦ Nat.succ_injective (injective_pow_sub_one hq1 h)

/-- Series expansion of `deriv (hq q) z` for `1 ≤ q` and `‖z‖ < 1`. -/
theorem hasSum_deriv_hq {q : ℕ} (hq1 : 1 ≤ q) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ (2 : ℂ) * (((k + 1) ^ q : ℕ) : ℂ) * z ^ ((k + 1) ^ q - 1))
      (deriv (hq q) z) := by
  have hd : deriv (hq q) z = (d⁄dX (hqSeries q)).evalAt z := (hasDerivAt_hq q hz).deriv
  have hsum :
      HasSum (fun n : ℕ ↦ ((PowerSeries.coeff n (d⁄dX (hqSeries q)) : ℝ) : ℂ) * z ^ n)
        (deriv (hq q) z) := by
    rw [hd]
    refine ((hqSeries_onOpenDisc q).derivative.hasSum_evalAt hz).congr_fun fun n ↦ ?_
    rw [Algebra.smul_def, Complex.coe_algebraMap]
  have hpull :
      HasSum (fun k : ℕ ↦
        ((PowerSeries.coeff ((k + 1) ^ q - 1) (d⁄dX (hqSeries q)) : ℝ) : ℂ) *
          z ^ ((k + 1) ^ q - 1))
        (deriv (hq q) z) := by
    refine ((injective_pow_sub_one hq1).hasSum_iff (f := fun n : ℕ ↦
      ((PowerSeries.coeff n (d⁄dX (hqSeries q)) : ℝ) : ℂ) * z ^ n) fun n hn ↦ ?_).mpr hsum
    have hnot : ¬∃ k : ℕ, k ^ q = n + 1 := by
      rintro ⟨k, hk⟩
      rcases k with _ | k
      · rw [Nat.zero_pow (by omega : 0 < q)] at hk
        omega
      · exact hn ⟨k, by dsimp only; omega⟩
    rw [PowerSeries.coeff_derivative, coeff_hqSeries, hqCoeff_eq_zero_of_not_pow hq1 hnot]
    simp
  refine hpull.congr_fun fun k ↦ ?_
  have hk1 : 1 ≤ (k + 1) ^ q := Nat.one_le_pow q (k + 1) (Nat.succ_pos k)
  rw [PowerSeries.coeff_derivative, coeff_hqSeries, show (k + 1) ^ q - 1 + 1 = (k + 1) ^ q by omega,
    hqCoeff_pow q (k + 1) hq1]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  rw [Nat.cast_sub hk1, Nat.cast_one, sub_add_cancel]
  push_cast
  ring

/-- At zero, `deriv (hq q) 0 = 2` for `1 ≤ q`. -/
@[simp, grind =]
theorem deriv_hq_zero {q : ℕ} (hq1 : 1 ≤ q) : deriv (hq q) 0 = 2 := by
  rw [(hasDerivAt_hq q (by simp)).deriv, PowerSeries.evalAt_at_zero,
    ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_derivative,
    zero_add, Nat.cast_zero, zero_add, mul_one, coeff_one_hqSeries hq1]
  norm_num

private lemma tsum_inj_le_tsum {α β : Type*} {ι : α → β}
    (hι : Function.Injective ι) {f : β → ℝ} (hf0 : ∀ b, 0 ≤ f b) (hf : Summable f) :
    ∑' a : α, f (ι a) ≤ ∑' b : β, f b := by
  classical
  refine (hf.comp_injective hι).tsum_le_of_sum_le fun s ↦ ?_
  calc
    ∑ a ∈ s, f (ι a) = ∑ b ∈ s.image ι, f b := (Finset.sum_image fun _ _ _ _ h ↦ hι h).symm
    _ ≤ ∑' b : β, f b := hf.sum_le_tsum (s.image ι) fun b _ ↦ hf0 b

private lemma norm_hq_sub_one_le_of_le {q : ℕ} (hq1 : 1 ≤ q) {z : ℂ} {r : ℝ}
    (hz : ‖z‖ ≤ r) (hr : r < 1) : ‖hq q z - 1‖ ≤ 2 * r / (1 - r) := by
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hz
  have hsum : HasSum (fun k : ℕ ↦ z ^ ((k + 1) ^ q)) ((hq q z - 1) / 2) := by
    have ht := hasSum_hq_nat hq1 (hz.trans_lt hr)
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one] at ht
    have h0 : (0 : ℕ) ^ q = 0 := Nat.zero_pow (by omega : 0 < q)
    simp only [↓reduceIte, h0, pow_zero, mul_one] at ht
    have hm : HasSum (fun k : ℕ ↦ z ^ ((k + 1) ^ q)) ((hq q z - 1) / 2) := by
      have hm' := (ht.mul_left (2⁻¹ : ℂ)).congr_fun (g := fun k : ℕ ↦ z ^ ((k + 1) ^ q)) fun k ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
        ring
      rwa [show (2⁻¹ : ℂ) * (hq q z - 1) = (hq q z - 1) / 2 by ring] at hm'
    exact hm
  have hgeom : HasSum (fun m : ℕ ↦ r ^ (m + 1)) (r / (1 - r)) := by
    have hg := (hasSum_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg hr0])).mul_left r
    convert hg using 1
    · ext m; rw [pow_succ']
    · ring
  have hle_pt : ∀ k : ℕ, ‖z ^ ((k + 1) ^ q)‖ ≤ r ^ (((k + 1) ^ q - 1) + 1) := by
    intro k
    have hk1 : 1 ≤ (k + 1) ^ q := Nat.one_le_pow q (k + 1) (Nat.succ_pos k)
    rw [norm_pow, Nat.sub_add_cancel hk1]
    exact pow_le_pow_left₀ (norm_nonneg z) hz _
  have hnorm_sum : Summable (fun k : ℕ ↦ ‖z ^ ((k + 1) ^ q)‖) :=
    (hgeom.summable.comp_injective (injective_pow_sub_one hq1)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hle_pt
  have htsum_le : ∑' k : ℕ, ‖z ^ ((k + 1) ^ q)‖ ≤ r / (1 - r) :=
    (hnorm_sum.tsum_le_tsum hle_pt (hgeom.summable.comp_injective
      (injective_pow_sub_one hq1))).trans ((tsum_inj_le_tsum (injective_pow_sub_one hq1)
        (fun _ ↦ pow_nonneg hr0 _) hgeom.summable).trans_eq hgeom.tsum_eq)
  have hnorm_half : ‖(hq q z - 1) / 2‖ ≤ r / (1 - r) := by
    rw [← hsum.tsum_eq]
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans htsum_le
  rw [norm_div, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, div_le_iff₀ two_pos] at hnorm_half
  linarith [show r / (1 - r) * 2 = 2 * r / (1 - r) by ring]

/-- Uniform bound `‖hq q z - 1‖ ≤ 2 / 7` for `2 ≤ q` and `‖z‖ ≤ 1 / 8`. -/
theorem norm_hq_sub_one_le {q : ℕ} (hq2 : 2 ≤ q) {z : ℂ} (hz : ‖z‖ ≤ 1 / 8) :
    ‖hq q z - 1‖ ≤ 2 / 7 :=
  (norm_hq_sub_one_le_of_le (by omega : 1 ≤ q) hz (by norm_num)).trans (by norm_num)

/-- Lower bound `5 / 7 ≤ ‖hq q z‖` for `2 ≤ q` and `‖z‖ ≤ 1 / 8`. -/
theorem norm_hq_ge_of_norm_le_eighth {q : ℕ} (hq2 : 2 ≤ q) {z : ℂ} (hz : ‖z‖ ≤ 1 / 8) :
    (5 / 7 : ℝ) ≤ ‖hq q z‖ := by
  have h := norm_hq_sub_one_le hq2 hz
  have h1 := norm_sub_norm_le (1 : ℂ) (hq q z)
  rw [norm_one, norm_sub_rev] at h1
  linarith

/-- Upper bound `‖hq q z‖ ≤ 9 / 7` for `2 ≤ q` and `‖z‖ ≤ 1 / 8`. -/
theorem norm_hq_le_of_norm_le_eighth {q : ℕ} (hq2 : 2 ≤ q) {z : ℂ} (hz : ‖z‖ ≤ 1 / 8) :
    ‖hq q z‖ ≤ 9 / 7 := by
  have h := norm_hq_sub_one_le hq2 hz
  have h1 : ‖hq q z‖ ≤ 1 + ‖hq q z - 1‖ := by
    simpa [norm_one] using norm_add_le (1 : ℂ) (hq q z - 1)
  linarith

/-- Nonvanishing of `hq q z` on `‖z‖ ≤ 1 / 8` for `2 ≤ q`. -/
theorem hq_ne_zero_of_norm_le_eighth {q : ℕ} (hq2 : 2 ≤ q) {z : ℂ} (hz : ‖z‖ ≤ 1 / 8) :
    hq q z ≠ 0 := by
  have h := norm_hq_ge_of_norm_le_eighth hq2 hz
  exact norm_pos_iff.mp (by linarith)

/-- Uniform bound `‖hq q z - 1‖ ≤ 2 / 15` for `2 ≤ q` and `‖z‖ ≤ 1 / 16`. -/
theorem norm_hq_sub_one_le_sixteenth {q : ℕ} (hq2 : 2 ≤ q) {z : ℂ} (hz : ‖z‖ ≤ 1 / 16) :
    ‖hq q z - 1‖ ≤ 2 / 15 :=
  (norm_hq_sub_one_le_of_le (by omega : 1 ≤ q) hz (by norm_num)).trans (by norm_num)

/-- Lower bound `13 / 15 ≤ ‖hq q z‖` for `2 ≤ q` and `‖z‖ ≤ 1 / 16`. -/
theorem norm_hq_ge_of_norm_le {q : ℕ} (hq2 : 2 ≤ q) {z : ℂ} (hz : ‖z‖ ≤ 1 / 16) :
    (13 / 15 : ℝ) ≤ ‖hq q z‖ := by
  have h := norm_hq_sub_one_le_sixteenth hq2 hz
  have h1 := norm_sub_norm_le (1 : ℂ) (hq q z)
  rw [norm_one, norm_sub_rev] at h1
  linarith

/-- Upper bound `‖hq q z‖ ≤ 17 / 15` for `2 ≤ q` and `‖z‖ ≤ 1 / 16`. -/
theorem norm_hq_le_of_norm_le {q : ℕ} (hq2 : 2 ≤ q) {z : ℂ} (hz : ‖z‖ ≤ 1 / 16) :
    ‖hq q z‖ ≤ 17 / 15 := by
  have h := norm_hq_sub_one_le_sixteenth hq2 hz
  have h1 : ‖hq q z‖ ≤ 1 + ‖hq q z - 1‖ := by
    simpa [norm_one] using norm_add_le (1 : ℂ) (hq q z - 1)
  linarith

private lemma norm_deriv_hq_sub_two_le {q : ℕ} (hq2 : 2 ≤ q) {z : ℂ} (hz : ‖z‖ ≤ 1 / 16) :
    ‖deriv (hq q) z - 2‖ ≤ 62 / 225 := by
  have hsum : HasSum (fun k : ℕ ↦ (((k + 2) ^ q : ℕ) : ℂ) * z ^ ((k + 2) ^ q - 1))
      ((deriv (hq q) z - 2) / 2) := by
    have hs := hasSum_deriv_hq (by omega : 1 ≤ q) (hz.trans_lt (by norm_num))
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one] at hs
    simp only [zero_add, one_pow, Nat.cast_one, mul_one, Nat.sub_self, pow_zero] at hs
    have hm := (hs.mul_left (2⁻¹ : ℂ)).congr_fun
      (g := fun k : ℕ ↦ (((k + 2) ^ q : ℕ) : ℂ) * z ^ ((k + 2) ^ q - 1)) fun k ↦ by
      rw [show (k + 1 + 1 : ℕ) = k + 2 by omega]
      ring
    rwa [show (2⁻¹ : ℂ) * (deriv (hq q) z - 2) = (deriv (hq q) z - 2) / 2 by ring] at hm
  have hgeom1 : HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * (1 / 16 : ℝ) ^ m) (256 / 225) := by
    have hc := hasSum_choose_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1 / 16 : ℝ)‖ < 1)
    convert hc using 1
    · ext m; simp [Nat.choose_one_right]
    · norm_num
  have hgeom : HasSum (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) * (1 / 16 : ℝ) ^ (m + 1)) (31 / 225) := by
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one] at hgeom1
    simp only [zero_add, Nat.cast_one, pow_zero, mul_one] at hgeom1
    have hs : HasSum (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) * (1 / 16 : ℝ) ^ (m + 1))
        (256 / 225 - 1) := hgeom1.congr_fun fun m ↦ by
      rw [show (m + 1 + 1 : ℕ) = m + 2 by omega]
    rwa [show (256 / 225 - 1 : ℝ) = 31 / 225 by norm_num] at hs
  have hpos_ge : ∀ k : ℕ, 1 ≤ (k + 2) ^ q - 1 := fun k ↦ by
    have hp : 2 ^ 2 ≤ (k + 2) ^ q :=
      (Nat.pow_le_pow_left (by omega : 2 ≤ k + 2) 2).trans (Nat.pow_le_pow_right (by omega) hq2)
    omega
  let φ : ℕ → ℕ := fun k ↦ ((k + 2) ^ q - 1) - 1
  have hφ_inj : Function.Injective φ := fun a b hab ↦ by
    have ha := hpos_ge a; have hb := hpos_ge b
    have h1 : (a + 2) ^ q - 1 = (b + 2) ^ q - 1 := by dsimp [φ] at hab; omega
    exact injective_add_two_pow_sub_one (by omega : 1 ≤ q) h1
  have hbd' : ∀ k : ℕ, ‖(((k + 2) ^ q : ℕ) : ℂ) * z ^ ((k + 2) ^ q - 1)‖ ≤
      ((φ k + 2 : ℕ) : ℝ) * (1 / 16 : ℝ) ^ (φ k + 1) := fun k ↦ by
    have hk := hpos_ge k
    have hφ1 : φ k + 1 = (k + 2) ^ q - 1 := Nat.sub_add_cancel hk
    have hφ2 : φ k + 2 = (k + 2) ^ q := by omega
    rw [hφ1, hφ2, norm_mul, Complex.norm_natCast, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz _) (by positivity)
  have hs1 : Summable (fun k : ℕ ↦ ‖(((k + 2) ^ q : ℕ) : ℂ) * z ^ ((k + 2) ^ q - 1)‖) :=
    (hgeom.summable.comp_injective hφ_inj).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd'
  have htsum_le : ∑' k : ℕ, ‖(((k + 2) ^ q : ℕ) : ℂ) * z ^ ((k + 2) ^ q - 1)‖ ≤ 31 / 225 :=
    (hs1.tsum_le_tsum hbd' (hgeom.summable.comp_injective hφ_inj)).trans
      ((tsum_inj_le_tsum hφ_inj (fun _ ↦ by positivity) hgeom.summable).trans_eq hgeom.tsum_eq)
  have hhalf : ‖(deriv (hq q) z - 2) / 2‖ ≤ 31 / 225 := by
    rw [← hsum.tsum_eq]
    exact (norm_tsum_le_tsum_norm hs1).trans htsum_le
  rw [norm_div, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, div_le_iff₀ two_pos] at hhalf
  linarith

/-- Uniform lower bound `388 / 225 ≤ ‖deriv (hq q) z‖` for `2 ≤ q` and `‖z‖ ≤ 1 / 16`. -/
theorem one_lt_norm_deriv_hq {q : ℕ} (hq2 : 2 ≤ q) {z : ℂ} (hz : ‖z‖ ≤ 1 / 16) :
    (388 / 225 : ℝ) ≤ ‖deriv (hq q) z‖ := by
  have h := norm_deriv_hq_sub_two_le hq2 hz
  have h1 := norm_sub_norm_le (2 : ℂ) (deriv (hq q) z)
  rw [show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, norm_sub_rev] at h1
  linarith

/-- Uniform upper bound `‖deriv (hq q) z‖ ≤ 512 / 225` for `2 ≤ q` and `‖z‖ ≤ 1 / 16`. -/
theorem norm_deriv_hq_le {q : ℕ} (hq2 : 2 ≤ q) {z : ℂ} (hz : ‖z‖ ≤ 1 / 16) :
    ‖deriv (hq q) z‖ ≤ 512 / 225 := by
  have h := norm_deriv_hq_sub_two_le hq2 hz
  have h1 : ‖deriv (hq q) z‖ ≤ 2 + ‖deriv (hq q) z - 2‖ := by
    have ha := norm_add_le (2 : ℂ) (deriv (hq q) z - 2)
    rw [show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num] at ha
    simpa using ha
  linarith

/-- Strict lower bound `1 < ‖deriv (hq q) z‖` for `2 ≤ q` and `‖z‖ ≤ 1 / 16`. -/
theorem norm_deriv_hq_gt_one {q : ℕ} (hq2 : 2 ≤ q) {z : ℂ} (hz : ‖z‖ ≤ 1 / 16) :
    1 < ‖deriv (hq q) z‖ :=
  lt_of_lt_of_le (by norm_num) (one_lt_norm_deriv_hq hq2 hz)

/-- Nonvanishing of `deriv (hq q) z` on `‖z‖ ≤ 1 / 16` for `2 ≤ q`. -/
theorem deriv_hq_ne_zero {q : ℕ} (hq2 : 2 ≤ q) {z : ℂ} (hz : ‖z‖ ≤ 1 / 16) :
    deriv (hq q) z ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans (norm_deriv_hq_gt_one hq2 hz))

/-- Complex analyticity of `Hq q` on `Metric.ball 0 (1 / 8)` for `2 ≤ q`. -/
theorem Hq_analyticOnNhd {q : ℕ} (hq2 : 2 ≤ q) :
    AnalyticOnNhd ℂ (Hq q) (Metric.ball (0 : ℂ) (1 / 8)) := by
  have hsub : Metric.ball (0 : ℂ) (1 / 8) ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.ball_subset_ball (by norm_num)
  intro z hz
  have hz8 : ‖z‖ ≤ 1 / 8 := by
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact hz.le
  exact (analyticAt_id.mul ((hq_analyticOnNhd q).deriv.mono hsub z hz)).div
    ((hq_analyticOnNhd q).mono hsub z hz) (hq_ne_zero_of_norm_le_eighth hq2 hz8)

/-- At `0`, `deriv (Hq q) 0 = 2` for `2 ≤ q`. -/
@[simp, grind =]
theorem deriv_Hq_zero {q : ℕ} (hq2 : 2 ≤ q) : deriv (Hq q) 0 = 2 := by
  have h_hq : AnalyticAt ℂ (hq q) 0 := hq_analyticOnNhd q 0 (Metric.mem_ball_self one_pos)
  have h_dhq : AnalyticAt ℂ (deriv (hq q)) 0 :=
    (hq_analyticOnNhd q).deriv 0 (Metric.mem_ball_self one_pos)
  have hquo := (h_dhq.div h_hq (by simp)).differentiableAt.hasDerivAt
  have hprod := (hasDerivAt_id 0).mul hquo
  have heq : id * (deriv (hq q) / hq q) = Hq q := by
    ext z; dsimp; rw [Hq_def, mul_div_assoc]
  rw [heq] at hprod
  simp only [Pi.div_apply, id_eq, zero_mul, add_zero, one_mul] at hprod
  rw [hprod.deriv, deriv_hq_zero (by omega), hq_zero]
  norm_num

/-- Order of vanishing of `Hq q` at `0` is `1` for `2 ≤ q`. -/
theorem analyticOrderNatAt_Hq_zero {q : ℕ} (hq2 : 2 ≤ q) :
    analyticOrderNatAt (Hq q) 0 = 1 := by
  have han : AnalyticAt ℂ (Hq q) 0 :=
    Hq_analyticOnNhd hq2 0 (Metric.mem_ball_self (by norm_num))
  have hord := han.analyticOrderAt_sub_eq_one_of_deriv_ne_zero (by rw [deriv_Hq_zero hq2]; norm_num)
  simp only [Hq_zero, sub_zero] at hord
  simp [analyticOrderNatAt, hord]

/-- For `2 ≤ q`, `Hq q` has no nonzero zeros in `Metric.closedBall 0 (1 / 16)`. -/
theorem Hq_ne_zero_of_mem_closedBall {q : ℕ} (hq2 : 2 ≤ q) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) (1 / 16)) (hz0 : z ≠ 0) : Hq q z ≠ 0 := by
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  rw [Hq_def]
  exact div_ne_zero (mul_ne_zero hz0 (deriv_hq_ne_zero hq2 hz))
    (hq_ne_zero_of_norm_le_eighth hq2 (hz.trans (by norm_num)))

/-- Uniform lower bound `1 / 32 < ‖Hq q z‖` on the sphere `‖z‖ = 1 / 16` for `2 ≤ q`. -/
theorem norm_Hq_sphere_gt {q : ℕ} (hq2 : 2 ≤ q) {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) (1 / 16)) : (1 / 32 : ℝ) < ‖Hq q z‖ := by
  have hzn : ‖z‖ = 1 / 16 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
  have hd : (388 / 225 : ℝ) ≤ ‖deriv (hq q) z‖ := one_lt_norm_deriv_hq hq2 hzn.le
  have hh : ‖hq q z‖ ≤ 17 / 15 := norm_hq_le_of_norm_le hq2 hzn.le
  have hpos : 0 < ‖hq q z‖ :=
    norm_pos_iff.mpr (hq_ne_zero_of_norm_le_eighth hq2 (hzn.le.trans (by norm_num)))
  rw [Hq_def, norm_div, norm_mul, hzn]
  have hlow : (97 / 1020 : ℝ) ≤ (1 / 16 : ℝ) * ‖deriv (hq q) z‖ / ‖hq q z‖ := by
    rw [le_div_iff₀ hpos]
    calc
      (97 / 1020 : ℝ) * ‖hq q z‖ ≤ (97 / 1020 : ℝ) * (17 / 15) := by gcongr
      _ = (1 / 16 : ℝ) * (388 / 225) := by norm_num
      _ ≤ (1 / 16 : ℝ) * ‖deriv (hq q) z‖ := by gcongr
  linarith

end HqBounds

/-! ### 2. Unique Root via Rouché, Cauchy Integral Inverse, and Power Series $r_q$ -/

section InverseAndSeries

private lemma sum_analyticOrderNatAt_Hq_ball {q : ℕ} (hq2 : 2 ≤ q) :
    (∑ᶠ z ∈ Metric.ball (0 : ℂ) (1 / 16), analyticOrderNatAt (Hq q) z) = 1 := by
  classical
  have hcb : Metric.closedBall (0 : ℂ) (1 / 16) ⊆ Metric.ball (0 : ℂ) (1 / 8) :=
    Metric.closedBall_subset_ball (by norm_num)
  have hsupp : (Function.support fun z ↦
      if z ∈ Metric.ball (0 : ℂ) (1 / 16) then analyticOrderNatAt (Hq q) z else 0) ⊆
      ({0} : Finset ℂ) := by
    intro z hz
    rw [Function.mem_support] at hz
    split_ifs at hz with hzb
    · by_contra h0
      have hne := Hq_ne_zero_of_mem_closedBall hq2 (Metric.ball_subset_closedBall hzb)
        (by simpa using h0)
      have han := Hq_analyticOnNhd hq2 z (hcb (Metric.ball_subset_closedBall hzb))
      exact hz (by simp [analyticOrderNatAt, han.analyticOrderAt_eq_zero.mpr hne])
    · exact absurd rfl hz
  rw [finsum_mem_eq_sum_of_subset _ (fun z hz ↦ hsupp (by simpa [Function.mem_support] using hz))
    (by simp), Finset.sum_singleton, analyticOrderNatAt_Hq_zero hq2]

/-- **Local invertibility via Rouché's theorem**: for `2 ≤ q` and `‖α‖ < 1 / 32`, there is a
unique `r ∈ Metric.ball 0 (1 / 16)` solving `Hq q r = α`. -/
theorem existsUnique_ball_Hq_eq {q : ℕ} (hq2 : 2 ≤ q) {α : ℂ} (hα : ‖α‖ < 1 / 32) :
    ∃! r ∈ Metric.ball (0 : ℂ) (1 / 16), Hq q r = α := by
  have hcb : Metric.closedBall (0 : ℂ) (1 / 16) ⊆ Metric.ball (0 : ℂ) (1 / 8) :=
    Metric.closedBall_subset_ball (by norm_num)
  have hf_an : AnalyticOnNhd ℂ (Hq q) (Metric.closedBall (0 : ℂ) (1 / 16)) :=
    (Hq_analyticOnNhd hq2).mono hcb
  have hg_an : AnalyticOnNhd ℂ (fun z ↦ Hq q z - α) (Metric.closedBall (0 : ℂ) (1 / 16)) :=
    hf_an.sub analyticOnNhd_const
  have hrouche := TauCeti.rouche hf_an hg_an fun z hz ↦ by
    simpa [sub_sub_cancel] using hα.trans (norm_Hq_sphere_gt hq2 hz)
  have hcount_g :
      (∑ᶠ z ∈ Metric.ball (0 : ℂ) (1 / 16), analyticOrderNatAt (fun w ↦ Hq q w - α) z) = 1 :=
    hrouche.symm.trans (sum_analyticOrderNatAt_Hq_ball hq2)
  have hg_ne_sph : ∀ z ∈ Metric.sphere (0 : ℂ) (1 / 16), Hq q z - α ≠ 0 := fun z hz h0 ↦ by
    have hgt := norm_Hq_sphere_gt hq2 hz
    rw [sub_eq_zero.mp h0] at hgt
    linarith
  obtain ⟨w, hw_cb, hgw⟩ :=
    TauCeti.exists_mem_closedBall_ne_zero_of_forall_mem_sphere_ne_zero (by norm_num) hg_ne_sph
  have hex : ∃ r ∈ Metric.ball (0 : ℂ) (1 / 16), Hq q r - α = 0 := by
    by_contra hnone
    push Not at hnone
    have h0 := (hg_an.finsum_analyticOrderNatAt_ball_eq_zero_iff ⟨w, hw_cb, hgw⟩).mpr hnone
    rw [hcount_g] at h0
    exact one_ne_zero h0
  obtain ⟨r, hr_ball, hgr⟩ := hex
  refine ⟨r, ⟨hr_ball, sub_eq_zero.mp hgr⟩, fun y ⟨hy_ball, hy_eq⟩ ↦ ?_⟩
  by_contra hyr
  obtain ⟨S, hS_iff, hS_sum⟩ := hg_an.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum hw_cb hgw
  have hrS : r ∈ S := (hS_iff r).mpr ⟨hr_ball, hgr⟩
  have hyS : y ∈ S := (hS_iff y).mpr ⟨hy_ball, sub_eq_zero.mpr hy_eq⟩
  have hord_pos : ∀ s ∈ S, 1 ≤ analyticOrderNatAt (fun w ↦ Hq q w - α) s := fun s hs ↦ by
    have hs_mem := (hS_iff s).mp hs
    have hne_top : analyticOrderAt (fun w ↦ Hq q w - α) s ≠ ⊤ :=
      hg_an.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall _ _).isPreconnected
        hw_cb (Metric.ball_subset_closedBall hs_mem.1)
        (by simp [(hg_an w hw_cb).analyticOrderAt_eq_zero.mpr hgw])
    have hne_zero : analyticOrderAt (fun w ↦ Hq q w - α) s ≠ 0 := fun h0 ↦
      ((hg_an s (Metric.ball_subset_closedBall hs_mem.1)).analyticOrderAt_eq_zero.mp h0) hs_mem.2
    exact Nat.pos_of_ne_zero (by simp [analyticOrderNatAt, ENat.toNat_eq_zero, hne_zero, hne_top])
  have hpair : ({y, r} : Finset ℂ) ⊆ S := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · exact hyS
    · rwa [Finset.mem_singleton.mp hs']
  have hle2 := Finset.sum_le_sum_of_subset (f := analyticOrderNatAt (fun w ↦ Hq q w - α)) hpair
  rw [Finset.sum_pair hyr, ← hS_sum, hcount_g] at hle2
  have h1 := hord_pos y hyS; have h2 := hord_pos r hrS
  omega

/-- Local inverse $r_q(\alpha)$ of $H_q(z) = z h'_q(z) / h_q(z)$ on `Metric.ball 0 (1 / 32)`,
defined via Cauchy's weighted argument residue integral. -/
noncomputable def invHq (q : ℕ) (α : ℂ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ *
    ∮ z in C(0, (1 / 16 : ℝ)), z * deriv (Hq q) z / (Hq q z - α)

/-- Definitional unfolding of `invHq`. -/
theorem invHq_def (q : ℕ) (α : ℂ) :
    invHq q α =
      (2 * Real.pi * Complex.I)⁻¹ *
        ∮ z in C(0, (1 / 16 : ℝ)), z * deriv (Hq q) z / (Hq q z - α) := by rfl

private lemma analyticOrderNatAt_Hq_sub_eq_one {q : ℕ} (hq2 : 2 ≤ q) {α r : ℂ}
    (hα : ‖α‖ < 1 / 32) (hr : r ∈ Metric.ball (0 : ℂ) (1 / 16)) (hHr : Hq q r = α) :
    analyticOrderNatAt (fun z ↦ Hq q z - α) r = 1 := by
  classical
  have hcb : Metric.closedBall (0 : ℂ) (1 / 16) ⊆ Metric.ball (0 : ℂ) (1 / 8) :=
    Metric.closedBall_subset_ball (by norm_num)
  have hf_an : AnalyticOnNhd ℂ (Hq q) (Metric.closedBall (0 : ℂ) (1 / 16)) :=
    (Hq_analyticOnNhd hq2).mono hcb
  have hg_an : AnalyticOnNhd ℂ (fun z ↦ Hq q z - α) (Metric.closedBall (0 : ℂ) (1 / 16)) :=
    hf_an.sub analyticOnNhd_const
  have hrouche := TauCeti.rouche hf_an hg_an fun z hz ↦ by
    simpa [sub_sub_cancel] using hα.trans (norm_Hq_sphere_gt hq2 hz)
  have hcount_g :
      (∑ᶠ z ∈ Metric.ball (0 : ℂ) (1 / 16), analyticOrderNatAt (fun w ↦ Hq q w - α) z) = 1 :=
    hrouche.symm.trans (sum_analyticOrderNatAt_Hq_ball hq2)
  have huniq := existsUnique_ball_Hq_eq hq2 hα
  have hsupp_g : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 16) ∩
      Function.support (analyticOrderNatAt (fun w ↦ Hq q w - α)), z ∈ ({r} : Finset ℂ) := by
    intro z hz
    have hzb : z ∈ Metric.ball (0 : ℂ) (1 / 16) := hz.1
    have hzs : analyticOrderNatAt (fun w ↦ Hq q w - α) z ≠ 0 := by simpa using hz.2
    by_contra hzr
    have hzr' : z ≠ r := by simpa using hzr
    have hne_val : Hq q z - α ≠ 0 := fun h0 ↦
      hzr' (huniq.unique ⟨hzb, sub_eq_zero.mp h0⟩ ⟨hr, hHr⟩)
    have han := hg_an z (Metric.ball_subset_closedBall hzb)
    exact hzs (by simp [analyticOrderNatAt, han.analyticOrderAt_eq_zero.mpr hne_val])
  have hsub_r : (({r} : Finset ℂ) : Set ℂ) ⊆ Metric.ball (0 : ℂ) (1 / 16) := by simpa using hr
  rw [finsum_mem_eq_sum_of_subset _ hsupp_g hsub_r, Finset.sum_singleton] at hcount_g
  exact hcount_g

/-- Agreement of `invHq q α` with the unique root `r ∈ Metric.ball 0 (1 / 16)` of `Hq q r = α`. -/
theorem invHq_eq_of_Hq_eq {q : ℕ} (hq2 : 2 ≤ q) {α r : ℂ} (hα : ‖α‖ < 1 / 32)
    (hr : r ∈ Metric.ball (0 : ℂ) (1 / 16)) (hHr : Hq q r = α) :
    invHq q α = r := by
  let f : ℂ → ℂ := fun z ↦ z * deriv (Hq q) z / (Hq q z - α)
  have hcb : Metric.closedBall (0 : ℂ) (1 / 16) ⊆ Metric.ball (0 : ℂ) (1 / 8) :=
    Metric.closedBall_subset_ball (by norm_num)
  have hHq_cb : AnalyticOnNhd ℂ (Hq q) (Metric.closedBall (0 : ℂ) (1 / 16)) :=
    (Hq_analyticOnNhd hq2).mono hcb
  have hf_mero : MeromorphicOn f (Metric.closedBall (0 : ℂ) (1 / 16)) := fun z hz ↦
    (analyticAt_id.mul (hHq_cb z hz).deriv).meromorphicAt.fun_div
      ((hHq_cb z hz).sub analyticAt_const).meromorphicAt
  have huniq := existsUnique_ball_Hq_eq hq2 hα
  have hsupp : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 16),
      meromorphicOrderAt f z < 0 → z ∈ ({r} : Finset ℂ) := by
    intro z hz hneg
    by_contra hzS
    have hzr : z ≠ r := by simpa using hzS
    have hne : Hq q z - α ≠ 0 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rcases lt_or_eq_of_le hz with hlt | heq
      · intro h0
        exact hzr (huniq.unique ⟨by rwa [Metric.mem_ball, dist_zero_right], sub_eq_zero.mp h0⟩
          ⟨hr, hHr⟩)
      · intro h0
        have hgt := norm_Hq_sphere_gt hq2 (by simpa [Metric.mem_sphere, dist_zero_right] using heq)
        rw [sub_eq_zero.mp h0] at hgt
        linarith
    have han_f : AnalyticAt ℂ f z :=
      (analyticAt_id.mul (hHq_cb z hz).deriv).div ((hHq_cb z hz).sub analyticAt_const) hne
    exact absurd hneg (not_lt.mpr han_f.meromorphicOrderAt_nonneg)
  have hres_thm := TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg
    (by norm_num : (0 : ℝ) < 1 / 16) {r} hf_mero (by simpa using hr) hsupp
  have hHq_r : AnalyticAt ℂ (Hq q) r := hHq_cb r (Metric.ball_subset_closedBall hr)
  have hord_nat := analyticOrderNatAt_Hq_sub_eq_one hq2 hα hr hHr
  have hne_top : analyticOrderAt (fun w ↦ Hq q w - α) r ≠ ⊤ := fun htop ↦ by
    rw [analyticOrderNatAt, htop, ENat.toNat_top] at hord_nat
    omega
  have hord_one : analyticOrderAt (fun w ↦ Hq q w - Hq q r) r = 1 := by
    rw [hHr, ← Nat.cast_analyticOrderNatAt hne_top, hord_nat, Nat.cast_one]
  have hderiv_ne : deriv (Hq q) r ≠ 0 :=
    (hHq_r.analyticOrderAt_sub_eq_one_iff_deriv_ne_zero).mp hord_one
  have hderiv_sub : deriv (fun w ↦ Hq q w - α) r ≠ 0 := by
    simpa only [deriv_sub_const] using hderiv_ne
  have hres_r : TauCeti.Contour.residue f r = r := by
    have hq := TauCeti.Contour.residue_div_of_zero_deriv_ne_zero
      (g := fun z ↦ z * deriv (Hq q) z) (h := fun z ↦ Hq q z - α)
      (analyticAt_id.mul hHq_r.deriv) (hHq_r.sub analyticAt_const) (sub_eq_zero.mpr hHr) hderiv_sub
    simpa only [f, deriv_sub_const, mul_div_cancel_right₀ r hderiv_ne] using hq
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [invHq_def]
  change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * circleIntegral f 0 (1 / 16) = r
  rw [hres_thm, Finset.sum_singleton, hres_r, ← mul_assoc, inv_mul_cancel₀ h2pi, one_mul]

/-- `invHq q α` lies in `Metric.ball 0 (1 / 16)` whenever `‖α‖ < 1 / 32`. -/
theorem invHq_mem_ball {q : ℕ} (hq2 : 2 ≤ q) {α : ℂ} (hα : ‖α‖ < 1 / 32) :
    invHq q α ∈ Metric.ball (0 : ℂ) (1 / 16) := by
  obtain ⟨r, ⟨hr_ball, hHr⟩, _⟩ := existsUnique_ball_Hq_eq hq2 hα
  rwa [invHq_eq_of_Hq_eq hq2 hα hr_ball hHr]

/-- `invHq q α` solves `Hq q (invHq q α) = α` whenever `‖α‖ < 1 / 32`. -/
theorem Hq_invHq {q : ℕ} (hq2 : 2 ≤ q) {α : ℂ} (hα : ‖α‖ < 1 / 32) :
    Hq q (invHq q α) = α := by
  obtain ⟨r, ⟨hr_ball, hHr⟩, _⟩ := existsUnique_ball_Hq_eq hq2 hα
  rwa [invHq_eq_of_Hq_eq hq2 hα hr_ball hHr]

/-- `invHq q α` equals `Classical.choose` on the Rouché existence witness. -/
theorem invHq_eq_choose {q : ℕ} (hq2 : 2 ≤ q) {α : ℂ} (hα : ‖α‖ < 1 / 32) :
    invHq q α = (existsUnique_ball_Hq_eq hq2 hα).exists.choose :=
  invHq_eq_of_Hq_eq hq2 hα (existsUnique_ball_Hq_eq hq2 hα).exists.choose_spec.1
    (existsUnique_ball_Hq_eq hq2 hα).exists.choose_spec.2

/-- At zero, `invHq q 0 = 0` for `2 ≤ q`. -/
@[simp, grind =]
theorem invHq_zero {q : ℕ} (hq2 : 2 ≤ q) : invHq q 0 = 0 :=
  invHq_eq_of_Hq_eq hq2 (by norm_num) (Metric.mem_ball_self (by norm_num)) (Hq_zero q)

/-- Real Lagrange–Bürmann Taylor coefficient $a_{k,q}$ of $r_q(\alpha)$ (`0` at `k = 0`). -/
noncomputable def rCoeff (q k : ℕ) : ℝ :=
  if k = 0 then 0
  else (k.factorial : ℝ)⁻¹ *
    iteratedDeriv (k - 1)
      (fun x : ℝ ↦ ((hqSeries q).evalAt x / (d⁄dX (hqSeries q)).evalAt x) ^ k) 0

/-- Definitional unfolding of `rCoeff`. -/
theorem rCoeff_def (q k : ℕ) :
    rCoeff q k =
      if k = 0 then 0
      else (k.factorial : ℝ)⁻¹ *
        iteratedDeriv (k - 1)
          (fun x : ℝ ↦ ((hqSeries q).evalAt x / (d⁄dX (hqSeries q)).evalAt x) ^ k) 0 := by rfl

/-- Constant coefficient `rCoeff q 0 = 0`. -/
@[simp, grind =]
theorem rCoeff_zero (q : ℕ) : rCoeff q 0 = 0 := by simp [rCoeff_def]

/-- Formal power series $r_q(\alpha) = \sum_{k=1}^\infty a_{k,q} \alpha^k \in \mathbb{R}\llbracket
X \rrbracket$. -/
noncomputable def rSeries (q : ℕ) : ℝ⟦X⟧ :=
  PowerSeries.mk (rCoeff q)

/-- Definitional unfolding of `rSeries`. -/
theorem rSeries_def (q : ℕ) : rSeries q = PowerSeries.mk (rCoeff q) := by rfl

/-- Coefficient extraction for `rSeries`. -/
@[simp, grind =]
theorem coeff_rSeries (q k : ℕ) : PowerSeries.coeff k (rSeries q) = rCoeff q k := by
  rw [rSeries_def, PowerSeries.coeff_mk]

private lemma analyticOnNhd_iteratedDeriv {f : ℂ → ℂ} {s : Set ℂ}
    (hf : AnalyticOnNhd ℂ f s) (m : ℕ) : AnalyticOnNhd ℂ (iteratedDeriv m f) s := by
  induction m with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ m ihm =>
    rw [iteratedDeriv_succ]
    exact ihm.deriv

private lemma ofReal_iteratedDeriv_eq_of_analyticOnNhd {fR : ℝ → ℝ} {fC : ℂ → ℂ} {R : ℝ}
    (hfC : AnalyticOnNhd ℂ fC (Metric.ball (0 : ℂ) R))
    (heq : ∀ x ∈ Metric.ball (0 : ℝ) R, (fR x : ℂ) = fC (x : ℂ)) (m : ℕ) :
    ∀ x ∈ Metric.ball (0 : ℝ) R,
      ((iteratedDeriv m fR x : ℝ) : ℂ) = iteratedDeriv m fC (x : ℂ) := by
  induction m with
  | zero => intro x hx; simpa [iteratedDeriv_zero] using heq x hx
  | succ m ih =>
    intro x hx
    have hxC : (x : ℂ) ∈ Metric.ball (0 : ℂ) R := by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real] using hx
    have h_diffC : DifferentiableAt ℂ (iteratedDeriv m fC) (x : ℂ) :=
      (analyticOnNhd_iteratedDeriv hfC m (x : ℂ) hxC).differentiableAt
    have hd_comp : HasDerivAt (fun t : ℝ ↦ iteratedDeriv m fC (t : ℂ))
        (deriv (iteratedDeriv m fC) (x : ℂ)) x := by
      simpa [Function.comp_def, smul_eq_mul, one_mul] using
        h_diffC.hasDerivAt.scomp x (Complex.ofRealCLM.hasDerivAt (x := x))
    have hev : (fun t : ℝ ↦ ((iteratedDeriv m fR t : ℝ) : ℂ)) =ᶠ[𝓝 x]
        fun t : ℝ ↦ iteratedDeriv m fC (t : ℂ) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun t ht ↦ ih t ht
    have h_diffR : DifferentiableAt ℝ (iteratedDeriv m fR) x :=
      (Complex.reCLM.differentiableAt.comp x hd_comp.differentiableAt).congr_of_eventuallyEq
        (hev.mono fun t ht ↦ by simpa using congrArg Complex.re ht)
    have hd_real : HasDerivAt (fun t : ℝ ↦ ((iteratedDeriv m fR t : ℝ) : ℂ))
        (((deriv (iteratedDeriv m fR) x : ℝ) : ℂ)) x := by
      simpa [Function.comp_def] using
        (Complex.ofRealCLM.hasDerivAt (x := iteratedDeriv m fR x)).scomp x h_diffR.hasDerivAt
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    exact ((hd_comp.congr_of_eventuallyEq hev).unique hd_real).symm

/-- Complexification of `rCoeff q k` agrees with the complex iterated derivative at `0`. -/
theorem coe_rCoeff_eq_iteratedDeriv {q k : ℕ} (hq2 : 2 ≤ q) (hk : 1 ≤ k) :
    ((rCoeff q k : ℝ) : ℂ) =
      (k.factorial : ℂ)⁻¹ *
        iteratedDeriv (k - 1) (fun z : ℂ ↦ (hq q z / deriv (hq q) z) ^ k) 0 := by
  rw [rCoeff_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  have han : AnalyticOnNhd ℂ (fun z : ℂ ↦ (hq q z / deriv (hq q) z) ^ k)
      (Metric.ball (0 : ℂ) (1 / 16)) := by
    have hsub : Metric.ball (0 : ℂ) (1 / 16) ⊆ Metric.ball (0 : ℂ) 1 :=
      Metric.ball_subset_ball (by norm_num)
    intro z hz
    have hzn : ‖z‖ ≤ 1 / 16 := by
      rw [Metric.mem_ball, dist_zero_right] at hz
      exact hz.le
    exact (((hq_analyticOnNhd q).mono hsub z hz).div ((hq_analyticOnNhd q).deriv.mono hsub z hz)
      (deriv_hq_ne_zero hq2 hzn)).pow k
  have heq : ∀ x ∈ Metric.ball (0 : ℝ) (1 / 16),
      ((((hqSeries q).evalAt x / (d⁄dX (hqSeries q)).evalAt x) ^ k : ℝ) : ℂ) =
        (hq q (x : ℂ) / deriv (hq q) (x : ℂ)) ^ k := fun x hx ↦ by
    have hx1 : ‖(x : ℂ)‖ < 1 := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hx.trans (by norm_num)
    have hd : deriv (hq q) (x : ℂ) = (((d⁄dX (hqSeries q)).evalAt x : ℝ) : ℂ) := by
      rw [(hasDerivAt_hq q hx1).deriv, PowerSeries.evalAt_complex_ofReal]
    have hval : hq q (x : ℂ) = (((hqSeries q).evalAt x : ℝ) : ℂ) := by
      rw [hq_def, PowerSeries.evalAt_complex_ofReal]
    rw [hval, hd, ← Complex.ofReal_div, ← Complex.ofReal_pow]
  have hiter := ofReal_iteratedDeriv_eq_of_analyticOnNhd han heq (k - 1) 0
    (Metric.mem_ball_self (by norm_num))
  simp only [Complex.ofReal_zero] at hiter
  push_cast
  rw [hiter]

/-- Repaired Cauchy integral representation of `rCoeff q k` on `C(0, 1 / 16)` for `2 ≤ q`
and `1 ≤ k` (using `z ^ k`, correcting the source's `z ^ (k + 1)`). -/
theorem rCoeff_eq_circleIntegral {q k : ℕ} (hq2 : 2 ≤ q) (hk : 1 ≤ k) :
    ((rCoeff q k : ℝ) : ℂ) =
      (2 * Real.pi * Complex.I * (k : ℂ))⁻¹ *
        ∮ z in C(0, (1 / 16 : ℝ)), (hq q z / deriv (hq q) z) ^ k / z ^ k := by
  have hsub : Metric.closedBall (0 : ℂ) (1 / 16) ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball (by norm_num)
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ (hq q z / deriv (hq q) z) ^ k)
      (Metric.closedBall (0 : ℂ) (1 / 16)) := fun z hz ↦ by
    have hzn : ‖z‖ ≤ 1 / 16 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    exact (((hq_analyticOnNhd q z (hsub hz)).div ((hq_analyticOnNhd q).deriv z (hsub hz))
      (deriv_hq_ne_zero hq2 hzn)).pow k).differentiableAt.differentiableWithinAt
  have hcauchy := hdiff.circleIntegral_one_div_sub_center_pow_smul (by norm_num : (0 : ℝ) < 1 / 16)
    (k - 1)
  rw [show k - 1 + 1 = k by omega] at hcauchy
  have hcongr :
      (∮ z in C(0, (1 / 16 : ℝ)), (1 / (z - 0) ^ k) • (hq q z / deriv (hq q) z) ^ k) =
        ∮ z in C(0, (1 / 16 : ℝ)), (hq q z / deriv (hq q) z) ^ k / z ^ k :=
    circleIntegral.integral_congr (by norm_num) fun z _ ↦ by
      simp only [sub_zero, smul_eq_mul, one_div]; ring
  rw [hcongr] at hcauchy
  rw [coe_rCoeff_eq_iteratedDeriv hq2 hk, hcauchy]
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac : k.factorial = k * (k - 1).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel hk]
    rw [Nat.factorial_succ, Nat.sub_add_cancel hk]
  rw [hfac, Nat.cast_mul]
  simp only [smul_eq_mul]
  field_simp [h2pi, hk0]

/-- Integration-by-parts identity relating the Cauchy residue integral of `z * Hq' / Hq^(k+1)` to
the repaired Cauchy integral `(hq / deriv hq)^k / z^k`. -/
theorem circleIntegral_Hq_eq_div_pow {q k : ℕ} (hq2 : 2 ≤ q) (hk : 1 ≤ k) :
    ∮ z in C(0, (1 / 16 : ℝ)), z * deriv (Hq q) z / (Hq q z) ^ (k + 1) =
      (k : ℂ)⁻¹ * ∮ z in C(0, (1 / 16 : ℝ)), (hq q z / deriv (hq q) z) ^ k / z ^ k := by
  have hsph_ne : ∀ z ∈ Metric.sphere (0 : ℂ) (1 / 16), Hq q z ≠ 0 := fun z hz h0 ↦ by
    have hgt := norm_Hq_sphere_gt hq2 hz
    rw [h0, norm_zero] at hgt
    norm_num at hgt
  have hsph_an : ∀ z ∈ Metric.sphere (0 : ℂ) (1 / 16), AnalyticAt ℂ (Hq q) z := fun z hz ↦
    Hq_analyticOnNhd hq2 z (Metric.closedBall_subset_ball (by norm_num)
      (Metric.sphere_subset_closedBall hz))
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hzero :
      (∮ z in C(0, (1 / 16 : ℝ)),
        ((1 : ℂ) / ((k : ℂ) * (Hq q z) ^ k) - z * deriv (Hq q) z / (Hq q z) ^ (k + 1))) = 0 := by
    refine circleIntegral.integral_eq_zero_of_hasDerivWithinAt
      (f := fun z ↦ z / ((k : ℂ) * (Hq q z) ^ k)) (by norm_num) fun z hz ↦ ?_
    have hpow := (((hsph_an z hz).differentiableAt.hasDerivAt.pow k).const_mul (k : ℂ))
    have hquo := (hasDerivAt_id z).div hpow (mul_ne_zero hk0 (pow_ne_zero k (hsph_ne z hz)))
    refine hquo.hasDerivWithinAt.congr_deriv ?_
    have hne := hsph_ne z hz
    have hpow_eq : (Hq q z) ^ (k - 1) * Hq q z = (Hq q z) ^ k := by
      conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ]
    have hpow_succ : (Hq q z) ^ (k + 1) = (Hq q z) ^ k * Hq q z := pow_succ (Hq q z) k
    field_simp [hne, hk0]
    simp only [Pi.pow_apply, id_eq, hpow_succ]
    calc
      (Hq q z ^ k - (k : ℂ) * z * Hq q z ^ (k - 1) * deriv (Hq q) z) * Hq q z ^ k *
          (Hq q z ^ k * Hq q z)
        = (Hq q z ^ k) ^ 2 * (Hq q z ^ k * Hq q z) -
            (Hq q z ^ k) ^ 2 * ((k : ℂ) * deriv (Hq q) z * (Hq q z ^ (k - 1) * Hq q z) * z) := by
          ring
      _ = (Hq q z ^ k) ^ 2 * (Hq q z ^ k * Hq q z) -
            (Hq q z ^ k) ^ 2 * ((k : ℂ) * deriv (Hq q) z * Hq q z ^ k * z) := by
          rw [hpow_eq]
      _ = (Hq q z ^ k) ^ 2 * (Hq q z ^ k * Hq q z - (k : ℂ) * deriv (Hq q) z * Hq q z ^ k * z) := by
          rw [← mul_sub]
  have hci1 : CircleIntegrable (fun z ↦ (1 : ℂ) / ((k : ℂ) * (Hq q z) ^ k)) 0 (1 / 16) :=
    ContinuousOn.circleIntegrable (by norm_num) fun z hz ↦
      (analyticAt_const.div (analyticAt_const.mul ((hsph_an z hz).pow k))
        (mul_ne_zero hk0 (pow_ne_zero k (hsph_ne z hz)))).continuousAt.continuousWithinAt
  have hci2 : CircleIntegrable (fun z ↦ z * deriv (Hq q) z / (Hq q z) ^ (k + 1)) 0 (1 / 16) :=
    ContinuousOn.circleIntegrable (by norm_num) fun z hz ↦
      ((analyticAt_id.mul (hsph_an z hz).deriv).div ((hsph_an z hz).pow (k + 1))
        (pow_ne_zero (k + 1) (hsph_ne z hz))).continuousAt.continuousWithinAt
  rw [circleIntegral.integral_sub hci1 hci2, sub_eq_zero] at hzero
  rw [← hzero]
  have hcongr :
      (∮ z in C(0, (1 / 16 : ℝ)), (1 : ℂ) / ((k : ℂ) * (Hq q z) ^ k)) =
        ∮ z in C(0, (1 / 16 : ℝ)), (k : ℂ)⁻¹ * ((hq q z / deriv (hq q) z) ^ k / z ^ k) := by
    refine circleIntegral.integral_congr (by norm_num) fun z hz ↦ ?_
    have hzn : ‖z‖ = 1 / 16 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp (by rw [hzn]; norm_num)
    have hd0 := deriv_hq_ne_zero hq2 hzn.le
    have hh0 := hq_ne_zero_of_norm_le_eighth hq2 (hzn.le.trans (by norm_num))
    rw [Hq_def]
    have hcancel : z ^ k = (z * deriv (hq q) z / hq q z) ^ k * (hq q z / deriv (hq q) z) ^ k := by
      rw [← mul_pow]
      congr 1
      field_simp [hd0, hh0]
    calc
      1 / ((k : ℂ) * (z * deriv (hq q) z / hq q z) ^ k)
        = (k : ℂ)⁻¹ * ((hq q z / deriv (hq q) z) ^ k /
            ((z * deriv (hq q) z / hq q z) ^ k * (hq q z / deriv (hq q) z) ^ k)) := by
            field_simp [hk0, pow_ne_zero k hd0, pow_ne_zero k hh0]
      _ = (k : ℂ)⁻¹ * ((hq q z / deriv (hq q) z) ^ k / z ^ k) := by rw [← hcancel]
  rw [hcongr, circleIntegral.integral_const_mul]

/-- Sharp uniform bound `|rCoeff q k| ≤ 16 ^ (k - 1) / k` for `2 ≤ q` and `1 ≤ k`. -/
theorem abs_rCoeff_le_inv_mul {q k : ℕ} (hq2 : 2 ≤ q) (hk : 1 ≤ k) :
    |rCoeff q k| ≤ (k : ℝ)⁻¹ * 16 ^ (k - 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_norm : ‖((rCoeff q k : ℝ) : ℂ)‖ = |rCoeff q k| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hsplit :
      (2 * Real.pi * Complex.I * (k : ℂ))⁻¹ *
          ∮ z in C(0, (1 / 16 : ℝ)), (hq q z / deriv (hq q) z) ^ k / z ^ k =
        (k : ℂ)⁻¹ * ((2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∮ z in C(0, (1 / 16 : ℝ)), (hq q z / deriv (hq q) z) ^ k / z ^ k) := by
    simp only [smul_eq_mul]; ring
  have hM : ∀ z ∈ Metric.sphere (0 : ℂ) (1 / 16),
      ‖(hq q z / deriv (hq q) z) ^ k / z ^ k‖ ≤ (16 : ℝ) ^ k := fun z hz ↦ by
    have hzn : ‖z‖ = 1 / 16 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hh := norm_hq_le_of_norm_le hq2 hzn.le
    have hd := one_lt_norm_deriv_hq hq2 hzn.le
    have hquo : ‖hq q z / deriv (hq q) z‖ ≤ 1 := by
      rw [norm_div, div_le_one (by linarith : (0 : ℝ) < ‖deriv (hq q) z‖)]
      linarith
    rw [norm_div, norm_pow, norm_pow, hzn, div_pow, one_pow, div_div_eq_mul_div, div_one]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hquo) (by positivity)).trans_eq
      (one_mul _)
  have hci_le := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (by norm_num : (0 : ℝ) ≤ 1 / 16) hM
  have hpow16 : (16 : ℝ) ^ k = 16 * 16 ^ (k - 1) := by
    nth_rw 1 [← Nat.sub_add_cancel hk]
    rw [pow_succ']
  have h16 : (1 / 16 : ℝ) * 16 ^ k = 16 ^ (k - 1) := by
    rw [hpow16]; ring
  rw [h16] at hci_le
  rw [← hr_norm, rCoeff_eq_circleIntegral hq2 hk, hsplit, norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left hci_le (inv_nonneg.mpr hk_pos.le)

/-- Sharp uniform bound on `|rCoeff q k|`: strictly `< 3 ^ k * 16 ^ (k - 1) / k`. -/
theorem norm_rCoeff_le {q k : ℕ} (hq2 : 2 ≤ q) (hk : 1 ≤ k) :
    |rCoeff q k| < 3 ^ k * 16 ^ (k - 1) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 := abs_rCoeff_le_inv_mul hq2 hk
  have h3pow : (1 : ℝ) < 3 ^ k := one_lt_pow₀ (by norm_num) (by omega)
  calc
    |rCoeff q k| ≤ (k : ℝ)⁻¹ * 16 ^ (k - 1) := h1
    _ = 1 * 16 ^ (k - 1) / (k : ℝ) := by ring
    _ < 3 ^ k * 16 ^ (k - 1) / (k : ℝ) := by gcongr

/-- Coarse bounds `|rCoeff q k| < 3 ^ k * 16 ^ k / k` and `|rCoeff q k| < 64 ^ k` matching
Remark `rem_r_function`. -/
theorem norm_rCoeff_lt_pow {q k : ℕ} (hq2 : 2 ≤ q) (hk : 1 ≤ k) :
    |rCoeff q k| < 3 ^ k * 16 ^ k / (k : ℝ) ∧ |rCoeff q k| < (64 : ℝ) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 := norm_rCoeff_le hq2 hk
  have hpow16 : (16 : ℝ) ^ (k - 1) ≤ 16 ^ k :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)
  have h2 : 3 ^ k * 16 ^ (k - 1) / (k : ℝ) ≤ 3 ^ k * 16 ^ k / (k : ℝ) := by gcongr
  have h3 : 3 ^ k * 16 ^ k / (k : ℝ) ≤ (64 : ℝ) ^ k := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    calc
      3 ^ k * 16 ^ k / (k : ℝ) ≤ 3 ^ k * 16 ^ k / 1 := by gcongr
      _ = (48 : ℝ) ^ k := by rw [div_one, ← mul_pow]; norm_num
      _ ≤ (64 : ℝ) ^ k := by gcongr; norm_num
  exact ⟨h1.trans_le h2, (h1.trans_le h2).trans_le h3⟩

private lemma abs_rCoeff_le_pow_sixteen {q : ℕ} (hq2 : 2 ≤ q) (k : ℕ) :
    |rCoeff q k| ≤ (16 : ℝ) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [rCoeff_zero]
  · have h1 := abs_rCoeff_le_inv_mul hq2 hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hpow : (16 : ℝ) ^ (k - 1) ≤ 16 ^ k :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)
    calc
      |rCoeff q k| ≤ (k : ℝ)⁻¹ * 16 ^ (k - 1) := h1
      _ ≤ 1 * 16 ^ k := mul_le_mul (inv_le_one_of_one_le₀ hk1) hpow (by positivity) zero_le_one
      _ = 16 ^ k := one_mul _

private lemma rSeries_onOpenDisc_sixteenth {q : ℕ} (hq2 : 2 ≤ q) :
    (rSeries q).OnOpenDisc (1 / 16) := by
  rw [PowerSeries.onOpenDisc_iff]
  intro r hr0 hr16
  rw [PowerSeries.isRestricted_iff']
  have h16r : |16 * r| < 1 := by rw [abs_of_pos (by positivity)]; linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one h16r) (fun _ ↦ by positivity) fun n ↦ ?_
  rw [coeff_rSeries, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (abs_rCoeff_le_pow_sixteen hq2 n) (pow_nonneg hr0.le n)

/-- `rSeries q` converges on the open disk of radius `1 / 64` for `2 ≤ q`. -/
theorem rSeries_onOpenDisc {q : ℕ} (hq2 : 2 ≤ q) : (rSeries q).OnOpenDisc (1 / 64) :=
  (rSeries_onOpenDisc_sixteenth hq2).mono (by norm_num)

private lemma rCoeff_eq_circleIntegral_Hq_pow {q k : ℕ} (hq2 : 2 ≤ q) :
    (2 * Real.pi * Complex.I)⁻¹ *
        ∮ z in C(0, (1 / 16 : ℝ)), z * deriv (Hq q) z / (Hq q z) ^ (k + 1) =
      (rCoeff q k : ℂ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [zero_add, pow_one, rCoeff_zero, Complex.ofReal_zero]
    simpa [invHq_def] using invHq_zero hq2
  · rw [circleIntegral_Hq_eq_div_pow hq2 hk, ← mul_assoc, rCoeff_eq_circleIntegral hq2 hk, mul_inv]
    congr 1; ring

private lemma inv_sub_sum_geom {w α : ℂ} (hw : w ≠ 0) (hwa : w - α ≠ 0) (N : ℕ) :
    1 / (w - α) - ∑ k ∈ Finset.range N, α ^ k / w ^ (k + 1) = (α / w) ^ N / (w - α) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, sub_add_eq_sub_sub, ih, pow_succ, div_pow, div_pow]
    field_simp [hw, hwa]
    ring

/-- Power-series expansion of `invHq q α` on `‖α‖ < 1 / 32`. -/
theorem hasSum_rCoeff_mul_pow_invHq_of_norm_lt {q : ℕ} (hq2 : 2 ≤ q) {α : ℂ}
    (hα : ‖α‖ < 1 / 32) :
    HasSum (fun k : ℕ ↦ (rCoeff q k : ℂ) * α ^ k) (invHq q α) := by
  have hα16 : ‖α‖ < 1 / 16 := hα.trans (by norm_num)
  have hsum_norm : Summable (fun k : ℕ ↦ ‖(rCoeff q k : ℂ) * α ^ k‖) := by
    have hs := (rSeries_onOpenDisc_sixteenth hq2).summable_norm_coeff_mul_pow
      (by rwa [abs_norm] : |‖α‖| < 1 / 16)
    refine hs.congr fun k ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_real, coeff_rSeries]
  have hcb : Metric.closedBall (0 : ℂ) (1 / 16) ⊆ Metric.ball (0 : ℂ) (1 / 8) :=
    Metric.closedBall_subset_ball (by norm_num)
  have hHq_an : AnalyticOnNhd ℂ (Hq q) (Metric.closedBall (0 : ℂ) (1 / 16)) :=
    (Hq_analyticOnNhd hq2).mono hcb
  have hsph_ne : ∀ z ∈ Metric.sphere (0 : ℂ) (1 / 16), Hq q z ≠ 0 := fun z hz h0 ↦ by
    have hgt := norm_Hq_sphere_gt hq2 hz; rw [h0, norm_zero] at hgt; norm_num at hgt
  have hsph_sub_ne : ∀ z ∈ Metric.sphere (0 : ℂ) (1 / 16), Hq q z - α ≠ 0 := fun z hz h0 ↦ by
    have hgt := norm_Hq_sphere_gt hq2 hz; rw [sub_eq_zero.mp h0] at hgt; linarith
  have hcont_rem : ContinuousOn (fun z ↦ z * deriv (Hq q) z / (Hq q z - α))
      (Metric.sphere (0 : ℂ) (1 / 16)) := fun z hz ↦
    ((analyticAt_id.mul (hHq_an z (Metric.sphere_subset_closedBall hz)).deriv).div
      ((hHq_an z (Metric.sphere_subset_closedBall hz)).sub analyticAt_const)
      (hsph_sub_ne z hz)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) (1 / 16)).exists_bound_of_continuousOn hcont_rem
  have hC0 : 0 ≤ C := (norm_nonneg _).trans
    (hC (((1 / 16 : ℝ) : ℂ)) (by simp))
  have hci_base : CircleIntegrable (fun z ↦ z * deriv (Hq q) z / (Hq q z - α)) 0 (1 / 16) :=
    hcont_rem.circleIntegrable (by norm_num)
  have hci_pow : ∀ k : ℕ,
      CircleIntegrable (fun z ↦ α ^ k * (z * deriv (Hq q) z / (Hq q z) ^ (k + 1))) 0 (1 / 16) :=
    fun k ↦ ContinuousOn.circleIntegrable (by norm_num) fun z hz ↦
      (analyticAt_const.mul ((analyticAt_id.mul
        (hHq_an z (Metric.sphere_subset_closedBall hz)).deriv).div
        ((hHq_an z (Metric.sphere_subset_closedBall hz)).pow (k + 1))
        (pow_ne_zero (k + 1) (hsph_ne z hz)))).continuousAt.continuousWithinAt
  have hrem_bd : ∀ N : ℕ,
      ‖(∑ k ∈ Finset.range N, (rCoeff q k : ℂ) * α ^ k) - invHq q α‖ ≤
        (1 / 16 : ℝ) * (C * (32 * ‖α‖) ^ N) := fun N ↦ by
    rw [norm_sub_rev]
    have hsum_ci : ∑ k ∈ Finset.range N, (rCoeff q k : ℂ) * α ^ k =
        (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(0, (1 / 16 : ℝ)),
          ∑ k ∈ Finset.range N, α ^ k * (z * deriv (Hq q) z / (Hq q z) ^ (k + 1)) := by
      rw [circleIntegral.integral_fun_sum fun k _ ↦ hci_pow k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [circleIntegral.integral_const_mul, mul_left_comm, rCoeff_eq_circleIntegral_Hq_pow hq2,
        mul_comm]
    have hdiff_ci : invHq q α - ∑ k ∈ Finset.range N, (rCoeff q k : ℂ) * α ^ k =
        (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(0, (1 / 16 : ℝ)),
          (z * deriv (Hq q) z / (Hq q z - α)) * (α / Hq q z) ^ N := by
      rw [invHq_def, hsum_ci, smul_eq_mul, ← mul_sub,
        ← circleIntegral.integral_sub hci_base (CircleIntegrable.fun_sum _ fun k _ ↦ hci_pow k)]
      congr 1
      refine circleIntegral.integral_congr (by norm_num) fun z hz ↦ ?_
      have hid := inv_sub_sum_geom (hsph_ne z hz) (hsph_sub_ne z hz) N
      have hcongr := congrArg (fun x ↦ z * deriv (Hq q) z * x) hid
      rw [mul_sub, Finset.mul_sum] at hcongr
      calc
        z * deriv (Hq q) z / (Hq q z - α) -
            ∑ k ∈ Finset.range N, α ^ k * (z * deriv (Hq q) z / Hq q z ^ (k + 1))
          = z * deriv (Hq q) z * (1 / (Hq q z - α)) -
              ∑ k ∈ Finset.range N, z * deriv (Hq q) z * (α ^ k / Hq q z ^ (k + 1)) := by
              congr 1
              · ring
              · refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
        _ = z * deriv (Hq q) z / (Hq q z - α) * (α / Hq q z) ^ N := by
              rw [hcongr]; ring
    rw [hdiff_ci]
    refine circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (by norm_num)
      fun z hz ↦ ?_
    rw [norm_mul, norm_pow]
    have hHgt := norm_Hq_sphere_gt hq2 hz
    have hq_le : ‖α / Hq q z‖ ≤ 32 * ‖α‖ := by
      rw [norm_div, div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg α]
    exact mul_le_mul (hC z hz) (pow_le_pow_left₀ (by positivity) hq_le N) (by positivity) hC0
  have h32 : ‖32 * ‖α‖‖ < 1 := by rw [Real.norm_of_nonneg (by positivity)]; linarith
  have ht0 : Tendsto (fun N : ℕ ↦ (1 / 16 : ℝ) * (C * (32 * ‖α‖) ^ N)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one h32).const_mul C).const_mul (1 / 16)
  have ht_norm :
      Tendsto (fun N : ℕ ↦ ‖(∑ k ∈ Finset.range N, (rCoeff q k : ℂ) * α ^ k) - invHq q α‖)
        atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) hrem_bd ht0
  exact (hasSum_iff_tendsto_nat_of_summable_norm hsum_norm).mpr
    (tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr ht_norm))

/-- `invHq q` is complex-analytic on `Metric.ball 0 (1 / 32)` for `2 ≤ q`. -/
theorem invHq_analyticOnNhd {q : ℕ} (hq2 : 2 ≤ q) :
    AnalyticOnNhd ℂ (invHq q) (Metric.ball (0 : ℂ) (1 / 32)) := by
  let R_ser : ℂ⟦X⟧ := (rSeries q).map (algebraMap ℝ ℂ)
  have hR_disc : R_ser.OnOpenDisc (1 / 32) :=
    ((rSeries_onOpenDisc_sixteenth hq2).mono (by norm_num)).map_ofReal
  have hfps := PowerSeries.hasFPowerSeriesOnBall_evalAt_of_onOpenDisc
    (by norm_num : (0 : ℝ) < 1 / 32) hR_disc
  have hfps_inv : HasFPowerSeriesOnBall (invHq q)
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ R_ser.coeff n)
      0 (ENNReal.ofReal (1 / 32)) := hfps.congr fun {α} hα ↦ by
    have hα32 : ‖α‖ < 1 / 32 := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at hα
      simpa using hα
    have hs1 : HasSum (fun n ↦ (rCoeff q n : ℂ) * α ^ n) (R_ser.evalAt α) :=
      (hR_disc.hasSum_evalAt hα32).congr_fun fun n ↦ by
        simp [R_ser, Complex.coe_algebraMap]
    exact hs1.unique (hasSum_rCoeff_mul_pow_invHq_of_norm_lt hq2 hα32)
  intro α hα
  have hα_eb : α ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal (1 / 32)) := by
    rw [Metric.mem_ball, dist_zero_right] at hα
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    exact hα
  exact hfps_inv.analyticAt_of_mem hα_eb

/-- Power-series expansion of `invHq q α` on `‖α‖ < 1 / 64` (matching `thm:3.6` with
$2c_1 = 1/64$). -/
theorem hasSum_rCoeff_mul_pow_invHq {q : ℕ} (hq2 : 2 ≤ q) {α : ℂ} (hα : ‖α‖ < 1 / 64) :
    HasSum (fun k : ℕ ↦ (rCoeff q k : ℂ) * α ^ k) (invHq q α) :=
  hasSum_rCoeff_mul_pow_invHq_of_norm_lt hq2 (hα.trans (by norm_num))

/-- Real-axis preservation: for real `α` with `|α| < 1 / 32`, `invHq q α` is real. -/
theorem invHq_ofReal_im_eq_zero {q : ℕ} (hq2 : 2 ≤ q) {α : ℝ} (hα : |α| < 1 / 32) :
    (invHq q (α : ℂ)).im = 0 := by
  have hαc : ‖(α : ℂ)‖ < 1 / 32 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hs := (hasSum_rCoeff_mul_pow_invHq_of_norm_lt hq2 hαc).map Complex.imCLM
    Complex.imCLM.continuous
  have hzero : HasSum (fun _ : ℕ ↦ (0 : ℝ)) (invHq q (α : ℂ)).im := hs.congr_fun fun k ↦ by
    simp only [Function.comp_apply, Complex.imCLM_apply]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_im]
  exact (hasSum_zero.unique hzero).symm

/-- Real restriction on `(0, 1 / 32)`: for real `0 < α < 1 / 32`, `(invHq q α).re ∈ (0, 1 / 16)`.
-/
theorem invHq_ofReal_re_mem_Ioo {q : ℕ} (hq2 : 2 ≤ q) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1 / 32) : (invHq q (α : ℂ)).re ∈ Set.Ioo (0 : ℝ) (1 / 16) := by
  let φ : ℝ → ℝ := fun x ↦ (Hq q (x : ℂ)).re
  have hcb : Metric.closedBall (0 : ℂ) (1 / 16) ⊆ Metric.ball (0 : ℂ) (1 / 8) :=
    Metric.closedBall_subset_ball (by norm_num)
  have hcont : ContinuousOn φ (Set.Icc (0 : ℝ) (1 / 16)) :=
    Complex.continuous_re.comp_continuousOn
      (((Hq_analyticOnNhd hq2).mono hcb).continuousOn.comp
        Complex.continuous_ofReal.continuousOn fun x hx ↦ by
          rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hx.1]
          exact hx.2)
  have hφ0 : φ 0 = 0 := by simp [φ, Hq_zero]
  have hφ_nonneg : 0 ≤ φ (1 / 16) := by
    dsimp [φ]
    rw [Hq_ofReal (by norm_num : |(1 / 16 : ℝ)| < 1), Complex.ofReal_re]
    have hd_nonneg : 0 ≤ (d⁄dX (hqSeries q)).evalAt (1 / 16 : ℝ) := by
      have hs := (hqSeries_onOpenDisc q).derivative.hasSum_evalAt (by norm_num : ‖(1 / 16 : ℝ)‖ < 1)
      rw [← hs.tsum_eq]
      exact tsum_nonneg fun n ↦ by
        rw [smul_eq_mul, PowerSeries.coeff_derivative, coeff_hqSeries]
        exact mul_nonneg (mul_nonneg (hqCoeff_nonneg q (n + 1)) (by positivity))
          (pow_nonneg (by norm_num) n)
    exact div_nonneg (mul_nonneg (by norm_num) hd_nonneg)
      (PowerSeries.evalAt_nonneg (hqSeries_onOpenDisc q) (by norm_num) (by norm_num))
  have hφ_gt : α < φ (1 / 16) := by
    have h_eq : Hq q ((1 / 16 : ℝ) : ℂ) = (φ (1 / 16) : ℂ) := by
      dsimp [φ]; rw [Hq_ofReal (by norm_num : |(1 / 16 : ℝ)| < 1), Complex.ofReal_re]
    have hnorm := norm_Hq_sphere_gt hq2 (z := ((1 / 16 : ℝ) : ℂ)) (by simp)
    rw [h_eq, Complex.norm_real, Real.norm_of_nonneg hφ_nonneg] at hnorm
    exact hα1.trans hnorm
  obtain ⟨r, hr_mem, hr_eq⟩ :=
    intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 16) hcont ⟨by linarith [hφ0], hφ_gt⟩
  have hr1 : |r| < 1 := by rw [abs_of_pos hr_mem.1]; exact hr_mem.2.trans (by norm_num)
  have hHr : Hq q (r : ℂ) = (α : ℂ) := by
    have h1 : Hq q (r : ℂ) = (φ r : ℂ) := by dsimp [φ]; rw [Hq_ofReal hr1, Complex.ofReal_re]
    rw [h1, hr_eq]
  have hαc : ‖(α : ℂ)‖ < 1 / 32 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hα0.le]; exact hα1
  have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) (1 / 16) := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr_mem.1.le]
    exact hr_mem.2
  rw [invHq_eq_of_Hq_eq hq2 hαc hr_ball hHr, Complex.ofReal_re]
  exact hr_mem

/-- On `(0, 1 / 32)`, `(invHq q α).re` solves `(hqSeries q).tiltedMean r = α`. -/
theorem tiltedMean_invHq_re_eq {q : ℕ} (hq2 : 2 ≤ q) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1 / 32) : (hqSeries q).tiltedMean (invHq q (α : ℂ)).re = α := by
  have hmem := invHq_ofReal_re_mem_Ioo hq2 hα0 hα1
  have him := invHq_ofReal_im_eq_zero hq2 (by rw [abs_of_pos hα0]; exact hα1)
  have hαc : ‖(α : ℂ)‖ < 1 / 32 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hα0.le]; exact hα1
  have hcast : (((invHq q (α : ℂ)).re : ℝ) : ℂ) = invHq q (α : ℂ) :=
    Complex.ext rfl (by simp [him])
  have hlt1 : |(invHq q (α : ℂ)).re| < 1 := by
    rw [abs_of_pos hmem.1]; exact hmem.2.trans (by norm_num)
  have hH := Hq_invHq hq2 hαc
  rw [← hcast, Hq_ofReal_eq_tiltedMean hlt1] at hH
  exact Complex.ofReal_injective hH

end InverseAndSeries

end Papers.arxiv_2608_28249
