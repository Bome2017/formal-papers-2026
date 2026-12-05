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

public import Papers.arxiv_2608_28249.GeneratingFunctions
public import Papers.arxiv_2608_28249.TaylorArcEstimates

import PaperLib.Combinatorics.Analytic.Hayman
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Uniform Saddle-Point Asymptotics for High-Dimensional $\ell^q$ Balls and Spheres

Establishes the uniform small-scale asymptotic equivalence
`|n^{1/q} B^q| \approx h_q(r)^d / (r^n \sqrt{n}) \approx |n^{1/q} S^q|`
across all dimensions `d`, exponents `q ≥ 2`, and radii `1 ≤ n ≤ (1 / 64) ^ 3 * d` with
uniform constants independent of `d`, `q`, and `n`.

## Main declarations

- `Papers.arxiv_2608_28249.smallScaleCutoff`,
  `Papers.arxiv_2608_28249.saddleTarget`: cutoff `10 ^ 16` and asymptotic target expression.
- `Papers.arxiv_2608_28249.small_n_hform_bounds`: elementary combinatorial and saddle-point
  comparison on the bounded regime `1 ≤ n ≤ smallScaleCutoff`.
- `Papers.arxiv_2608_28249.ballMajorArc`, `Papers.arxiv_2608_28249.ballMinorArc`,
  `Papers.arxiv_2608_28249.lqBallCount_eq_ballMajorArc_add_ballMinorArc`,
  `Papers.arxiv_2608_28249.norm_ballMajorArc_le`,
  `Papers.arxiv_2608_28249.norm_ballMinorArc_le`,
  `Papers.arxiv_2608_28249.large_n_lqBallCount_le`: major/minor-arc decomposition and
  Gaussian upper bound for the $\ell^q$ ball lattice count.
- `Papers.arxiv_2608_28249.sphereMajorArc`, `Papers.arxiv_2608_28249.sphereMinorArc`,
  `Papers.arxiv_2608_28249.lqSphereCount_eq_sphereMajorArc_add_sphereMinorArc`,
  `Papers.arxiv_2608_28249.re_sphereMajorArc_eq`,
  `Papers.arxiv_2608_28249.re_sphereMajorArc_ge`,
  `Papers.arxiv_2608_28249.norm_sphereMinorArc_le`,
  `Papers.arxiv_2608_28249.large_n_lqSphereCount_ge`: major/minor-arc decomposition and
  saddle-point lower bound for the $\ell^q$ sphere lattice count for `n > smallScaleCutoff`.
- `Papers.arxiv_2608_28249.hform_approx`,
  `Papers.arxiv_2608_28249.lqBallCount_approx_saddleTarget`,
  `Papers.arxiv_2608_28249.saddleTarget_approx_lqSphereCount`,
  `Papers.arxiv_2608_28249.lqBallCount_approx_lqSphereCount`: uniform asymptotic equivalence.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.28249`):
- Section 2 (`main.tex:230-235`): `\label{eq:{thm:3.4}:hform}` of Theorem `thm:3.4`.
- Section 3 (`main.tex:384-523`): small-`n` combinatorial bounds, ball major/minor arcs
  `W_1, W_2`, and sphere
  major/minor arcs `V_1, V_2`.

## Formalization Notes

None in this module; formalized under standard Lean axioms.
-/

public section

open Filter Finset MeasureTheory Metric Set Topology
open scoped BigOperators PowerSeries Real

namespace Papers.arxiv_2608_28249

/-! ### 1. Regime Cutoff, Target Expression, and Regime Helpers -/

section TargetExpression

/-- Cutoff separating bounded small scales `1 ≤ n ≤ 10 ^ 16` from large scales `n > 10 ^ 16`. -/
def smallScaleCutoff : ℕ := 10 ^ 16

/-- Definitional unfolding of `smallScaleCutoff`. -/
theorem smallScaleCutoff_def : smallScaleCutoff = 10 ^ 16 := by rfl

/-- Saddle-point asymptotic target `(hqSeries q).evalAt r ^ d / r ^ n / √n` at
`r = saddlePoint q (n / d)`. -/
noncomputable def saddleTarget (d q n : ℕ) : ℝ :=
  (hqSeries q).evalAt (saddlePoint q ((n : ℝ) / d)) ^ d /
    (saddlePoint q ((n : ℝ) / d)) ^ n / Real.sqrt n

/-- Definitional unfolding of `saddleTarget`. -/
theorem saddleTarget_def (d q n : ℕ) :
    saddleTarget d q n =
      (hqSeries q).evalAt (saddlePoint q ((n : ℝ) / d)) ^ d /
        (saddlePoint q ((n : ℝ) / d)) ^ n / Real.sqrt n := by
  rfl

private lemma regime_params {d q n : ℕ} (hq2 : 2 ≤ q) (hn : 1 ≤ n)
    (hnd : (n : ℝ) ≤ (1 / 64 : ℝ) ^ 3 * d) :
    let α := (n : ℝ) / d
    let r := saddlePoint q α
    0 < d ∧ 0 < α ∧ α ≤ (1 / 64 : ℝ) ^ 3 ∧ 0 < r ∧ r < α ∧ r < 1 / 8 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_pos : (0 : ℝ) < d := by nlinarith
  have hd : 0 < d := Nat.cast_pos.mp hd_pos
  have hα0 : 0 < (n : ℝ) / d := div_pos hn0 hd_pos
  have hα1 : (n : ℝ) / d ≤ (1 / 64 : ℝ) ^ 3 := (div_le_iff₀ hd_pos).mpr hnd
  obtain ⟨_, hr_hi, _⟩ := saddlePoint_bounds_of_pos hq2 hα0 (hα1.trans (by norm_num))
  have hr0 : 0 < saddlePoint q ((n : ℝ) / d) :=
    lt_trans (by positivity) (saddlePoint_bounds_of_pos hq2 hα0 (hα1.trans (by norm_num))).1
  exact ⟨hd, hα0, hα1, hr0, hr_hi, hr_hi.trans_le (hα1.trans (by norm_num))⟩

private lemma saddleTarget_pos {d q n : ℕ} (hq2 : 2 ≤ q) (hn : 1 ≤ n)
    (hnd : (n : ℝ) ≤ (1 / 64 : ℝ) ^ 3 * d) : 0 < saddleTarget d q n := by
  obtain ⟨_, _, _, hr0, _, hr8⟩ := regime_params hq2 hn hnd
  have heval_pos : 0 < (hqSeries q).evalAt (saddlePoint q ((n : ℝ) / d)) :=
    hq_evalAt_pos (by omega) hr0.le (hr8.trans (by norm_num))
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  rw [saddleTarget_def]
  positivity

end TargetExpression

/-! ### 2. Small-`n` Combinatorial and Saddle-Point Bounds -/

section SmallScaleRegime

private lemma pow_half_le_descFactorial {d n : ℕ} (hnd : 2 * n ≤ d) :
    ((d : ℝ) / 2) ^ n ≤ (d.descFactorial n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hdk : (d : ℝ) / 2 ≤ ((d - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      have : (2 * (k + 1) : ℝ) ≤ d := by exact_mod_cast hnd
      linarith
    rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ']
    exact mul_le_mul hdk (ih (by omega)) (by positivity) (by positivity)

private lemma hq_evalAt_le_one_add_three_mul {q : ℕ} (hq1 : 1 ≤ q) {r : ℝ} (hr0 : 0 ≤ r)
    (hr4 : r ≤ 1 / 4) : (hqSeries q).evalAt r ≤ 1 + 3 * r := by
  have hr1 : r < 1 := hr4.trans_lt (by norm_num)
  have hgeom : HasSum (fun k : ℕ ↦ r ^ (k + 1)) (r / (1 - r)) := by
    have hg := (hasSum_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg hr0])).mul_left r
    convert hg using 1
    · ext k; rw [pow_succ']
    · rw [div_eq_mul_inv]
  have hbd : ∀ k : ℕ, r ^ ((k + 1) ^ q) ≤ r ^ (k + 1) := fun k ↦
    pow_le_pow_of_le_one hr0 hr1.le (Nat.le_self_pow (by omega : q ≠ 0) (k + 1))
  have hsum_q : Summable (fun k : ℕ ↦ r ^ ((k + 1) ^ q)) :=
    hgeom.summable.of_nonneg_of_le (fun _ ↦ pow_nonneg hr0 _) hbd
  rw [hq_evalAt_eq_one_add_two_tsum hq1 (by rwa [abs_of_nonneg hr0])]
  have htsum := (hsum_q.tsum_le_tsum hbd hgeom.summable).trans_eq hgeom.tsum_eq
  have hfrac : 2 * (r / (1 - r)) ≤ 3 * r := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- Uniform two-sided comparison on the bounded small-`n` regime `1 ≤ n ≤ smallScaleCutoff`
with `(n : ℝ) ≤ (1 / 64 : ℝ) ^ 3 * d`. -/
theorem small_n_hform_bounds :
    ∃ C ≥ 1, ∀ {d q n : ℕ}, 2 ≤ q → 1 ≤ n → n ≤ smallScaleCutoff →
      (n : ℝ) ≤ (1 / 64 : ℝ) ^ 3 * d →
      C⁻¹ * saddleTarget d q n ≤ (lqSphereCount d q n : ℝ) ∧
        (lqBallCount d q n : ℝ) ≤ C * saddleTarget d q n := by
  let K : ℝ := smallScaleCutoff
  let C_lo : ℝ := Real.exp (3 * K) * (4 : ℝ) ^ smallScaleCutoff * (smallScaleCutoff.factorial : ℝ)
  let C_hi : ℝ := (3 : ℝ) ^ smallScaleCutoff * K ^ smallScaleCutoff * Real.sqrt K
  let C : ℝ := max C_lo C_hi
  have hK1 : 1 ≤ K := by dsimp only [K]; rw [smallScaleCutoff_def]; norm_num
  have hC_ge : 1 ≤ C := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) (one_le_pow₀ (by norm_num)))
    (by exact_mod_cast Nat.factorial_pos smallScaleCutoff)) (le_max_left _ _)
  refine ⟨C, hC_ge, fun {d q n} hq2 hn1 hn_cut hnd ↦ ?_⟩
  obtain ⟨hd, hα0, _, hr0, hr_hi, hr8⟩ := regime_params hq2 hn1 hnd
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  set α := (n : ℝ) / d
  set r := saddlePoint q α
  have hr_lo : α / 4 < r := (saddlePoint_bounds_of_pos hq2 hα0 (by linarith)).1
  have hn_le_K : (n : ℝ) ≤ K := by dsimp only [K]; exact_mod_cast hn_cut
  have hfact_pos : (0 : ℝ) < smallScaleCutoff.factorial :=
    Nat.cast_pos.mpr (Nat.factorial_pos smallScaleCutoff)
  have h_sph_comb : (d : ℝ) ^ n / (smallScaleCutoff.factorial : ℝ) ≤ (lqSphereCount d q n : ℝ) := by
    have hdesc := pow_half_le_descFactorial (by exact_mod_cast (by nlinarith : (2 * n : ℝ) ≤ d))
    have hcomb : ((2 ^ n * d.choose n : ℕ) : ℝ) ≤ lqSphereCount d q n :=
      by exact_mod_cast two_pow_mul_choose_le_lqSphereCount d q n (by omega)
    have hfact_le : (n.factorial : ℝ) ≤ smallScaleCutoff.factorial :=
      by exact_mod_cast Nat.factorial_le hn_cut
    have hdesc_eq : (d.descFactorial n : ℝ) = n.factorial * d.choose n :=
      by exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose d n
    refine (div_le_iff₀ hfact_pos).mpr ?_
    calc
      (d : ℝ) ^ n = (2 : ℝ) ^ n * ((d : ℝ) / 2) ^ n := by rw [← mul_pow]; ring
      _ ≤ (2 : ℝ) ^ n * d.descFactorial n :=
        mul_le_mul_of_nonneg_left hdesc (pow_nonneg zero_le_two n)
      _ = n.factorial * ((2 ^ n * d.choose n : ℕ) : ℝ) := by rw [hdesc_eq]; push_cast; ring
      _ ≤ lqSphereCount d q n * smallScaleCutoff.factorial := by
        rw [mul_comm (lqSphereCount d q n : ℝ)]
        exact mul_le_mul hfact_le hcomb (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h_ball_comb : (lqBallCount d q n : ℝ) ≤ (3 : ℝ) ^ smallScaleCutoff * (d : ℝ) ^ n :=
    (by exact_mod_cast lqBallCount_le_three_pow_mul_pow (by omega : 1 ≤ q) hd (n := n) :
      (lqBallCount d q n : ℝ) ≤ (3 : ℝ) ^ n * (d : ℝ) ^ n).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn_cut) (pow_nonneg hd0.le n))
  have heval_ge : 1 ≤ (hqSeries q).evalAt r := hq_evalAt_ge_one (by omega) hr0.le (by linarith)
  have heval_le : (hqSeries q).evalAt r ≤ Real.exp (3 * α) :=
    ((hq_evalAt_le_one_add_three_mul (by omega) hr0.le (by linarith)).trans
      (by linarith : 1 + 3 * r ≤ 1 + 3 * α)).trans
      (by simpa [add_comm] using Real.add_one_le_exp (3 * α))
  have hpow_eval_le : (hqSeries q).evalAt r ^ d ≤ Real.exp (3 * K) := by
    have h2 : (Real.exp (3 * α)) ^ d = Real.exp (3 * (n : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; dsimp only [α]; field_simp [hd0.ne']
    exact ((pow_le_pow_left₀ (by positivity) heval_le d).trans_eq h2).trans
      (Real.exp_le_exp.mpr (by linarith))
  have hr_pow_lo : (n : ℝ) ^ n / ((4 : ℝ) ^ n * (d : ℝ) ^ n) ≤ r ^ n := by
    rw [show (n : ℝ) ^ n / ((4 : ℝ) ^ n * (d : ℝ) ^ n) = (α / 4) ^ n by
      dsimp only [α]; rw [div_pow, div_pow, div_div, mul_comm ((d : ℝ) ^ n)]]
    exact pow_le_pow_left₀ (by positivity) hr_lo.le n
  have hr_pow_hi : r ^ n ≤ (n : ℝ) ^ n / (d : ℝ) ^ n := by
    rw [show (n : ℝ) ^ n / (d : ℝ) ^ n = α ^ n by dsimp only [α]; rw [div_pow]]
    exact pow_le_pow_left₀ hr0.le hr_hi.le n
  have hn_pow_le : (n : ℝ) ^ n ≤ K ^ smallScaleCutoff :=
    (pow_le_pow_left₀ hn0.le hn_le_K n).trans (pow_le_pow_right₀ hK1 hn_cut)
  have htarget_le : saddleTarget d q n ≤ Real.exp (3 * K) * (4 : ℝ) ^ smallScaleCutoff *
      (d : ℝ) ^ n := by
    have hr_inv : (r ^ n)⁻¹ ≤ (4 : ℝ) ^ smallScaleCutoff * (d : ℝ) ^ n := by
      have h1 := (inv_anti₀ (by positivity) hr_pow_lo).trans_eq (inv_div _ _)
      exact (h1.trans (div_le_self (by positivity) (one_le_pow₀ (by exact_mod_cast hn1)))).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn_cut) (pow_nonneg hd0.le n))
    rw [saddleTarget_def]
    have hsn_ge : 1 ≤ Real.sqrt n := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hn1)
    have h1 : (hqSeries q).evalAt r ^ d / r ^ n / Real.sqrt n ≤
        (hqSeries q).evalAt r ^ d * (r ^ n)⁻¹ :=
      (div_le_self (by positivity) hsn_ge).trans_eq (div_eq_mul_inv _ _)
    exact (h1.trans (mul_le_mul hpow_eval_le hr_inv (by positivity) (Real.exp_pos _).le)).trans_eq
      (by ring)
  have htarget_ge : (d : ℝ) ^ n / (K ^ smallScaleCutoff * Real.sqrt K) ≤ saddleTarget d q n := by
    have hinv : (d : ℝ) ^ n / (n : ℝ) ^ n ≤ (r ^ n)⁻¹ := by
      have h1 := inv_anti₀ (pow_pos hr0 n) hr_pow_hi; rwa [inv_div] at h1
    have h1 : (d : ℝ) ^ n / K ^ smallScaleCutoff ≤ (r ^ n)⁻¹ :=
      (div_le_div_of_nonneg_left (pow_nonneg hd0.le n) (pow_pos hn0 n) hn_pow_le).trans hinv
    have hnum : (d : ℝ) ^ n / K ^ smallScaleCutoff ≤ (hqSeries q).evalAt r ^ d / r ^ n := by
      rw [div_eq_mul_inv]
      exact h1.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ heval_ge))
    rw [saddleTarget_def, ← div_div]
    exact (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hn0)
      (Real.sqrt_le_sqrt hn_le_K)).trans (div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg n))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC_ge
  refine ⟨(inv_mul_le_iff₀ hC_pos).mpr ?_, ?_⟩
  · have hstep : saddleTarget d q n ≤ C_lo * ((d : ℝ) ^ n / smallScaleCutoff.factorial) := by
      refine htarget_le.trans_eq ?_; dsimp only [C_lo]; field_simp [hfact_pos.ne']
    exact hstep.trans (mul_le_mul (le_max_left _ _) h_sph_comb (by positivity) hC_pos.le)
  · have hstep : (lqBallCount d q n : ℝ) ≤
        C_hi * ((d : ℝ) ^ n / (K ^ smallScaleCutoff * Real.sqrt K)) := by
      refine h_ball_comb.trans_eq ?_; dsimp only [C_hi]
      have hden : K ^ smallScaleCutoff * Real.sqrt K ≠ 0 := by positivity
      field_simp [hden]
    exact hstep.trans (mul_le_mul (le_max_right _ _) htarget_ge (by positivity) hC_pos.le)

end SmallScaleRegime

/-! ### 3. Polar Phase Identity, Continuity, and Arc Helpers -/

section PolarHelpers

private lemma norm_mul_cexp {r : ℝ} (hr0 : 0 ≤ r) (θ : ℝ) :
    ‖(r : ℂ) * Complex.exp (Complex.I * θ)‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, Complex.norm_exp_I_mul_ofReal, mul_one]

private lemma circle_pt_mem {r θ : ℝ} (hr0 : 0 < r) (hr8 : r < 1 / 8) (hθ : |θ| ≤ 1 / 16) :
    (r : ℂ) * Complex.exp (Complex.I * θ) ∈
      Metric.ball (0 : ℂ) (1 / 8) ∩ Complex.slitPlane := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(abs_le.mp hθ).1, Real.two_le_pi],
     by linarith [(abs_le.mp hθ).2, Real.two_le_pi]⟩
  have hre : ((r : ℂ) * Complex.exp (Complex.I * θ)).re = r * Real.cos θ := by
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
    simp [Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  exact ⟨by rwa [Metric.mem_ball, dist_zero_right, norm_mul_cexp hr0.le θ],
    Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [hre]; exact mul_pos hr0 hcos))⟩

private lemma cexp_nat_mul_fq_circle {d q n : ℕ} (hq2 : 2 ≤ q) (hn : 1 ≤ n)
    (hnd : (n : ℝ) ≤ (1 / 64 : ℝ) ^ 3 * d) {θ : ℝ} (hθ : |θ| ≤ 1 / 16) :
    let α := (n : ℝ) / d
    let r := saddlePoint q α
    let z := (r : ℂ) * Complex.exp (Complex.I * θ)
    ((r : ℂ) ^ n)⁻¹ * (hq q z ^ d * Complex.exp (-(n : ℂ) * Complex.I * θ)) =
      (((hqSeries q).evalAt r ^ d / r ^ n : ℝ) : ℂ) *
        (((Real.exp ((d : ℝ) * ψq q α θ) : ℝ) : ℂ) *
          ((Real.cos ((d : ℝ) * φq q α θ) : ℂ) +
            Complex.I * (Real.sin ((d : ℝ) * φq q α θ) : ℂ))) := by
  intro α r z
  obtain ⟨hd, _, _, hr0, _, hr8⟩ := regime_params hq2 hn hnd
  have hz_mem := circle_pt_mem hr0 hr8 hθ
  have hzn : ‖z‖ ≤ 1 / 8 := by
    have hz1 := hz_mem.1; rw [Metric.mem_ball, dist_zero_right] at hz1; exact hz1.le
  have hlhs : ((r : ℂ) ^ n)⁻¹ * (hq q z ^ d * Complex.exp (-(n : ℂ) * Complex.I * θ)) =
      Complex.exp ((d : ℂ) * fq q α z) := by
    rw [cexp_nat_mul_fq rfl hd hzn hz_mem.2 hq2,
      show z ^ n = (r : ℂ) ^ n * Complex.exp ((n : ℂ) * Complex.I * θ) by
        dsimp only [z]; rw [mul_pow, ← Complex.exp_nat_mul]; congr 2; ring,
      show Complex.exp (-(n : ℂ) * Complex.I * θ) = (Complex.exp ((n : ℂ) * Complex.I * θ))⁻¹ by
        rw [← Complex.exp_neg]; congr 1; ring]
    field_simp [pow_ne_zero n (Complex.ofReal_ne_zero.mpr hr0.ne'), Complex.exp_ne_zero _]
  have hcexp_r : Complex.exp ((d : ℂ) * fq q α (r : ℂ)) =
      (((hqSeries q).evalAt r ^ d / r ^ n : ℝ) : ℂ) := by
    have hr_ball : ‖(r : ℂ)‖ ≤ 1 / 8 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hr8.le
    rw [cexp_nat_mul_fq rfl hd hr_ball (Complex.ofReal_mem_slitPlane.mpr hr0) hq2, hq_def,
      PowerSeries.evalAt_complex_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      ← Complex.ofReal_div]
  have hf_im_r : (fq q α (r : ℂ)).im = 0 := by
    have heval_pos := hq_evalAt_pos (by omega : 1 ≤ q) hr0.le (hr8.trans (by norm_num))
    rw [fq_def, Complex.sub_im, hq_def, PowerSeries.evalAt_complex_ofReal,
      ← Complex.ofReal_log heval_pos.le, ← Complex.ofReal_log hr0.le, ← Complex.ofReal_mul]
    simp
  have hf_z_eq : fq q α z = fq q α (r : ℂ) + (ψq q α θ : ℂ) + Complex.I * (φq q α θ : ℂ) := by
    dsimp only [z]; apply Complex.ext <;> simp [ψq_def, φq_def, r, α, hf_im_r]
  rw [hlhs, hf_z_eq, mul_add, mul_add, Complex.exp_add, Complex.exp_add, hcexp_r, mul_assoc]
  congr 1
  rw [show (d : ℂ) * (ψq q α θ : ℂ) = (((d : ℝ) * ψq q α θ : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp,
    show (d : ℂ) * (Complex.I * (φq q α θ : ℂ)) =
      (((d : ℝ) * φq q α θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring

private lemma norm_one_sub_mul_cexp_ge_half {r : ℝ} (hr0 : 0 ≤ r) (hr4 : r ≤ 1 / 4) (θ : ℝ) :
    (1 / 2 : ℝ) ≤ ‖1 - (r : ℂ) * Complex.exp (Complex.I * θ)‖ := by
  have h1 := norm_mul_cexp hr0 θ
  linarith [norm_sub_norm_le (1 : ℂ) ((r : ℂ) * Complex.exp (Complex.I * θ)),
    norm_one (α := ℂ)]

private lemma continuous_ball_integrand {d q n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous fun θ : ℝ ↦
      hq q ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ d /
        (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) * Complex.exp (-(n : ℂ) * Complex.I * θ) := by
  have h1 : Continuous fun θ : ℝ ↦ hq q ((r : ℂ) * Complex.exp (Complex.I * θ)) := by
    simpa only [hq_def] using (hqSeries_onOpenDisc q).continuous_evalAt_circle hr0 hr1
  have hne : ∀ θ : ℝ, 1 - (r : ℂ) * Complex.exp (Complex.I * θ) ≠ 0 := fun θ h ↦ by
    have hnorm := norm_mul_cexp hr0 θ
    rw [(sub_eq_zero.mp h).symm, norm_one] at hnorm; linarith
  exact ((h1.pow d).div (by fun_prop) hne).mul (by fun_prop)

private lemma continuous_sphere_integrand {d q n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous fun θ : ℝ ↦
      hq q ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ d *
        Complex.exp (-(n : ℂ) * Complex.I * θ) := by
  have h1 : Continuous fun θ : ℝ ↦ hq q ((r : ℂ) * Complex.exp (Complex.I * θ)) := by
    simpa only [hq_def] using (hqSeries_onOpenDisc q).continuous_evalAt_circle hr0 hr1
  exact (h1.pow d).mul (by fun_prop)

private lemma integral_split_arcs {F : ℝ → ℂ} (hcont : Continuous F) :
    (∫ θ in (-Real.pi)..Real.pi, F θ) = (∫ θ in (-deltaArc)..deltaArc, F θ) +
      ((∫ θ in (-Real.pi)..(-deltaArc), F θ) + (∫ θ in deltaArc..Real.pi, F θ)) := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-Real.pi) (-deltaArc))
    (hcont.intervalIntegrable (μ := volume) (-deltaArc) deltaArc)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-Real.pi) deltaArc)
    (hcont.intervalIntegrable (μ := volume) deltaArc Real.pi)
  rw [← h2, ← h1]; ring

private lemma norm_minorArc_integrals_le {F : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ θ : ℝ, deltaArc ≤ |θ| → |θ| ≤ Real.pi → ‖F θ‖ ≤ M) :
    ‖(∫ θ in (-Real.pi)..(-deltaArc), F θ) + (∫ θ in deltaArc..Real.pi, F θ)‖ ≤
      2 * Real.pi * M := by
  have hδ0 : 0 < deltaArc := by rw [deltaArc_def]; norm_num
  have hδ_pi : deltaArc ≤ Real.pi := by rw [deltaArc_def]; linarith [Real.two_le_pi]
  have hseg (a b : ℝ) (hab : a ≤ b) (hlen : b - a ≤ Real.pi)
      (hsub : ∀ θ ∈ Set.Ioc a b, deltaArc ≤ |θ| ∧ |θ| ≤ Real.pi) :
      ‖∫ θ in a..b, F θ‖ ≤ M * Real.pi :=
    (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun θ hθ ↦ by
      rw [Set.uIoc_of_le hab] at hθ; exact hF θ (hsub θ hθ).1 (hsub θ hθ).2).trans
      (by rw [abs_of_nonneg (sub_nonneg.mpr hab)]; exact mul_le_mul_of_nonneg_left hlen hM)
  have h1 := hseg (-Real.pi) (-deltaArc) (by linarith) (by linarith) fun θ hθ ↦
    ⟨by rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.2],
      abs_le.mpr ⟨hθ.1.le, by linarith [hθ.2, hδ_pi]⟩⟩
  have h2 := hseg deltaArc Real.pi hδ_pi (by linarith) fun θ hθ ↦
    ⟨by rw [abs_of_pos (hδ0.trans hθ.1)]; exact hθ.1.le,
      abs_le.mpr ⟨by linarith [hθ.1, hδ0], hθ.2⟩⟩
  exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

private lemma sqrt_nat_le_self {n : ℕ} (hn : 1 ≤ n) : Real.sqrt n ≤ (n : ℝ) := by
  have h1 : 1 ≤ Real.sqrt n := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hn)
  simpa [Real.mul_self_sqrt (Nat.cast_nonneg n)] using
    mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg n)

private lemma norm_minorArc_bound {d q n : ℕ} (hq2 : 2 ≤ q) (hn : 1 ≤ n)
    (hnd : (n : ℝ) ≤ (1 / 64 : ℝ) ^ 3 * d) {F : ℝ → ℂ} {c E : ℝ} (hc : 0 ≤ c)
    (hF : ∀ θ : ℝ, deltaArc ≤ |θ| → |θ| ≤ Real.pi →
      ‖F θ‖ ≤ c * ‖hq q ((saddlePoint q ((n : ℝ) / d) : ℂ) * Complex.exp (Complex.I * θ))‖ ^ d)
    (hE : Real.exp (-c2Const * (n : ℝ) / 8) ≤ E / Real.sqrt n) :
    ‖((saddlePoint q ((n : ℝ) / d) : ℂ) ^ n)⁻¹ / (2 * Real.pi) *
        ((∫ θ in (-Real.pi)..(-deltaArc), F θ) + (∫ θ in deltaArc..Real.pi, F θ))‖ ≤
      (c * E) * saddleTarget d q n := by
  obtain ⟨hd, _, hα1, hr0, _, hr8⟩ := regime_params hq2 hn hnd
  set r := saddlePoint q ((n : ℝ) / d)
  have heval_pos : 0 < (hqSeries q).evalAt r :=
    hq_evalAt_pos (by omega) hr0.le (hr8.trans (by norm_num))
  have hF' : ∀ θ : ℝ, deltaArc ≤ |θ| → |θ| ≤ Real.pi →
      ‖F θ‖ ≤ c * (hqSeries q).evalAt r ^ d * Real.exp (-c2Const * (n : ℝ) / 8) :=
    fun θ hθ1 hθ2 ↦ by
      have hpow := norm_hq_div_evalAt_pow_saddlePoint_le_exp hq2 hn hd rfl hα1 hθ1 hθ2
      rw [div_pow] at hpow
      have hhq := ((div_le_iff₀ (pow_pos heval_pos d)).mp hpow).trans_eq (mul_comm _ _)
      exact (hF θ hθ1 hθ2).trans
        ((mul_le_mul_of_nonneg_left hhq hc).trans_eq (mul_assoc _ _ _).symm)
  have hint_bd := norm_minorArc_integrals_le (by positivity) hF'
  have hpi_norm : ‖(2 : ℂ) * Real.pi‖ = 2 * Real.pi := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [norm_mul, norm_div, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le,
    hpi_norm]
  have h1 : (r ^ n)⁻¹ / (2 * Real.pi) *
      ‖(∫ θ in (-Real.pi)..(-deltaArc), F θ) + (∫ θ in deltaArc..Real.pi, F θ)‖ ≤
      ((hqSeries q).evalAt r ^ d / r ^ n) * (c * Real.exp (-c2Const * (n : ℝ) / 8)) :=
    (mul_le_mul_of_nonneg_left hint_bd (by positivity)).trans_eq
      (by field_simp [Real.pi_ne_zero])
  exact (h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hc)
    (by positivity))).trans_eq (by rw [saddleTarget_def]; ring)

private lemma real_exp_neg_le_inv {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 1 / x := by
  rw [Real.exp_neg, one_div]; exact inv_anti₀ hx (by linarith [Real.add_one_le_exp x])

private lemma real_exp_neg_le_four_div_sq {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ 4 / x ^ 2 := by
  have h2 : (x / 2) ^ 2 ≤ (Real.exp (x / 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (x / 2)]) 2
  rw [← Real.exp_nat_mul, show (2 : ℕ) * (x / 2) = x by push_cast; ring] at h2
  rw [Real.exp_neg]
  exact (inv_anti₀ (by positivity) (by linarith [show (x / 2) ^ 2 = x ^ 2 / 4 by ring])).trans_eq
    (inv_div (x ^ 2) 4)

end PolarHelpers

/-! ### 4. Ball Upper Bound via Major and Minor Arcs (`W₁ + W₂`) -/

section BallUpperBound

/-- Major-arc contribution `W₁` (`|θ| ≤ deltaArc`) to `lqBallCount d q n`. -/
noncomputable def ballMajorArc (d q n : ℕ) : ℂ :=
  let r := saddlePoint q ((n : ℝ) / d)
  ((r : ℂ) ^ n)⁻¹ / (2 * Real.pi) *
    ∫ θ in (-deltaArc)..deltaArc,
      hq q ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ d /
        (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) * Complex.exp (-(n : ℂ) * Complex.I * θ)

/-- Definitional unfolding of `ballMajorArc`. -/
theorem ballMajorArc_def (d q n : ℕ) :
    ballMajorArc d q n =
      ((saddlePoint q ((n : ℝ) / d) : ℂ) ^ n)⁻¹ / (2 * Real.pi) *
        ∫ θ in (-deltaArc)..deltaArc,
          hq q ((saddlePoint q ((n : ℝ) / d) : ℂ) * Complex.exp (Complex.I * θ)) ^ d /
            (1 - (saddlePoint q ((n : ℝ) / d) : ℂ) * Complex.exp (Complex.I * θ)) *
            Complex.exp (-(n : ℂ) * Complex.I * θ) := by rfl

/-- Minor-arc contribution `W₂` (`deltaArc ≤ |θ| ≤ π`) to `lqBallCount d q n`. -/
noncomputable def ballMinorArc (d q n : ℕ) : ℂ :=
  let r := saddlePoint q ((n : ℝ) / d)
  ((r : ℂ) ^ n)⁻¹ / (2 * Real.pi) *
    ((∫ θ in (-Real.pi)..(-deltaArc),
      hq q ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ d /
        (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) * Complex.exp (-(n : ℂ) * Complex.I * θ)) +
    (∫ θ in deltaArc..Real.pi,
      hq q ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ d /
        (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) * Complex.exp (-(n : ℂ) * Complex.I * θ)))

/-- Definitional unfolding of `ballMinorArc`. -/
theorem ballMinorArc_def (d q n : ℕ) :
    ballMinorArc d q n =
      ((saddlePoint q ((n : ℝ) / d) : ℂ) ^ n)⁻¹ / (2 * Real.pi) *
        ((∫ θ in (-Real.pi)..(-deltaArc),
          hq q ((saddlePoint q ((n : ℝ) / d) : ℂ) * Complex.exp (Complex.I * θ)) ^ d /
            (1 - (saddlePoint q ((n : ℝ) / d) : ℂ) * Complex.exp (Complex.I * θ)) *
            Complex.exp (-(n : ℂ) * Complex.I * θ)) +
        (∫ θ in deltaArc..Real.pi,
          hq q ((saddlePoint q ((n : ℝ) / d) : ℂ) * Complex.exp (Complex.I * θ)) ^ d /
            (1 - (saddlePoint q ((n : ℝ) / d) : ℂ) * Complex.exp (Complex.I * θ)) *
            Complex.exp (-(n : ℂ) * Complex.I * θ))) := by rfl

/-- Decomposition `(lqBallCount d q n : ℂ) = ballMajorArc d q n + ballMinorArc d q n`. -/
theorem lqBallCount_eq_ballMajorArc_add_ballMinorArc {d q n : ℕ} (hq2 : 2 ≤ q) (hn : 1 ≤ n)
    (hnd : (n : ℝ) ≤ (1 / 64 : ℝ) ^ 3 * d) :
    (lqBallCount d q n : ℂ) = ballMajorArc d q n + ballMinorArc d q n := by
  obtain ⟨_, _, _, hr0, _, hr8⟩ := regime_params hq2 hn hnd
  have hr1 : saddlePoint q ((n : ℝ) / d) < 1 := hr8.trans (by norm_num)
  rw [lqBallCount_eq_polarIntegral (by omega : 1 ≤ q) hr0 hr1, ballMajorArc_def, ballMinorArc_def,
    integral_split_arcs (continuous_ball_integrand hr0.le hr1)]
  ring

/-- Major-arc Gaussian upper bound `‖ballMajorArc d q n‖ ≤ (2 / √π) * saddleTarget d q n`. -/
theorem norm_ballMajorArc_le {d q n : ℕ} (hq2 : 2 ≤ q) (hn : 1 ≤ n)
    (hnd : (n : ℝ) ≤ (1 / 64 : ℝ) ^ 3 * d) :
    ‖ballMajorArc d q n‖ ≤ (2 / Real.sqrt Real.pi) * saddleTarget d q n := by
  obtain ⟨hd, hα0, hα1, hr0, _, hr8⟩ := regime_params hq2 hn hnd
  set α := (n : ℝ) / d
  set r := saddlePoint q α
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdn : (d : ℝ) * α = n := by dsimp only [α]; field_simp [hd0.ne']
  have heval_pos : 0 < (hqSeries q).evalAt r :=
    hq_evalAt_pos (by omega) hr0.le (hr8.trans (by norm_num))
  have hdelta_le : -deltaArc ≤ deltaArc := by rw [deltaArc_def]; norm_num
  let c : ℝ := (hqSeries q).evalAt r ^ d / r ^ n
  let G : ℝ → ℝ := fun θ ↦ 2 * c * Real.exp (-((1 / 4 : ℝ) * n) * θ ^ 2)
  have hpt : ∀ θ ∈ Set.Ioc (-deltaArc) deltaArc,
      ‖((r : ℂ) ^ n)⁻¹ * (hq q ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ d /
        (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) *
        Complex.exp (-(n : ℂ) * Complex.I * θ))‖ ≤ G θ := fun θ hθ ↦ by
    have hθ_16 : |θ| ≤ 1 / 16 :=
      (abs_le.mpr ⟨hθ.1.le, hθ.2⟩).trans (by rw [deltaArc_def]; norm_num)
    have hψ_scaled : (d : ℝ) * ψq q α θ ≤ -((1 / 4 : ℝ) * n) * θ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left (ψq_bounds hq2 hα0 hα1 hθ_16).2 hd0.le
      exact h1.trans_eq (by rw [mul_comm (-(1 / 4 : ℝ)) α, ← mul_assoc, ← mul_assoc, hdn]; ring)
    rw [show ((r : ℂ) ^ n)⁻¹ * (hq q ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ d /
        (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) * Complex.exp (-(n : ℂ) * Complex.I * θ)) =
        (((r : ℂ) ^ n)⁻¹ * (hq q ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ d *
          Complex.exp (-(n : ℂ) * Complex.I * θ))) /
        (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) by ring,
      norm_div, cexp_nat_mul_fq_circle hq2 hn hnd hθ_16, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm Complex.I,
      Complex.norm_add_mul_I, Real.cos_sq_add_sin_sq, Real.sqrt_one, mul_one]
    exact ((div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (norm_one_sub_mul_cexp_ge_half hr0.le (by linarith) θ)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hψ_scaled) (by positivity))
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le hdelta_le
    (Filter.Eventually.of_forall hpt)
    ((by fun_prop : Continuous G).intervalIntegrable (μ := volume) _ _)
  have hgauss_le : (∫ θ in (-deltaArc)..deltaArc, Real.exp (-((1 / 4 : ℝ) * n) * θ ^ 2)) ≤
      2 * Real.sqrt Real.pi / Real.sqrt n := by
    have hgauss_int := integrable_exp_neg_mul_sq (b := (1 / 4 : ℝ) * n) (by positivity)
    rw [intervalIntegral.integral_of_le hdelta_le]
    refine (MeasureTheory.setIntegral_le_integral hgauss_int
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).trans_eq ?_
    rw [integral_gaussian ((1 / 4 : ℝ) * n),
      show Real.pi / ((1 / 4 : ℝ) * n) = 4 * Real.pi / n by ring,
      Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hball_eq : ballMajorArc d q n = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ θ in (-deltaArc)..deltaArc, ((r : ℂ) ^ n)⁻¹ *
        (hq q ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ d /
          (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) *
          Complex.exp (-(n : ℂ) * Complex.I * θ)) := by
    rw [ballMajorArc_def, intervalIntegral.integral_const_mul]; push_cast; ring
  rw [hball_eq, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  rw [show ∫ θ in (-deltaArc)..deltaArc, G θ = 2 * c *
      ∫ θ in (-deltaArc)..deltaArc, Real.exp (-((1 / 4 : ℝ) * n) * θ ^ 2) by
    dsimp only [G]; rw [intervalIntegral.integral_const_mul]] at hint_norm
  refine (mul_le_mul_of_nonneg_left
    (hint_norm.trans (mul_le_mul_of_nonneg_left hgauss_le (by positivity)))
    (by positivity)).trans_eq ?_
  rw [saddleTarget_def]; dsimp only [c, α, r]; nth_rw 1 [← Real.sq_sqrt Real.pi_pos.le]
  field_simp [(Real.sqrt_pos.mpr hn0).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- Minor-arc upper bound `‖ballMinorArc d q n‖ ≤ (16 / c2Const) * saddleTarget d q n`
for all `1 ≤ n` with `(n : ℝ) ≤ (1 / 64 : ℝ) ^ 3 * d`. -/
theorem norm_ballMinorArc_le {d q n : ℕ} (hq2 : 2 ≤ q) (hn : 1 ≤ n)
    (hnd : (n : ℝ) ≤ (1 / 64 : ℝ) ^ 3 * d) :
    ‖ballMinorArc d q n‖ ≤ (16 / c2Const) * saddleTarget d q n := by
  obtain ⟨_, _, _, hr0, _, hr8⟩ := regime_params hq2 hn hnd
  set r := saddlePoint q ((n : ℝ) / d)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc2_pos : 0 < c2Const := by rw [c2Const_def, deltaArc_def]; positivity
  have hF : ∀ θ : ℝ, deltaArc ≤ |θ| → |θ| ≤ Real.pi →
      ‖hq q ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ d /
        (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) * Complex.exp (-(n : ℂ) * Complex.I * θ)‖ ≤
      2 * ‖hq q ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ d := fun θ _ _ ↦ by
    rw [norm_mul, norm_div, norm_pow, show -(n : ℂ) * Complex.I * (θ : ℂ) =
      Complex.I * (-(n : ℝ) * θ : ℝ) by push_cast; ring, Complex.norm_exp_I_mul_ofReal, mul_one]
    exact (div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (norm_one_sub_mul_cexp_ge_half hr0.le (by linarith) θ)).trans_eq (by ring)
  have hexp_bd : Real.exp (-c2Const * (n : ℝ) / 8) ≤ (8 / c2Const) / Real.sqrt n := by
    have hdiv := div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr hn0) (sqrt_nat_le_self hn)
    rw [show -c2Const * (n : ℝ) / 8 = -(c2Const * (n : ℝ) / 8) by ring]
    refine (real_exp_neg_le_inv (by positivity)).trans ?_
    rw [show 1 / (c2Const * (n : ℝ) / 8) = (8 / c2Const) * (1 / (n : ℝ)) by ring,
      show (8 / c2Const) / Real.sqrt n = (8 / c2Const) * (1 / Real.sqrt n) by ring]
    exact mul_le_mul_of_nonneg_left hdiv (by positivity)
  rw [ballMinorArc_def]
  exact (norm_minorArc_bound hq2 hn hnd zero_le_two hF hexp_bd).trans_eq (by ring)

/-- Uniform large-scale upper bound on `(lqBallCount d q n : ℝ)` for `1 ≤ n` and
`(n : ℝ) ≤ (1 / 64 : ℝ) ^ 3 * d`. -/
theorem large_n_lqBallCount_le {d q n : ℕ} (hq2 : 2 ≤ q) (hn : 1 ≤ n)
    (hnd : (n : ℝ) ≤ (1 / 64 : ℝ) ^ 3 * d) :
    (lqBallCount d q n : ℝ) ≤ (2 / Real.sqrt Real.pi + 16 / c2Const) * saddleTarget d q n := by
  have hcast : (lqBallCount d q n : ℝ) = ‖(lqBallCount d q n : ℂ)‖ := by rw [Complex.norm_natCast]
  rw [hcast, lqBallCount_eq_ballMajorArc_add_ballMinorArc hq2 hn hnd]
  linarith [norm_add_le (ballMajorArc d q n) (ballMinorArc d q n),
    norm_ballMajorArc_le hq2 hn hnd, norm_ballMinorArc_le hq2 hn hnd]

end BallUpperBound

/-! ### 5. Sphere Lower Bound via Major and Minor Arcs (`Re(V₁) - ‖V₂‖`) -/

section SphereLowerBound

/-- Major-arc contribution `V₁` (`|θ| ≤ deltaArc`) to `lqSphereCount d q n`. -/
noncomputable def sphereMajorArc (d q n : ℕ) : ℂ :=
  let r := saddlePoint q ((n : ℝ) / d)
  ((r : ℂ) ^ n)⁻¹ / (2 * Real.pi) *
    ∫ θ in (-deltaArc)..deltaArc,
      hq q ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ d * Complex.exp (-(n : ℂ) * Complex.I * θ)

/-- Definitional unfolding of `sphereMajorArc`. -/
theorem sphereMajorArc_def (d q n : ℕ) :
    sphereMajorArc d q n =
      ((saddlePoint q ((n : ℝ) / d) : ℂ) ^ n)⁻¹ / (2 * Real.pi) *
        ∫ θ in (-deltaArc)..deltaArc,
          hq q ((saddlePoint q ((n : ℝ) / d) : ℂ) * Complex.exp (Complex.I * θ)) ^ d *
            Complex.exp (-(n : ℂ) * Complex.I * θ) := by rfl

/-- Minor-arc contribution `V₂` (`deltaArc ≤ |θ| ≤ π`) to `lqSphereCount d q n`. -/
noncomputable def sphereMinorArc (d q n : ℕ) : ℂ :=
  let r := saddlePoint q ((n : ℝ) / d)
  ((r : ℂ) ^ n)⁻¹ / (2 * Real.pi) *
    ((∫ θ in (-Real.pi)..(-deltaArc),
      hq q ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ d * Complex.exp (-(n : ℂ) * Complex.I * θ)) +
    (∫ θ in deltaArc..Real.pi,
      hq q ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ d * Complex.exp (-(n : ℂ) * Complex.I * θ)))

/-- Definitional unfolding of `sphereMinorArc`. -/
theorem sphereMinorArc_def (d q n : ℕ) :
    sphereMinorArc d q n =
      ((saddlePoint q ((n : ℝ) / d) : ℂ) ^ n)⁻¹ / (2 * Real.pi) *
        ((∫ θ in (-Real.pi)..(-deltaArc),
          hq q ((saddlePoint q ((n : ℝ) / d) : ℂ) * Complex.exp (Complex.I * θ)) ^ d *
            Complex.exp (-(n : ℂ) * Complex.I * θ)) +
        (∫ θ in deltaArc..Real.pi,
          hq q ((saddlePoint q ((n : ℝ) / d) : ℂ) * Complex.exp (Complex.I * θ)) ^ d *
            Complex.exp (-(n : ℂ) * Complex.I * θ))) := by rfl

/-- Decomposition `(lqSphereCount d q n : ℂ) = sphereMajorArc d q n + sphereMinorArc d q n`. -/
theorem lqSphereCount_eq_sphereMajorArc_add_sphereMinorArc {d q n : ℕ} (hq2 : 2 ≤ q) (hn : 1 ≤ n)
    (hnd : (n : ℝ) ≤ (1 / 64 : ℝ) ^ 3 * d) :
    (lqSphereCount d q n : ℂ) = sphereMajorArc d q n + sphereMinorArc d q n := by
  obtain ⟨_, _, _, hr0, _, hr8⟩ := regime_params hq2 hn hnd
  have hr1 : saddlePoint q ((n : ℝ) / d) < 1 := hr8.trans (by norm_num)
  rw [lqSphereCount_eq_polarIntegral (by omega : 1 ≤ q) hr0 hr1, sphereMajorArc_def,
    sphereMinorArc_def, integral_split_arcs (continuous_sphere_integrand hr0.le hr1)]
  ring

/-- Real-part phase formula for `sphereMajorArc d q n`. -/
theorem re_sphereMajorArc_eq {d q n : ℕ} (hq2 : 2 ≤ q) (hn : 1 ≤ n)
    (hnd : (n : ℝ) ≤ (1 / 64 : ℝ) ^ 3 * d) :
    let α := (n : ℝ) / d
    let r := saddlePoint q α
    (sphereMajorArc d q n).re =
      ((hqSeries q).evalAt r ^ d / r ^ n) / (2 * Real.pi) *
        ∫ θ in (-deltaArc)..deltaArc,
          Real.cos ((d : ℝ) * φq q α θ) * Real.exp ((d : ℝ) * ψq q α θ) := by
  intro α r
  obtain ⟨_, _, _, hr0, _, hr8⟩ := regime_params hq2 hn hnd
  let f : ℝ → ℂ := fun θ ↦
    ((r : ℂ) ^ n)⁻¹ * (hq q ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ d *
      Complex.exp (-(n : ℂ) * Complex.I * θ))
  have hint : IntervalIntegrable f volume (-deltaArc) deltaArc :=
    ((continuous_sphere_integrand hr0.le (hr8.trans (by norm_num))).const_mul _).intervalIntegrable
      _ _
  have hV_eq : sphereMajorArc d q n =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in (-deltaArc)..deltaArc, f θ := by
    rw [sphereMajorArc_def, intervalIntegral.integral_const_mul]; push_cast; ring
  have hre_int : (∫ θ in (-deltaArc)..deltaArc, f θ).re =
      ∫ θ in (-deltaArc)..deltaArc, (f θ).re :=
    (Complex.reCLM.intervalIntegral_comp_comm hint).symm
  rw [hV_eq, show ((2 * Real.pi : ℝ) : ℂ)⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, hre_int]
  have hcongr : (∫ θ in (-deltaArc)..deltaArc, (f θ).re) =
      ∫ θ in (-deltaArc)..deltaArc, ((hqSeries q).evalAt r ^ d / r ^ n) *
        (Real.cos ((d : ℝ) * φq q α θ) * Real.exp ((d : ℝ) * ψq q α θ)) := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le (by rw [deltaArc_def]; norm_num)] at hθ
    dsimp only [f]
    rw [cexp_nat_mul_fq_circle hq2 hn hnd
      ((abs_le.mpr hθ).trans (by rw [deltaArc_def]; norm_num)),
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, sub_zero, mul_zero, add_zero]; ring
  rw [hcongr, intervalIntegral.integral_const_mul]; ring

private lemma one_sub_sq_div_two_le_cos (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hsq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  have hcos_eq : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have h2 := Real.cos_two_mul' (x / 2); rw [show 2 * (x / 2) = x by ring] at h2
    linarith [Real.sin_sq_add_cos_sq (x / 2)]
  linarith

private lemma continuousOn_phase_circle {d q n : ℕ} (hq2 : 2 ≤ q) (hn : 1 ≤ n)
    (hnd : (n : ℝ) ≤ (1 / 64 : ℝ) ^ 3 * d) (sn : ℝ) (hsn : 0 < sn) :
    let α := (n : ℝ) / d
    ContinuousOn (fun s : ℝ ↦
      Real.cos ((d : ℝ) * φq q α (s / sn)) * Real.exp ((d : ℝ) * ψq q α (s / sn)))
      (Set.Icc (-(deltaArc * sn)) (deltaArc * sn)) := by
  intro α s hs
  obtain ⟨_, _, _, hr0, _, hr8⟩ := regime_params hq2 hn hnd
  set r := saddlePoint q α
  have hθ_16 : |s / sn| ≤ 1 / 16 :=
    (by rw [abs_div, abs_of_pos hsn, div_le_iff₀ hsn]; exact abs_le.mpr hs :
      |s / sn| ≤ deltaArc).trans (by rw [deltaArc_def]; norm_num)
  have hz_mem := circle_pt_mem hr0 hr8 hθ_16
  have hcomp : ContinuousAt (fun t : ℝ ↦
      fq q α ((r : ℂ) * Complex.exp (Complex.I * ((t / sn : ℝ) : ℂ)))) s :=
    ContinuousAt.comp (g := fq q α) (fq_analyticOnNhd hq2 α _ hz_mem).continuousAt
      ((by fun_prop : Continuous fun t : ℝ ↦
        (r : ℂ) * Complex.exp (Complex.I * ((t / sn : ℝ) : ℂ))).continuousAt (x := s))
  have hφ : ContinuousAt (fun t : ℝ ↦ φq q α (t / sn)) s := by
    dsimp only [r] at hcomp
    rw [show (fun t : ℝ ↦ φq q α (t / sn)) = Complex.im ∘ fun t : ℝ ↦
        fq q α ((saddlePoint q α : ℂ) * Complex.exp (Complex.I * ((t / sn : ℝ) : ℂ))) from
      funext fun t ↦ φq_def q α (t / sn)]
    exact Complex.continuous_im.continuousAt.comp hcomp
  have hψ : ContinuousAt (fun t : ℝ ↦ ψq q α (t / sn)) s := by
    have hsub := hcomp.sub (continuousAt_const (y := fq q α (r : ℂ)))
    dsimp only [r] at hsub
    rw [show (fun t : ℝ ↦ ψq q α (t / sn)) = Complex.re ∘ fun t : ℝ ↦
        fq q α ((saddlePoint q α : ℂ) * Complex.exp (Complex.I * ((t / sn : ℝ) : ℂ))) -
          fq q α (saddlePoint q α : ℂ) from funext fun t ↦ ψq_def q α (t / sn)]
    exact Complex.continuous_re.continuousAt.comp hsub
  exact ((Real.continuous_cos.continuousAt.comp (continuousAt_const.mul hφ)).mul
    (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul hψ))).continuousWithinAt

private lemma integral_exp_neg_subinterval (a b : ℝ) :
    (∫ s in a..b, Real.exp (-s)) = Real.exp (-a) - Real.exp (-b) := by
  have hderiv : ∀ s ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) (Real.exp (-s)) s :=
    fun s _ ↦ ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).neg.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-s)).intervalIntegrable a b)]
  ring

private lemma integral_exp_pos_subinterval (a b : ℝ) :
    (∫ s in a..b, Real.exp s) = Real.exp b - Real.exp a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ Real.hasDerivAt_exp s)
    (Real.continuous_exp.intervalIntegrable a b)

/-- Large-scale major-arc real-part lower bound:
`(1 / 200) * saddleTarget d q n ≤ (sphereMajorArc d q n).re` for `smallScaleCutoff < n` and
`(n : ℝ) ≤ (1 / 64 : ℝ) ^ 3 * d`. -/
theorem re_sphereMajorArc_ge {d q n : ℕ} (hq2 : 2 ≤ q) (hn_cut : smallScaleCutoff < n)
    (hnd : (n : ℝ) ≤ (1 / 64 : ℝ) ^ 3 * d) :
    (1 / 200 : ℝ) * saddleTarget d q n ≤ (sphereMajorArc d q n).re := by
  have hn : 1 ≤ n := by rw [smallScaleCutoff_def] at hn_cut; omega
  obtain ⟨hd, hα0, hα1, _, _, _⟩ := regime_params hq2 hn hnd
  set α := (n : ℝ) / d
  set r := saddlePoint q α
  set sn := Real.sqrt n
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsn_pos : 0 < sn := Real.sqrt_pos.mpr hn0
  have hsn_sq : sn ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hdn : (d : ℝ) * α = n := by dsimp only [α]; field_simp [hd0.ne']
  have hscale (c s : ℝ) : (d : ℝ) * (c * α * (s / sn) ^ 2) = c * s ^ 2 := by
    rw [div_pow, hsn_sq,
      show (d : ℝ) * (c * α * (s ^ 2 / n)) = c * s ^ 2 * ((d : ℝ) * α / n) by ring,
      hdn, div_self hn0.ne', mul_one]
  have hsn_gt : (10 ^ 8 : ℝ) < sn := by
    have hn_gt : (10 ^ 16 : ℝ) < n := by
      have : smallScaleCutoff < n := hn_cut; rw [smallScaleCutoff_def] at this; exact_mod_cast this
    nlinarith [show (10 ^ 8 : ℝ) ^ 2 = (10 ^ 16 : ℝ) by norm_num]
  set A : ℝ := deltaArc * sn
  have hA_gt : 4 < A := by dsimp only [A]; rw [deltaArc_def]; linarith
  have hθ_16 : ∀ s ∈ Set.Icc (-A) A, |s / sn| ≤ 1 / 16 := fun s hs ↦ by
    rw [abs_div, abs_of_pos hsn_pos, div_le_iff₀ hsn_pos]
    exact (abs_le.mpr hs).trans (by dsimp only [A]; rw [deltaArc_def]; nlinarith)
  let g : ℝ → ℝ := fun s ↦
    Real.cos ((d : ℝ) * φq q α (s / sn)) * Real.exp ((d : ℝ) * ψq q α (s / sn))
  have hg_cont := continuousOn_phase_circle hq2 hn hnd sn hsn_pos
  have hg_int (a b : ℝ) (ha : -A ≤ a) (hab : a ≤ b) (hb : b ≤ A) :
      IntervalIntegrable g volume a b :=
    (hg_cont.mono (by rw [Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc ha hb)).intervalIntegrable
  have hg_add (a b c : ℝ) (ha : -A ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ A) :
      (∫ s in a..b, g s) + ∫ s in b..c, g s = ∫ s in a..c, g s :=
    intervalIntegral.integral_add_adjacent_intervals
      (hg_int a b ha hab (hbc.trans hc)) (hg_int b c (ha.trans hab) hbc hc)
  have hcos_ge : ∀ s ∈ Set.Icc (-4 : ℝ) 4, (1 / 2 : ℝ) ≤ Real.cos ((d : ℝ) * φq q α (s / sn)) :=
    fun s hs ↦ by
      have hcub : |s| ^ 3 ≤ 64 :=
        (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hs) 3).trans_eq (by norm_num)
      have hbd : |(d : ℝ) * φq q α (s / sn)| ≤ 640 / (10 ^ 8 : ℝ) := by
        rw [abs_mul, abs_of_nonneg hd0.le]
        calc
          (d : ℝ) * |φq q α (s / sn)| ≤ d * (10 * α * |s / sn| ^ 3) :=
            mul_le_mul_of_nonneg_left (abs_φq_le hq2 hα0 hα1 (hθ_16 s ⟨by linarith [hs.1],
              by linarith [hs.2]⟩)) hd0.le
          _ = 10 * |s| ^ 3 / sn := by
            rw [abs_div, abs_of_pos hsn_pos, div_pow, show sn ^ 3 = sn ^ 2 * sn by ring, hsn_sq,
              ← hdn]; field_simp [hd0.ne', hn0.ne', hsn_pos.ne']
          _ ≤ 10 * 64 / (10 ^ 8 : ℝ) :=
            div_le_div₀ (by positivity) (by linarith) (by positivity) hsn_gt.le
          _ = 640 / (10 ^ 8 : ℝ) := by norm_num
      have hsq : ((d : ℝ) * φq q α (s / sn)) ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hbd.trans (by norm_num))
      linarith [one_sub_sq_div_two_le_cos ((d : ℝ) * φq q α (s / sn))]
  have hg_nn : ∀ s ∈ Set.Icc (-4 : ℝ) 4, 0 ≤ g s := fun s hs ↦
    mul_nonneg (by linarith [hcos_ge s hs]) (Real.exp_pos _).le
  have hint_44 : Real.exp (-2) ≤ ∫ s in (-4 : ℝ)..4, g s := by
    have hg_ge_11 : ∀ s ∈ Set.Icc (-1 : ℝ) 1, (1 / 2 : ℝ) * Real.exp (-2) ≤ g s := fun s hs ↦ by
      have hs4 : s ∈ Set.Icc (-4 : ℝ) 4 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hψ := mul_le_mul_of_nonneg_left (ψq_bounds hq2 hα0 hα1 (hθ_16 s ⟨by linarith [hs.1],
        by linarith [hs.2]⟩)).1 hd0.le
      rw [hscale (-2) s] at hψ
      have hs_sq : s ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr hs)
      exact mul_le_mul (hcos_ge s hs4) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
        (by linarith [hcos_ge s hs4])
    have h_l : 0 ≤ ∫ s in (-4 : ℝ)..(-1), g s :=
      intervalIntegral.integral_nonneg (by norm_num) fun s hs ↦ hg_nn s ⟨hs.1, by linarith [hs.2]⟩
    have h_r : 0 ≤ ∫ s in (1 : ℝ)..4, g s :=
      intervalIntegral.integral_nonneg (by norm_num) fun s hs ↦ hg_nn s ⟨by linarith [hs.1], hs.2⟩
    have h_m : Real.exp (-2) ≤ ∫ s in (-1 : ℝ)..1, g s := by
      have hmono := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
        intervalIntegrable_const (hg_int (-1) 1 (by linarith) (by norm_num) (by linarith)) hg_ge_11
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono; linarith
    have hsp1 := hg_add (-4) (-1) 1 (by linarith) (by norm_num) (by norm_num) (by linarith)
    have hsp2 := hg_add (-4) 1 4 (by linarith) (by norm_num) (by norm_num) (by linarith)
    linarith
  have htail_bd : ∀ s ∈ Set.Icc (-A) A, |g s| ≤ Real.exp (-(s ^ 2 / 4)) := fun s hs ↦ by
    have hψ := mul_le_mul_of_nonneg_left (ψq_bounds hq2 hα0 hα1 (hθ_16 s hs)).2 hd0.le
    rw [hscale (-(1 / 4 : ℝ)) s] at hψ
    rw [show |g s| = |Real.cos ((d : ℝ) * φq q α (s / sn))| * Real.exp ((d : ℝ) * ψq q α (s / sn))
      by dsimp only [g]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]]
    exact (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (Real.exp_pos _).le).trans
      (by rw [one_mul]; exact Real.exp_le_exp.mpr (by linarith))
  have hint_pos_tail : -Real.exp (-4) ≤ ∫ s in (4 : ℝ)..A, g s := by
    have hmono := intervalIntegral.integral_mono_on hA_gt.le
      ((by fun_prop : Continuous fun s : ℝ ↦ -Real.exp (-s)).intervalIntegrable 4 A)
      (hg_int 4 A (by linarith) hA_gt.le le_rfl) fun s hs ↦
        (abs_le.mp ((htail_bd s ⟨by linarith [hs.1], hs.2⟩).trans
          (Real.exp_le_exp.mpr (by nlinarith [hs.1])))).1
    rw [intervalIntegral.integral_neg, integral_exp_neg_subinterval] at hmono
    linarith [Real.exp_pos (-A)]
  have hint_neg_tail : -Real.exp (-4) ≤ ∫ s in (-A)..(-4), g s := by
    have hmono := intervalIntegral.integral_mono_on (by linarith : -A ≤ -4)
      ((by fun_prop : Continuous fun s : ℝ ↦ -Real.exp s).intervalIntegrable (-A) (-4))
      (hg_int (-A) (-4) le_rfl (by linarith) (by linarith)) fun s hs ↦
        (abs_le.mp ((htail_bd s ⟨hs.1, by linarith [hs.2]⟩).trans
          (Real.exp_le_exp.mpr (by nlinarith [hs.2])))).1
    rw [intervalIntegral.integral_neg, integral_exp_pos_subinterval] at hmono
    linarith [Real.exp_pos (-A)]
  have hexp_2_gt : (1 / 8 : ℝ) < Real.exp (-2) := by
    have hsq : Real.exp 1 ^ 2 < 8 := by nlinarith [Real.exp_one_lt_d9, (Real.exp_pos 1).le]
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * 1 = 2 by norm_num] at hsq
    rw [Real.exp_neg, one_div]; exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 2)).mpr hsq
  have hexp_4_lt : Real.exp (-4) < 1 / 53 := by
    have h2 : (2.71 : ℝ) ^ 2 < Real.exp 1 ^ 2 := by
      nlinarith [Real.exp_one_gt_d9, (Real.exp_pos 1).le]
    have h4 : (53 : ℝ) < Real.exp 1 ^ 4 := by nlinarith [Real.exp_one_gt_d9, (Real.exp_pos 1).le]
    rw [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * 1 = 4 by norm_num] at h4
    rw [Real.exp_neg, one_div]; exact (inv_lt_inv₀ (Real.exp_pos 4) (by norm_num)).mpr h4
  have hint_total : (1 / 12 : ℝ) ≤ ∫ s in (-A)..A, g s := by
    have hsp1 := hg_add (-A) (-4) 4 le_rfl (by linarith) (by norm_num) (by linarith)
    have hsp2 := hg_add (-A) 4 A le_rfl (by linarith) hA_gt.le le_rfl
    linarith
  have hcomp_div : ∫ θ in (-deltaArc)..deltaArc,
      Real.cos ((d : ℝ) * φq q α θ) * Real.exp ((d : ℝ) * ψq q α θ) =
      sn⁻¹ * ∫ s in (-A)..A, g s := by
    have h := intervalIntegral.inv_mul_integral_comp_div
      (f := fun θ ↦ Real.cos ((d : ℝ) * φq q α θ) * Real.exp ((d : ℝ) * ψq q α θ))
      (a := -A) (b := A) sn
    rw [show -A / sn = -deltaArc by dsimp only [A]; field_simp [hsn_pos.ne'],
      show A / sn = deltaArc by dsimp only [A]; field_simp [hsn_pos.ne']] at h
    exact h.symm
  have hst := (saddleTarget_pos hq2 hn hnd).le
  have hdiv : (1 / 12 : ℝ) / 8 ≤ (∫ s in (-A)..A, g s) / (2 * Real.pi) :=
    div_le_div₀ (by linarith [hint_total]) hint_total (by positivity)
      (by linarith [Real.pi_le_four])
  rw [re_sphereMajorArc_eq hq2 hn hnd, hcomp_div]
  calc
    (1 / 200 : ℝ) * saddleTarget d q n ≤ saddleTarget d q n * ((1 / 12) / 8) := by nlinarith
    _ ≤ saddleTarget d q n * ((∫ s in (-A)..A, g s) / (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hdiv hst
    _ = ((hqSeries q).evalAt r ^ d / r ^ n) / (2 * Real.pi) *
        (sn⁻¹ * ∫ s in (-A)..A, g s) := by rw [saddleTarget_def]; ring

/-- Large-scale minor-arc decay bound
`‖sphereMinorArc d q n‖ ≤ (1 / 1000) * saddleTarget d q n` for `smallScaleCutoff < n` and
`(n : ℝ) ≤ (1 / 64 : ℝ) ^ 3 * d`. -/
theorem norm_sphereMinorArc_le {d q n : ℕ} (hq2 : 2 ≤ q) (hn_cut : smallScaleCutoff < n)
    (hnd : (n : ℝ) ≤ (1 / 64 : ℝ) ^ 3 * d) :
    ‖sphereMinorArc d q n‖ ≤ (1 / 1000 : ℝ) * saddleTarget d q n := by
  have hn : 1 ≤ n := by rw [smallScaleCutoff_def] at hn_cut; omega
  set r := saddlePoint q ((n : ℝ) / d)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc2_val : c2Const = (1 / 163840 : ℝ) := by rw [c2Const_def, deltaArc_def]; norm_num
  have hc2_pos : 0 < c2Const := by rw [hc2_val]; norm_num
  have hF : ∀ θ : ℝ, deltaArc ≤ |θ| → |θ| ≤ Real.pi →
      ‖hq q ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ d * Complex.exp (-(n : ℂ) * Complex.I * θ)‖ ≤
      1 * ‖hq q ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ d := fun θ _ _ ↦ by
    rw [norm_mul, norm_pow, show -(n : ℂ) * Complex.I * (θ : ℂ) =
      Complex.I * (-(n : ℝ) * θ : ℝ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, mul_one, one_mul]
  have hexp_bd : Real.exp (-c2Const * (n : ℝ) / 8) ≤ (1 / 1000 : ℝ) / Real.sqrt n := by
    have hn_gt : (10 ^ 16 : ℝ) < n := by
      have : smallScaleCutoff < n := hn_cut; rw [smallScaleCutoff_def] at this; exact_mod_cast this
    rw [show -c2Const * (n : ℝ) / 8 = -(c2Const * (n : ℝ) / 8) by ring,
      le_div_iff₀ (Real.sqrt_pos.mpr hn0)]
    have h1 : Real.exp (-(c2Const * (n : ℝ) / 8)) * Real.sqrt n ≤ (256 / c2Const ^ 2) / n :=
      (mul_le_mul (real_exp_neg_le_four_div_sq (by positivity)) (sqrt_nat_le_self hn)
        (Real.sqrt_nonneg _) (by positivity)).trans_eq (by field_simp [hn0.ne', hc2_pos.ne']; ring)
    have h2 : (256 / c2Const ^ 2 : ℝ) / n ≤ (256 * 163840 ^ 2 : ℝ) / (10 ^ 16 : ℝ) := by
      rw [hc2_val]
      exact (div_le_div_of_nonneg_left (by positivity) (by norm_num) hn_gt.le).trans_eq' (by ring)
    exact h1.trans (h2.trans (by norm_num))
  rw [sphereMinorArc_def]
  exact (norm_minorArc_bound hq2 hn hnd zero_le_one hF hexp_bd).trans_eq (by ring)

/-- Uniform large-scale lower bound `(1 / 250) * saddleTarget d q n ≤ (lqSphereCount d q n : ℝ)`
for `smallScaleCutoff < n` and `(n : ℝ) ≤ (1 / 64 : ℝ) ^ 3 * d`. -/
theorem large_n_lqSphereCount_ge {d q n : ℕ} (hq2 : 2 ≤ q) (hn_cut : smallScaleCutoff < n)
    (hnd : (n : ℝ) ≤ (1 / 64 : ℝ) ^ 3 * d) :
    (1 / 250 : ℝ) * saddleTarget d q n ≤ (lqSphereCount d q n : ℝ) := by
  have hn : 1 ≤ n := by rw [smallScaleCutoff_def] at hn_cut; omega
  have hre : (lqSphereCount d q n : ℝ) =
      (sphereMajorArc d q n).re + (sphereMinorArc d q n).re := by
    simpa using congrArg Complex.re (lqSphereCount_eq_sphereMajorArc_add_sphereMinorArc hq2 hn hnd)
  have hmin_re : -‖sphereMinorArc d q n‖ ≤ (sphereMinorArc d q n).re :=
    (abs_le.mp (Complex.abs_re_le_norm (sphereMinorArc d q n))).1
  linarith [re_sphereMajorArc_ge hq2 hn_cut hnd, norm_sphereMinorArc_le hq2 hn_cut hnd]

end SphereLowerBound

/-! ### 6. Main Uniform Asymptotic Equivalence -/

section MainAsymptotics

private theorem hform_two_sided_bounds :
    ∃ C ≥ 1, ∀ {d q n : ℕ}, 2 ≤ q → 1 ≤ n → (n : ℝ) ≤ (1 / 64 : ℝ) ^ 3 * d →
      C⁻¹ * saddleTarget d q n ≤ (lqSphereCount d q n : ℝ) ∧
        (lqBallCount d q n : ℝ) ≤ C * saddleTarget d q n := by
  obtain ⟨C₁, hC₁_ge, hsmall⟩ := small_n_hform_bounds
  let C₂ : ℝ := 2 / Real.sqrt Real.pi + 16 / c2Const
  have hC₂_ge : 1 ≤ C₂ := by
    dsimp only [C₂]; rw [c2Const_def, deltaArc_def]
    linarith [show (0 : ℝ) < 2 / Real.sqrt Real.pi by positivity]
  let C : ℝ := max C₁ (max C₂ 250)
  refine ⟨C, hC₁_ge.trans (le_max_left _ _), fun {d q n} hq2 hn1 hnd ↦ ?_⟩
  have htarget_nn : 0 ≤ saddleTarget d q n := (saddleTarget_pos hq2 hn1 hnd).le
  by_cases hcut : n ≤ smallScaleCutoff
  · obtain ⟨hlo, hhi⟩ := hsmall hq2 hn1 hcut hnd
    exact ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (le_max_left _ _))
      htarget_nn).trans hlo, hhi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) htarget_nn)⟩
  · have hinv : C⁻¹ ≤ (1 / 250 : ℝ) := by
      rw [one_div]; exact inv_anti₀ (by norm_num) ((le_max_right C₂ 250).trans (le_max_right C₁ _))
    exact ⟨(mul_le_mul_of_nonneg_right hinv htarget_nn).trans
        (large_n_lqSphereCount_ge hq2 (Nat.lt_of_not_le hcut) hnd),
      (large_n_lqBallCount_le hq2 hn1 hnd).trans (mul_le_mul_of_nonneg_right
        ((le_max_left C₂ 250).trans (le_max_right C₁ _)) htarget_nn)⟩

/-- Uniform two-sided asymptotic equivalence `|n^{1/q} B^q| ≈ saddleTarget d q n`. -/
theorem lqBallCount_approx_saddleTarget :
    approxEquiv
      (fun x : ℕ × ℕ × ℕ ↦ 2 ≤ x.2.1 ∧ 1 ≤ x.2.2 ∧ (x.2.2 : ℝ) ≤ (1 / 64 : ℝ) ^ 3 * x.1)
      (fun x ↦ (lqBallCount x.1 x.2.1 x.2.2 : ℝ))
      (fun x ↦ saddleTarget x.1 x.2.1 x.2.2) := by
  obtain ⟨C, hC_ge, hbd⟩ := hform_two_sided_bounds
  refine approxEquiv_symm ?_; rw [approxEquiv_def]
  refine ⟨C, hC_ge, fun ⟨d, q, n⟩ ⟨hq2, hn1, hnd⟩ ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hbd hq2 hn1 hnd
  exact ⟨hlo.trans (Nat.cast_le.mpr (lqSphereCount_le_lqBallCount (Nat.le_of_succ_le hq2))), hhi⟩

/-- Uniform two-sided asymptotic equivalence `saddleTarget d q n ≈ |n^{1/q} S^q|`. -/
theorem saddleTarget_approx_lqSphereCount :
    approxEquiv
      (fun x : ℕ × ℕ × ℕ ↦ 2 ≤ x.2.1 ∧ 1 ≤ x.2.2 ∧ (x.2.2 : ℝ) ≤ (1 / 64 : ℝ) ^ 3 * x.1)
      (fun x ↦ saddleTarget x.1 x.2.1 x.2.2)
      (fun x ↦ (lqSphereCount x.1 x.2.1 x.2.2 : ℝ)) := by
  obtain ⟨C, hC_ge, hbd⟩ := hform_two_sided_bounds
  rw [approxEquiv_def]
  refine ⟨C, hC_ge, fun ⟨d, q, n⟩ ⟨hq2, hn1, hnd⟩ ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hbd hq2 hn1 hnd
  exact ⟨hlo, (Nat.cast_le.mpr (lqSphereCount_le_lqBallCount (Nat.le_of_succ_le hq2))).trans hhi⟩

/-- Uniform two-sided asymptotic equivalence `|n^{1/q} B^q| ≈ |n^{1/q} S^q|`. -/
theorem lqBallCount_approx_lqSphereCount :
    approxEquiv
      (fun x : ℕ × ℕ × ℕ ↦ 2 ≤ x.2.1 ∧ 1 ≤ x.2.2 ∧ (x.2.2 : ℝ) ≤ (1 / 64 : ℝ) ^ 3 * x.1)
      (fun x ↦ (lqBallCount x.1 x.2.1 x.2.2 : ℝ))
      (fun x ↦ (lqSphereCount x.1 x.2.1 x.2.2 : ℝ)) :=
  approxEquiv_trans lqBallCount_approx_saddleTarget saddleTarget_approx_lqSphereCount

/-- Combined saddle-point asymptotic equivalence
`|n^{1/q} B^q| ≈ h_q(r)^d / (r^n √n) ≈ |n^{1/q} S^q|` on
`2 ≤ q`, `1 ≤ n`, and `n ≤ (1 / 64) ^ 3 * d`. -/
theorem hform_approx :
    approxEquiv
        (fun x : ℕ × ℕ × ℕ ↦ 2 ≤ x.2.1 ∧ 1 ≤ x.2.2 ∧ (x.2.2 : ℝ) ≤ (1 / 64 : ℝ) ^ 3 * x.1)
        (fun x ↦ (lqBallCount x.1 x.2.1 x.2.2 : ℝ))
        (fun x ↦ saddleTarget x.1 x.2.1 x.2.2) ∧
      approxEquiv
        (fun x : ℕ × ℕ × ℕ ↦ 2 ≤ x.2.1 ∧ 1 ≤ x.2.2 ∧ (x.2.2 : ℝ) ≤ (1 / 64 : ℝ) ^ 3 * x.1)
        (fun x ↦ saddleTarget x.1 x.2.1 x.2.2)
        (fun x ↦ (lqSphereCount x.1 x.2.1 x.2.2 : ℝ)) :=
  ⟨lqBallCount_approx_saddleTarget, saddleTarget_approx_lqSphereCount⟩

end MainAsymptotics

end Papers.arxiv_2608_28249
