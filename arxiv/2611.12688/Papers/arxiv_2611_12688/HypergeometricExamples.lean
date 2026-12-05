module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Meikle, Adri Olde Daalhuis,
   "Second-Order Linear $q$-Difference Equations", arXiv:2611.12688 (v1),
   https://arxiv.org/abs/2611.12688v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12688.Defs
public import Papers.arxiv_2611_12688.ExactDiscreteSolutions
public import Papers.arxiv_2611_12688.LaplacePairs
public import Papers.arxiv_2611_12688.RemainderAndStokes
public import Papers.arxiv_2611_12688.StokesMonodromy

import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Basic Hypergeometric Series ${}_2\phi_0$ and ${}_0\psi_2$ and the Ismail--Li Family (§10)

This module formalizes §10 of `arXiv:2611.12688v1` ("Second-Order Linear
$q$-Difference Equations" by Daniel Meikle and Adri Olde Daalhuis):

1. **${}_2\phi_0$ equation, reduction, and Stokes multiplier**: coefficient sequences
   `twoPhi0ACoeff` and `twoPhi0BCoeff`, equivalence `\eqref{2phi0diffeq}`, exact closed form
   `cCoeff_twoPhi0`, general convergence `\eqref{cnasymptotics}` (`tendsto_cCoeff_eq_stokesMult`),
   and `stokesMult_twoPhi0`.
2. **Local solutions $w_2, w_3, w_4$ and $q$-Kummer resummations**: `twoPhi0W2`, `twoPhi0W2Alt`,
   `twoPhi0W3`, `twoPhi0W4`, verification that each solves `\eqref{2phi0diffeq}`, Heine's
   transformation `twoPhi0W2_eq_twoPhi0W2Alt`, disk coincidence
   `basicHypergeom_two_one_zero_eq_qBorelSeries`, and the resummation equations for
   `ySolE`, `ySolTheta`, `ySolDiscrete` (`ySol*_twoPhi0_satisfies_q_difference`).
3. **Case $a = b = 0$ and bilateral ${}_0\psi_2$**: `qBorelMerom_zero_zero_eq_inv_qPochhammerInf`
   is formalized in `AnalyticKummer.lean`; `qPochhammerInt_neg_eq`, `\eqref{tempUq}`
   (`uKumMeromDiscrete_zero_zero`, `uKumDiscrete_zero_zero`), `qPsi02_zero_eq_qPsi02Zero`,
   `tendsto_qPsi02_zero`, bilateral inversion (`\eqref{psi02}`), and Theorem 7.1 $z \to 0$
   asymptotic remainder bounds (`qPsi02Zero_asymptotic`, `qPsi02_zero_asymptotic`) are formalized
   in `BilateralPsi02.lean`.
4. **Ismail--Li family `ismailLiF`**: `ismailLiMult`, its $q$-periodicity in $z$ and
   $1$-periodicity in $s$, the second-order $q$-difference equation `ismailLiF_q_difference`,
   the discrete $q$-Kummer identity `uKumDiscrete_lam_s_eq_ismailLi`, and the Ramanujan
   specialization `ismailLiF_zero_eq_ramanujan`.
-/

public section

namespace Papers.arxiv_2611_12688

open Complex Filter MeasureTheory Metric Set
open TauCeti (qPochhammer qPochhammerInf)
open QCalculus (basicHypergeom basicHypergeomTerm phi11)
open scoped BigOperators Real Topology

/-! ### Common Helpers -/

section Helpers

private lemma q_norm_lt_one_h {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ‖(q : ℂ)‖ < 1 := by
  simpa [Real.norm_of_nonneg hq0.le] using hq1
private lemma q_ne_zero_h {q : ℝ} (hq0 : 0 < q) : (q : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr hq0.ne'

private lemma one_sub_qpow_succ_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    1 - (q : ℂ) ^ (n + 1) ≠ 0 := fun h ↦ by
  have h1 : ‖(q : ℂ) ^ (n + 1)‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le] at h1
  exact (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero n)).ne h1

private lemma int_mul_pred_div_two_h (n : ℤ) :
    ((n * (n - 1) / 2 : ℤ) : ℂ) = (n : ℂ) * ((n : ℂ) - 1) / 2 := by
  obtain ⟨m, hm⟩ := Int.even_mul_pred_self n
  have hdiv : n * (n - 1) / 2 = m := by omega
  have hc : ((n * (n - 1) : ℤ) : ℂ) = ((m + m : ℤ) : ℂ) := congrArg Int.cast hm
  rw [hdiv]; push_cast at hc ⊢; linear_combination -hc / 2

private lemma nat_choose_two_eq_int (n : ℕ) :
    ((n.choose 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) / 2 := by
  rw [Nat.choose_two_right, Int.natCast_ediv]; cases n <;> simp

private lemma integral_Ioi_comp_mul_h {a : ℝ} (ha : 0 < a) (F : ℝ → ℂ) :
    ∫ u in Set.Ioi (0 : ℝ), F u = ∫ t in Set.Ioi (0 : ℝ), a • F (a * t) := by
  have him : (a * ·) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ mul_pos ha ht,
      fun hu ↦ ⟨a⁻¹ * u, mul_pos (inv_pos.mpr ha) hu, by field_simp [ha.ne']⟩⟩
  conv_lhs => rw [← him, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi (fun t _ ↦ by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul a).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ ha.ne' h)]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [abs_of_pos ha]

private lemma cpow_ofReal_pos_mul {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) (s : ℂ) :
    ((r : ℂ) * z) ^ s = (r : ℂ) ^ s * z ^ s := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr0 hz), Complex.cpow_def_of_ne_zero hr0,
    Complex.cpow_def_of_ne_zero hz, ← Complex.exp_add, ← add_mul]
  congr 2; apply Complex.ext
  · simp only [Complex.log_re, Complex.add_re, norm_mul, Complex.norm_of_nonneg hr.le,
      Real.log_mul hr.ne' (norm_ne_zero_iff.mpr hz)]
  · simp only [Complex.log_im, Complex.add_im, Complex.arg_real_mul z hr,
      Complex.arg_ofReal_of_nonneg hr.le, zero_add]

private lemma cpow_ofReal_pos_div {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) (s : ℂ) :
    (z / (r : ℂ)) ^ s = z ^ s / (r : ℂ) ^ s := by
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, cpow_ofReal_pos_mul (inv_pos.mpr hr) hz s,
    Complex.ofReal_inv, Complex.inv_cpow_eq_ite,
    ite_eq_right_iff.mpr (by simp [Complex.arg_ofReal_of_nonneg hr.le, Real.pi_ne_zero.symm]),
    div_eq_mul_inv, mul_comm]

end Helpers

/-! ### §10.1 ${}_2\phi_0$ Equation, Reduction, $c_n$, and Stokes Multiplier $K(q)$ -/

section TwoPhi0Equation

theorem twoPhi0ACoeff_tsum (a b z : ℂ) :
    ∑' m : ℕ, twoPhi0ACoeff a b m * z ^ m = 1 - (a + b) * z := by
  rw [tsum_eq_sum (s := Finset.range 2) fun m hm ↦ by
    obtain ⟨k, hk⟩ :=
      Nat.exists_eq_add_of_le' (by simp only [Finset.mem_range, not_lt] at hm; exact hm)
    rw [hk, twoPhi0ACoeff_add_two, zero_mul]]
  simp [Finset.sum_range_succ]; ring

theorem twoPhi0BCoeff_tsum (a b z : ℂ) :
    ∑' m : ℕ, twoPhi0BCoeff a b m * z ^ m = 1 - a * b * z := by
  rw [tsum_eq_sum (s := Finset.range 2) fun m hm ↦ by
    obtain ⟨k, hk⟩ :=
      Nat.exists_eq_add_of_le' (by simp only [Finset.mem_range, not_lt] at hm; exact hm)
    rw [hk, twoPhi0BCoeff_add_two, zero_mul]]
  simp [Finset.sum_range_succ]; ring

theorem norm_twoPhi0ACoeff_le (a b : ℂ) (m : ℕ) :
    ‖twoPhi0ACoeff a b m‖ ≤ (‖a + b‖ + 1) ^ m := by
  rcases m with _ | _ | m
  · simp
  · rw [twoPhi0ACoeff_one, norm_neg, pow_one]; linarith [norm_add_le a b]
  · simp only [twoPhi0ACoeff_add_two, norm_zero]; positivity

theorem norm_twoPhi0BCoeff_le (a b : ℂ) (m : ℕ) :
    ‖twoPhi0BCoeff a b m‖ ≤ (‖a * b‖ + 1) ^ m := by
  rcases m with _ | _ | m
  · simp
  · rw [twoPhi0BCoeff_one, norm_neg, pow_one]; linarith [norm_nonneg (a * b)]
  · simp only [twoPhi0BCoeff_add_two, norm_zero]; positivity

/-- Reduction of `\eqref{2phi0diffeq}` under $z = x / q$, $w(x) = y(x / q)$:
$x w(x q^{-2}) + (q - (a+b)x) w(x q^{-1}) - (q - abx) w(x) = 0$ iff
$z y(z q^{-2}) + (1 - (a+b)z) y(z q^{-1}) - (1 - abz) y(z) = 0$. -/
theorem twoPhi0_q_diff_eq_iff {q : ℂ} (hq : q ≠ 0) (a b : ℂ) {y : ℂ → ℂ} {x : ℂ} :
    let w := fun t : ℂ ↦ y (t / q)
    let z := x / q
    x * w (x * q⁻¹ ^ 2) + (q - (a + b) * x) * w (x * q⁻¹) - (q - a * b * x) * w x = 0 ↔
      z * y (z * q⁻¹ ^ 2) + (1 - (a + b) * z) * y (z * q⁻¹) - (1 - a * b * z) * y z = 0 := by
  intro w z
  have h1 : x * q⁻¹ ^ 2 / q = z * q⁻¹ ^ 2 := by dsimp only [z]; ring
  have h2 : x * q⁻¹ / q = z * q⁻¹ := by dsimp only [z]; ring
  have hmul : x * w (x * q⁻¹ ^ 2) + (q - (a + b) * x) * w (x * q⁻¹) - (q - a * b * x) * w x =
      q * (z * y (z * q⁻¹ ^ 2) + (1 - (a + b) * z) * y (z * q⁻¹) -
        (1 - a * b * z) * y z) := by
    dsimp only [w]; rw [h1, h2]; dsimp only [z]; field_simp [hq]
  rw [hmul, mul_eq_zero, or_iff_right hq]

/-- Closed form of the formal series coefficients for ${}_2\phi_0(a, b; -; q, x)$:
$c_n = (a; q)_n (b; q)_n / (q; q)_n$. -/
theorem cCoeff_twoPhi0 {q : ℂ} (hq_ne : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    (a b : ℂ) (n : ℕ) :
    cCoeff q (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) n =
      qPochhammer a q n * qPochhammer b q n / qPochhammer q q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cCoeff_succ, ih]
    have hsum_single :
        (∑ m ∈ Finset.range (n + 1),
          cCoeff q (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) m * (-1 : ℂ) ^ (n + 1 - m) *
            q ^ ((n + 1).choose 2 - m.choose 2) *
            (twoPhi0ACoeff a b (n + 1 - m) - twoPhi0BCoeff a b (n + 1 - m) * q ^ m)) =
          cCoeff q (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) n * (-1 : ℂ) ^ 1 *
            q ^ ((n + 1).choose 2 - n.choose 2) * (-(a + b) + a * b * q ^ n) := by
      rw [Finset.sum_eq_single n]
      · simp only [Nat.add_sub_cancel_left, pow_one]
        rw [twoPhi0ACoeff_one, twoPhi0BCoeff_one]; ring
      · intro m hm hmn
        have hm_le : m + 1 ≤ n := by have := Finset.mem_range.mp hm; omega
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n + 1 - m by omega)
        rw [hk, twoPhi0ACoeff_add_two, twoPhi0BCoeff_add_two]
        simp
      · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn
    have hch : (n + 1).choose 2 - n.choose 2 = n := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_tsub_cancel_right]
    rw [hsum_single, ih, hch]
    have hfac :
        (qPochhammer a q n * qPochhammer b q n / qPochhammer q q n -
          qPochhammer a q n * qPochhammer b q n / qPochhammer q q n *
            (-1 : ℂ) ^ 1 * q ^ n * (-(a + b) + a * b * q ^ n)) =
          (qPochhammer a q n * (1 - a * q ^ n)) *
            (qPochhammer b q n * (1 - b * q ^ n)) / qPochhammer q q n := by
      ring
    rw [hfac, ← TauCeti.qPochhammer_succ a q n, ← TauCeti.qPochhammer_succ b q n,
      TauCeti.qPochhammer_succ q q n, ← pow_succ' q n]
    field_simp [hq_ne n]

/-- General convergence `\eqref{cnasymptotics}`: $c_n \to K(q) = \mathrm{stokesMult}\,q\,a\,b$
as $n \to \infty$ whenever $\lVert a_m \rVert \le A^m$ and $\lVert b_m \rVert \le B^m$. -/
theorem tendsto_cCoeff_eq_stokesMult {q A B : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hA : 0 < A)
    (hB : 0 < B) {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (ha : ∀ m : ℕ, ‖a m‖ ≤ A ^ m) (hb : ∀ m : ℕ, ‖b m‖ ≤ B ^ m) :
    Tendsto (fun n : ℕ ↦ cCoeff (q : ℂ) a b n) atTop (𝓝 (stokesMult (q : ℂ) a b)) := by
  have hqnorm := q_norm_lt_one_h hq0 hq1
  have hq_ne := q_ne_zero_h hq0
  have hq_ne_all := one_sub_qpow_succ_ne_zero hq0 hq1
  obtain ⟨M, hM, D, hD, hsum⟩ := exists_bound_sum_dCoeff_mul_alphaCoeff hq0 hq1 hA hB ha hb
  have hst_sum : Summable fun l : ℕ ↦
      alphaCoeff (q : ℂ) a b l * (-1 : ℂ) ^ l * (q : ℂ) ^ ((l : ℤ) * (l - 5) / 2) :=
    summable_stokesMult_term hq0 hq1 hM.le hD hsum
  have hhead : Tendsto (fun n : ℕ ↦ ∑ l ∈ Finset.range (n + 1),
      alphaCoeff (q : ℂ) a b l * (-1 : ℂ) ^ l * (q : ℂ) ^ ((l : ℤ) * (l - 5) / 2))
      atTop (𝓝 (stokesMult (q : ℂ) a b)) := by
    rw [stokesMult_def]
    exact (hst_sum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hnorm_st : Summable fun l : ℕ ↦
      ‖alphaCoeff (q : ℂ) a b l * (-1 : ℂ) ^ l *
        (q : ℂ) ^ ((l : ℤ) * (l - 5) / 2)‖ :=
    summable_norm_stokesMult_term hq0 hq1 hM.le hD hsum
  set Cα : ℝ := ∑' l : ℕ,
    ‖alphaCoeff (q : ℂ) a b l * (-1 : ℂ) ^ l * (q : ℂ) ^ ((l : ℤ) * (l - 5) / 2)‖
  have hCα_nn : 0 ≤ Cα := tsum_nonneg fun _ ↦ norm_nonneg _
  have hinner_bd : ∀ N : ℕ, ‖∑ l ∈ Finset.range N,
      alphaCoeff (q : ℂ) a b l * (q : ℂ) ^ ((l : ℤ) * (l - 5) / 2) *
        (-1 : ℂ) ^ l‖ ≤ Cα := fun N ↦ by
    calc ‖∑ l ∈ Finset.range N, _‖
        ≤ ∑ l ∈ Finset.range N, ‖alphaCoeff (q : ℂ) a b l * (-1 : ℂ) ^ l *
            (q : ℂ) ^ ((l : ℤ) * (l - 5) / 2)‖ := by
          refine (norm_sum_le _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun l _ ↦ by ring_nf
      _ ≤ Cα := hnorm_st.sum_le_tsum (Finset.range N) fun _ _ ↦ norm_nonneg _
  set C := max A B
  have hC : 0 < C := lt_max_iff.mpr (Or.inl hA)
  set r := 1 + q / C
  have hr : 0 < r := by positivity
  set Md := max 1 (r * Real.exp (r * q / (1 - q)) / qPochhammerInf q q)
  have hqpi_pos : 0 < qPochhammerInf q q := qPochhammerInf_self_pos hq0.le hq1
  set Rd := C * q ^ 2
  have hRd_pos : 0 < Rd := mul_pos hC (sq_pos_of_pos hq0)
  have hd_bd : ∀ m : ℕ, ‖dCoeff (q : ℂ) a b m‖ ≤ Md * Rd ^ m := fun m ↦ by
    cases m with
    | zero => rw [dCoeff_zero, norm_one, pow_zero, mul_one]; exact le_max_left 1 _
    | succ m =>
      have hdm := norm_dCoeff_succ_le hq0 hq1 hA hB ha hb m
      refine hdm.trans ?_
      have hqp_num : qPochhammer (-r * q) q m ≤ Real.exp (r * q / (1 - q)) := by
        have hle := QCalculus.norm_qPochhammer_le_exp (-r * q) (by simpa using hqnorm) m
        have hnn : 0 ≤ qPochhammer (-r * q) q m :=
          (TauCeti.qPochhammer_pos (by nlinarith) hq0.le hq1.le m).le
        rw [Real.norm_of_nonneg hnn, norm_mul, norm_neg, Real.norm_of_nonneg hr.le,
          Real.norm_of_nonneg hq0.le] at hle
        exact hle
      have hqp_den : qPochhammerInf q q ≤ qPochhammer q q (m + 1) :=
        qPochhammer_self_inf_le hq0.le hq1 (m + 1)
      have hpow : q ^ (2 * (m + 1)) * C ^ (m + 1) = Rd ^ (m + 1) := by
        dsimp only [Rd]; rw [mul_pow, ← pow_mul, mul_comm 2 (m + 1), mul_comm (C ^ (m + 1))]
      calc r * q ^ (2 * (m + 1)) * C ^ (m + 1) * qPochhammer (-r * q) q m /
            qPochhammer q q (m + 1)
          = (r * qPochhammer (-r * q) q m / qPochhammer q q (m + 1)) *
              (q ^ (2 * (m + 1)) * C ^ (m + 1)) := by ring
        _ ≤ (r * Real.exp (r * q / (1 - q)) / qPochhammerInf q q) * Rd ^ (m + 1) := by
            rw [hpow]
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hRd_pos.le _)
            exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hqp_num hr.le)
              hqpi_pos hqp_den
        _ ≤ Md * Rd ^ (m + 1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hRd_pos.le _)
  let tail : ℕ → ℂ := fun n ↦ ∑ m ∈ Finset.Ico 1 (n + 1),
    dCoeff (q : ℂ) a b m * (q : ℂ) ^ (-((m.choose 2 : ℕ) : ℤ) + ((n : ℤ) - 2) * m) *
      ∑ l ∈ Finset.range (n - m + 1),
        alphaCoeff (q : ℂ) a b l * (q : ℂ) ^ ((l : ℤ) * (l - 5) / 2) * (-1 : ℂ) ^ (l + m)
  have hsplit : ∀ n : ℕ, cCoeff (q : ℂ) a b n =
      (∑ l ∈ Finset.range (n + 1),
        alphaCoeff (q : ℂ) a b l * (-1 : ℂ) ^ l * (q : ℂ) ^ ((l : ℤ) * (l - 5) / 2)) +
      tail n := fun n ↦ by
    rw [cCoeff_eq_sum_dCoeff_alphaCoeff hq_ne hq_ne_all ha0 hb0 n,
      Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
    simp only [dCoeff_zero, Nat.cast_zero, mul_zero, add_zero, Nat.sub_zero, one_mul,
      ← Finset.range_eq_Ico]
    norm_num
    change (∑ x ∈ Finset.range (n + 1),
        alphaCoeff (q : ℂ) a b x * (q : ℂ) ^ ((x : ℤ) * (x - 5) / 2) * (-1 : ℂ) ^ x) +
      tail n = _
    exact congr_arg (· + tail n) (Finset.sum_congr rfl fun l _ ↦ by ring)
  have htail_lim : Tendsto tail atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    obtain ⟨K₀, hK₀⟩ :=
      exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < (2 * Rd + 1)⁻¹) hq1
    have hK₀_lt : Rd * q ^ K₀ < 1 / 2 := by
      have hK₀' : (2 * Rd + 1) * q ^ K₀ < 1 := by
        calc (2 * Rd + 1) * q ^ K₀ < (2 * Rd + 1) * (2 * Rd + 1)⁻¹ :=
              mul_lt_mul_of_pos_left hK₀ (by positivity)
          _ = 1 := mul_inv_cancel₀ (by positivity)
      have hq_pos : 0 < q ^ K₀ := pow_pos hq0 K₀
      nlinarith
    have hgeom_lim : Tendsto (fun n : ℕ ↦ 2 * Md * Cα * (Rd * q ^ ((n - 3) / 2)))
        atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (n - 3) / 2) atTop atTop :=
        Filter.tendsto_atTop.mpr fun b ↦
          Filter.eventually_atTop.mpr ⟨2 * b + 3, fun n hn ↦ by omega⟩
      have hpow : Tendsto (fun n : ℕ ↦ q ^ ((n - 3) / 2)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
          simpa [Real.norm_of_nonneg hq0.le] using hq1)).comp hdiv
      simpa using (tendsto_const_nhds.mul (tendsto_const_nhds.mul hpow))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hgeom_lim
    rw [eventually_atTop]
    refine ⟨2 * K₀ + 3, fun n hn ↦ ?_⟩
    have hkn : K₀ ≤ (n - 3) / 2 := by omega
    have hrn : Rd * q ^ ((n - 3) / 2) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le hkn) hRd_pos.le).trans
        hK₀_lt.le
    calc ‖tail n‖
        ≤ ∑ m ∈ Finset.Ico 1 (n + 1),
            ‖dCoeff (q : ℂ) a b m *
              (q : ℂ) ^ (-((m.choose 2 : ℕ) : ℤ) + ((n : ℤ) - 2) * m) *
              ∑ l ∈ Finset.range (n - m + 1),
                alphaCoeff (q : ℂ) a b l * (q : ℂ) ^ ((l : ℤ) * (l - 5) / 2) *
                  (-1 : ℂ) ^ (l + m)‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.Ico 1 (n + 1),
            (Md * Cα) * (Rd * q ^ ((n - 3) / 2)) ^ m := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
          have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hm).2
          have hsum_m :
              (∑ l ∈ Finset.range (n - m + 1),
                alphaCoeff (q : ℂ) a b l * (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2) *
                  (-1 : ℂ) ^ (l + m)) =
                (-1 : ℂ) ^ m * ∑ l ∈ Finset.range (n - m + 1),
                  alphaCoeff (q : ℂ) a b l * (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2) *
                    (-1 : ℂ) ^ l := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by rw [pow_add]; ring
          rw [norm_mul, norm_mul, hsum_m, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
            one_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
          have hexp : ((m * ((n - 3) / 2) : ℕ) : ℤ) ≤
              -((m.choose 2 : ℕ) : ℤ) + ((n : ℤ) - 2) * m := by
            rw [nat_choose_two_eq_int, Nat.cast_mul]
            obtain ⟨c, hc⟩ := Int.even_mul_pred_self (m : ℤ)
            have hdiv : (m : ℤ) * ((m : ℤ) - 1) / 2 = c := by omega
            have h2k : 2 * ((n - 3) / 2 : ℕ) ≤ n - 3 := Nat.mul_div_le (n - 3) 2
            have hn3 : 3 ≤ n := by omega
            have h2k_z : (2 : ℤ) * (((n - 3) / 2 : ℕ) : ℤ) ≤ (n : ℤ) - 3 := by omega
            have hmn_z : (m : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr hmn
            have hm0 : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
            have hstep : (m : ℤ) * (2 * (((n - 3) / 2 : ℕ) : ℤ)) ≤
                (m : ℤ) * (2 * (n : ℤ) - 3 - m) := mul_le_mul_of_nonneg_left (by linarith) hm0
            rw [hdiv]
            have h2c : 2 * c = (m : ℤ) * ((m : ℤ) - 1) := by omega
            nlinarith
          have hqpow : q ^ (-((m.choose 2 : ℕ) : ℤ) + ((n : ℤ) - 2) * m) ≤
              q ^ (m * ((n - 3) / 2)) := by
            rw [← zpow_natCast q]; exact zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hexp
          have hmul_pow : (Rd * q ^ ((n - 3) / 2)) ^ m = Rd ^ m * q ^ (m * ((n - 3) / 2)) := by
            rw [mul_pow, ← pow_mul, mul_comm ((n - 3) / 2) m]
          calc ‖dCoeff (q : ℂ) a b m‖ *
                q ^ (-((m.choose 2 : ℕ) : ℤ) + ((n : ℤ) - 2) * m) * ‖∑ l ∈ _, _‖
              ≤ (Md * Rd ^ m) * q ^ (m * ((n - 3) / 2)) * Cα := by
                gcongr
                · exact hd_bd m
                · exact hinner_bd (n - m + 1)
            _ = (Md * Cα) * (Rd * q ^ ((n - 3) / 2)) ^ m := by rw [hmul_pow]; ring
      _ ≤ (Md * Cα) * (2 * (Rd * q ^ ((n - 3) / 2))) := by
          set u := Rd * q ^ ((n - 3) / 2)
          have hu0 : 0 ≤ u := by positivity
          have h1u : 0 < 1 - u := by linarith
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsub : ∑ m ∈ Finset.Ico 1 (n + 1), u ^ m =
              u * ∑ k ∈ Finset.range n, u ^ k := by
            rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by rw [add_comm 1 k, pow_succ']
          rw [hsub, geom_sum_eq (ne_of_lt (lt_of_le_of_lt hrn (by norm_num : (1 / 2 : ℝ) < 1)))]
          have hgeom : (u ^ n - 1) / (u - 1) ≤ 2 := by
            rw [show (u ^ n - 1) / (u - 1) = (1 - u ^ n) / (1 - u) by
              field_simp [h1u.ne, (sub_ne_zero.mpr (ne_of_lt (by linarith : u < 1)))]; ring]
            calc (1 - u ^ n) / (1 - u) ≤ 1 / (1 - u) :=
                  div_le_div_of_nonneg_right (by linarith [pow_nonneg hu0 n]) h1u.le
              _ ≤ 1 / (1 / 2) := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
              _ = 2 := by norm_num
          exact (mul_le_mul_of_nonneg_left hgeom hu0).trans_eq (by ring)
      _ = 2 * Md * Cα * (Rd * q ^ ((n - 3) / 2)) := by ring
  simpa [hsplit] using hhead.add htail_lim

/-- Closed form of the Stokes multiplier $K(q)$ for ${}_2\phi_0(a, b; -; q, x)$ (`L966`):
$K(q) = \frac{(a; q)_\infty (b; q)_\infty}{(q; q)_\infty}$. -/
theorem stokesMult_twoPhi0 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a b : ℂ) :
    stokesMult (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) =
      qPochhammerInf a (q : ℂ) * qPochhammerInf b (q : ℂ) /
        qPochhammerInf (q : ℂ) (q : ℂ) := by
  have hqnorm := q_norm_lt_one_h hq0 hq1
  have hqpi : qPochhammerInf (q : ℂ) (q : ℂ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqnorm hqnorm
  have hlim1 := tendsto_cCoeff_eq_stokesMult hq0 hq1 (by positivity) (by positivity)
    (twoPhi0ACoeff_zero a b) (twoPhi0BCoeff_zero a b)
    (norm_twoPhi0ACoeff_le a b) (norm_twoPhi0BCoeff_le a b)
  have hlim2 : Tendsto (fun n : ℕ ↦ cCoeff (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) n)
      atTop (𝓝 (qPochhammerInf a (q : ℂ) * qPochhammerInf b (q : ℂ) /
        qPochhammerInf (q : ℂ) (q : ℂ))) := by
    have heq : (fun n : ℕ ↦ cCoeff (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) n) =
        fun n : ℕ ↦ qPochhammer a (q : ℂ) n * qPochhammer b (q : ℂ) n /
          qPochhammer (q : ℂ) (q : ℂ) n :=
      funext (cCoeff_twoPhi0 (one_sub_qpow_succ_ne_zero hq0 hq1) a b)
    rw [heq]
    exact ((TauCeti.tendsto_qPochhammer hqnorm a).mul
      (TauCeti.tendsto_qPochhammer hqnorm b)).div (TauCeti.tendsto_qPochhammer hqnorm q) hqpi
  exact tendsto_nhds_unique hlim1 hlim2

end TwoPhi0Equation

/-! ### §10.2 Local Solutions $w_2, w_3, w_4$ and $q$-Kummer Resummations -/

section TwoPhi0Solutions

/-- Second solution $w_2(x) = K(e^{\pi i} q x) (a b x; q)_\infty
{}_2\phi_1(q/a, q/b; 0; q, a b x)$ near $x = 0$ (`L971–972`). -/
noncomputable def twoPhi0W2 (K : ℂ → ℂ) (a b q x : ℂ) : ℂ :=
  K (Complex.exp (Real.pi * Complex.I) * q * x) * qPochhammerInf (a * b * x) q *
    basicHypergeom ![q / a, q / b] ![0] q (a * b * x)

theorem twoPhi0W2_def (K : ℂ → ℂ) (a b q x : ℂ) : twoPhi0W2 K a b q x =
    K (Complex.exp (Real.pi * Complex.I) * q * x) * qPochhammerInf (a * b * x) q *
      basicHypergeom ![q / a, q / b] ![0] q (a * b * x) := by unfold twoPhi0W2; rfl

/-- Alternative ${}_1\phi_1$ form of $w_2(x)$ (`L973–974`):
$K(e^{\pi i} q x) (b q x; q)_\infty {}_1\phi_1(q/a; b q x; q, a q x)$. -/
noncomputable def twoPhi0W2Alt (K : ℂ → ℂ) (a b q x : ℂ) : ℂ :=
  K (Complex.exp (Real.pi * Complex.I) * q * x) * qPochhammerInf (b * q * x) q *
    phi11 (q / a) (b * q * x) q (a * q * x)

theorem twoPhi0W2Alt_def (K : ℂ → ℂ) (a b q x : ℂ) : twoPhi0W2Alt K a b q x =
    K (Complex.exp (Real.pi * Complex.I) * q * x) * qPochhammerInf (b * q * x) q *
      phi11 (q / a) (b * q * x) q (a * q * x) := by unfold twoPhi0W2Alt; rfl

/-- Solution $w_3(x) = x^{-\ln a / \ln q} {}_2\phi_1(a, 0; a q / b; q, q / (a b x))$ near
$x = \infty$ (`L979`). -/
noncomputable def twoPhi0W3 (a b q x : ℂ) : ℂ :=
  x ^ (-Complex.log a / Complex.log q) *
    basicHypergeom ![a, 0] ![a * q / b] q (q / (a * b * x))

theorem twoPhi0W3_def (a b q x : ℂ) : twoPhi0W3 a b q x =
    x ^ (-Complex.log a / Complex.log q) *
      basicHypergeom ![a, 0] ![a * q / b] q (q / (a * b * x)) := by unfold twoPhi0W3; rfl

/-- Solution $w_4(x) = x^{-\ln b / \ln q} {}_2\phi_1(b, 0; b q / a; q, q / (a b x))$ near
$x = \infty$ (`L980`). -/
noncomputable def twoPhi0W4 (a b q x : ℂ) : ℂ :=
  x ^ (-Complex.log b / Complex.log q) *
    basicHypergeom ![b, 0] ![b * q / a] q (q / (a * b * x))

theorem twoPhi0W4_def (a b q x : ℂ) : twoPhi0W4 a b q x =
    x ^ (-Complex.log b / Complex.log q) *
      basicHypergeom ![b, 0] ![b * q / a] q (q / (a * b * x)) := by unfold twoPhi0W4; rfl

private lemma phi21_zero_eq_tsum (α β q z : ℂ) : basicHypergeom ![α, β] ![0] q z =
    ∑' n : ℕ, qPochhammer α q n * qPochhammer β q n /
      qPochhammer q q n * z ^ n := by
  rw [QCalculus.basicHypergeom_def]; refine tsum_congr fun n ↦ ?_
  rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_two, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, TauCeti.qPochhammer_zero_left, mul_one,
    Nat.cast_one]; norm_num

private lemma summable_phi21_zero {α β q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    Summable fun n : ℕ ↦ qPochhammer α q n * qPochhammer β q n /
      qPochhammer q q n * z ^ n :=
  (QCalculus.summable_norm_phi21_term α β (c := 0) hq hz (fun _ ↦ by simp)).of_norm.congr
    fun _ ↦ by simp

private lemma twoPhi0_v1_satisfies_u_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b x : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hbx : ‖a * b * x‖ < q ^ 2) :
    qPochhammerInf (a * b * (x * (q : ℂ)⁻¹ ^ 2)) (q : ℂ) *
        basicHypergeom ![(q : ℂ) / a, (q : ℂ) / b] ![0] (q : ℂ)
          (a * b * (x * (q : ℂ)⁻¹ ^ 2)) -
      (1 - (a + b) * x / (q : ℂ)) *
        (qPochhammerInf (a * b * (x * (q : ℂ)⁻¹)) (q : ℂ) *
          basicHypergeom ![(q : ℂ) / a, (q : ℂ) / b] ![0] (q : ℂ)
            (a * b * (x * (q : ℂ)⁻¹))) -
      x * (1 - a * b * x / (q : ℂ)) *
        (qPochhammerInf (a * b * x) (q : ℂ) *
          basicHypergeom ![(q : ℂ) / a, (q : ℂ) / b] ![0] (q : ℂ) (a * b * x)) = 0 := by
  have hqnorm := q_norm_lt_one_h hq0 hq1
  have hq_ne := q_ne_zero_h hq0
  have hq_le1 : q ≤ 1 := hq1.le
  set u := a * b * x
  have hu0 : ‖u‖ < 1 := hbx.trans_le (pow_le_one₀ hq0.le hq_le1)
  have hu1 : ‖a * b * (x * (q : ℂ)⁻¹)‖ < 1 := by
    rw [show a * b * (x * (q : ℂ)⁻¹) = u / (q : ℂ) by dsimp only [u]; ring, norm_div,
      Complex.norm_real, Real.norm_of_nonneg hq0.le, div_lt_one hq0]
    exact hbx.trans_le (by nlinarith [hq0, hq1])
  have hu2 : ‖a * b * (x * (q : ℂ)⁻¹ ^ 2)‖ < 1 := by
    rw [show a * b * (x * (q : ℂ)⁻¹ ^ 2) = u / (q : ℂ) ^ 2 by dsimp only [u]; ring, norm_div,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le, div_lt_one (sq_pos_of_pos hq0)]
    exact hbx
  have hsh1 : qPochhammerInf (a * b * (x * (q : ℂ)⁻¹)) (q : ℂ) =
      (1 - u / (q : ℂ)) * qPochhammerInf u (q : ℂ) := by
    have h := TauCeti.qPochhammerInf_eq_mul_shift hqnorm (a * b * (x * (q : ℂ)⁻¹))
    rw [show a * b * (x * (q : ℂ)⁻¹) * (q : ℂ) = u by
        dsimp only [u]; field_simp [hq_ne]] at h
    simpa only [show a * b * (x * (q : ℂ)⁻¹) = u / (q : ℂ) by dsimp only [u]; ring] using h
  have hsh2 : qPochhammerInf (a * b * (x * (q : ℂ)⁻¹ ^ 2)) (q : ℂ) =
      (1 - u / (q : ℂ) ^ 2) * (1 - u / (q : ℂ)) * qPochhammerInf u (q : ℂ) := by
    have h := TauCeti.qPochhammerInf_eq_mul_shift hqnorm (a * b * (x * (q : ℂ)⁻¹ ^ 2))
    rw [show a * b * (x * (q : ℂ)⁻¹ ^ 2) * (q : ℂ) = a * b * (x * (q : ℂ)⁻¹) by
        field_simp [hq_ne], hsh1] at h
    simpa only [show a * b * (x * (q : ℂ)⁻¹ ^ 2) = u / (q : ℂ) ^ 2 by
      dsimp only [u]; ring, mul_assoc] using h
  let c : ℕ → ℂ := fun n ↦
    qPochhammer ((q : ℂ) / a) (q : ℂ) n * qPochhammer ((q : ℂ) / b) (q : ℂ) n /
      qPochhammer (q : ℂ) (q : ℂ) n
  have hϕ : ∀ t : ℂ,
      basicHypergeom ![(q : ℂ) / a, (q : ℂ) / b] ![0] (q : ℂ) (a * b * t) =
        ∑' n : ℕ, c n * (a * b * t) ^ n := fun t ↦ phi21_zero_eq_tsum _ _ _ _
  have hs0 : Summable fun n : ℕ ↦ c n * u ^ n := summable_phi21_zero hqnorm hu0
  have hs1 : Summable fun n : ℕ ↦ c n * (u / (q : ℂ)) ^ n :=
    (summable_phi21_zero (α := (q : ℂ) / a) (β := (q : ℂ) / b) hqnorm hu1).congr fun n ↦ by
      dsimp only [u]; rw [show a * b * (x * (q : ℂ)⁻¹) = a * b * x / (q : ℂ) by ring]
  have hs2 : Summable fun n : ℕ ↦ c n * (u / (q : ℂ) ^ 2) ^ n :=
    (summable_phi21_zero (α := (q : ℂ) / a) (β := (q : ℂ) / b) hqnorm hu2).congr fun n ↦ by
      dsimp only [u]; rw [show a * b * (x * (q : ℂ)⁻¹ ^ 2) = a * b * x / (q : ℂ) ^ 2 by ring]
  have hsum_id :
      (1 - u / (q : ℂ) ^ 2) * (∑' n : ℕ, c n * (u / (q : ℂ) ^ 2) ^ n) -
        (1 - (a + b) * x / (q : ℂ)) * (∑' n : ℕ, c n * (u / (q : ℂ)) ^ n) -
        x * (∑' n : ℕ, c n * u ^ n) = 0 := by
    have hsA : Summable fun n : ℕ ↦
        c n * (u / (q : ℂ) ^ 2) ^ n - c n * (u / (q : ℂ)) ^ n := hs2.sub hs1
    have hsB : Summable fun n : ℕ ↦
        -(u / (q : ℂ) ^ 2) * (c n * (u / (q : ℂ) ^ 2) ^ n) +
          ((a + b) * x / (q : ℂ)) * (c n * (u / (q : ℂ)) ^ n) - x * (c n * u ^ n) :=
      ((hs2.mul_left _).add (hs1.mul_left _)).sub (hs0.mul_left _)
    have hsplit1 :
        (1 - u / (q : ℂ) ^ 2) * (∑' n : ℕ, c n * (u / (q : ℂ) ^ 2) ^ n) -
          (1 - (a + b) * x / (q : ℂ)) * (∑' n : ℕ, c n * (u / (q : ℂ)) ^ n) -
          x * (∑' n : ℕ, c n * u ^ n) =
          (∑' n : ℕ, (c n * (u / (q : ℂ) ^ 2) ^ n - c n * (u / (q : ℂ)) ^ n)) +
            ∑' n : ℕ, (-(u / (q : ℂ) ^ 2) * (c n * (u / (q : ℂ) ^ 2) ^ n) +
              ((a + b) * x / (q : ℂ)) * (c n * (u / (q : ℂ)) ^ n) - x * (c n * u ^ n)) := by
      rw [← hs2.tsum_mul_left, ← hs1.tsum_mul_left, ← hs0.tsum_mul_left,
        ← (hs2.mul_left (1 - u / (q : ℂ) ^ 2)).tsum_sub
          (hs1.mul_left (1 - (a + b) * x / (q : ℂ))),
        ← ((hs2.mul_left (1 - u / (q : ℂ) ^ 2)).sub
          (hs1.mul_left (1 - (a + b) * x / (q : ℂ)))).tsum_sub (hs0.mul_left x),
        ← hsA.tsum_add hsB]
      refine tsum_congr fun n ↦ by ring
    have hshift1 : (∑' n : ℕ, (c n * (u / (q : ℂ) ^ 2) ^ n - c n * (u / (q : ℂ)) ^ n)) =
        ∑' n : ℕ, (c (n + 1) * (u / (q : ℂ) ^ 2) ^ (n + 1) -
          c (n + 1) * (u / (q : ℂ)) ^ (n + 1)) := by
      rw [hsA.tsum_eq_zero_add]; simp only [pow_zero, mul_one, sub_self, zero_add]
    rw [hsplit1, hshift1]
    have hsA' := hsA.comp_injective Nat.succ_injective
    rw [show (∑' n : ℕ, (c (n + 1) * (u / (q : ℂ) ^ 2) ^ (n + 1) -
        c (n + 1) * (u / (q : ℂ)) ^ (n + 1))) = ∑' n : ℕ,
        ((fun n : ℕ ↦ c n * (u / (q : ℂ) ^ 2) ^ n - c n * (u / (q : ℂ)) ^ n) ∘ Nat.succ) n
        from rfl, ← hsA'.tsum_add hsB, ← tsum_zero]
    refine tsum_congr fun n ↦ ?_
    change c (n + 1) * (u / (q : ℂ) ^ 2) ^ (n + 1) - c (n + 1) * (u / (q : ℂ)) ^ (n + 1) +
      (-(u / (q : ℂ) ^ 2) * (c n * (u / (q : ℂ) ^ 2) ^ n) +
        ((a + b) * x / (q : ℂ)) * (c n * (u / (q : ℂ)) ^ n) - x * (c n * u ^ n)) = 0
    have hcn1 : c (n + 1) = c n * (1 - (q : ℂ) ^ (n + 1) / a) * (1 - (q : ℂ) ^ (n + 1) / b) /
        (1 - (q : ℂ) ^ (n + 1)) := by
      dsimp only [c]
      rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ _ _ n,
        ← pow_succ' (q : ℂ) n]
      field_simp [one_sub_qpow_succ_ne_zero hq0 hq1 n]; ring
    rw [hcn1, div_pow, div_pow, pow_succ u n, ← pow_mul (q : ℂ) 2 (n + 1)]
    have hqn_ne : (q : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ hq_ne
    have hqn0_ne : (q : ℂ) ^ n ≠ 0 := pow_ne_zero _ hq_ne
    have h1q_ne : 1 - (q : ℂ) ^ (n + 1) ≠ 0 := one_sub_qpow_succ_ne_zero hq0 hq1 n
    have h1q' : 1 - (q : ℂ) ^ n * (q : ℂ) ≠ 0 := by rw [← pow_succ]; exact h1q_ne
    dsimp only [u]
    rw [div_pow, div_pow, ← pow_mul (q : ℂ) 2 n,
      show (q : ℂ) ^ (2 * (n + 1)) = (q : ℂ) ^ (n + 1) * (q : ℂ) ^ (n + 1) by
        rw [← pow_add, two_mul],
      show (q : ℂ) ^ (2 * n) = (q : ℂ) ^ n * (q : ℂ) ^ n by rw [← pow_add, two_mul],
      pow_succ (q : ℂ) n]
    field_simp [ha, hb, hq_ne, hqn_ne, hqn0_ne, h1q_ne, h1q']; ring
  rw [hsh2, hsh1, hϕ x, hϕ (x * (q : ℂ)⁻¹), hϕ (x * (q : ℂ)⁻¹ ^ 2),
    show a * b * (x * (q : ℂ)⁻¹ ^ 2) = u / (q : ℂ) ^ 2 by dsimp only [u]; ring,
    show a * b * (x * (q : ℂ)⁻¹) = u / (q : ℂ) by dsimp only [u]; ring,
    show a * b * x = u by rfl]
  have hfac :
      (1 - u / (q : ℂ) ^ 2) * (1 - u / (q : ℂ)) * qPochhammerInf u (q : ℂ) *
          (∑' n : ℕ, c n * (u / (q : ℂ) ^ 2) ^ n) -
        (1 - (a + b) * x / (q : ℂ)) * ((1 - u / (q : ℂ)) * qPochhammerInf u (q : ℂ) *
          (∑' n : ℕ, c n * (u / (q : ℂ)) ^ n)) -
        x * (1 - u / (q : ℂ)) * (qPochhammerInf u (q : ℂ) * ∑' n : ℕ, c n * u ^ n) =
      (1 - u / (q : ℂ)) * qPochhammerInf u (q : ℂ) *
        ((1 - u / (q : ℂ) ^ 2) * (∑' n : ℕ, c n * (u / (q : ℂ) ^ 2) ^ n) -
          (1 - (a + b) * x / (q : ℂ)) * (∑' n : ℕ, c n * (u / (q : ℂ)) ^ n) -
          x * ∑' n : ℕ, c n * u ^ n) := by ring
  rw [hfac, hsum_id, mul_zero]

private lemma phi11_eq_tsum (α β q z : ℂ) : phi11 α β q z =
    ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n.choose 2) * qPochhammer α q n /
      (qPochhammer q q n * qPochhammer β q n) * z ^ n := by
  rw [QCalculus.phi11_def, QCalculus.basicHypergeom_def]; refine tsum_congr fun n ↦ ?_
  rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_one, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Nat.cast_one, show ((1 : ℤ) + 1 - 1) = 1 by omega, zpow_one]
  ring

private lemma twoPhi0_v2_eq_tsum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b x : ℂ}
    (hbq : ∀ k : ℕ, b * (q : ℂ) * x * (q : ℂ) ^ k ≠ 1) :
    qPochhammerInf (b * (q : ℂ) * x) (q : ℂ) *
        phi11 ((q : ℂ) / a) (b * (q : ℂ) * x) (q : ℂ) (a * (q : ℂ) * x) =
      ∑' n : ℕ, (-1 : ℂ) ^ n * (q : ℂ) ^ (n.choose 2) *
        qPochhammer ((q : ℂ) / a) (q : ℂ) n / qPochhammer (q : ℂ) (q : ℂ) n *
        (a * (q : ℂ) * x) ^ n * qPochhammerInf (b * (q : ℂ) * x * (q : ℂ) ^ n) (q : ℂ) := by
  rw [phi11_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul (q_norm_lt_one_h hq0 hq1)
    (b * (q : ℂ) * x) n
  have hne : qPochhammer (b * (q : ℂ) * x) (q : ℂ) n ≠ 0 := by
    rw [TauCeti.qPochhammer_def]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ sub_ne_zero.mpr (hbq k).symm
  rw [hfac]; field_simp [hne]

private lemma summable_twoPhi0_v2 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a b x : ℂ) :
    Summable fun n : ℕ ↦ (-1 : ℂ) ^ n * (q : ℂ) ^ (n.choose 2) *
      qPochhammer ((q : ℂ) / a) (q : ℂ) n / qPochhammer (q : ℂ) (q : ℂ) n *
      (a * (q : ℂ) * x) ^ n * qPochhammerInf (b * (q : ℂ) * x * (q : ℂ) ^ n) (q : ℂ) := by
  have hqnorm := q_norm_lt_one_h hq0 hq1
  let C : ℝ := Real.exp (‖(q : ℂ) / a‖ / (1 - q)) *
    ((1 + ‖b * (q : ℂ) * x‖) * Real.exp (‖b * (q : ℂ) * x‖ / (1 - q)))
  refine ((QCalculus.summable_norm_euler_qPochhammerInf hqnorm (a * (q : ℂ) * x)).mul_left C
    |>.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_).of_norm
  have h1 := QCalculus.norm_qPochhammer_le_exp ((q : ℂ) / a) hqnorm n
  have hqp : ‖b * (q : ℂ) * x * (q : ℂ) ^ n‖ ≤ ‖b * (q : ℂ) * x‖ := by
    rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) hqnorm.le)
  have h2 : ‖qPochhammerInf (b * (q : ℂ) * x * (q : ℂ) ^ n) (q : ℂ)‖ ≤
      (1 + ‖b * (q : ℂ) * x‖) * Real.exp (‖b * (q : ℂ) * x‖ / (1 - q)) := by
    refine (TauCeti.norm_qPochhammerInf_le hqnorm (b * (q : ℂ) * x * (q : ℂ) ^ n)).trans ?_
    rw [show ‖(q : ℂ)‖ = q from by simp [Real.norm_of_nonneg hq0.le]]
    have hsub : ‖1 - b * (q : ℂ) * x * (q : ℂ) ^ n‖ ≤ 1 + ‖b * (q : ℂ) * x‖ := by
      calc ‖1 - b * (q : ℂ) * x * (q : ℂ) ^ n‖
          ≤ ‖(1 : ℂ)‖ + ‖b * (q : ℂ) * x * (q : ℂ) ^ n‖ := norm_sub_le _ _
        _ ≤ 1 + ‖b * (q : ℂ) * x‖ := by rw [norm_one]; linarith
    refine mul_le_mul hsub
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        ((mul_le_of_le_one_left (norm_nonneg _) hq1.le).trans hqp) (sub_pos.mpr hq1).le))
      (Real.exp_nonneg _) (by positivity)
  rw [show ‖(q : ℂ)‖ = q from by simp [Real.norm_of_nonneg hq0.le]] at h1
  have hrew : ‖(-1 : ℂ) ^ n * (q : ℂ) ^ (n.choose 2) *
      qPochhammer ((q : ℂ) / a) (q : ℂ) n / qPochhammer (q : ℂ) (q : ℂ) n *
      (a * (q : ℂ) * x) ^ n * qPochhammerInf (b * (q : ℂ) * x * (q : ℂ) ^ n) (q : ℂ)‖ =
      (‖qPochhammer ((q : ℂ) / a) (q : ℂ) n‖ *
        ‖qPochhammerInf (b * (q : ℂ) * x * (q : ℂ) ^ n) (q : ℂ)‖) *
        ‖(-1 : ℂ) ^ n * (q : ℂ) ^ n.choose 2 * (a * (q : ℂ) * x) ^ n /
          qPochhammer (q : ℂ) (q : ℂ) n‖ := by
    simp only [norm_div, norm_mul]; ring
  rw [hrew]; dsimp only [C]; gcongr

private lemma twoPhi0_v2_satisfies_u_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b x : ℂ}
    (ha : a ≠ 0) (hbq : ∀ k : ℤ, k ≤ 1 → b * x ≠ (q : ℂ) ^ k) :
    qPochhammerInf (b * (q : ℂ) * (x * (q : ℂ)⁻¹ ^ 2)) (q : ℂ) *
        phi11 ((q : ℂ) / a) (b * (q : ℂ) * (x * (q : ℂ)⁻¹ ^ 2)) (q : ℂ)
          (a * (q : ℂ) * (x * (q : ℂ)⁻¹ ^ 2)) -
      (1 - (a + b) * x / (q : ℂ)) *
        (qPochhammerInf (b * (q : ℂ) * (x * (q : ℂ)⁻¹)) (q : ℂ) *
          phi11 ((q : ℂ) / a) (b * (q : ℂ) * (x * (q : ℂ)⁻¹)) (q : ℂ)
            (a * (q : ℂ) * (x * (q : ℂ)⁻¹))) -
      x * (1 - a * b * x / (q : ℂ)) *
        (qPochhammerInf (b * (q : ℂ) * x) (q : ℂ) *
          phi11 ((q : ℂ) / a) (b * (q : ℂ) * x) (q : ℂ) (a * (q : ℂ) * x)) = 0 := by
  have hqnorm := q_norm_lt_one_h hq0 hq1
  have hq_ne := q_ne_zero_h hq0
  have h0 : ∀ k : ℕ, b * (q : ℂ) * x * (q : ℂ) ^ k ≠ 1 := fun k hk ↦ by
    apply hbq (-(k + 1 : ℤ)) (by omega)
    rw [zpow_neg, ← Nat.cast_add_one k, zpow_natCast, pow_succ']
    field_simp [hq_ne, pow_ne_zero k hq_ne] at hk ⊢; linear_combination hk
  have h1 : ∀ k : ℕ,
      b * (q : ℂ) * (x * (q : ℂ)⁻¹) * (q : ℂ) ^ k ≠ 1 := fun k hk ↦ by
    apply hbq (-(k : ℤ)) (by omega)
    rw [zpow_neg, zpow_natCast]
    field_simp [hq_ne, pow_ne_zero k hq_ne] at hk ⊢; linear_combination hk
  have h2 : ∀ k : ℕ,
      b * (q : ℂ) * (x * (q : ℂ)⁻¹ ^ 2) * (q : ℂ) ^ k ≠ 1 := fun k hk ↦ by
    apply hbq (1 - (k : ℤ)) (by omega)
    rw [zpow_sub₀ hq_ne, zpow_one, zpow_natCast]
    field_simp [hq_ne, pow_ne_zero k hq_ne] at hk ⊢; linear_combination hk
  let T : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ n * (q : ℂ) ^ (n.choose 2) *
    qPochhammer ((q : ℂ) / a) (q : ℂ) n / qPochhammer (q : ℂ) (q : ℂ) n *
    (a * (q : ℂ) * x) ^ n * qPochhammerInf (b * (q : ℂ) * x * (q : ℂ) ^ n) (q : ℂ)
  have hT_sum : Summable T := summable_twoPhi0_v2 hq0 hq1 a b x
  have hv0 := twoPhi0_v2_eq_tsum (a := a) hq0 hq1 h0
  have hzm : ∀ k : ℕ, (q : ℂ) ^ (-(k : ℤ)) = ((q : ℂ) ^ k)⁻¹ := fun k ↦ by
    rw [zpow_neg, zpow_natCast]
  have hz2 : ∀ k : ℕ,
      (q : ℂ) ^ (-(2 * k : ℤ)) = ((q : ℂ) ^ k * (q : ℂ) ^ k)⁻¹ := fun k ↦ by
    rw [zpow_neg]; norm_cast; rw [two_mul, pow_add]
  have hzsub : ∀ k : ℕ,
      (q : ℂ) ^ (-(k : ℤ) - 1) = ((q : ℂ) ^ k * (q : ℂ))⁻¹ := fun k ↦ by
    rw [zpow_sub₀ hq_ne, zpow_neg, zpow_one, zpow_natCast]
    field_simp [hq_ne, pow_ne_zero k hq_ne]
  have hT1_term : ∀ n : ℕ,
      (-1 : ℂ) ^ n * (q : ℂ) ^ (n.choose 2) * qPochhammer ((q : ℂ) / a) (q : ℂ) n /
        qPochhammer (q : ℂ) (q : ℂ) n * (a * (q : ℂ) * (x * (q : ℂ)⁻¹)) ^ n *
        qPochhammerInf (b * (q : ℂ) * (x * (q : ℂ)⁻¹) * (q : ℂ) ^ n) (q : ℂ) =
      ((q : ℂ) ^ (-(n : ℤ)) - b * x) * T n := fun n ↦ by
    have hsh := TauCeti.qPochhammerInf_eq_mul_shift hqnorm (b * x * (q : ℂ) ^ n)
    rw [show b * x * (q : ℂ) ^ n * (q : ℂ) = b * (q : ℂ) * x * (q : ℂ) ^ n by ring] at hsh
    have hqn_ne : (q : ℂ) ^ n ≠ 0 := pow_ne_zero n hq_ne
    rw [show b * (q : ℂ) * (x * (q : ℂ)⁻¹) * (q : ℂ) ^ n = b * x * (q : ℂ) ^ n by
        field_simp [hq_ne], hsh,
      show (a * (q : ℂ) * (x * (q : ℂ)⁻¹)) ^ n =
        (q : ℂ) ^ (-(n : ℤ)) * (a * (q : ℂ) * x) ^ n by
        rw [hzm n, mul_pow, mul_pow, mul_pow, inv_pow]; field_simp [hqn_ne]; ring]
    dsimp only [T]; rw [hzm n]; field_simp [hqn_ne]
  have hT2_term : ∀ n : ℕ,
      (-1 : ℂ) ^ n * (q : ℂ) ^ (n.choose 2) * qPochhammer ((q : ℂ) / a) (q : ℂ) n /
        qPochhammer (q : ℂ) (q : ℂ) n * (a * (q : ℂ) * (x * (q : ℂ)⁻¹ ^ 2)) ^ n *
        qPochhammerInf (b * (q : ℂ) * (x * (q : ℂ)⁻¹ ^ 2) * (q : ℂ) ^ n) (q : ℂ) =
      ((q : ℂ) ^ (-(2 * n : ℤ)) -
        b * x * ((q : ℂ) ^ (-(n : ℤ)) + (q : ℂ) ^ (-(n : ℤ) - 1)) +
        b ^ 2 * x ^ 2 * (q : ℂ)⁻¹) * T n := fun n ↦ by
    have hsh1 := TauCeti.qPochhammerInf_eq_mul_shift hqnorm (b * x * (q : ℂ) ^ (-(1 : ℤ) + n))
    have hsh2 := TauCeti.qPochhammerInf_eq_mul_shift hqnorm (b * x * (q : ℂ) ^ n)
    rw [show b * x * (q : ℂ) ^ (-(1 : ℤ) + n) * (q : ℂ) = b * x * (q : ℂ) ^ n by
        rw [zpow_add₀ hq_ne, zpow_neg_one, zpow_natCast]; field_simp [hq_ne]] at hsh1
    rw [show b * x * (q : ℂ) ^ n * (q : ℂ) = b * (q : ℂ) * x * (q : ℂ) ^ n by ring] at hsh2
    have hqn_ne : (q : ℂ) ^ n ≠ 0 := pow_ne_zero n hq_ne
    rw [show b * (q : ℂ) * (x * (q : ℂ)⁻¹ ^ 2) * (q : ℂ) ^ n =
          b * x * (q : ℂ) ^ (-(1 : ℤ) + n) by
        rw [zpow_add₀ hq_ne, zpow_neg_one, zpow_natCast]; field_simp [hq_ne],
      hsh1, hsh2,
      show (a * (q : ℂ) * (x * (q : ℂ)⁻¹ ^ 2)) ^ n =
        (q : ℂ) ^ (-(2 * n : ℤ)) * (a * (q : ℂ) * x) ^ n by
        rw [hz2 n, mul_pow, mul_pow, mul_pow, inv_pow, inv_pow, ← pow_mul, two_mul,
          pow_add]; field_simp [hqn_ne]; ring]
    rw [hz2 n, hzm n, hzsub n, zpow_add₀ hq_ne, zpow_neg_one, zpow_natCast]
    dsimp only [T]; field_simp [hq_ne, hqn_ne]; ring
  have hs1 : Summable fun n : ℕ ↦ ((q : ℂ) ^ (-(n : ℤ)) - b * x) * T n :=
    (summable_twoPhi0_v2 hq0 hq1 a b (x * (q : ℂ)⁻¹)).congr hT1_term
  have hs2 : Summable fun n : ℕ ↦
      ((q : ℂ) ^ (-(2 * n : ℤ)) -
        b * x * ((q : ℂ) ^ (-(n : ℤ)) + (q : ℂ) ^ (-(n : ℤ) - 1)) +
        b ^ 2 * x ^ 2 * (q : ℂ)⁻¹) * T n :=
    (summable_twoPhi0_v2 hq0 hq1 a b (x * (q : ℂ)⁻¹ ^ 2)).congr hT2_term
  have hv1 : qPochhammerInf (b * (q : ℂ) * (x * (q : ℂ)⁻¹)) (q : ℂ) *
      phi11 ((q : ℂ) / a) (b * (q : ℂ) * (x * (q : ℂ)⁻¹)) (q : ℂ)
        (a * (q : ℂ) * (x * (q : ℂ)⁻¹)) =
      ∑' n : ℕ, ((q : ℂ) ^ (-(n : ℤ)) - b * x) * T n := by
    rw [twoPhi0_v2_eq_tsum (a := a) hq0 hq1 h1]; exact tsum_congr hT1_term
  have hv2 : qPochhammerInf (b * (q : ℂ) * (x * (q : ℂ)⁻¹ ^ 2)) (q : ℂ) *
      phi11 ((q : ℂ) / a) (b * (q : ℂ) * (x * (q : ℂ)⁻¹ ^ 2)) (q : ℂ)
        (a * (q : ℂ) * (x * (q : ℂ)⁻¹ ^ 2)) =
      ∑' n : ℕ, ((q : ℂ) ^ (-(2 * n : ℤ)) - b * x * ((q : ℂ) ^ (-(n : ℤ)) +
        (q : ℂ) ^ (-(n : ℤ) - 1)) + b ^ 2 * x ^ 2 * (q : ℂ)⁻¹) * T n := by
    rw [twoPhi0_v2_eq_tsum (a := a) hq0 hq1 h2]; exact tsum_congr hT2_term
  have hqT : Summable fun n : ℕ ↦ (q : ℂ) ^ (-(n : ℤ)) * T n :=
    (hs1.add (hT_sum.mul_left (b * x))).congr fun n ↦ by ring
  have hsB : Summable fun n : ℕ ↦
      (a * (q : ℂ) ^ (-(n : ℤ) - 1) - 1) * x * T n :=
    ((hqT.mul_left (a * (q : ℂ)⁻¹ * x)).add (hT_sum.mul_left (-x))).congr fun n ↦ by
      rw [zpow_sub₀ hq_ne, zpow_one]; ring
  have hsA : Summable fun n : ℕ ↦
      (((q : ℂ) ^ (-(2 * n : ℤ)) - (q : ℂ) ^ (-(n : ℤ))) -
        b * ((q : ℂ) ^ (-(n : ℤ)) - 1) * x) * T n := by
    refine ((hs2.sub (hs1.mul_left (1 - (a + b) * x / (q : ℂ)))).sub
      (hT_sum.mul_left (x * (1 - a * b * x / (q : ℂ))))).sub hsB |>.congr fun n ↦ ?_
    have hqn_ne : (q : ℂ) ^ n ≠ 0 := pow_ne_zero n hq_ne
    rw [hz2 n, hzm n, hzsub n]
    field_simp [hq_ne, hqn_ne]; ring
  have htel : ∀ n : ℕ,
      (((q : ℂ) ^ (-(2 * (n + 1 : ℕ) : ℤ)) - (q : ℂ) ^ (-((n + 1 : ℕ) : ℤ))) -
        b * ((q : ℂ) ^ (-((n + 1 : ℕ) : ℤ)) - 1) * x) * T (n + 1) =
      -(a * (q : ℂ) ^ (-(n : ℤ) - 1) - 1) * x * T n := fun n ↦ by
    have hsh := TauCeti.qPochhammerInf_eq_mul_shift hqnorm (b * (q : ℂ) * x * (q : ℂ) ^ n)
    rw [show b * (q : ℂ) * x * (q : ℂ) ^ n * (q : ℂ) =
        b * (q : ℂ) * x * (q : ℂ) ^ (n + 1) by rw [pow_succ']; ring] at hsh
    have hqn_ne : (q : ℂ) ^ n ≠ 0 := pow_ne_zero n hq_ne
    have h1q_ne : 1 - (q : ℂ) ^ (n + 1) ≠ 0 := one_sub_qpow_succ_ne_zero hq0 hq1 n
    have hfac :
        ((q : ℂ) ^ (-(2 * (n + 1 : ℕ) : ℤ)) - (q : ℂ) ^ (-((n + 1 : ℕ) : ℤ)) -
          b * ((q : ℂ) ^ (-((n + 1 : ℕ) : ℤ)) - 1) * x) =
        (1 - (q : ℂ) ^ (n + 1)) * (1 - b * (q : ℂ) * x * (q : ℂ) ^ n) *
          (q : ℂ) ^ (-(2 * (n + 1 : ℕ) : ℤ)) := by
      rw [hz2 (n + 1), hzm (n + 1), pow_succ (q : ℂ) n]
      field_simp [hq_ne, hqn_ne]
    rw [hfac, hz2 (n + 1), hzsub n]
    dsimp only [T]
    rw [hsh, Nat.choose_succ_succ, Nat.choose_one_right, pow_add (q : ℂ) n,
      pow_succ (-1 : ℂ) n, pow_succ (a * (q : ℂ) * x) n,
      TauCeti.qPochhammer_succ _ _ n, TauCeti.qPochhammer_succ (q : ℂ) (q : ℂ) n,
      ← pow_succ' (q : ℂ) n]
    have h1q1 : 1 - (q : ℂ) ^ n * (q : ℂ) ^ 1 ≠ 0 := by rw [← pow_add]; exact h1q_ne
    have h1q' : 1 - (q : ℂ) * (q : ℂ) ^ n ≠ 0 := by rw [← pow_succ']; exact h1q_ne
    have h1q'' : 1 - (q : ℂ) ^ n * (q : ℂ) ≠ 0 := by rw [← pow_succ]; exact h1q_ne
    have hqp_ne : qPochhammer (q : ℂ) (q : ℂ) n ≠ 0 := by
      rw [TauCeti.qPochhammer_def]
      exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ by
        rw [← pow_succ']; exact one_sub_qpow_succ_ne_zero hq0 hq1 k
    have hden_ne : -((q : ℂ) * (q : ℂ) ^ n * qPochhammer (q : ℂ) (q : ℂ) n) +
        qPochhammer (q : ℂ) (q : ℂ) n ≠ 0 := by
      rw [show -((q : ℂ) * (q : ℂ) ^ n * qPochhammer (q : ℂ) (q : ℂ) n) +
          qPochhammer (q : ℂ) (q : ℂ) n =
          qPochhammer (q : ℂ) (q : ℂ) n * (1 - (q : ℂ) * (q : ℂ) ^ n) by ring]
      exact mul_ne_zero hqp_ne h1q'
    rw [pow_succ (q : ℂ) n]
    field_simp [ha, hq_ne, hqn_ne, h1q_ne, h1q1, h1q', h1q'', hqp_ne, hden_ne]; ring
  rw [hv2, hv1, hv0]
  calc (∑' n : ℕ, ((q : ℂ) ^ (-(2 * n : ℤ)) - b * x * ((q : ℂ) ^ (-(n : ℤ)) +
          (q : ℂ) ^ (-(n : ℤ) - 1)) + b ^ 2 * x ^ 2 * (q : ℂ)⁻¹) * T n) -
        (1 - (a + b) * x / (q : ℂ)) * (∑' n : ℕ, ((q : ℂ) ^ (-(n : ℤ)) - b * x) * T n) -
        x * (1 - a * b * x / (q : ℂ)) * (∑' n : ℕ, T n)
      = (∑' n : ℕ, (((q : ℂ) ^ (-(2 * n : ℤ)) - (q : ℂ) ^ (-(n : ℤ))) -
          b * ((q : ℂ) ^ (-(n : ℤ)) - 1) * x) * T n) +
          ∑' n : ℕ, (a * (q : ℂ) ^ (-(n : ℤ) - 1) - 1) * x * T n := by
          rw [← hs1.tsum_mul_left, ← hT_sum.tsum_mul_left,
            ← hs2.tsum_sub (hs1.mul_left (1 - (a + b) * x / (q : ℂ))),
            ← (hs2.sub (hs1.mul_left (1 - (a + b) * x / (q : ℂ)))).tsum_sub
              (hT_sum.mul_left (x * (1 - a * b * x / (q : ℂ)))),
            ← hsA.tsum_add hsB]
          refine tsum_congr fun n ↦ ?_
          have hqn_ne : (q : ℂ) ^ n ≠ 0 := pow_ne_zero n hq_ne
          rw [hz2 n, hzm n, hzsub n]
          field_simp [hq_ne, hqn_ne]; ring
    _ = (∑' n : ℕ,
          (((q : ℂ) ^ (-(2 * (n + 1 : ℕ) : ℤ)) - (q : ℂ) ^ (-((n + 1 : ℕ) : ℤ))) -
          b * ((q : ℂ) ^ (-((n + 1 : ℕ) : ℤ)) - 1) * x) * T (n + 1)) +
          ∑' n : ℕ, (a * (q : ℂ) ^ (-(n : ℤ) - 1) - 1) * x * T n := by
          rw [hsA.tsum_eq_zero_add]; simp only [Nat.cast_zero, mul_zero, neg_zero, zpow_zero,
            sub_self, zero_mul, zero_add]
    _ = 0 := by
          have hsA' := hsA.comp_injective Nat.succ_injective
          rw [show (∑' n : ℕ, (((q : ℂ) ^ (-(2 * (n + 1 : ℕ) : ℤ)) -
              (q : ℂ) ^ (-((n + 1 : ℕ) : ℤ))) -
              b * ((q : ℂ) ^ (-((n + 1 : ℕ) : ℤ)) - 1) * x) * T (n + 1)) =
              ∑' n : ℕ, ((fun n : ℕ ↦
                (((q : ℂ) ^ (-(2 * n : ℤ)) - (q : ℂ) ^ (-(n : ℤ))) -
                b * ((q : ℂ) ^ (-(n : ℤ)) - 1) * x) * T n) ∘ Nat.succ) n from rfl,
            ← hsA'.tsum_add hsB, ← tsum_zero]
          refine tsum_congr fun n ↦ ?_
          change (((q : ℂ) ^ (-(2 * (n + 1 : ℕ) : ℤ)) -
              (q : ℂ) ^ (-((n + 1 : ℕ) : ℤ))) -
              b * ((q : ℂ) ^ (-((n + 1 : ℕ) : ℤ)) - 1) * x) * T (n + 1) +
            (a * (q : ℂ) ^ (-(n : ℤ) - 1) - 1) * x * T n = 0
          rw [htel n]; ring

private lemma twoPhi0_secondsol_factor {q : ℝ} (hq0 : 0 < q) (_hq1 : q < 1)
    {K : ℂ → ℂ} (hK : ∀ t : ℂ, t ≠ 0 → K ((q : ℂ) * t) = t * K t) {a b : ℂ}
    {v : ℂ → ℂ} {x : ℂ} (hx : x ≠ 0)
    (hv : v (x * (q : ℂ)⁻¹ ^ 2) - (1 - (a + b) * x / (q : ℂ)) * v (x * (q : ℂ)⁻¹) -
      x * (1 - a * b * x / (q : ℂ)) * v x = 0) :
    x * (K (Complex.exp (Real.pi * Complex.I) * (q : ℂ) * (x * (q : ℂ)⁻¹ ^ 2)) *
        v (x * (q : ℂ)⁻¹ ^ 2)) +
      ((q : ℂ) - (a + b) * x) * (K (Complex.exp (Real.pi * Complex.I) * (q : ℂ) *
        (x * (q : ℂ)⁻¹)) * v (x * (q : ℂ)⁻¹)) -
      ((q : ℂ) - a * b * x) *
        (K (Complex.exp (Real.pi * Complex.I) * (q : ℂ) * x) * v x) = 0 := by
  have hq_ne := q_ne_zero_h hq0
  have hexp : Complex.exp (Real.pi * Complex.I) = -1 := Complex.exp_pi_mul_I
  have hK1 : K (Complex.exp (Real.pi * Complex.I) * (q : ℂ) * (x * (q : ℂ)⁻¹)) =
      -x⁻¹ * K (Complex.exp (Real.pi * Complex.I) * (q : ℂ) * x) := by
    have h := hK (Complex.exp (Real.pi * Complex.I) * x) (by rw [hexp]; simp [hx])
    rw [show (q : ℂ) * (Complex.exp (Real.pi * Complex.I) * x) =
        Complex.exp (Real.pi * Complex.I) * (q : ℂ) * x by ring] at h
    rw [show Complex.exp (Real.pi * Complex.I) * (q : ℂ) * (x * (q : ℂ)⁻¹) =
        Complex.exp (Real.pi * Complex.I) * x by field_simp [hq_ne], h, hexp]
    field_simp [hx]
  have hK2 : K (Complex.exp (Real.pi * Complex.I) * (q : ℂ) * (x * (q : ℂ)⁻¹ ^ 2)) =
      (q : ℂ) * x⁻¹ ^ 2 * K (Complex.exp (Real.pi * Complex.I) * (q : ℂ) * x) := by
    have h := hK (Complex.exp (Real.pi * Complex.I) * (x * (q : ℂ)⁻¹))
      (by rw [hexp]; simp [hx, hq_ne])
    rw [show (q : ℂ) * (Complex.exp (Real.pi * Complex.I) * (x * (q : ℂ)⁻¹)) =
        Complex.exp (Real.pi * Complex.I) * (q : ℂ) * (x * (q : ℂ)⁻¹) by ring] at h
    have hK2' : K (Complex.exp (Real.pi * Complex.I) * (x * (q : ℂ)⁻¹)) =
        (Complex.exp (Real.pi * Complex.I) * (x * (q : ℂ)⁻¹))⁻¹ *
          K (Complex.exp (Real.pi * Complex.I) * (q : ℂ) * (x * (q : ℂ)⁻¹)) := by
      rw [h]; field_simp [hx, hq_ne]
    rw [show Complex.exp (Real.pi * Complex.I) * (q : ℂ) * (x * (q : ℂ)⁻¹ ^ 2) =
        Complex.exp (Real.pi * Complex.I) * (x * (q : ℂ)⁻¹) by field_simp [hq_ne],
      hK2', hK1, hexp]
    field_simp [hx, hq_ne]
  rw [hK1, hK2]
  calc x * ((q : ℂ) * x⁻¹ ^ 2 * K (Complex.exp (Real.pi * Complex.I) * (q : ℂ) * x) *
          v (x * (q : ℂ)⁻¹ ^ 2)) +
        ((q : ℂ) - (a + b) * x) *
          (-x⁻¹ * K (Complex.exp (Real.pi * Complex.I) * (q : ℂ) * x) *
            v (x * (q : ℂ)⁻¹)) -
        ((q : ℂ) - a * b * x) * (K (Complex.exp (Real.pi * Complex.I) * (q : ℂ) * x) * v x)
      = (q : ℂ) * x⁻¹ * K (Complex.exp (Real.pi * Complex.I) * (q : ℂ) * x) *
          (v (x * (q : ℂ)⁻¹ ^ 2) - (1 - (a + b) * x / (q : ℂ)) * v (x * (q : ℂ)⁻¹) -
            x * (1 - a * b * x / (q : ℂ)) * v x) := by field_simp [hx, hq_ne]; ring
    _ = 0 := by rw [hv, mul_zero]

/-- `twoPhi0W2` solves `\eqref{2phi0diffeq}` for any kernel $K$ satisfying $K(qt) = t K(t)$
(e.g. `kappaE q` or `kappaTheta q`) when $\lVert a b x \rVert < q^2$ and $x \ne 0$. -/
theorem twoPhi0W2_satisfies_q_difference {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {K : ℂ → ℂ}
    (hK : ∀ t : ℂ, t ≠ 0 → K ((q : ℂ) * t) = t * K t)
    {a b x : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hx : x ≠ 0) (hbx : ‖a * b * x‖ < q ^ 2) :
    x * twoPhi0W2 K a b (q : ℂ) (x * (q : ℂ)⁻¹ ^ 2) +
      ((q : ℂ) - (a + b) * x) * twoPhi0W2 K a b (q : ℂ) (x * (q : ℂ)⁻¹) -
      ((q : ℂ) - a * b * x) * twoPhi0W2 K a b (q : ℂ) x = 0 := by
  simpa only [twoPhi0W2_def, mul_assoc] using
    twoPhi0_secondsol_factor (a := a) (b := b)
      (v := fun t ↦ qPochhammerInf (a * b * t) (q : ℂ) *
        basicHypergeom ![(q : ℂ) / a, (q : ℂ) / b] ![0] (q : ℂ) (a * b * t))
      hq0 hq1 hK hx (twoPhi0_v1_satisfies_u_eq hq0 hq1 ha hb hbx)

/-- `twoPhi0W2Alt` solves `\eqref{2phi0diffeq}` for any kernel $K$ satisfying $K(qt) = t K(t)$
for all $x \ne 0$ avoiding the poles $b x = q^k$ ($k \in \mathbb{Z}$). -/
theorem twoPhi0W2Alt_satisfies_q_difference {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {K : ℂ → ℂ}
    (hK : ∀ t : ℂ, t ≠ 0 → K ((q : ℂ) * t) = t * K t) {a b x : ℂ} (ha : a ≠ 0)
    (hx : x ≠ 0) (hbq : ∀ k : ℤ, b * x ≠ (q : ℂ) ^ k) :
    x * twoPhi0W2Alt K a b (q : ℂ) (x * (q : ℂ)⁻¹ ^ 2) +
      ((q : ℂ) - (a + b) * x) * twoPhi0W2Alt K a b (q : ℂ) (x * (q : ℂ)⁻¹) -
      ((q : ℂ) - a * b * x) * twoPhi0W2Alt K a b (q : ℂ) x = 0 := by
  simpa only [twoPhi0W2Alt_def, mul_assoc] using
    twoPhi0_secondsol_factor (a := a) (b := b)
      (v := fun t ↦ qPochhammerInf (b * (q : ℂ) * t) (q : ℂ) *
        phi11 ((q : ℂ) / a) (b * (q : ℂ) * t) (q : ℂ) (a * (q : ℂ) * t))
      hq0 hq1 hK hx (twoPhi0_v2_satisfies_u_eq hq0 hq1 ha fun k _ ↦ hbq k)

private noncomputable def w2c1 (a b q : ℂ) (n : ℕ) : ℂ :=
  qPochhammer (q / a) q n * qPochhammer (q / b) q n /
    qPochhammer q q n * (a * b) ^ n

private noncomputable def w2e1 (a b q : ℂ) (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ m * q ^ (m.choose 2) * (a * b) ^ m / qPochhammer q q m

private noncomputable def w2c2 (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ (n.choose 2) * qPochhammer (q / a) q n /
    qPochhammer q q n * (a * q) ^ n

private noncomputable def w2e2 (b q : ℂ) (n m : ℕ) : ℂ :=
  (-1 : ℂ) ^ m * q ^ (m.choose 2) * (b * q ^ (n + 1)) ^ m / qPochhammer q q m

private def w2AntiEquiv :
    (Σ N : ℕ, {p : ℕ × ℕ // p ∈ Finset.antidiagonal N}) ≃ ℕ × ℕ :=
  { toFun := fun ⟨_, p⟩ ↦ p.1
    invFun := fun p ↦ ⟨p.1 + p.2, p, Finset.mem_antidiagonal.mpr rfl⟩
    left_inv := fun ⟨_, _, hp⟩ ↦ by cases Finset.mem_antidiagonal.mp hp; rfl
    right_inv := fun _ ↦ rfl }

private lemma twoPhi0W2_v1_sum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b t : ℂ}
    (ht : ‖a * b * t‖ < 1) :
    qPochhammerInf (a * b * t) (q : ℂ) *
        basicHypergeom ![(q : ℂ) / a, (q : ℂ) / b] ![0] (q : ℂ) (a * b * t) =
      ∑' N : ℕ, (∑ p ∈ Finset.antidiagonal N,
        w2c1 a b (q : ℂ) p.1 * w2e1 a b (q : ℂ) p.2) * t ^ N := by
  have hqnorm := q_norm_lt_one_h hq0 hq1
  have hsA : Summable fun n : ℕ ↦ ‖w2c1 a b (q : ℂ) n * t ^ n‖ := by
    refine (QCalculus.summable_norm_phi21_term ((q : ℂ) / a) ((q : ℂ) / b) (c := 0) hqnorm ht
      (fun _ ↦ by simp)).congr fun n ↦ ?_
    simp [w2c1, mul_pow, mul_assoc]
  have hsB : Summable fun m : ℕ ↦ ‖w2e1 a b (q : ℂ) m * t ^ m‖ := by
    refine (QCalculus.summable_norm_euler_qPochhammerInf hqnorm (a * b * t)).congr fun m ↦ ?_
    dsimp only [w2e1]; rw [mul_pow]; ring_nf
  rw [phi21_zero_eq_tsum, ← QCalculus.tsum_euler_qPochhammerInf hqnorm (a * b * t),
    show (∑' m : ℕ, (-1 : ℂ) ^ m * (q : ℂ) ^ m.choose 2 * (a * b * t) ^ m /
        qPochhammer (q : ℂ) (q : ℂ) m) = ∑' m : ℕ, w2e1 a b (q : ℂ) m * t ^ m from
      tsum_congr fun m ↦ by dsimp only [w2e1]; rw [mul_pow]; ring,
    show (∑' n : ℕ, qPochhammer ((q : ℂ) / a) (q : ℂ) n *
        qPochhammer ((q : ℂ) / b) (q : ℂ) n / qPochhammer (q : ℂ) (q : ℂ) n *
        (a * b * t) ^ n) = ∑' n : ℕ, w2c1 a b (q : ℂ) n * t ^ n from
      tsum_congr fun n ↦ by dsimp only [w2c1]; rw [mul_pow]; ring,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsB hsA]
  refine tsum_congr fun N ↦ ?_
  rw [Finset.sum_mul, ← Finset.Nat.sum_antidiagonal_swap
    (f := fun p : ℕ × ℕ ↦ w2c1 a b (q : ℂ) p.1 * w2e1 a b (q : ℂ) p.2 * t ^ N)]
  exact Finset.sum_congr rfl fun p hp ↦ by
    have hp' : p.2 + p.1 = N := by simpa [add_comm] using Finset.mem_antidiagonal.mp hp
    rw [← hp', pow_add]; simp only [Prod.fst_swap, Prod.snd_swap]; ring

private lemma twoPhi0W2_v2_sum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b t : ℂ}
    (htb : ∀ k : ℕ, b * (q : ℂ) * t * (q : ℂ) ^ k ≠ 1) :
    qPochhammerInf (b * (q : ℂ) * t) (q : ℂ) *
        phi11 ((q : ℂ) / a) (b * (q : ℂ) * t) (q : ℂ) (a * (q : ℂ) * t) =
      ∑' N : ℕ, (∑ p ∈ Finset.antidiagonal N,
        w2c2 a (q : ℂ) p.1 * w2e2 b (q : ℂ) p.1 p.2) * t ^ N := by
  have hqnorm := q_norm_lt_one_h hq0 hq1
  have hv2_prod : Summable fun nm : ℕ × ℕ ↦
      ‖w2c2 a (q : ℂ) nm.1 * w2e2 b (q : ℂ) nm.1 nm.2 * t ^ (nm.1 + nm.2)‖ := by
    have hC1 : Summable fun n : ℕ ↦ ‖w2c2 a (q : ℂ) n * t ^ n‖ := by
      refine (QCalculus.summable_norm_euler_qPochhammerInf hqnorm (a * (q : ℂ) * t)).mul_left
        (Real.exp (‖(q : ℂ) / a‖ / (1 - q))) |>.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        fun n ↦ ?_
      have h1 := QCalculus.norm_qPochhammer_le_exp ((q : ℂ) / a) hqnorm n
      rw [show ‖(q : ℂ)‖ = q from by simp [Real.norm_of_nonneg hq0.le]] at h1
      calc ‖w2c2 a (q : ℂ) n * t ^ n‖
          = ‖qPochhammer ((q : ℂ) / a) (q : ℂ) n‖ *
              ‖(-1 : ℂ) ^ n * (q : ℂ) ^ n.choose 2 * (a * (q : ℂ) * t) ^ n /
                qPochhammer (q : ℂ) (q : ℂ) n‖ := by
            dsimp only [w2c2]; simp only [norm_div, norm_mul, norm_pow, mul_pow]; ring
        _ ≤ _ := by gcongr
    have hC2 := QCalculus.summable_norm_euler_qPochhammerInf hqnorm (b * t)
    refine (hC1.mul_of_nonneg hC2 (fun _ ↦ norm_nonneg _)
      (fun _ ↦ norm_nonneg _)).of_norm_bounded fun nm ↦ ?_
    have hqle : ‖(q : ℂ) ^ ((nm.1 + 1) * nm.2)‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hqnorm.le
    calc ‖‖w2c2 a (q : ℂ) nm.1 * w2e2 b (q : ℂ) nm.1 nm.2 * t ^ (nm.1 + nm.2)‖‖
        = ‖w2c2 a (q : ℂ) nm.1 * t ^ nm.1‖ * ‖w2e2 b (q : ℂ) nm.1 nm.2 * t ^ nm.2‖ := by
          rw [norm_norm, pow_add]; simp only [norm_mul]; ring
      _ ≤ ‖w2c2 a (q : ℂ) nm.1 * t ^ nm.1‖ *
            ‖(-1 : ℂ) ^ nm.2 * (q : ℂ) ^ nm.2.choose 2 * (b * t) ^ nm.2 /
              qPochhammer (q : ℂ) (q : ℂ) nm.2‖ := by
          gcongr
          calc ‖w2e2 b (q : ℂ) nm.1 nm.2 * t ^ nm.2‖
              = ‖(-1 : ℂ) ^ nm.2 * (q : ℂ) ^ nm.2.choose 2 * (b * t) ^ nm.2 /
                  qPochhammer (q : ℂ) (q : ℂ) nm.2‖ *
                  ‖(q : ℂ) ^ ((nm.1 + 1) * nm.2)‖ := by
                dsimp only [w2e2]
                rw [mul_pow, mul_pow, ← pow_mul, mul_comm (nm.1 + 1) nm.2]
                simp only [norm_div, norm_mul, norm_pow]; ring
            _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) hqle
  rw [twoPhi0_v2_eq_tsum hq0 hq1 htb]
  have hrow : (∑' n : ℕ, (-1 : ℂ) ^ n * (q : ℂ) ^ (n.choose 2) *
      qPochhammer ((q : ℂ) / a) (q : ℂ) n / qPochhammer (q : ℂ) (q : ℂ) n *
      (a * (q : ℂ) * t) ^ n * qPochhammerInf (b * (q : ℂ) * t * (q : ℂ) ^ n) (q : ℂ)) =
      ∑' n : ℕ, ∑' m : ℕ, w2c2 a (q : ℂ) n * w2e2 b (q : ℂ) n m * t ^ (n + m) :=
    tsum_congr fun n ↦ by
      rw [← QCalculus.tsum_euler_qPochhammerInf hqnorm (b * (q : ℂ) * t * (q : ℂ) ^ n),
        ← tsum_mul_left]
      exact tsum_congr fun m ↦ by
        dsimp only [w2c2, w2e2]
        rw [show b * (q : ℂ) * t * (q : ℂ) ^ n = b * (q : ℂ) ^ (n + 1) * t by
            rw [pow_succ']; ring, mul_pow (b * (q : ℂ) ^ (n + 1)) t m,
          mul_pow (a * (q : ℂ)) t n, pow_add t n m]; ring
  let F : ℕ × ℕ → ℂ := fun nm ↦
    w2c2 a (q : ℂ) nm.1 * w2e2 b (q : ℂ) nm.1 nm.2 * t ^ (nm.1 + nm.2)
  have hF_summ : Summable F := hv2_prod.of_norm
  have hrow_sum : ∀ n : ℕ, Summable fun m : ℕ ↦ F (n, m) := fun n ↦
    hF_summ.comp_injective fun _ _ h ↦ by simpa using h
  have hsig :
      (∑' c : (N : ℕ) × {p : ℕ × ℕ // p ∈ Finset.antidiagonal N}, F (w2AntiEquiv c)) =
      ∑' N : ℕ, ∑' p : {p : ℕ × ℕ // p ∈ Finset.antidiagonal N}, F p.1 :=
    (hF_summ.comp_injective w2AntiEquiv.injective).tsum_sigma' (fun _ ↦ Summable.of_finite)
  rw [hrow, ← hF_summ.tsum_prod' hrow_sum, ← w2AntiEquiv.tsum_eq, hsig]
  refine tsum_congr fun N ↦ ?_
  rw [tsum_fintype, show (∑ p : {p : ℕ × ℕ // p ∈ Finset.antidiagonal N}, F p.1) =
      ∑ p ∈ Finset.antidiagonal N, F p from Finset.sum_coe_sort (Finset.antidiagonal N) F,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun p hp ↦ by dsimp only [F]; rw [Finset.mem_antidiagonal.mp hp]

private lemma twoPhi0W2_inner_sum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (α : ℂ) (M : ℕ) :
    (∑ r ∈ Finset.range (M + 1),
      qPochhammer α (q : ℂ) r / qPochhammer (q : ℂ) (q : ℂ) r *
        ((-1 : ℂ) ^ (M - r) * (q : ℂ) ^ ((M - r).choose 2) /
          qPochhammer (q : ℂ) (q : ℂ) (M - r))) =
    (-1 : ℂ) ^ M * (q : ℂ) ^ (M.choose 2) * α ^ M / qPochhammer (q : ℂ) (q : ℂ) M := by
  have hqp_ne : ∀ n : ℕ, qPochhammer (q : ℂ) (q : ℂ) n ≠ 0 := fun n ↦ by
    rw [TauCeti.qPochhammer_def]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ by
      rw [← pow_succ']; exact one_sub_qpow_succ_ne_zero hq0 hq1 k
  have hexp : ∀ r ∈ Finset.range (M + 1),
      qPochhammer α (q : ℂ) r / qPochhammer (q : ℂ) (q : ℂ) r *
        ((-1 : ℂ) ^ (M - r) * (q : ℂ) ^ ((M - r).choose 2) /
          qPochhammer (q : ℂ) (q : ℂ) (M - r)) =
      ∑ s ∈ Finset.range (M + 1), if s ≤ r then
        ((-1 : ℂ) ^ s * (q : ℂ) ^ (s.choose 2) * α ^ s /
          (qPochhammer (q : ℂ) (q : ℂ) s * qPochhammer (q : ℂ) (q : ℂ) (r - s))) *
        ((-1 : ℂ) ^ (M - r) * (q : ℂ) ^ ((M - r).choose 2) /
          qPochhammer (q : ℂ) (q : ℂ) (M - r)) else 0 := fun r hr ↦ by
    have hrM : r ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [← QCalculus.sum_qBinomial_finite α (hqp_ne r), Finset.sum_mul,
      ← Finset.sum_filter (p := (· ≤ r))]
    congr 1; ext s; simp [Finset.mem_range]; omega
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  calc (∑ s ∈ Finset.range (M + 1), ∑ r ∈ Finset.range (M + 1),
          if s ≤ r then ((-1 : ℂ) ^ s * (q : ℂ) ^ (s.choose 2) * α ^ s /
            (qPochhammer (q : ℂ) (q : ℂ) s *
              qPochhammer (q : ℂ) (q : ℂ) (r - s))) *
            ((-1 : ℂ) ^ (M - r) * (q : ℂ) ^ ((M - r).choose 2) /
              qPochhammer (q : ℂ) (q : ℂ) (M - r)) else 0)
      = ∑ s ∈ Finset.range (M + 1),
          ((-1 : ℂ) ^ s * (q : ℂ) ^ (s.choose 2) * α ^ s / qPochhammer (q : ℂ) (q : ℂ) s) *
          ∑ t ∈ Finset.range (M - s + 1),
            (-1 : ℂ) ^ ((M - s) - t) * (q : ℂ) ^ (((M - s) - t).choose 2) /
              (qPochhammer (q : ℂ) (q : ℂ) t *
                qPochhammer (q : ℂ) (q : ℂ) ((M - s) - t)) := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsM : s ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        rw [Finset.mul_sum, ← Finset.sum_filter (p := (s ≤ ·))]
        refine Finset.sum_bij (fun r _ ↦ r - s)
          (fun r hr ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢; omega)
          (fun r₁ hr₁ r₂ hr₂ h ↦ by
            simp only [Finset.mem_filter, Finset.mem_range] at hr₁ hr₂; omega)
          (fun t ht ↦ ⟨s + t, by
            simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢; omega, by omega⟩)
          (fun r hr ↦ by
            simp only [Finset.mem_filter, Finset.mem_range] at hr
            rw [show M - r = M - s - (r - s) by omega]; ring)
    _ = ∑ s ∈ Finset.range (M + 1),
          ((-1 : ℂ) ^ s * (q : ℂ) ^ (s.choose 2) * α ^ s / qPochhammer (q : ℂ) (q : ℂ) s) *
          (qPochhammer (1 : ℂ) (q : ℂ) (M - s) /
            qPochhammer (q : ℂ) (q : ℂ) (M - s)) := by
        refine Finset.sum_congr rfl fun s _ ↦ congr_arg _ ?_
        symm
        rw [← QCalculus.sum_qBinomial_finite (1 : ℂ) (hqp_ne (M - s)),
          ← Finset.sum_range_reflect (fun k ↦ (-1 : ℂ) ^ k * (q : ℂ) ^ (k.choose 2) *
            (1 : ℂ) ^ k / (qPochhammer (q : ℂ) (q : ℂ) k *
              qPochhammer (q : ℂ) (q : ℂ) (M - s - k))) (M - s + 1)]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have htK : t ≤ M - s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        rw [Nat.add_sub_cancel, one_pow, mul_one, show M - s - (M - s - t) = t by omega,
          mul_comm (qPochhammer (q : ℂ) (q : ℂ) (M - s - t))]
    _ = (-1 : ℂ) ^ M * (q : ℂ) ^ (M.choose 2) * α ^ M / qPochhammer (q : ℂ) (q : ℂ) M := by
        rw [Finset.sum_eq_single M (fun s hs hne ↦ ?_) (fun h ↦ by simp at h),
          Nat.sub_self, TauCeti.qPochhammer_zero, TauCeti.qPochhammer_zero, div_one, mul_one]
        have hpos : 0 < M - s := Nat.sub_pos_of_lt (lt_of_le_of_ne
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) hne)
        have hq1_zero : qPochhammer (1 : ℂ) (q : ℂ) (M - s) = 0 := by
          rw [TauCeti.qPochhammer_def]
          exact Finset.prod_eq_zero (Finset.mem_range.mpr hpos) (by simp)
        rw [hq1_zero, zero_div, mul_zero]

private lemma twoPhi0W2_coeff_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (N : ℕ) :
    (∑ p ∈ Finset.antidiagonal N, w2c1 a b (q : ℂ) p.1 * w2e1 a b (q : ℂ) p.2) =
      ∑ p ∈ Finset.antidiagonal N, w2c2 a (q : ℂ) p.1 * w2e2 b (q : ℂ) p.1 p.2 := by
  have hq_ne := q_ne_zero_h hq0
  have hqp_ne : ∀ n : ℕ, qPochhammer (q : ℂ) (q : ℂ) n ≠ 0 := fun n ↦ by
    rw [TauCeti.qPochhammer_def]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ by
      rw [← pow_succ']; exact one_sub_qpow_succ_ne_zero hq0 hq1 k
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ w2c1 a b (q : ℂ) i *
      w2e1 a b (q : ℂ) j),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ w2c2 a (q : ℂ) i *
      w2e2 b (q : ℂ) i j)]
  have hexp : ∀ k ∈ Finset.range (N + 1), w2c1 a b (q : ℂ) k * w2e1 a b (q : ℂ) (N - k) =
      ∑ j ∈ Finset.range (N + 1), if j ≤ k then
        ((-1 : ℂ) ^ j * (q : ℂ) ^ (j.choose 2) * ((q : ℂ) / b) ^ j /
          (qPochhammer (q : ℂ) (q : ℂ) j *
            qPochhammer (q : ℂ) (q : ℂ) (k - j))) *
        (qPochhammer ((q : ℂ) / a) (q : ℂ) k * (a * b) ^ k) *
        ((-1 : ℂ) ^ (N - k) * (q : ℂ) ^ ((N - k).choose 2) * (a * b) ^ (N - k) /
          qPochhammer (q : ℂ) (q : ℂ) (N - k)) else 0 := fun k hk ↦ by
    dsimp only [w2c1, w2e1]
    rw [← Finset.sum_filter (p := (· ≤ k)),
      show Finset.filter (· ≤ k) (Finset.range (N + 1)) = Finset.range (k + 1) by
        ext j; simp only [Finset.mem_filter, Finset.mem_range]
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); constructor <;> intro h <;> omega]
    have hqb := QCalculus.sum_qBinomial_finite ((q : ℂ) / b) (hqp_ne k)
    calc (qPochhammer ((q : ℂ) / a) (q : ℂ) k * qPochhammer ((q : ℂ) / b) (q : ℂ) k /
            qPochhammer (q : ℂ) (q : ℂ) k * (a * b) ^ k) *
          ((-1 : ℂ) ^ (N - k) * (q : ℂ) ^ ((N - k).choose 2) * (a * b) ^ (N - k) /
            qPochhammer (q : ℂ) (q : ℂ) (N - k))
        = (qPochhammer ((q : ℂ) / b) (q : ℂ) k / qPochhammer (q : ℂ) (q : ℂ) k) *
            (qPochhammer ((q : ℂ) / a) (q : ℂ) k * (a * b) ^ k) *
            ((-1 : ℂ) ^ (N - k) * (q : ℂ) ^ ((N - k).choose 2) * (a * b) ^ (N - k) /
              qPochhammer (q : ℂ) (q : ℂ) (N - k)) := by ring
      _ = _ := by rw [← hqb, Finset.sum_mul, Finset.sum_mul]
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← Finset.sum_filter (p := (j ≤ ·))]
  have hsub_sum :
      (∑ k ∈ Finset.filter (j ≤ ·) (Finset.range (N + 1)),
        ((-1 : ℂ) ^ j * (q : ℂ) ^ (j.choose 2) * ((q : ℂ) / b) ^ j /
          (qPochhammer (q : ℂ) (q : ℂ) j *
            qPochhammer (q : ℂ) (q : ℂ) (k - j))) *
        (qPochhammer ((q : ℂ) / a) (q : ℂ) k * (a * b) ^ k) *
        ((-1 : ℂ) ^ (N - k) * (q : ℂ) ^ ((N - k).choose 2) * (a * b) ^ (N - k) /
          qPochhammer (q : ℂ) (q : ℂ) (N - k))) =
      ((-1 : ℂ) ^ j * (q : ℂ) ^ (j.choose 2) * ((q : ℂ) / b) ^ j *
        qPochhammer ((q : ℂ) / a) (q : ℂ) j * (a * b) ^ N /
        qPochhammer (q : ℂ) (q : ℂ) j) *
      ∑ r ∈ Finset.range (N - j + 1),
        qPochhammer ((q : ℂ) / a * (q : ℂ) ^ j) (q : ℂ) r /
          qPochhammer (q : ℂ) (q : ℂ) r *
        ((-1 : ℂ) ^ ((N - j) - r) * (q : ℂ) ^ (((N - j) - r).choose 2) /
          qPochhammer (q : ℂ) (q : ℂ) ((N - j) - r)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ k - j)
      (fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂; omega)
      (fun r hr ↦ ⟨j + r, by
        simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢; omega, by omega⟩)
      (fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        have hqadd := TauCeti.qPochhammer_add ((q : ℂ) / a) (q : ℂ) j (k - j)
        rw [Nat.add_sub_of_le hk.2] at hqadd
        rw [hqadd, show N - j - (k - j) = N - k by omega,
          show (a * b) ^ N = (a * b) ^ k * (a * b) ^ (N - k) by
            rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp hk.1)]]
        ring)
  rw [hsub_sum, twoPhi0W2_inner_sum hq0 hq1 ((q : ℂ) / a * (q : ℂ) ^ j) (N - j)]
  dsimp only [w2c2, w2e2]
  have haN : a ^ N = a ^ j * a ^ (N - j) := by rw [← pow_add, Nat.add_sub_of_le hjN]
  have hbN : b ^ N = b ^ j * b ^ (N - j) := by rw [← pow_add, Nat.add_sub_of_le hjN]
  rw [mul_pow ((q : ℂ) / a) ((q : ℂ) ^ j) (N - j), div_pow, div_pow, mul_pow a b N, haN, hbN,
    mul_pow a (q : ℂ) j, mul_pow b ((q : ℂ) ^ (j + 1)) (N - j), ← pow_mul (q : ℂ) j (N - j),
    ← pow_mul (q : ℂ) (j + 1) (N - j)]
  have hpow_ne : ∀ k : ℕ, (q : ℂ) ^ k ≠ 0 := fun k ↦ pow_ne_zero k hq_ne
  have hq2_eq :
      (q : ℂ) ^ (j * (N - j)) * (q : ℂ) ^ (N - j) = (q : ℂ) ^ ((j + 1) * (N - j)) := by
    rw [← pow_add, add_mul, one_mul]
  field_simp [ha, hb, hq_ne, hpow_ne j, hpow_ne (N - j), hqp_ne j, hqp_ne (N - j)]
  rw [← hq2_eq]; ring

/-- Heine transformation equating the two forms of $w_2(x)$ (`L971–974`) on
$\lVert a b x \rVert < 1$: `twoPhi0W2 K a b q x = twoPhi0W2Alt K a b q x`. -/
theorem twoPhi0W2_eq_twoPhi0W2Alt {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (K : ℂ → ℂ)
    {a b x : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hbx : ‖a * b * x‖ < 1)
    (hbq : ∀ k : ℕ, b * (q : ℂ) * x * (q : ℂ) ^ k ≠ 1) :
    twoPhi0W2 K a b (q : ℂ) x = twoPhi0W2Alt K a b (q : ℂ) x := by
  rw [twoPhi0W2_def, twoPhi0W2Alt_def,
    mul_assoc (K (Complex.exp (Real.pi * Complex.I) * (q : ℂ) * x)),
    mul_assoc (K (Complex.exp (Real.pi * Complex.I) * (q : ℂ) * x)),
    twoPhi0W2_v1_sum hq0 hq1 hbx, twoPhi0W2_v2_sum hq0 hq1 hbq]
  exact congr_arg _ (tsum_congr fun N ↦ by rw [twoPhi0W2_coeff_eq hq0 hq1 ha hb N])

private lemma twoPhi0W3_q_diff_aux {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b x : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx : x ∈ Complex.slitPlane)
    (hx_rad : ‖(q : ℂ) / (a * b * x)‖ < 1)
    (hab : ∀ k : ℕ, (a * (q : ℂ) / b) * (q : ℂ) ^ k ≠ 1) :
    x * twoPhi0W3 a b (q : ℂ) (x * (q : ℂ)⁻¹ ^ 2) +
      ((q : ℂ) - (a + b) * x) * twoPhi0W3 a b (q : ℂ) (x * (q : ℂ)⁻¹) -
      ((q : ℂ) - a * b * x) * twoPhi0W3 a b (q : ℂ) x = 0 := by
  have hqnorm := q_norm_lt_one_h hq0 hq1
  have hq_ne := q_ne_zero_h hq0
  have hx0 : x ≠ 0 := Complex.slitPlane_ne_zero hx
  have hlogq : Complex.log (q : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_log hq0.le]; exact Complex.ofReal_ne_zero.mpr (Real.log_neg hq0 hq1).ne
  set α : ℂ := -Complex.log a / Complex.log (q : ℂ)
  have hqinv_α : (q : ℂ)⁻¹ ^ α = a := by
    rw [← Complex.ofReal_inv,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (inv_pos.mpr hq0).ne'),
      ← Complex.ofReal_log (inv_pos.mpr hq0).le, Real.log_inv, Complex.ofReal_neg,
      Complex.ofReal_log hq0.le, show -Complex.log (q : ℂ) * α = Complex.log a by
        dsimp only [α]; field_simp [hlogq], Complex.exp_log ha]
  have hpow1 : (x * (q : ℂ)⁻¹) ^ α = x ^ α * a := by
    rw [mul_comm, ← Complex.ofReal_inv, cpow_ofReal_pos_mul (inv_pos.mpr hq0) hx0,
      Complex.ofReal_inv, hqinv_α, mul_comm]
  have hpow2 : (x * (q : ℂ)⁻¹ ^ 2) ^ α = x ^ α * a ^ 2 := by
    have hq2_pos : 0 < q ^ (-2 : ℤ) := zpow_pos hq0 (-2)
    have hq2_eq : (q : ℂ)⁻¹ ^ 2 = ((q ^ (-2 : ℤ) : ℝ) : ℂ) := by
      push_cast; simp [zpow_neg, sq]
    rw [hq2_eq, mul_comm, cpow_ofReal_pos_mul hq2_pos hx0,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq2_pos.ne'),
      ← Complex.ofReal_log hq2_pos.le, Real.log_zpow, Complex.ofReal_mul, Complex.ofReal_intCast,
      Complex.ofReal_log hq0.le, show ((-2 : ℤ) : ℂ) * Complex.log (q : ℂ) * α =
        (2 : ℕ) * Complex.log a by dsimp only [α]; push_cast; field_simp [hlogq],
      Complex.exp_nat_mul, Complex.exp_log ha, mul_comm]
  set u := (q : ℂ) / (a * b * x)
  have hu1 : ‖(q : ℂ) * u‖ < 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hqnorm.le).trans_lt hx_rad
  have hu2 : ‖(q : ℂ) ^ 2 * u‖ < 1 := by
    rw [norm_mul, norm_pow]; exact (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) hqnorm.le)).trans_lt hx_rad
  let c : ℕ → ℂ := fun n ↦ qPochhammer a (q : ℂ) n /
    (qPochhammer (q : ℂ) (q : ℂ) n * qPochhammer (a * (q : ℂ) / b) (q : ℂ) n)
  have hf : ∀ t : ℂ, basicHypergeom ![a, 0] ![a * (q : ℂ) / b] (q : ℂ) t =
      ∑' n : ℕ, c n * t ^ n := fun t ↦ by
    rw [QCalculus.basicHypergeom_def]; refine tsum_congr fun n ↦ ?_
    rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_two, Fin.prod_univ_one]
    dsimp only [c]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      TauCeti.qPochhammer_zero_left, mul_one, Nat.cast_one]; norm_num
  have hs_u : ∀ w : ℂ, ‖w‖ < 1 → Summable fun n : ℕ ↦ c n * w ^ n := fun w hw ↦
    (QCalculus.summable_phi21_term a 0 hqnorm hw hab).congr fun _ ↦ by
      dsimp only [c]; simp [TauCeti.qPochhammer_zero_left]
  have hs0 := hs_u u hx_rad; have hs1 := hs_u ((q : ℂ) * u) hu1
  have hs2 := hs_u ((q : ℂ) ^ 2 * u) hu2
  have hsum_id : (a / b) * (∑' n : ℕ, c n * ((q : ℂ) ^ 2 * u) ^ n) +
        (a * u - (a + b) / b) * (∑' n : ℕ, c n * ((q : ℂ) * u) ^ n) -
        (u - 1) * (∑' n : ℕ, c n * u ^ n) = 0 := by
    have hsP : Summable fun n : ℕ ↦ (a / b) * (c n * ((q : ℂ) ^ 2 * u) ^ n) -
        ((a + b) / b) * (c n * ((q : ℂ) * u) ^ n) + c n * u ^ n :=
      ((hs2.mul_left _).sub (hs1.mul_left _)).add hs0
    have hsQ : Summable fun n : ℕ ↦ a * u * (c n * ((q : ℂ) * u) ^ n) - u * (c n * u ^ n) :=
      (hs1.mul_left _).sub (hs0.mul_left _)
    have hsplit : (a / b) * (∑' n : ℕ, c n * ((q : ℂ) ^ 2 * u) ^ n) +
          (a * u - (a + b) / b) * (∑' n : ℕ, c n * ((q : ℂ) * u) ^ n) -
          (u - 1) * (∑' n : ℕ, c n * u ^ n) =
        (∑' n : ℕ, ((a / b) * (c n * ((q : ℂ) ^ 2 * u) ^ n) -
          ((a + b) / b) * (c n * ((q : ℂ) * u) ^ n) + c n * u ^ n)) +
          ∑' n : ℕ, (a * u * (c n * ((q : ℂ) * u) ^ n) - u * (c n * u ^ n)) := by
      rw [← hs2.tsum_mul_left, ← hs1.tsum_mul_left, ← hs0.tsum_mul_left,
        ← (hs2.mul_left (a / b)).tsum_add (hs1.mul_left (a * u - (a + b) / b)),
        ← ((hs2.mul_left (a / b)).add (hs1.mul_left (a * u - (a + b) / b))).tsum_sub
          (hs0.mul_left (u - 1)), ← hsP.tsum_add hsQ]
      exact tsum_congr fun n ↦ by ring
    have hshift : (∑' n : ℕ, ((a / b) * (c n * ((q : ℂ) ^ 2 * u) ^ n) -
          ((a + b) / b) * (c n * ((q : ℂ) * u) ^ n) + c n * u ^ n)) =
        ∑' n : ℕ, ((a / b) * (c (n + 1) * ((q : ℂ) ^ 2 * u) ^ (n + 1)) -
          ((a + b) / b) * (c (n + 1) * ((q : ℂ) * u) ^ (n + 1)) + c (n + 1) * u ^ (n + 1)) := by
      rw [hsP.tsum_eq_zero_add]
      have h0 : (a / b) * (c 0 * ((q : ℂ) ^ 2 * u) ^ 0) -
          ((a + b) / b) * (c 0 * ((q : ℂ) * u) ^ 0) + c 0 * u ^ 0 = 0 := by
        dsimp only [c]; simp; field_simp [hb]; ring
      rw [h0, zero_add]
    rw [hsplit, hshift]
    have hsP' := hsP.comp_injective Nat.succ_injective
    rw [show (∑' n : ℕ, ((a / b) * (c (n + 1) * ((q : ℂ) ^ 2 * u) ^ (n + 1)) -
        ((a + b) / b) * (c (n + 1) * ((q : ℂ) * u) ^ (n + 1)) + c (n + 1) * u ^ (n + 1))) =
        ∑' n : ℕ, ((fun n : ℕ ↦ (a / b) * (c n * ((q : ℂ) ^ 2 * u) ^ n) -
          ((a + b) / b) * (c n * ((q : ℂ) * u) ^ n) + c n * u ^ n) ∘ Nat.succ) n from rfl,
      ← hsP'.tsum_add hsQ, ← tsum_zero]
    refine tsum_congr fun n ↦ ?_
    change ((a / b) * (c (n + 1) * ((q : ℂ) ^ 2 * u) ^ (n + 1)) -
      ((a + b) / b) * (c (n + 1) * ((q : ℂ) * u) ^ (n + 1)) + c (n + 1) * u ^ (n + 1)) +
      (a * u * (c n * ((q : ℂ) * u) ^ n) - u * (c n * u ^ n)) = 0
    have h1q : 1 - (q : ℂ) ^ (n + 1) ≠ 0 := one_sub_qpow_succ_ne_zero hq0 hq1 n
    have hqb_ne : 1 - (a * (q : ℂ) / b) * (q : ℂ) ^ n ≠ 0 := sub_ne_zero.mpr (hab n).symm
    have hbq_ne : b - a * (q : ℂ) ^ n * (q : ℂ) ≠ 0 := fun h ↦ hqb_ne (by
      rw [show a * (q : ℂ) / b * (q : ℂ) ^ n = a * (q : ℂ) ^ n * (q : ℂ) / b by ring,
        ← sub_eq_zero.mp h, div_self hb, sub_self])
    have hcn1 : c (n + 1) = c n * (1 - a * (q : ℂ) ^ n) /
        ((1 - (q : ℂ) ^ (n + 1)) * (1 - (a * (q : ℂ) / b) * (q : ℂ) ^ n)) := by
      dsimp only [c]
      rw [TauCeti.qPochhammer_succ a _ n, TauCeti.qPochhammer_succ (q : ℂ) _ n,
        TauCeti.qPochhammer_succ (a * (q : ℂ) / b) _ n, ← pow_succ' (q : ℂ) n]
      field_simp [h1q, hqb_ne]
    have hfac_n : (a / b) * ((q : ℂ) ^ (n + 1) * (q : ℂ) ^ (n + 1)) -
        ((a + b) / b) * (q : ℂ) ^ (n + 1) + 1 =
        (1 - (q : ℂ) ^ (n + 1)) * (1 - (a * (q : ℂ) / b) * (q : ℂ) ^ n) := by
      rw [pow_succ (q : ℂ) n]; field_simp [hb]; ring
    rw [show ((q : ℂ) ^ 2 * u) ^ (n + 1) = (q : ℂ) ^ (n + 1) * (q : ℂ) ^ (n + 1) * (u ^ n * u)
        by rw [mul_pow, ← pow_mul, two_mul, pow_add, pow_succ u n],
      show ((q : ℂ) * u) ^ (n + 1) = (q : ℂ) ^ (n + 1) * (u ^ n * u) by
        rw [mul_pow, pow_succ u n],
      show ((q : ℂ) * u) ^ n = (q : ℂ) ^ n * u ^ n by rw [mul_pow]]
    calc (a / b) * (c (n + 1) * ((q : ℂ) ^ (n + 1) * (q : ℂ) ^ (n + 1) * (u ^ n * u))) -
          ((a + b) / b) * (c (n + 1) * ((q : ℂ) ^ (n + 1) * (u ^ n * u))) +
          c (n + 1) * (u ^ n * u) +
          (a * u * (c n * ((q : ℂ) ^ n * u ^ n)) - u * (c n * u ^ n))
        = c (n + 1) * (u ^ n * u) * ((a / b) * ((q : ℂ) ^ (n + 1) * (q : ℂ) ^ (n + 1)) -
              ((a + b) / b) * (q : ℂ) ^ (n + 1) + 1) +
            (a * u * (c n * ((q : ℂ) ^ n * u ^ n)) - u * (c n * u ^ n)) := by ring
      _ = c n * (1 - a * (q : ℂ) ^ n) * (u ^ n * u) +
            (a * u * (c n * ((q : ℂ) ^ n * u ^ n)) - u * (c n * u ^ n)) := by
          rw [hcn1, hfac_n]; field_simp [h1q, hqb_ne, hbq_ne]
      _ = 0 := by ring
  rw [twoPhi0W3_def, twoPhi0W3_def, twoPhi0W3_def, hpow2, hpow1,
    show (q : ℂ) / (a * b * (x * (q : ℂ)⁻¹ ^ 2)) = (q : ℂ) ^ 2 * u by
      dsimp only [u]; field_simp [ha, hb, hx0, hq_ne],
    show (q : ℂ) / (a * b * (x * (q : ℂ)⁻¹)) = (q : ℂ) * u by
      dsimp only [u]; field_simp [ha, hb, hx0, hq_ne],
    show (q : ℂ) / (a * b * x) = u from rfl, hf, hf, hf]
  calc x * (x ^ α * a ^ 2 * ∑' n : ℕ, c n * ((q : ℂ) ^ 2 * u) ^ n) +
        ((q : ℂ) - (a + b) * x) * (x ^ α * a * ∑' n : ℕ, c n * ((q : ℂ) * u) ^ n) -
        ((q : ℂ) - a * b * x) * (x ^ α * ∑' n : ℕ, c n * u ^ n)
      = ((q : ℂ) * x ^ α / u) *
          ((a / b) * (∑' n : ℕ, c n * ((q : ℂ) ^ 2 * u) ^ n) +
            (a * u - (a + b) / b) * (∑' n : ℕ, c n * ((q : ℂ) * u) ^ n) -
            (u - 1) * (∑' n : ℕ, c n * u ^ n)) := by
          rw [show (u : ℂ) = (q : ℂ) / (a * b * x) from rfl]
          field_simp [ha, hb, hx0, hq_ne]
    _ = 0 := by rw [hsum_id, mul_zero]

/-- Solution $w_3(x) = x^{-\ln a / \ln q} {}_2\phi_1(a, 0; a q / b; q, q / (a b x))$ solves
`\eqref{2phi0diffeq}` for $0 < q < 1$, $a, b \ne 0$, $x \in \mathbb{C} \setminus (-\infty, 0]$
with $\lVert q / (a b x) \rVert < 1$ and $(a q / b) q^k \ne 1$ (`L979`). -/
theorem twoPhi0W3_satisfies_q_difference {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b x : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx : x ∈ Complex.slitPlane)
    (hx_rad : ‖(q : ℂ) / (a * b * x)‖ < 1)
    (hab : ∀ k : ℕ, (a * (q : ℂ) / b) * (q : ℂ) ^ k ≠ 1) :
    x * twoPhi0W3 a b (q : ℂ) (x * (q : ℂ)⁻¹ ^ 2) +
      ((q : ℂ) - (a + b) * x) * twoPhi0W3 a b (q : ℂ) (x * (q : ℂ)⁻¹) -
      ((q : ℂ) - a * b * x) * twoPhi0W3 a b (q : ℂ) x = 0 :=
  twoPhi0W3_q_diff_aux hq0 hq1 ha hb hx hx_rad hab

/-- Solution $w_4(x) = x^{-\ln b / \ln q} {}_2\phi_1(b, 0; b q / a; q, q / (a b x))$ solves
`\eqref{2phi0diffeq}` (`L980`). -/
theorem twoPhi0W4_satisfies_q_difference {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b x : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx : x ∈ Complex.slitPlane)
    (hx_rad : ‖(q : ℂ) / (a * b * x)‖ < 1)
    (hba : ∀ k : ℕ, (b * (q : ℂ) / a) * (q : ℂ) ^ k ≠ 1) :
    x * twoPhi0W4 a b (q : ℂ) (x * (q : ℂ)⁻¹ ^ 2) +
      ((q : ℂ) - (a + b) * x) * twoPhi0W4 a b (q : ℂ) (x * (q : ℂ)⁻¹) -
      ((q : ℂ) - a * b * x) * twoPhi0W4 a b (q : ℂ) x = 0 := by
  have h := twoPhi0W3_q_diff_aux hq0 hq1 hb ha hx
    (by simpa [mul_comm a b] using hx_rad) hba
  simpa only [twoPhi0W4_def, twoPhi0W3_def, add_comm b a, mul_comm b a] using h

/-- On the disk of convergence $\lVert t \rVert < 1$,
${}_2\phi_1(a, b; 0; q, -t) = B_q^{\mathrm{series}}(t / q)$ for
$a_m, b_m$ given by `twoPhi0ACoeff a b`, `twoPhi0BCoeff a b`. -/
theorem basicHypergeom_two_one_zero_eq_qBorelSeries {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (a b : ℂ) {t : ℂ} (_ht : ‖t‖ < 1) :
    basicHypergeom ![a, b] ![0] (q : ℂ) (-t) =
      qBorelSeries (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (t / (q : ℂ)) := by
  have hq_ne := q_ne_zero_h hq0
  rw [phi21_zero_eq_tsum, qBorelSeries_def]
  refine tsum_congr fun n ↦ ?_
  rw [cCoeff_twoPhi0 (one_sub_qpow_succ_ne_zero hq0 hq1) a b n,
    show -(q : ℂ) * (t / (q : ℂ)) = -t by field_simp [hq_ne]]

/-- On $\lVert t \rVert < 1$, ${}_2\phi_1(a, b; 0; q, -t) = B_q^{\mathrm{merom}}(t / q)$ for
$a_m, b_m$ given by `twoPhi0ACoeff a b`, `twoPhi0BCoeff a b`. -/
theorem basicHypergeom_two_one_zero_eq_qBorelMerom {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (a b : ℂ) {t : ℂ} (ht : ‖t‖ < 1) :
    basicHypergeom ![a, b] ![0] (q : ℂ) (-t) =
      qBorelMerom (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (t / (q : ℂ)) := by
  obtain ⟨M, hM, D, hD, hsum⟩ := exists_bound_sum_dCoeff_mul_alphaCoeff hq0 hq1
    (by positivity : 0 < ‖a + b‖ + 1) (by positivity : 0 < ‖a * b‖ + 1)
    (norm_twoPhi0ACoeff_le a b) (norm_twoPhi0BCoeff_le a b)
  rw [basicHypergeom_two_one_zero_eq_qBorelSeries hq0 hq1 a b ht,
    qBorelMerom_eq_qBorelSeries hq0 hq1 hM.le hD.le (twoPhi0ACoeff_zero a b)
      (twoPhi0BCoeff_zero a b) hsum
      (by simpa [div_mul_cancel₀ _ (q_ne_zero_h hq0)] using ht)]

private lemma twoPhi0_qdiff_of_ySol {q : ℝ} (hq0 : 0 < q) (a b : ℂ) {y : ℂ → ℂ}
    (hy : ∃ R > (0 : ℝ), ∀ z ∈ Complex.slitPlane ∩ Metric.ball (0 : ℂ) R,
      z * y (z * (q : ℂ)⁻¹ ^ 2) +
        (∑' m : ℕ, twoPhi0ACoeff a b m * z ^ m) * y (z * (q : ℂ)⁻¹) -
        (∑' m : ℕ, twoPhi0BCoeff a b m * z ^ m) * y z = 0) :
    ∃ R > (0 : ℝ), ∀ x ∈ Complex.slitPlane ∩ Metric.ball (0 : ℂ) R,
      let w := fun t : ℂ ↦ y (t / (q : ℂ))
      x * w (x * (q : ℂ)⁻¹ ^ 2) + ((q : ℂ) - (a + b) * x) * w (x * (q : ℂ)⁻¹) -
        ((q : ℂ) - a * b * x) * w x = 0 := by
  obtain ⟨R, hR, hdiff⟩ := hy
  refine ⟨R * q, mul_pos hR hq0, fun x ⟨hx_slit, hx_ball⟩ ↦ ?_⟩
  have hxq_slit : x / (q : ℂ) ∈ Complex.slitPlane := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm]
    rcases hx_slit with h | h
    · left; simpa using mul_pos (inv_pos.mpr hq0) h
    · right; simpa [hq0.ne'] using h
  have hxq_ball : x / (q : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hq0.le, div_lt_iff₀ hq0]
    simpa [Metric.mem_ball, dist_zero_right] using hx_ball
  have heq := hdiff (x / (q : ℂ)) ⟨hxq_slit, hxq_ball⟩
  rw [twoPhi0ACoeff_tsum, twoPhi0BCoeff_tsum] at heq
  exact (twoPhi0_q_diff_eq_iff (q_ne_zero_h hq0) a b).mpr heq

/-- `ySolE` with `twoPhi0ACoeff a b`, `twoPhi0BCoeff a b` evaluated at $x / q$ solves
`\eqref{2phi0diffeq}` for small $x \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem ySolE_twoPhi0_satisfies_q_difference {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a b : ℂ) :
    ∃ R > (0 : ℝ), ∀ x ∈ Complex.slitPlane ∩ Metric.ball (0 : ℂ) R,
      let w := fun t : ℂ ↦ ySolE q (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (t / (q : ℂ))
      x * w (x * (q : ℂ)⁻¹ ^ 2) + ((q : ℂ) - (a + b) * x) * w (x * (q : ℂ)⁻¹) -
        ((q : ℂ) - a * b * x) * w x = 0 :=
  twoPhi0_qdiff_of_ySol hq0 a b <| ySolE_satisfies_q_difference hq0 hq1 (by positivity)
    (by positivity) (twoPhi0ACoeff_zero a b) (twoPhi0BCoeff_zero a b)
    (norm_twoPhi0ACoeff_le a b) (norm_twoPhi0BCoeff_le a b)

/-- `ySolTheta` with `twoPhi0ACoeff a b`, `twoPhi0BCoeff a b` evaluated at $x / q$ solves
`\eqref{2phi0diffeq}` for small $x \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem ySolTheta_twoPhi0_satisfies_q_difference {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a b : ℂ) :
    ∃ R > (0 : ℝ), ∀ x ∈ Complex.slitPlane ∩ Metric.ball (0 : ℂ) R,
      let w := fun t : ℂ ↦ ySolTheta q (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (t / (q : ℂ))
      x * w (x * (q : ℂ)⁻¹ ^ 2) + ((q : ℂ) - (a + b) * x) * w (x * (q : ℂ)⁻¹) -
        ((q : ℂ) - a * b * x) * w x = 0 :=
  twoPhi0_qdiff_of_ySol hq0 a b <| ySolTheta_satisfies_q_difference hq0 hq1 (by positivity)
    (by positivity) (twoPhi0ACoeff_zero a b) (twoPhi0BCoeff_zero a b)
    (norm_twoPhi0ACoeff_le a b) (norm_twoPhi0BCoeff_le a b)

/-- `ySolDiscrete` with `twoPhi0ACoeff a b`, `twoPhi0BCoeff a b` evaluated at $x / q$ solves
`\eqref{2phi0diffeq}` for $\lambda > 0$ and small $x \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem ySolDiscrete_twoPhi0_satisfies_q_difference {q lam : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hlam : 0 < lam) (a b : ℂ) :
    ∃ R > (0 : ℝ), ∀ x ∈ Complex.slitPlane ∩ Metric.ball (0 : ℂ) R,
      let w := fun t : ℂ ↦
        ySolDiscrete q (lam : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (t / (q : ℂ))
      x * w (x * (q : ℂ)⁻¹ ^ 2) + ((q : ℂ) - (a + b) * x) * w (x * (q : ℂ)⁻¹) -
        ((q : ℂ) - a * b * x) * w x = 0 :=
  twoPhi0_qdiff_of_ySol hq0 a b <| ySolDiscrete_satisfies_q_difference hq0 hq1 hlam (by positivity)
    (by positivity) (twoPhi0ACoeff_zero a b) (twoPhi0BCoeff_zero a b)
    (norm_twoPhi0ACoeff_le a b) (norm_twoPhi0BCoeff_le a b)

end TwoPhi0Solutions

end Papers.arxiv_2611_12688
