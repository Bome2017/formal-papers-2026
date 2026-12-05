module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taro Kimura, "Determinantal formulas for
   Sklyanin-Whittaker integrals", arXiv:2603.12438 (v1), https://arxiv.org/abs/2603.12438.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.CircularMorris
public import Papers.arxiv_2603_12438.RosengrenSchlosserA
public import Papers.arxiv_2603_12438.RosengrenSchlosserB
public import Papers.arxiv_2603_12438.RosengrenSchlosserC
public import Papers.arxiv_2603_12438.RosengrenSchlosserD
public import Papers.arxiv_2603_12438.SklyaninIntegral

import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# $q$-Sklyanin--Whittaker Integrals and Toeplitz--Hankel Determinants

Definition of $Z_G^{(q)}$ (eq. 2.32), Proposition 2.13 Toeplitz--Hankel determinantal
formulas (eqs. 2.38a--2.38d), and the $q = 0$ Cartan torus specialization (eq. 2.40) of
Taro Kimura, *Determinantal formulas for Sklyanin--Whittaker integrals* (`arXiv:2603.12438v1`).
-/

@[expose] public section

namespace Papers.arxiv_2603_12438

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Real

/-! ### Proposition 2.13: $q$-Sklyanin--Whittaker integral and Toeplitz--Hankel determinants -/

/-- The $q$-Sklyanin--Whittaker integral $Z_G^{(q)}$ over the maximal torus $\mathbb{T}^n$
parameterized by $\theta \in (0, 2\pi]^n$ with normalized Haar measure
`ProbabilityTheory.zeroTwoPiProbMeasure` (eq. 2.32). -/
noncomputable def qSklyaninWhittakerIntegral (G : ClassicalRootType) (n : ℕ) (q : ℂ)
    (w : ℂ → ℂ) : ℂ :=
  (weylGroupOrder G n : ℂ)⁻¹ *
    ∫ θ : Fin n → ℝ,
      qRootProd G q (fun i ↦ Complex.exp (Complex.I * (θ i : ℂ))) *
        ∏ i : Fin n, w (Complex.exp (Complex.I * (θ i : ℂ)))
      ∂Measure.pi (fun _ ↦ ProbabilityTheory.zeroTwoPiProbMeasure)

/-- Definitional unfolding of `qSklyaninWhittakerIntegral`. -/
theorem qSklyaninWhittakerIntegral_def (G : ClassicalRootType) (n : ℕ) (q : ℂ) (w : ℂ → ℂ) :
    qSklyaninWhittakerIntegral G n q w =
      (weylGroupOrder G n : ℂ)⁻¹ *
        ∫ θ : Fin n → ℝ,
          qRootProd G q (fun i ↦ Complex.exp (Complex.I * (θ i : ℂ))) *
            ∏ i : Fin n, w (Complex.exp (Complex.I * (θ i : ℂ)))
          ∂Measure.pi (fun _ ↦ ProbabilityTheory.zeroTwoPiProbMeasure) := rfl

private lemma integral_zeroTwoPi_exp_I_int (N : ℤ) :
    ∫ θ : ℝ, Complex.exp (Complex.I * (N : ℂ) * (θ : ℂ))
      ∂ProbabilityTheory.zeroTwoPiProbMeasure = if N = 0 then 1 else 0 := by
  rw [ProbabilityTheory.integral_zeroTwoPiProbMeasure]
  by_cases hN : N = 0
  · subst hN
    simp
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  · simp only [hN, ↓reduceIte]
    have hc : Complex.I * (N : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hN)
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (N : ℂ) * (t : ℂ)) /
          (Complex.I * (N : ℂ))) (Complex.exp (Complex.I * (N : ℂ) * (θ : ℂ))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (N : ℂ) * (t : ℂ))
          (Complex.I * (N : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (N : ℂ))
      simpa [mul_div_cancel_right₀ _ hc] using h1.cexp.div_const (Complex.I * (N : ℂ))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _)]
    have h2pi : Complex.exp (Complex.I * (N : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * (N : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
        (N : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    have h0 : Complex.exp (Complex.I * (N : ℂ) * ((0 : ℝ) : ℂ)) = 1 := by simp
    rw [h2pi, h0, sub_self, mul_zero]

private lemma integral_zeroTwoPi_w_mul_exp_I_int {w : ℂ → ℂ} {wCoeff : ℤ → ℂ}
    (hw_sum : ∀ θ : ℝ,
      HasSum (fun r : ℤ ↦ wCoeff r * Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ)))
        (w (Complex.exp (Complex.I * (θ : ℂ)))))
    (hw_abs : Summable fun r : ℤ ↦ ‖wCoeff r‖) (N : ℤ) :
    ∫ θ : ℝ, w (Complex.exp (Complex.I * (θ : ℂ))) *
      Complex.exp (Complex.I * (N : ℂ) * (θ : ℂ))
      ∂ProbabilityTheory.zeroTwoPiProbMeasure = wCoeff (-N) := by
  let F : ℤ → ℝ → ℂ := fun r θ ↦
    wCoeff r * Complex.exp (Complex.I * ((r + N : ℤ) : ℂ) * (θ : ℂ))
  have hfn (θ : ℝ) :
      w (Complex.exp (Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (N : ℂ) * (θ : ℂ)) =
        ∑' r : ℤ, F r θ := by
    rw [← (hw_sum θ).tsum_eq, ← tsum_mul_right]
    refine tsum_congr fun r ↦ ?_
    dsimp only [F]
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hfn)]
  have hF_int (r : ℤ) : Integrable (F r) ProbabilityTheory.zeroTwoPiProbMeasure :=
    ProbabilityTheory.integrable_zeroTwoPiProbMeasure_iff.mpr
      ((continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _)
  have hF_norm (r : ℤ) (θ : ℝ) : ‖F r θ‖ = ‖wCoeff r‖ := by
    dsimp only [F]
    rw [norm_mul, show Complex.I * ((r + N : ℤ) : ℂ) * (θ : ℂ) =
      ((((r + N : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hF_sum : Summable fun r : ℤ ↦ ∫ θ : ℝ, ‖F r θ‖ ∂ProbabilityTheory.zeroTwoPiProbMeasure :=
    hw_abs.congr fun r ↦ by simp_rw [hF_norm]; simp
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hterm (r : ℤ) :
      (∫ θ : ℝ, F r θ ∂ProbabilityTheory.zeroTwoPiProbMeasure) =
        if r = -N then wCoeff (-N) else 0 := by
    dsimp only [F]; rw [integral_const_mul, integral_zeroTwoPi_exp_I_int]
    split_ifs with h1 h2 h2
    · subst h2; simp
    · omega
    · omega
    · simp
  simp_rw [hterm]; rw [tsum_eq_single (-N) (fun r hr ↦ by simp [hr])]; simp

private lemma summable_jacobi_nat {q z : ℂ} (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦
      ‖(-1 : ℂ) ^ (m : ℤ) * q ^ ((m : ℤ) * ((m : ℤ) - 1) / 2) * z ^ (m : ℤ)‖ := by
  have hq_norm : ‖(‖q‖ : ℝ)‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg q)]
  have ht : Tendsto (fun k : ℕ ↦ ‖q‖ ^ k * ‖z‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq_norm).mul_const ‖z‖
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
  have hgeom : Summable fun m : ℕ ↦ (‖q‖ ^ k * ‖z‖) ^ m :=
    summable_geometric_of_lt_one (by positivity) hk
  rw [← summable_nat_add_iff (2 * k + 1)] at hgeom ⊢
  refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun d ↦ ?_
  set m' := d + 2 * k
  have hm_eq : d + (2 * k + 1) = m' + 1 := by omega
  rw [hm_eq]
  have hexp : (((m' + 1 : ℕ) : ℤ) * (((m' + 1 : ℕ) : ℤ) - 1) / 2) =
      (((m' + 1).choose 2 : ℕ) : ℤ) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]; push_cast; exact congrArg (· / 2) (by ring)
  rw [hexp]
  simp only [zpow_natCast, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, mul_pow,
    ← pow_mul]
  have hle : k * (m' + 1) ≤ (m' + 1).choose 2 := by
    have hdiv (p : ℕ) : p = 2 * p / 2 := by omega
    rw [hdiv (k * (m' + 1)), ← Nat.mul_assoc, Nat.choose_two_right, Nat.add_sub_cancel,
      Nat.mul_comm (m' + 1) m']
    exact Nat.div_le_div_right (Nat.mul_le_mul_right (m' + 1) (by omega : 2 * k ≤ m'))
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (norm_nonneg q) hq.le hle) (pow_nonneg (norm_nonneg z) (m' + 1))

private lemma neg_succ_mul_sub_one_div_two (n : ℕ) :
    (-((n + 1 : ℕ) : ℤ)) * (-((n + 1 : ℕ) : ℤ) - 1) / 2 =
      (((n + 1) * n / 2 + (n + 1) : ℕ) : ℤ) := by
  have hchs : (n + 2) * (n + 1) / 2 = (n + 1) * n / 2 + (n + 1) := by
    rw [show (n + 2) * (n + 1) = (n + 1) * n + 2 * (n + 1) by ring,
      Nat.add_mul_div_left _ _ two_pos]
  rw [← hchs]; push_cast; exact congrArg (· / 2) (by ring)

private lemma summable_jacobi_int {q z : ℂ} (hq : ‖q‖ < 1) (_hz : z ≠ 0) :
    Summable fun m : ℤ ↦ ‖(-1 : ℂ) ^ m * q ^ (m * (m - 1) / 2) * z ^ m‖ := by
  refine Summable.of_nat_of_neg_add_one (summable_jacobi_nat hq) ?_
  have hneg := (summable_jacobi_nat (z := q * z⁻¹) hq).comp_injective (add_left_injective 1)
  refine hneg.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  have hn1 : -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hn1, neg_succ_mul_sub_one_div_two n]
  have hexp_pos : ((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 1) / 2 =
      (((n + 1) * n / 2 : ℕ) : ℤ) := by push_cast; exact congrArg (· / 2) (by ring)
  rw [hexp_pos]
  simp only [_root_.zpow_neg, zpow_natCast, mul_pow, pow_add, norm_mul, norm_pow,
    norm_neg, norm_one, one_pow, one_mul, inv_pow, norm_inv]
  ring

private lemma norm_qBinom_le (q : ℂ) (n k : ℕ) :
    ‖QAnalogue.qBinom q n k‖ ≤ QAnalogue.qBinom ‖q‖ n k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [QAnalogue.qBinom_eq_zero_of_lt]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [QAnalogue.qBinom_succ_succ', QAnalogue.qBinom_succ_succ']
      refine (norm_add_le _ _).trans (add_le_add (ih (k + 1)) ?_)
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (ih k) (pow_nonneg (norm_nonneg q) _)

private lemma qBinom_mul_qPochhammer_mul_qPochhammer_self {R : Type*} [CommRing R] (q : R)
    {n k : ℕ} (hk : k ≤ n) :
    QAnalogue.qBinom q n k * QAnalogue.qPochhammer q q k * QAnalogue.qPochhammer q q (n - k) =
      QAnalogue.qPochhammer q q n := by
  rw [QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial,
    QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial,
    QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial]
  have h1 : QAnalogue.qBinom q n k * ((1 - q) ^ k * QAnalogue.qFactorial q k) *
      ((1 - q) ^ (n - k) * QAnalogue.qFactorial q (n - k)) =
      (1 - q) ^ (k + (n - k)) *
        (QAnalogue.qBinom q n k * QAnalogue.qFactorial q k * QAnalogue.qFactorial q (n - k)) := by
    rw [pow_add]; ring
  rw [h1, QAnalogue.qBinom_mul_qFactorial_mul_qFactorial, Nat.add_sub_cancel' hk]; exact hk

private lemma qPochhammer_self_eq_prod_range {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    QAnalogue.qPochhammer q q n = ∏ m ∈ Finset.range n, (1 - q ^ (m + 1)) := by
  induction n with
  | zero => simp [QAnalogue.qPochhammer_zero]
  | succ n ih => rw [QAnalogue.qPochhammer_succ_right, ih, Finset.prod_range_succ, ← pow_succ']

private lemma prod_range_le_one (f : ℕ → ℝ) (h0 : ∀ n, 0 ≤ f n) (h1 : ∀ n, f n ≤ 1) (M : ℕ) :
    ∏ n ∈ Finset.range M, f n ≤ 1 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.prod_range_succ]
    exact (mul_le_mul ih (h1 M) (h0 M) zero_le_one).trans_eq (one_mul 1)

private lemma thetaQ_eq_tsum {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    thetaQ q z = (TauCeti.qPochhammerInf q q)⁻¹ *
      ∑' m : ℤ, (-1 : ℂ) ^ m * q ^ (m * (m - 1) / 2) * z ^ m := by
  have hqp_ne : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  -- Use finite symmetric Jacobi identity `QAnalogue.prod_one_add_mul_one_add_eq_sum_Icc`
  have hab : (-z) * (-q * z⁻¹) = q := by field_simp [hz]
  have hfin (N : ℕ) :
      (∏ i ∈ Finset.range N, (1 - z * q ^ i) * (1 - q ^ (i + 1) * z⁻¹)) =
        ∑' k : ℤ,
          if -(N : ℤ) ≤ k ∧ k ≤ N then
            QAnalogue.qBinom q (2 * N) (N + k).toNat *
              ((-1 : ℂ) ^ k * q ^ (k * (k - 1) / 2) * z ^ k)
          else 0 := by
    have hpoly := QAnalogue.prod_one_add_mul_one_add_eq_sum_Icc (-z) (-q * z⁻¹) N
    have hprod_eq :
        (∏ i ∈ Finset.range N, (1 + (-z) * ((-z) * (-q * z⁻¹)) ^ i) *
          (1 + (-q * z⁻¹) * ((-z) * (-q * z⁻¹)) ^ i)) =
        ∏ i ∈ Finset.range N, (1 - z * q ^ i) * (1 - q ^ (i + 1) * z⁻¹) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hab, pow_succ']; ring
    rw [hprod_eq] at hpoly
    rw [hpoly, tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) N) (fun k hk ↦ by
      simp [Finset.mem_Icc.not.mp hk])]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Icc.mp hk, and_self, ↓reduceIte]
    rw [QAnalogue.jacobiTerm_eq_mul_pow, hab]
    congr 1
    cases k with
    | ofNat n =>
      simp only [Int.ofNat_eq_natCast, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast,
        zpow_natCast]
      rw [show (-z) ^ n = (-1 : ℂ) ^ n * z ^ n by rw [neg_eq_neg_one_mul, mul_pow]]
      have hexp : ((n : ℤ) * ((n : ℤ) - 1) / 2) = ((n * (n - 1) / 2 : ℕ) : ℤ) := by
        cases n with
        | zero => simp
        | succ m =>
          rw [Nat.add_sub_cancel]
          push_cast
          exact congrArg (· / 2) (by ring)
      rw [hexp, zpow_natCast]; ring
    | negSucc n =>
      have hnot : ¬ (0 : ℤ) ≤ Int.negSucc n := by omega
      simp only [hnot, ↓reduceIte, Int.natAbs_negSucc]
      have hsucc : n.succ = n + 1 := rfl
      rw [hsucc, Nat.add_sub_cancel]
      have hneg : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
      rw [hneg, neg_succ_mul_sub_one_div_two n, _root_.zpow_neg, _root_.zpow_neg,
        zpow_natCast, zpow_natCast, zpow_natCast, pow_add q ((n + 1) * n / 2) (n + 1),
        mul_pow (-q) z⁻¹ (n + 1), inv_pow,
        show (-q) ^ (n + 1) = (-1 : ℂ) ^ (n + 1) * q ^ (n + 1) by
          rw [neg_eq_neg_one_mul, mul_pow],
        ← inv_pow (-1 : ℂ) (n + 1), show (-1 : ℂ)⁻¹ = -1 by norm_num]
      ring
  have hlim_lhs : Tendsto (fun N : ℕ ↦
      ∏ i ∈ Finset.range N, (1 - z * q ^ i) * (1 - q ^ (i + 1) * z⁻¹)) atTop
      (𝓝 (thetaQ q z)) := by
    have hm1 : Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1) * z :=
      TauCeti.multipliable_one_sub_pow_mul hq z
    have hm1' : Multipliable fun n : ℕ ↦ (fun i : ℕ ↦ 1 - z * q ^ i) (n + 1) :=
      hm1.congr fun n ↦ by dsimp only; ring
    have hm2 : Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1) * z⁻¹ :=
      TauCeti.multipliable_one_sub_pow_mul hq z⁻¹
    have hp1 : HasProd (fun i : ℕ ↦ 1 - z * q ^ i)
        ((1 - z) * ∏' n : ℕ, (1 - q ^ (n + 1) * z)) := by
      have hz0 := HasProd.zero_mul (f := fun i : ℕ ↦ 1 - z * q ^ i) hm1'.hasProd
      have ht_eq : (∏' n : ℕ, (1 - z * q ^ (n + 1))) = ∏' n : ℕ, (1 - q ^ (n + 1) * z) :=
        tprod_congr fun n ↦ by ring
      simpa only [pow_zero, mul_one, ht_eq] using hz0
    have hprod_val : ((1 - z) * ∏' n : ℕ, (1 - q ^ (n + 1) * z)) *
        (∏' n : ℕ, (1 - q ^ (n + 1) * z⁻¹)) = thetaQ q z := by
      rw [mul_assoc, ← (hm1.hasProd.mul hm2.hasProd).tprod_eq, thetaQ_def, TauCeti.qTheta_def]
    rw [← hprod_val]
    simpa only [← Finset.prod_mul_distrib] using
      hp1.tendsto_prod_nat.mul hm2.hasProd.tendsto_prod_nat
  have hlim_qp (c : ℤ) : Tendsto (fun N : ℕ ↦ QAnalogue.qPochhammer q q (N + c).toNat) atTop
      (𝓝 (TauCeti.qPochhammerInf q q)) := by
    simp_rw [qPochhammer_self_eq_prod_range]
    have hm_qq : Multipliable fun n : ℕ ↦ (fun m : ℕ ↦ 1 - q ^ (m + 1)) (n + 1) :=
      (TauCeti.multipliable_one_sub_pow_mul hq q).congr fun m ↦ by dsimp only; rw [← pow_succ]
    have hp_qq : HasProd (fun m : ℕ ↦ 1 - q ^ (m + 1)) (TauCeti.qPochhammerInf q q) := by
      have hz0 := HasProd.zero_mul (f := fun m : ℕ ↦ 1 - q ^ (m + 1)) hm_qq.hasProd
      have ht_eq : (∏' m : ℕ, (1 - q ^ (m + 1 + 1))) = ∏' m : ℕ, (1 - q ^ (m + 1) * q) :=
        tprod_congr fun m ↦ by rw [pow_succ]
      simpa only [zero_add, pow_one, ht_eq, ← TauCeti.qPochhammerInf_def] using hz0
    refine hp_qq.tendsto_prod_nat.comp ?_
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨b + c.natAbs, fun N hN ↦ by omega⟩
  have hq_norm : ‖(‖q‖ : ℝ)‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg q)]
  have hp_norm_qq : HasProd (fun m : ℕ ↦ 1 - ‖q‖ ^ (m + 1)) (TauCeti.qPochhammerInf ‖q‖ ‖q‖) := by
    have hm_nqq : Multipliable fun n : ℕ ↦ (fun m : ℕ ↦ 1 - ‖q‖ ^ (m + 1)) (n + 1) :=
      (TauCeti.multipliable_one_sub_pow_mul hq_norm ‖q‖).congr fun m ↦ by
        dsimp only; rw [← pow_succ]
    have hz0 := HasProd.zero_mul (f := fun m : ℕ ↦ 1 - ‖q‖ ^ (m + 1)) hm_nqq.hasProd
    have ht_eq : (∏' m : ℕ, (1 - ‖q‖ ^ (m + 1 + 1))) = ∏' m : ℕ, (1 - ‖q‖ ^ (m + 1) * ‖q‖) :=
      tprod_congr fun m ↦ by rw [pow_succ]
    simpa only [zero_add, pow_one, ht_eq, ← TauCeti.qPochhammerInf_def] using hz0
  have hdom_qp : 0 < TauCeti.qPochhammerInf ‖q‖ ‖q‖ := by
    have hnn : 0 ≤ TauCeti.qPochhammerInf ‖q‖ ‖q‖ :=
      ge_of_tendsto' hp_norm_qq.tendsto_prod_nat fun N ↦
        Finset.prod_nonneg fun m _ ↦ sub_nonneg.mpr (pow_le_one₀ (norm_nonneg q) hq.le)
    exact lt_of_le_of_ne hnn
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_norm hq_norm).symm
  have hlim_rhs : Tendsto (fun N : ℕ ↦
      ∑' k : ℤ,
        if -(N : ℤ) ≤ k ∧ k ≤ N then
          QAnalogue.qBinom q (2 * N) (N + k).toNat *
            ((-1 : ℂ) ^ k * q ^ (k * (k - 1) / 2) * z ^ k)
        else 0) atTop
      (𝓝 (∑' k : ℤ, (TauCeti.qPochhammerInf q q)⁻¹ *
        ((-1 : ℂ) ^ k * q ^ (k * (k - 1) / 2) * z ^ k))) := by
    refine tendsto_tsum_of_dominated_convergence
      ((summable_jacobi_int hq hz).mul_left ((TauCeti.qPochhammerInf ‖q‖ ‖q‖) ^ 2)⁻¹)
      (fun k ↦ ?_) (Filter.Eventually.of_forall fun N k ↦ ?_)
    · have hev : ∀ᶠ N : ℕ in atTop, -(N : ℤ) ≤ k ∧ k ≤ N := by
        rw [Filter.eventually_atTop]
        exact ⟨k.natAbs, fun N hN ↦ ⟨by omega, by omega⟩⟩
      have hbin : Tendsto (fun N : ℕ ↦ QAnalogue.qBinom q (2 * N) (N + k).toNat) atTop
          (𝓝 (TauCeti.qPochhammerInf q q)⁻¹) := by
        have hlim_qp0 : Tendsto (fun N : ℕ ↦ QAnalogue.qPochhammer q q N) atTop
            (𝓝 (TauCeti.qPochhammerInf q q)) := by
          simpa only [add_zero, Int.toNat_natCast] using hlim_qp 0
        have hqp2 : Tendsto (fun N : ℕ ↦ QAnalogue.qPochhammer q q (2 * N)) atTop
            (𝓝 (TauCeti.qPochhammerInf q q)) :=
          (hlim_qp0.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun N hN ↦ by omega⟩)).congr
            fun _ ↦ rfl
        have hqpk := hlim_qp k
        have hqpnk : Tendsto (fun N : ℕ ↦ QAnalogue.qPochhammer q q (2 * N - (N + k).toNat)) atTop
            (𝓝 (TauCeti.qPochhammerInf q q)) := by
          refine (hlim_qp (-k)).congr' ?_
          filter_upwards [hev] with N hN
          congr 1; omega
        have hratio : Tendsto (fun N : ℕ ↦
            QAnalogue.qPochhammer q q (2 * N) /
              (QAnalogue.qPochhammer q q (N + k).toNat *
                QAnalogue.qPochhammer q q (2 * N - (N + k).toNat))) atTop
            (𝓝 (TauCeti.qPochhammerInf q q /
              (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf q q))) :=
          hqp2.div (hqpk.mul hqpnk) (mul_ne_zero hqp_ne hqp_ne)
        rw [show TauCeti.qPochhammerInf q q /
            (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf q q) =
            (TauCeti.qPochhammerInf q q)⁻¹ by field_simp [hqp_ne]] at hratio
        have hne (s : ℕ) : QAnalogue.qPochhammer q q s ≠ 0 := by
          rw [qPochhammer_self_eq_prod_range]
          refine Finset.prod_ne_zero_iff.mpr fun m _ hm ↦ ?_
          have h1 : ‖q ^ (m + 1)‖ < 1 := by
            rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq m.succ_ne_zero
          rw [sub_eq_zero] at hm; rw [← hm, norm_one] at h1; exact lt_irrefl 1 h1
        refine hratio.congr' ?_
        filter_upwards [hev] with N hN
        have hle : (N + k).toNat ≤ 2 * N := by omega
        have hrel := qBinom_mul_qPochhammer_mul_qPochhammer_self q hle
        rw [← hrel, mul_assoc, mul_div_cancel_right₀ _ (mul_ne_zero (hne _) (hne _))]
      refine (hbin.mul_const _).congr' ?_
      filter_upwards [hev] with N hN
      split_ifs
      rfl
    · split_ifs with hk
      · rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hle : (N + k).toNat ≤ 2 * N := by omega
        have hrel := qBinom_mul_qPochhammer_mul_qPochhammer_self ‖q‖ hle
        have hqp_ge (s : ℕ) :
            TauCeti.qPochhammerInf ‖q‖ ‖q‖ ≤ QAnalogue.qPochhammer ‖q‖ ‖q‖ s := by
          rw [qPochhammer_self_eq_prod_range]
          have hm_tail : Multipliable fun n : ℕ ↦ (fun m ↦ 1 - ‖q‖ ^ (m + 1)) (n + s) :=
            (TauCeti.multipliable_one_sub_pow_mul hq_norm (‖q‖ ^ s)).congr fun n ↦ by
              dsimp only; rw [← pow_add]; congr 2; omega
          have hsplit : TauCeti.qPochhammerInf ‖q‖ ‖q‖ =
              (∏ i ∈ Finset.range s, (1 - ‖q‖ ^ (i + 1))) *
                ∏' n : ℕ, (1 - ‖q‖ ^ (n + s + 1)) :=
            hp_norm_qq.unique hm_tail.hasProd.prod_range_mul
          have htail_le : (∏' n : ℕ, (1 - ‖q‖ ^ (n + s + 1))) ≤ 1 :=
            le_of_tendsto' hm_tail.hasProd.tendsto_prod_nat
              (prod_range_le_one _ (fun _ ↦ sub_nonneg.mpr (pow_le_one₀ (norm_nonneg q) hq.le))
                (fun _ ↦ sub_le_self 1 (pow_nonneg (norm_nonneg q) _)))
          rw [hsplit]
          exact mul_le_of_le_one_right
            (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (pow_le_one₀ (norm_nonneg q) hq.le))
            htail_le
        have hqp_le_one : QAnalogue.qPochhammer ‖q‖ ‖q‖ (2 * N) ≤ 1 := by
          rw [qPochhammer_self_eq_prod_range]
          exact prod_range_le_one _ (fun _ ↦ sub_nonneg.mpr (pow_le_one₀ (norm_nonneg q) hq.le))
            (fun _ ↦ sub_le_self 1 (pow_nonneg (norm_nonneg q) _)) (2 * N)
        have hbin_nn : 0 ≤ QAnalogue.qBinom ‖q‖ (2 * N) (N + k).toNat := by
          have : 0 ≤ QAnalogue.qBinom ‖q‖ (2 * N) (N + k).toNat *
              QAnalogue.qPochhammer ‖q‖ ‖q‖ (N + k).toNat *
              QAnalogue.qPochhammer ‖q‖ ‖q‖ (2 * N - (N + k).toNat) := by
            rw [hrel, qPochhammer_self_eq_prod_range]
            exact Finset.prod_nonneg fun m _ ↦ sub_nonneg.mpr (pow_le_one₀ (norm_nonneg q) hq.le)
          exact nonneg_of_mul_nonneg_left
            (nonneg_of_mul_nonneg_left this (hdom_qp.trans_le (hqp_ge _)))
            (hdom_qp.trans_le (hqp_ge _))
        have hprod_ge : (TauCeti.qPochhammerInf ‖q‖ ‖q‖) ^ 2 ≤
            QAnalogue.qPochhammer ‖q‖ ‖q‖ (N + k).toNat *
              QAnalogue.qPochhammer ‖q‖ ‖q‖ (2 * N - (N + k).toNat) := by
          rw [sq]
          exact mul_le_mul (hqp_ge _) (hqp_ge _) hdom_qp.le (hdom_qp.trans_le (hqp_ge _)).le
        have hle2 : QAnalogue.qBinom ‖q‖ (2 * N) (N + k).toNat *
            (TauCeti.qPochhammerInf ‖q‖ ‖q‖) ^ 2 ≤ 1 := by
          calc QAnalogue.qBinom ‖q‖ (2 * N) (N + k).toNat *
                (TauCeti.qPochhammerInf ‖q‖ ‖q‖) ^ 2
            _ ≤ QAnalogue.qBinom ‖q‖ (2 * N) (N + k).toNat *
                  (QAnalogue.qPochhammer ‖q‖ ‖q‖ (N + k).toNat *
                    QAnalogue.qPochhammer ‖q‖ ‖q‖ (2 * N - (N + k).toNat)) :=
                mul_le_mul_of_nonneg_left hprod_ge hbin_nn
            _ = QAnalogue.qPochhammer ‖q‖ ‖q‖ (2 * N) := by rw [← mul_assoc, hrel]
            _ ≤ 1 := hqp_le_one
        have hbin_le : QAnalogue.qBinom ‖q‖ (2 * N) (N + k).toNat ≤
            ((TauCeti.qPochhammerInf ‖q‖ ‖q‖) ^ 2)⁻¹ := by
          rw [inv_eq_one_div]; exact (le_div_iff₀ (pow_pos hdom_qp 2)).mpr hle2
        exact (norm_qBinom_le q (2 * N) (N + k).toNat).trans hbin_le
      · rw [norm_zero]; positivity
  simp_rw [hfin] at hlim_lhs
  rw [← tsum_mul_left]
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

private lemma integral_zeroTwoPi_w_mul_zpow_mul_thetaQ {Q c : ℂ} (hQ : ‖Q‖ < 1) (hc : c ≠ 0)
    {w : ℂ → ℂ} {wCoeff : ℤ → ℂ}
    (hw_sum : ∀ θ : ℝ,
      HasSum (fun r : ℤ ↦ wCoeff r * Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ)))
        (w (Complex.exp (Complex.I * (θ : ℂ)))))
    (hw_abs : Summable fun r : ℤ ↦ ‖wCoeff r‖) (a s : ℤ) :
    ∫ θ : ℝ, w (Complex.exp (Complex.I * (θ : ℂ))) *
      (Complex.exp (Complex.I * (θ : ℂ))) ^ a *
      thetaQ Q (c * (Complex.exp (Complex.I * (θ : ℂ))) ^ s)
      ∂ProbabilityTheory.zeroTwoPiProbMeasure =
    (TauCeti.qPochhammerInf Q Q)⁻¹ *
      ∑' m : ℤ, (-1 : ℂ) ^ m * Q ^ (m * (m - 1) / 2) * c ^ m * wCoeff (-a - s * m) := by
  have hnorm_w (r : ℤ) (θ : ℝ) :
      ‖wCoeff r * Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ))‖ = ‖wCoeff r‖ := by
    rw [norm_mul, show Complex.I * (r : ℂ) * (θ : ℂ) = (((r : ℝ) * θ : ℝ) : ℂ) * Complex.I
      by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hw_bound : ∀ θ : ℝ, ‖w (Complex.exp (Complex.I * (θ : ℂ)))‖ ≤ ∑' r : ℤ, ‖wCoeff r‖ := by
    intro θ
    rw [← (hw_sum θ).tsum_eq]
    exact (norm_tsum_le_tsum_norm (hw_abs.congr fun r ↦ (hnorm_w r θ).symm)).trans
      (le_of_eq (tsum_congr fun r ↦ hnorm_w r θ))
  have hw_cont : Continuous fun θ : ℝ ↦ w (Complex.exp (Complex.I * (θ : ℂ))) := by
    have hfun : (fun θ : ℝ ↦ w (Complex.exp (Complex.I * (θ : ℂ)))) =
        fun θ : ℝ ↦ ∑' r : ℤ, wCoeff r * Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ)) :=
      funext fun θ ↦ (hw_sum θ).tsum_eq.symm
    rw [hfun]
    refine continuous_tsum (fun r ↦ by fun_prop) hw_abs fun r θ ↦ ?_
    exact (hnorm_w r θ).le
  let F : ℤ → ℝ → ℂ := fun m θ ↦
    ((TauCeti.qPochhammerInf Q Q)⁻¹ * ((-1 : ℂ) ^ m * Q ^ (m * (m - 1) / 2) * c ^ m)) *
      (w (Complex.exp (Complex.I * (θ : ℂ))) *
        Complex.exp (Complex.I * ((a + s * m : ℤ) : ℂ) * (θ : ℂ)))
  have hfn (θ : ℝ) :
      w (Complex.exp (Complex.I * (θ : ℂ))) * (Complex.exp (Complex.I * (θ : ℂ))) ^ a *
        thetaQ Q (c * (Complex.exp (Complex.I * (θ : ℂ))) ^ s) =
      ∑' m : ℤ, F m θ := by
    rw [thetaQ_eq_tsum hQ (mul_ne_zero hc (zpow_ne_zero _ (exp_ne_zero _))),
      ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    dsimp only [F]
    rw [mul_zpow, ← zpow_mul, ← Complex.exp_int_mul, ← Complex.exp_int_mul]
    have hexp : Complex.exp ((a : ℂ) * (Complex.I * (θ : ℂ))) *
        Complex.exp (((s * m : ℤ) : ℂ) * (Complex.I * (θ : ℂ))) =
        Complex.exp (Complex.I * ((a + s * m : ℤ) : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination (w (Complex.exp (Complex.I * (θ : ℂ))) *
      (TauCeti.qPochhammerInf Q Q)⁻¹ *
      ((-1 : ℂ) ^ m * Q ^ (m * (m - 1) / 2) * c ^ m)) * hexp
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hfn)]
  have hF_int (m : ℤ) : Integrable (F m) ProbabilityTheory.zeroTwoPiProbMeasure :=
    ProbabilityTheory.integrable_zeroTwoPiProbMeasure_iff.mpr
      ((continuous_const.mul (hw_cont.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)))).intervalIntegrable _ _)
  have hF_sum : Summable fun m : ℤ ↦ ∫ θ : ℝ, ‖F m θ‖ ∂ProbabilityTheory.zeroTwoPiProbMeasure := by
    let Bw : ℝ := max (∑' r : ℤ, ‖wCoeff r‖) 0
    refine ((summable_jacobi_int hQ hc).mul_left
      (‖(TauCeti.qPochhammerInf Q Q)⁻¹‖ * Bw)).of_nonneg_of_le
      (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun m ↦ ?_
    have hpt (θ : ℝ) : ‖F m θ‖ ≤
        (‖(TauCeti.qPochhammerInf Q Q)⁻¹‖ * Bw) *
          ‖(-1 : ℂ) ^ m * Q ^ (m * (m - 1) / 2) * c ^ m‖ := by
      dsimp only [F]
      rw [norm_mul, norm_mul (TauCeti.qPochhammerInf Q Q)⁻¹, norm_mul (w _),
        show Complex.I * ((a + s * m : ℤ) : ℂ) * (θ : ℂ) =
          ((((a + s * m : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      have h1 : ‖w (Complex.exp (Complex.I * (θ : ℂ)))‖ ≤ Bw :=
        (hw_bound θ).trans (le_max_left _ _)
      calc ‖(TauCeti.qPochhammerInf Q Q)⁻¹‖ *
            ‖(-1 : ℂ) ^ m * Q ^ (m * (m - 1) / 2) * c ^ m‖ *
            ‖w (Complex.exp (Complex.I * (θ : ℂ)))‖
        _ ≤ ‖(TauCeti.qPochhammerInf Q Q)⁻¹‖ *
              ‖(-1 : ℂ) ^ m * Q ^ (m * (m - 1) / 2) * c ^ m‖ * Bw := by gcongr
        _ = _ := by ring
    calc (∫ θ : ℝ, ‖F m θ‖ ∂ProbabilityTheory.zeroTwoPiProbMeasure)
      _ ≤ ∫ _ : ℝ, (‖(TauCeti.qPochhammerInf Q Q)⁻¹‖ * Bw) *
            ‖(-1 : ℂ) ^ m * Q ^ (m * (m - 1) / 2) * c ^ m‖
            ∂ProbabilityTheory.zeroTwoPiProbMeasure :=
          integral_mono (hF_int m).norm (integrable_const _) hpt
      _ = _ := by simp
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  dsimp only [F]
  rw [integral_const_mul, integral_zeroTwoPi_w_mul_exp_I_int hw_sum hw_abs (a + s * m)]
  have hexp : -(a + s * m) = -a - s * m := by ring
  rw [hexp]; ring

private lemma integrable_zeroTwoPi_w_mul_zpow_mul_thetaQ {Q c : ℂ} (hQ : ‖Q‖ < 1)
    {w : ℂ → ℂ} {wCoeff : ℤ → ℂ}
    (hw_sum : ∀ θ : ℝ,
      HasSum (fun r : ℤ ↦ wCoeff r * Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ)))
        (w (Complex.exp (Complex.I * (θ : ℂ)))))
    (hw_abs : Summable fun r : ℤ ↦ ‖wCoeff r‖) (a s : ℤ) :
    Integrable (fun θ : ℝ ↦ w (Complex.exp (Complex.I * (θ : ℂ))) *
      (Complex.exp (Complex.I * (θ : ℂ))) ^ a *
      thetaQ Q (c * (Complex.exp (Complex.I * (θ : ℂ))) ^ s))
      ProbabilityTheory.zeroTwoPiProbMeasure := by
  have hw_cont : Continuous fun θ : ℝ ↦ w (Complex.exp (Complex.I * (θ : ℂ))) := by
    have hfun : (fun θ : ℝ ↦ w (Complex.exp (Complex.I * (θ : ℂ)))) =
        fun θ : ℝ ↦ ∑' r : ℤ, wCoeff r * Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ)) :=
      funext fun θ ↦ (hw_sum θ).tsum_eq.symm
    rw [hfun]
    refine continuous_tsum (fun r ↦ by fun_prop) hw_abs fun r θ ↦ ?_
    rw [norm_mul, show Complex.I * (r : ℂ) * (θ : ℂ) = (((r : ℝ) * θ : ℝ) : ℂ) * Complex.I
      by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hth_cont : Continuous fun θ : ℝ ↦
      thetaQ Q (c * (Complex.exp (Complex.I * (θ : ℂ))) ^ s) := by
    have h1 : (fun θ : ℝ ↦ thetaQ Q (c * (Complex.exp (Complex.I * (θ : ℂ))) ^ s)) =
        fun θ : ℝ ↦ TauCeti.qTheta Q (c * (Complex.exp (Complex.I * (θ : ℂ))) ^ s) := rfl
    rw [h1]
    rcases eq_or_ne c 0 with rfl | hc
    · simp [continuous_const]
    · refine (TauCeti.differentiableOn_qTheta hQ).continuousOn.comp_continuous
        (continuous_const.mul ((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).zpow₀ s fun θ ↦
          Or.inl (exp_ne_zero _))) fun θ ↦
        mul_ne_zero hc (zpow_ne_zero _ (exp_ne_zero _))
  exact ProbabilityTheory.integrable_zeroTwoPiProbMeasure_iff.mpr
    ((hw_cont.mul ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).zpow₀ a fun _ ↦
      Or.inl (exp_ne_zero _)) |>.mul hth_cont).intervalIntegrable _ _)

private lemma norm_det_le_factorial_mul_pow {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hM : ∀ i j, ‖M i j‖ ≤ C) :
    ‖M.det‖ ≤ (n.factorial : ℝ) * C ^ n := by
  rw [Matrix.det_apply]
  simp only [Units.smul_def, zsmul_eq_mul]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ σ : Equiv.Perm (Fin n), ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j : Fin n, M (σ j) j‖
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), C ^ n := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        have hsign_norm : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
        rw [norm_mul, hsign_norm, one_mul, norm_prod]
        have hprod (s : Finset (Fin n)) : (∏ j ∈ s, ‖M (σ j) j‖) ≤ C ^ s.card := by
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
            exact mul_le_mul (hM (σ a) a) ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hC
        simpa using hprod Finset.univ
    _ = (n.factorial : ℝ) * C ^ n := by simp [Fintype.card_perm, Fintype.card_fin]

private lemma summable_norm_thetaInvCoeff_mul_zpow {q t : ℂ} (hqt : ‖q‖ < ‖t‖) (ht : ‖t‖ < 1) :
    Summable fun k : ℤ ↦ ‖thetaInvCoeff q k * t ^ k‖ := by
  have hq : ‖q‖ < 1 := hqt.trans ht
  have hp : Summable fun k : ℕ ↦
      ∑' n : ℕ, ‖(-1 : ℂ) ^ n * q ^ ((n + 1).choose 2 + k * n) * t ^ k‖ :=
    (summable_thetaInv_pos hq ht).prod_symm.prod.congr fun k ↦
      tsum_congr fun n ↦ by dsimp only [Prod.swap]
  have hn : Summable fun k : ℕ ↦
      ∑' n : ℕ, ‖(-1 : ℂ) ^ n * q ^ ((n + 1).choose 2 + (k + 1) * (n + 1)) *
        t ^ (-((k + 1 : ℕ) : ℤ))‖ :=
    (summable_thetaInv_neg hqt ht).prod_symm.prod.congr fun k ↦
      tsum_congr fun n ↦ by dsimp only [Prod.swap]
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · refine (hp.mul_left ‖(TauCeti.qPochhammerInf q q ^ 2)⁻¹‖).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have hinj : Function.Injective (fun n : ℕ ↦ (n, k)) := fun _ _ h ↦ (Prod.mk.inj h).1
    have hsk : Summable fun n : ℕ ↦
        ‖(-1 : ℂ) ^ n * q ^ ((n + 1).choose 2 + k * n) * t ^ k‖ :=
      ((summable_thetaInv_pos hq ht).comp_injective hinj).congr fun n ↦ by
        dsimp only [Function.comp_apply]
    rw [thetaInvCoeff_def]
    simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, zpow_natCast]
    rw [mul_assoc, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [← tsum_mul_right]
    exact tsum_of_norm_bounded hsk.hasSum fun _ ↦ le_rfl
  · refine (hn.mul_left ‖(TauCeti.qPochhammerInf q q ^ 2)⁻¹‖).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have hinj : Function.Injective (fun n : ℕ ↦ (n, k)) := fun _ _ h ↦ (Prod.mk.inj h).1
    have hsk : Summable fun n : ℕ ↦
        ‖(-1 : ℂ) ^ n * q ^ ((n + 1).choose 2 + (k + 1) * (n + 1)) *
          t ^ (-((k + 1 : ℕ) : ℤ))‖ :=
      ((summable_thetaInv_neg hqt ht).comp_injective hinj).congr fun n ↦ by
        dsimp only [Function.comp_apply]
    have hk1 : -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hk1, thetaInvCoeff_def]
    have hnot : ¬ (0 : ℤ) ≤ -((k + 1 : ℕ) : ℤ) := by omega
    simp only [hnot, ↓reduceIte, neg_neg, Int.toNat_natCast]
    rw [mul_assoc, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [← tsum_mul_right]
    exact tsum_of_norm_bounded hsk.hasSum fun _ ↦ le_rfl

private lemma det_of_const_mul {n : ℕ} (c : ℂ) (f : Fin n → Fin n → ℂ) :
    (Matrix.of fun i j : Fin n ↦ c * f i j).det = c ^ n * (Matrix.of f).det := by
  have h := Matrix.det_mul_column (fun _ : Fin n ↦ c) (Matrix.of f)
  simp only [Matrix.of_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- **Proposition 2.13(a)**: Toeplitz--Hankel determinantal formula for type $A_{n-1}$
(eq. 2.38a, `1 ≤ n`, `‖q‖ < ‖t‖ < 1`). -/
theorem qSklyaninWhittakerIntegral_A_eq_det {n : ℕ} (hn : 1 ≤ n) {q t : ℂ}
    (hqt : ‖q‖ < ‖t‖) (ht : ‖t‖ < 1) (hq₀ : q ≠ 0)
    {w : ℂ → ℂ} {wCoeff : ℤ → ℂ}
    (hw_sum : ∀ θ : ℝ,
      HasSum (fun r : ℤ ↦ wCoeff r * Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ)))
        (w (Complex.exp (Complex.I * (θ : ℂ)))))
    (hw_abs : Summable fun r : ℤ ↦ ‖wCoeff r‖) :
    qSklyaninWhittakerIntegral .A n q w =
      (TauCeti.qPochhammerInf q q ^ n)⁻¹ *
        ∑' k : ℤ, thetaInvCoeff q k * t ^ k *
          (Matrix.of fun i j : Fin n ↦
            ∑' m : ℤ, (-1 : ℂ) ^ ((n : ℤ) * m) *
              q ^ ((j.1 : ℤ) * m + (n : ℤ) * (m * (m - 1) / 2)) * t ^ m *
              wCoeff ((i.1 : ℤ) - (j.1 : ℤ) - (n : ℤ) * m - k)).det := by
  have hn₀ : n ≠ 0 := by omega
  have hq : ‖q‖ < 1 := hqt.trans ht
  have hqn : ‖q ^ n‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hn₀
  have ht₀ : t ≠ 0 := norm_ne_zero_iff.mp (lt_of_le_of_lt (norm_nonneg q) hqt).ne'
  have hqp1 : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hqp2 : TauCeti.qPochhammerInf (q ^ n) (q ^ n) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqn hqn
  let μ := ProbabilityTheory.zeroTwoPiProbMeasure
  let zOf : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * (θ : ℂ))
  have hz_norm (θ : ℝ) : ‖zOf θ‖ = 1 := by
    simp only [zOf, show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I]
  have hz_ne (θ : ℝ) : zOf θ ≠ 0 := exp_ne_zero _
  let g : Fin n → ℝ → ℂ := fun i θ ↦ (zOf θ) ^ (-(i.1 : ℤ))
  let f : ℤ → Fin n → ℝ → ℂ := fun k j θ ↦
    w (zOf θ) * (zOf θ) ^ (k + (j.1 : ℤ)) *
      thetaQ (q ^ n) (((-1 : ℂ) ^ (n - 1) * q ^ j.1 * t) * (zOf θ) ^ (n : ℤ))
  have hfg_int (k : ℤ) (i j : Fin n) : Integrable (fun θ : ℝ ↦ g i θ * f k j θ) μ := by
    have heq : (fun θ : ℝ ↦ g i θ * f k j θ) =
        fun θ : ℝ ↦ w (zOf θ) * (zOf θ) ^ (-(i.1 : ℤ) + k + (j.1 : ℤ)) *
          thetaQ (q ^ n) (((-1 : ℂ) ^ (n - 1) * q ^ j.1 * t) * (zOf θ) ^ (n : ℤ)) := by
      ext θ; simp only [g, f]
      have h1 : (zOf θ) ^ (-(i.1 : ℤ)) * (zOf θ) ^ (k + (j.1 : ℤ)) =
          (zOf θ) ^ (-(i.1 : ℤ) + k + (j.1 : ℤ)) := by
        rw [← zpow_add₀ (hz_ne θ)]; congr 1; ring
      linear_combination w (zOf θ) *
        thetaQ (q ^ n) (((-1 : ℂ) ^ (n - 1) * q ^ j.1 * t) * (zOf θ) ^ (n : ℤ)) * h1
    rw [heq]
    exact integrable_zeroTwoPi_w_mul_zpow_mul_thetaQ hqn hw_sum hw_abs _ _
  have hpoint (θ : Fin n → ℝ) :
      qRootProd .A q (fun i ↦ zOf (θ i)) * ∏ i : Fin n, w (zOf (θ i)) =
      (TauCeti.qPochhammerInf (q ^ n) (q ^ n) / TauCeti.qPochhammerInf q q) ^ n *
        ∑' k : ℤ, thetaInvCoeff q k * t ^ k *
          ((Matrix.of fun r c : Fin n ↦ g c (θ r)).det *
            (Matrix.of fun r c : Fin n ↦ f k c (θ r)).det) := by
    rw [qRootProd_eq_mul_thetaQ .A hq]
    dsimp only
    rw [prod_thetaQ_A_eq_det q fun i ↦ hz_ne (θ i)]
    have hrs := rosengren_schlosser_A hn hq hq₀ ht₀ (fun i ↦ hz_ne (θ i))
    have hprod_norm : ‖t * ∏ i : Fin n, zOf (θ i)‖ = ‖t‖ := by
      rw [norm_mul, norm_prod]; simp [hz_norm]
    have hth_ne : thetaQ q (t * ∏ i : Fin n, zOf (θ i)) ≠ 0 := by
      refine TauCeti.qTheta_ne_zero hq fun r hr ↦ ?_
      have h1 := congrArg norm hr
      rw [hprod_norm, norm_zpow] at h1
      rcases lt_trichotomy r 0 with hr0 | rfl | hr0
      · have : 1 < ‖q‖ ^ r := one_lt_norm_zpow_of_neg hq hq₀ hr0; linarith
      · rw [zpow_zero] at h1; linarith
      · have hr_nat : r = (r.toNat : ℤ) := (Int.toNat_of_nonneg hr0.le).symm
        have : ‖q‖ ^ r ≤ ‖q‖ := by
          rw [hr_nat, zpow_natCast]
          simpa only [pow_one] using
            pow_le_pow_of_le_one (norm_nonneg q) hq.le (show 1 ≤ r.toNat by omega)
        linarith
    have hW_eq : ellipticVandermondeA q (fun i ↦ zOf (θ i)) =
        (TauCeti.qPochhammerInf (q ^ n) (q ^ n) / TauCeti.qPochhammerInf q q) ^ n *
          (thetaQ q (t * ∏ i : Fin n, zOf (θ i)))⁻¹ *
          (Matrix.of fun r c : Fin n ↦
            zOf (θ r) ^ c.1 * thetaQ (q ^ n) ((-1 : ℂ) ^ (n - 1) * q ^ c.1 * t *
              zOf (θ r) ^ n)).det := by
      rw [hrs, div_pow, div_pow]
      field_simp [hqp1, hqp2, hth_ne]
    rw [hW_eq, ← (hasSum_thetaQ_inv (hprod_norm ▸ hqt) (hprod_norm ▸ ht)).tsum_eq]
    have hterm (k : ℤ) :
        ((TauCeti.qPochhammerInf (q ^ n) (q ^ n) / TauCeti.qPochhammerInf q q) ^ n *
          (thetaInvCoeff q k * (t * ∏ i : Fin n, zOf (θ i)) ^ k) *
          (Matrix.of fun r c : Fin n ↦
            zOf (θ r) ^ c.1 * thetaQ (q ^ n) ((-1 : ℂ) ^ (n - 1) * q ^ c.1 * t *
              zOf (θ r) ^ n)).det) *
        (Matrix.of fun r c : Fin n ↦ zOf (θ r) ^ (-(c.1 : ℤ))).det *
        (∏ i : Fin n, w (zOf (θ i))) =
        (TauCeti.qPochhammerInf (q ^ n) (q ^ n) / TauCeti.qPochhammerInf q q) ^ n *
          (thetaInvCoeff q k * t ^ k *
            ((Matrix.of fun r c : Fin n ↦ g c (θ r)).det *
              (Matrix.of fun r c : Fin n ↦ f k c (θ r)).det)) := by
      rw [mul_zpow, ← Finset.prod_zpow]
      have hdet_mul :
          ((∏ i : Fin n, zOf (θ i) ^ k) * ∏ i : Fin n, w (zOf (θ i))) *
            (Matrix.of fun r c : Fin n ↦
              zOf (θ r) ^ c.1 * thetaQ (q ^ n) ((-1 : ℂ) ^ (n - 1) * q ^ c.1 * t *
                zOf (θ r) ^ n)).det =
          (Matrix.of fun r c : Fin n ↦ f k c (θ r)).det := by
        rw [← Finset.prod_mul_distrib, ← Matrix.det_mul_column]
        congr 1; ext r c
        simp only [Matrix.of_apply, f, zpow_add₀ (hz_ne (θ r)), zpow_natCast]
        ring
      calc ((TauCeti.qPochhammerInf (q ^ n) (q ^ n) / TauCeti.qPochhammerInf q q) ^ n *
            (thetaInvCoeff q k * (t ^ k * ∏ i : Fin n, zOf (θ i) ^ k)) *
            (Matrix.of fun r c : Fin n ↦
              zOf (θ r) ^ c.1 * thetaQ (q ^ n) ((-1 : ℂ) ^ (n - 1) * q ^ c.1 * t *
                zOf (θ r) ^ n)).det) *
          (Matrix.of fun r c : Fin n ↦ zOf (θ r) ^ (-(c.1 : ℤ))).det *
          (∏ i : Fin n, w (zOf (θ i)))
        _ = (TauCeti.qPochhammerInf (q ^ n) (q ^ n) / TauCeti.qPochhammerInf q q) ^ n *
              (thetaInvCoeff q k * t ^ k *
                ((Matrix.of fun r c : Fin n ↦ g c (θ r)).det *
                  (((∏ i : Fin n, zOf (θ i) ^ k) * ∏ i : Fin n, w (zOf (θ i))) *
                    (Matrix.of fun r c : Fin n ↦
                      zOf (θ r) ^ c.1 * thetaQ (q ^ n) ((-1 : ℂ) ^ (n - 1) * q ^ c.1 * t *
                        zOf (θ r) ^ n)).det))) := by
            simp only [g]; ring
        _ = _ := by rw [hdet_mul]
    rw [← tsum_mul_left, ← tsum_mul_right, ← tsum_mul_right, ← tsum_mul_right, ← tsum_mul_left]
    exact tsum_congr hterm
  rw [qSklyaninWhittakerIntegral_def,
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpoint),
    MeasureTheory.integral_const_mul]
  let FK : ℤ → (Fin n → ℝ) → ℂ := fun k θ ↦
    thetaInvCoeff q k * t ^ k *
      ((Matrix.of fun r c : Fin n ↦ g c (θ r)).det *
        (Matrix.of fun r c : Fin n ↦ f k c (θ r)).det)
  have hFK_int (k : ℤ) : Integrable (FK k) (Measure.pi fun _ ↦ μ) :=
    (ProbabilityTheory.integrable_det_mul_det_measure_complex (hfg_int k)).const_mul _
  have hFK_sum : Summable fun k : ℤ ↦ ∫ θ : Fin n → ℝ, ‖FK k θ‖ ∂Measure.pi fun _ ↦ μ := by
    let Bw : ℝ := max (∑' r : ℤ, ‖wCoeff r‖) 0
    have hnorm_w (r : ℤ) (x : ℝ) :
        ‖wCoeff r * Complex.exp (Complex.I * (r : ℂ) * (x : ℂ))‖ = ‖wCoeff r‖ := by
      rw [norm_mul, show Complex.I * (r : ℂ) * (x : ℂ) = (((r : ℝ) * x : ℝ) : ℂ) * Complex.I
        by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hw_bd (x : ℝ) : ‖w (zOf x)‖ ≤ Bw := by
      refine le_trans ?_ (le_max_left _ _)
      dsimp only [zOf]
      rw [← (hw_sum x).tsum_eq]
      exact (norm_tsum_le_tsum_norm (hw_abs.congr fun r ↦ (hnorm_w r x).symm)).trans
        (le_of_eq (tsum_congr fun r ↦ hnorm_w r x))
    let Bth : ℝ := Real.exp ((‖q ^ n‖ * ‖t‖ + ‖q‖ * ‖t‖⁻¹) / (1 - ‖q ^ n‖))
    have hf_bd (k : ℤ) (c : Fin n) (x : ℝ) : ‖f k c x‖ ≤ Bw * (2 * Bth) := by
      simp only [f, norm_mul, norm_zpow, hz_norm, one_zpow, mul_one]
      have hth_le := TauCeti.norm_qTheta_le hqn
        (((-1 : ℂ) ^ (n - 1) * q ^ c.1 * t) * (zOf x) ^ (n : ℤ))
      have harg_norm : ‖((-1 : ℂ) ^ (n - 1) * q ^ c.1 * t) * (zOf x) ^ (n : ℤ)‖ ≤ ‖t‖ := by
        simp only [norm_mul, norm_pow, norm_zpow, norm_neg, norm_one, one_pow, one_mul, hz_norm,
          one_zpow, mul_one]
        exact mul_le_of_le_one_left (norm_nonneg t) (pow_le_one₀ (norm_nonneg q) hq.le)
      have h1sub : ‖1 - ((-1 : ℂ) ^ (n - 1) * q ^ c.1 * t) * (zOf x) ^ (n : ℤ)‖ ≤ 2 := by
        calc ‖1 - _‖ ≤ ‖(1 : ℂ)‖ + ‖((-1 : ℂ) ^ (n - 1) * q ^ c.1 * t) * (zOf x) ^ (n : ℤ)‖ :=
              norm_sub_le _ _
          _ ≤ 1 + ‖t‖ := by rw [norm_one]; linarith
          _ ≤ 2 := by linarith
      have hexp_le : Real.exp (‖q ^ n‖ *
            (‖((-1 : ℂ) ^ (n - 1) * q ^ c.1 * t) * (zOf x) ^ (n : ℤ)‖ +
              ‖((-1 : ℂ) ^ (n - 1) * q ^ c.1 * t) * (zOf x) ^ (n : ℤ)‖⁻¹) /
            (1 - ‖q ^ n‖)) ≤ Bth := by
        dsimp only [Bth]
        refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr hqn.le))
        rw [mul_add]
        refine add_le_add (mul_le_mul_of_nonneg_left harg_norm (norm_nonneg _)) ?_
        simp only [norm_mul, norm_pow, norm_zpow, norm_neg, norm_one, one_pow, one_mul, hz_norm,
          one_zpow, mul_one, mul_inv]
        have hc : c.1 < n := c.2
        have hq_eq : ‖q‖ ^ n * ((‖q‖ ^ c.1)⁻¹ * ‖t‖⁻¹) = ‖q‖ ^ (n - c.1) * ‖t‖⁻¹ := by
          have hpow_n : ‖q‖ ^ n = ‖q‖ ^ (n - c.1) * ‖q‖ ^ c.1 := by
            rw [← pow_add]; congr 1; omega
          rw [hpow_n]
          field_simp [pow_ne_zero c.1 (norm_ne_zero_iff.mpr hq₀)]
        rw [hq_eq]
        exact mul_le_mul_of_nonneg_right
          (by simpa only [pow_one] using
            pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega : 1 ≤ n - c.1))
          (by positivity)
      have hth_bd : ‖thetaQ (q ^ n) (((-1 : ℂ) ^ (n - 1) * q ^ c.1 * t) * (zOf x) ^ (n : ℤ))‖ ≤
          2 * Bth :=
        hth_le.trans (mul_le_mul h1sub hexp_le (Real.exp_pos _).le (by norm_num))
      exact mul_le_mul (hw_bd x) hth_bd (norm_nonneg _) (le_max_right _ _)
    let Cdet : ℝ := ((n.factorial : ℝ) * 1 ^ n) * ((n.factorial : ℝ) * (Bw * (2 * Bth)) ^ n)
    refine ((summable_norm_thetaInvCoeff_mul_zpow hqt ht).mul_left Cdet).of_nonneg_of_le
      (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have hpt (θ : Fin n → ℝ) : ‖FK k θ‖ ≤ Cdet * ‖thetaInvCoeff q k * t ^ k‖ := by
      dsimp only [FK]
      rw [norm_mul, norm_mul ((Matrix.of fun r c : Fin n ↦ g c (θ r)).det),
        mul_comm ‖thetaInvCoeff q k * t ^ k‖]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hg_det :
          ‖(Matrix.of fun r c : Fin n ↦ g c (θ r)).det‖ ≤ (n.factorial : ℝ) * 1 ^ n :=
        norm_det_le_factorial_mul_pow _ zero_le_one fun r c ↦ by simp [g, hz_norm]
      have hf_det : ‖(Matrix.of fun r c : Fin n ↦ f k c (θ r)).det‖ ≤
          (n.factorial : ℝ) * (Bw * (2 * Bth)) ^ n :=
        norm_det_le_factorial_mul_pow _ (by positivity) fun r c ↦ hf_bd k c (θ r)
      exact mul_le_mul hg_det hf_det (norm_nonneg _) (by positivity)
    calc (∫ θ : Fin n → ℝ, ‖FK k θ‖ ∂Measure.pi fun _ ↦ μ)
      _ ≤ ∫ _ : Fin n → ℝ, Cdet * ‖thetaInvCoeff q k * t ^ k‖ ∂Measure.pi fun _ ↦ μ :=
          integral_mono (hFK_int k).norm (integrable_const _) hpt
      _ = Cdet * ‖thetaInvCoeff q k * t ^ k‖ := by dsimp only [μ]; simp
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hFK_int hFK_sum]
  dsimp only [FK]
  have hweyl : (weylGroupOrder .A n : ℂ) = (n.factorial : ℂ) := by simp [weylGroupOrder_def]
  rw [hweyl, mul_left_comm, ← tsum_mul_left]
  have hterm_int (k : ℤ) :
      ((n.factorial : ℂ)⁻¹ *
        ∫ θ : Fin n → ℝ, thetaInvCoeff q k * t ^ k *
          ((Matrix.of fun r c : Fin n ↦ g c (θ r)).det *
            (Matrix.of fun r c : Fin n ↦ f k c (θ r)).det)
          ∂Measure.pi fun _ ↦ μ) =
      thetaInvCoeff q k * t ^ k * (TauCeti.qPochhammerInf (q ^ n) (q ^ n) ^ n)⁻¹ *
        (Matrix.of fun i j : Fin n ↦
          ∑' m : ℤ, (-1 : ℂ) ^ ((n : ℤ) * m) *
            q ^ ((j.1 : ℤ) * m + (n : ℤ) * (m * (m - 1) / 2)) * t ^ m *
            wCoeff ((i.1 : ℤ) - (j.1 : ℤ) - (n : ℤ) * m - k)).det := by
    rw [integral_const_mul, mul_left_comm,
      ProbabilityTheory.andreief_integral_eq_det_measure_complex (hfg_int k)]
    have hentry (i j : Fin n) :
        (∫ θ : ℝ, g i θ * f k j θ ∂μ) =
          (TauCeti.qPochhammerInf (q ^ n) (q ^ n))⁻¹ *
            ∑' m : ℤ, (-1 : ℂ) ^ ((n : ℤ) * m) *
              q ^ ((j.1 : ℤ) * m + (n : ℤ) * (m * (m - 1) / 2)) * t ^ m *
              wCoeff ((i.1 : ℤ) - (j.1 : ℤ) - (n : ℤ) * m - k) := by
      have heq : (fun θ : ℝ ↦ g i θ * f k j θ) =
          fun θ : ℝ ↦ w (zOf θ) * (zOf θ) ^ (-(i.1 : ℤ) + k + (j.1 : ℤ)) *
            thetaQ (q ^ n) (((-1 : ℂ) ^ (n - 1) * q ^ j.1 * t) * (zOf θ) ^ (n : ℤ)) := by
        ext θ; simp only [g, f]
        have h1 : (zOf θ) ^ (-(i.1 : ℤ)) * (zOf θ) ^ (k + (j.1 : ℤ)) =
            (zOf θ) ^ (-(i.1 : ℤ) + k + (j.1 : ℤ)) := by
          rw [← zpow_add₀ (hz_ne θ)]; congr 1; ring
        linear_combination w (zOf θ) *
          thetaQ (q ^ n) (((-1 : ℂ) ^ (n - 1) * q ^ j.1 * t) * (zOf θ) ^ (n : ℤ)) * h1
      rw [heq, integral_zeroTwoPi_w_mul_zpow_mul_thetaQ hqn
        (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hq₀)) ht₀)
        hw_sum hw_abs _ _]
      congr 1; refine tsum_congr fun m ↦ ?_
      have hsign : (-1 : ℂ) ^ m * ((-1 : ℂ) ^ (n - 1)) ^ m = (-1 : ℂ) ^ ((n : ℤ) * m) := by
        rw [← zpow_natCast (-1 : ℂ) (n - 1), ← _root_.zpow_mul, ← zpow_add₀ (by norm_num),
          Int.ofNat_sub hn]
        congr 1; ring
      have hqpow : (q ^ n) ^ (m * (m - 1) / 2) * (q ^ j.1) ^ m =
          q ^ ((j.1 : ℤ) * m + (n : ℤ) * (m * (m - 1) / 2)) := by
        rw [← zpow_natCast q n, ← zpow_natCast q j.1, ← _root_.zpow_mul, ← _root_.zpow_mul,
          ← zpow_add₀ hq₀]
        congr 1; ring
      have hwidx : -(-(i.1 : ℤ) + k + (j.1 : ℤ)) - (n : ℤ) * m =
          (i.1 : ℤ) - (j.1 : ℤ) - (n : ℤ) * m - k := by ring
      rw [mul_zpow, mul_zpow, hwidx]
      calc (-1 : ℂ) ^ m * (q ^ n) ^ (m * (m - 1) / 2) *
            (((-1 : ℂ) ^ (n - 1)) ^ m * (q ^ j.1) ^ m * t ^ m) *
            wCoeff ((i.1 : ℤ) - (j.1 : ℤ) - (n : ℤ) * m - k)
        _ = ((-1 : ℂ) ^ m * ((-1 : ℂ) ^ (n - 1)) ^ m) *
              ((q ^ n) ^ (m * (m - 1) / 2) * (q ^ j.1) ^ m) * t ^ m *
              wCoeff ((i.1 : ℤ) - (j.1 : ℤ) - (n : ℤ) * m - k) := by ring
        _ = _ := by rw [hsign, hqpow]
    have hmat : (Matrix.of fun i j : Fin n ↦ ∫ θ : ℝ, g i θ * f k j θ ∂μ) =
        Matrix.of fun i j : Fin n ↦
          (TauCeti.qPochhammerInf (q ^ n) (q ^ n))⁻¹ *
            ∑' m : ℤ, (-1 : ℂ) ^ ((n : ℤ) * m) *
              q ^ ((j.1 : ℤ) * m + (n : ℤ) * (m * (m - 1) / 2)) * t ^ m *
              wCoeff ((i.1 : ℤ) - (j.1 : ℤ) - (n : ℤ) * m - k) := by
      ext i j; exact hentry i j
    rw [hmat, det_of_const_mul, inv_pow]; ring
  simp_rw [hterm_int]
  rw [show (∑' k : ℤ, thetaInvCoeff q k * t ^ k * (TauCeti.qPochhammerInf (q ^ n) (q ^ n) ^ n)⁻¹ *
        (Matrix.of fun i j : Fin n ↦ _).det) =
      (TauCeti.qPochhammerInf (q ^ n) (q ^ n) ^ n)⁻¹ *
        ∑' k : ℤ, thetaInvCoeff q k * t ^ k * (Matrix.of fun i j : Fin n ↦ _).det by
    rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_; ring]
  rw [div_pow]
  field_simp [pow_ne_zero n hqp1, pow_ne_zero n hqp2]


private lemma integrable_zeroTwoPi_pair_thetaQ {Q c : ℂ} (hQ : ‖Q‖ < 1)
    {w : ℂ → ℂ} {wCoeff : ℤ → ℂ}
    (hw_sum : ∀ θ : ℝ,
      HasSum (fun r : ℤ ↦ wCoeff r * Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ)))
        (w (Complex.exp (Complex.I * (θ : ℂ)))))
    (hw_abs : Summable fun r : ℤ ↦ ‖wCoeff r‖)
    (a₁ a₂ b₁ b₂ M : ℤ) (σg σf : ℂ) :
    Integrable (fun θ : ℝ ↦
      ((Complex.exp (Complex.I * (θ : ℂ))) ^ a₁ + σg * (Complex.exp (Complex.I * (θ : ℂ))) ^ a₂) *
      (w (Complex.exp (Complex.I * (θ : ℂ))) *
        ((Complex.exp (Complex.I * (θ : ℂ))) ^ b₁ *
          thetaQ Q (c * (Complex.exp (Complex.I * (θ : ℂ))) ^ M) +
         σf * (Complex.exp (Complex.I * (θ : ℂ))) ^ b₂ *
          thetaQ Q (c * (Complex.exp (Complex.I * (θ : ℂ))) ^ (-M)))))
      ProbabilityTheory.zeroTwoPiProbMeasure := by
  have heq : (fun θ : ℝ ↦
      ((Complex.exp (Complex.I * (θ : ℂ))) ^ a₁ + σg * (Complex.exp (Complex.I * (θ : ℂ))) ^ a₂) *
      (w (Complex.exp (Complex.I * (θ : ℂ))) *
        ((Complex.exp (Complex.I * (θ : ℂ))) ^ b₁ *
          thetaQ Q (c * (Complex.exp (Complex.I * (θ : ℂ))) ^ M) +
         σf * (Complex.exp (Complex.I * (θ : ℂ))) ^ b₂ *
          thetaQ Q (c * (Complex.exp (Complex.I * (θ : ℂ))) ^ (-M))))) =
      fun θ : ℝ ↦
        (w (Complex.exp (Complex.I * (θ : ℂ))) * (Complex.exp (Complex.I * (θ : ℂ))) ^ (a₁ + b₁) *
          thetaQ Q (c * (Complex.exp (Complex.I * (θ : ℂ))) ^ M)) +
        σf * (w (Complex.exp (Complex.I * (θ : ℂ))) *
          (Complex.exp (Complex.I * (θ : ℂ))) ^ (a₁ + b₂) *
          thetaQ Q (c * (Complex.exp (Complex.I * (θ : ℂ))) ^ (-M))) +
        σg * (w (Complex.exp (Complex.I * (θ : ℂ))) *
          (Complex.exp (Complex.I * (θ : ℂ))) ^ (a₂ + b₁) *
          thetaQ Q (c * (Complex.exp (Complex.I * (θ : ℂ))) ^ M)) +
        (σg * σf) * (w (Complex.exp (Complex.I * (θ : ℂ))) *
          (Complex.exp (Complex.I * (θ : ℂ))) ^ (a₂ + b₂) *
          thetaQ Q (c * (Complex.exp (Complex.I * (θ : ℂ))) ^ (-M))) := by
    ext θ; simp only [zpow_add₀ (exp_ne_zero _)]; ring
  rw [heq]
  exact (((integrable_zeroTwoPi_w_mul_zpow_mul_thetaQ hQ hw_sum hw_abs _ _).add
    ((integrable_zeroTwoPi_w_mul_zpow_mul_thetaQ hQ hw_sum hw_abs _ _).const_mul _)).add
    ((integrable_zeroTwoPi_w_mul_zpow_mul_thetaQ hQ hw_sum hw_abs _ _).const_mul _)).add
    ((integrable_zeroTwoPi_w_mul_zpow_mul_thetaQ hQ hw_sum hw_abs _ _).const_mul _)

private lemma integral_zeroTwoPi_pair_thetaQ_eq {Q c : ℂ} (hQ : ‖Q‖ < 1) (hc : c ≠ 0)
    {w : ℂ → ℂ} {wCoeff : ℤ → ℂ}
    (hw_sum : ∀ θ : ℝ,
      HasSum (fun r : ℤ ↦ wCoeff r * Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ)))
        (w (Complex.exp (Complex.I * (θ : ℂ)))))
    (hw_abs : Summable fun r : ℤ ↦ ‖wCoeff r‖)
    (a₁ a₂ b₁ b₂ M : ℤ) (σg σf : ℂ) :
    ∫ θ : ℝ,
      ((Complex.exp (Complex.I * (θ : ℂ))) ^ a₁ + σg * (Complex.exp (Complex.I * (θ : ℂ))) ^ a₂) *
      (w (Complex.exp (Complex.I * (θ : ℂ))) *
        ((Complex.exp (Complex.I * (θ : ℂ))) ^ b₁ *
          thetaQ Q (c * (Complex.exp (Complex.I * (θ : ℂ))) ^ M) +
         σf * (Complex.exp (Complex.I * (θ : ℂ))) ^ b₂ *
          thetaQ Q (c * (Complex.exp (Complex.I * (θ : ℂ))) ^ (-M))))
      ∂ProbabilityTheory.zeroTwoPiProbMeasure =
    (TauCeti.qPochhammerInf Q Q)⁻¹ *
      ∑' m : ℤ, (-1 : ℂ) ^ m * Q ^ (m * (m - 1) / 2) * c ^ m *
        (wCoeff (-a₁ - b₁ - M * m) + σf * wCoeff (-a₁ - b₂ + M * m) +
          σg * wCoeff (-a₂ - b₁ - M * m) + σg * σf * wCoeff (-a₂ - b₂ + M * m)) := by
  have hsum_term (idx : ℤ → ℤ) (α : ℂ) :
      Summable fun m : ℤ ↦
        (-1 : ℂ) ^ m * Q ^ (m * (m - 1) / 2) * c ^ m * (α * wCoeff (idx m)) := by
    let Bw : ℝ := max (∑' r : ℤ, ‖wCoeff r‖) 0
    refine ((summable_jacobi_int hQ hc).mul_left (‖α‖ * Bw)).of_norm_bounded fun m ↦ ?_
    rw [norm_mul, norm_mul α]
    have hw_le : ‖wCoeff (idx m)‖ ≤ Bw :=
      (le_hasSum (hw_abs.hasSum) (idx m) fun _ _ ↦ norm_nonneg _).trans (le_max_left _ _)
    calc ‖(-1 : ℂ) ^ m * Q ^ (m * (m - 1) / 2) * c ^ m‖ * (‖α‖ * ‖wCoeff (idx m)‖)
      _ ≤ ‖(-1 : ℂ) ^ m * Q ^ (m * (m - 1) / 2) * c ^ m‖ * (‖α‖ * Bw) := by gcongr
      _ = ‖α‖ * Bw * ‖(-1 : ℂ) ^ m * Q ^ (m * (m - 1) / 2) * c ^ m‖ := by ring
  let t1 : ℝ → ℂ := fun θ ↦
    w (Complex.exp (Complex.I * (θ : ℂ))) * (Complex.exp (Complex.I * (θ : ℂ))) ^ (a₁ + b₁) *
      thetaQ Q (c * (Complex.exp (Complex.I * (θ : ℂ))) ^ M)
  let t2 : ℝ → ℂ := fun θ ↦
    σf * (w (Complex.exp (Complex.I * (θ : ℂ))) *
      (Complex.exp (Complex.I * (θ : ℂ))) ^ (a₁ + b₂) *
      thetaQ Q (c * (Complex.exp (Complex.I * (θ : ℂ))) ^ (-M)))
  let t3 : ℝ → ℂ := fun θ ↦
    σg * (w (Complex.exp (Complex.I * (θ : ℂ))) *
      (Complex.exp (Complex.I * (θ : ℂ))) ^ (a₂ + b₁) *
      thetaQ Q (c * (Complex.exp (Complex.I * (θ : ℂ))) ^ M))
  let t4 : ℝ → ℂ := fun θ ↦
    (σg * σf) * (w (Complex.exp (Complex.I * (θ : ℂ))) *
      (Complex.exp (Complex.I * (θ : ℂ))) ^ (a₂ + b₂) *
      thetaQ Q (c * (Complex.exp (Complex.I * (θ : ℂ))) ^ (-M)))
  have ht1 : Integrable t1 ProbabilityTheory.zeroTwoPiProbMeasure :=
    integrable_zeroTwoPi_w_mul_zpow_mul_thetaQ hQ hw_sum hw_abs _ _
  have ht2 : Integrable t2 ProbabilityTheory.zeroTwoPiProbMeasure :=
    (integrable_zeroTwoPi_w_mul_zpow_mul_thetaQ hQ hw_sum hw_abs _ _).const_mul _
  have ht3 : Integrable t3 ProbabilityTheory.zeroTwoPiProbMeasure :=
    (integrable_zeroTwoPi_w_mul_zpow_mul_thetaQ hQ hw_sum hw_abs _ _).const_mul _
  have ht4 : Integrable t4 ProbabilityTheory.zeroTwoPiProbMeasure :=
    (integrable_zeroTwoPi_w_mul_zpow_mul_thetaQ hQ hw_sum hw_abs _ _).const_mul _
  have heq (θ : ℝ) :
      ((Complex.exp (Complex.I * (θ : ℂ))) ^ a₁ + σg * (Complex.exp (Complex.I * (θ : ℂ))) ^ a₂) *
      (w (Complex.exp (Complex.I * (θ : ℂ))) *
        ((Complex.exp (Complex.I * (θ : ℂ))) ^ b₁ *
          thetaQ Q (c * (Complex.exp (Complex.I * (θ : ℂ))) ^ M) +
         σf * (Complex.exp (Complex.I * (θ : ℂ))) ^ b₂ *
          thetaQ Q (c * (Complex.exp (Complex.I * (θ : ℂ))) ^ (-M)))) =
      ((t1 + t2 + t3) + t4) θ := by
    simp only [Pi.add_apply, t1, t2, t3, t4, zpow_add₀ (exp_ne_zero _)]; ring
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall heq)]
  change ∫ a : ℝ, (t1 + t2 + t3) a + t4 a ∂ProbabilityTheory.zeroTwoPiProbMeasure = _
  rw [integral_add ((ht1.add ht2).add ht3) ht4]
  change (∫ a : ℝ, (t1 + t2) a + t3 a ∂ProbabilityTheory.zeroTwoPiProbMeasure) + _ = _
  rw [integral_add (ht1.add ht2) ht3]
  change ((∫ a : ℝ, t1 a + t2 a ∂ProbabilityTheory.zeroTwoPiProbMeasure) + _) + _ = _
  rw [integral_add ht1 ht2]
  dsimp only [t1, t2, t3, t4]
  rw [integral_const_mul, integral_const_mul, integral_const_mul,
    integral_zeroTwoPi_w_mul_zpow_mul_thetaQ hQ hc hw_sum hw_abs _ _,
    integral_zeroTwoPi_w_mul_zpow_mul_thetaQ hQ hc hw_sum hw_abs _ _,
    integral_zeroTwoPi_w_mul_zpow_mul_thetaQ hQ hc hw_sum hw_abs _ _,
    integral_zeroTwoPi_w_mul_zpow_mul_thetaQ hQ hc hw_sum hw_abs _ _]
  have hs1 := hsum_term (fun m ↦ -(a₁ + b₁) - M * m) 1
  have hs2 := hsum_term (fun m ↦ -(a₁ + b₂) - -M * m) σf
  have hs3 := hsum_term (fun m ↦ -(a₂ + b₁) - M * m) σg
  have hs4 := hsum_term (fun m ↦ -(a₂ + b₂) - -M * m) (σg * σf)
  simp only [one_mul] at hs1
  have hpull (α : ℂ) (idx : ℤ → ℤ) :
      α * ((TauCeti.qPochhammerInf Q Q)⁻¹ *
        ∑' m : ℤ, (-1 : ℂ) ^ m * Q ^ (m * (m - 1) / 2) * c ^ m * wCoeff (idx m)) =
      (TauCeti.qPochhammerInf Q Q)⁻¹ *
        ∑' m : ℤ, (-1 : ℂ) ^ m * Q ^ (m * (m - 1) / 2) * c ^ m * (α * wCoeff (idx m)) := by
    rw [mul_left_comm, ← tsum_mul_left]
    congr 1; exact tsum_congr fun _ ↦ by ring
  rw [hpull σf, hpull σg, hpull (σg * σf), ← mul_add, ← mul_add, ← mul_add]
  congr 1
  rw [← hs1.tsum_add hs2, ← (hs1.add hs2).tsum_add hs3, ← ((hs1.add hs2).add hs3).tsum_add hs4]
  refine tsum_congr fun m ↦ ?_
  have he1 : -(a₁ + b₁) - M * m = -a₁ - b₁ - M * m := by ring
  have he2 : -(a₁ + b₂) - -M * m = -a₁ - b₂ + M * m := by ring
  have he3 : -(a₂ + b₁) - M * m = -a₂ - b₁ - M * m := by ring
  have he4 : -(a₂ + b₂) - -M * m = -a₂ - b₂ + M * m := by ring
  rw [he1, he2, he3, he4]; ring

private lemma qPow_norm_lt_one_and_qPochhammerInf_ne_zero {q : ℂ} (hq : ‖q‖ < 1)
    {M : ℕ} (hM₀ : M ≠ 0) :
    ‖q ^ M‖ < 1 ∧ TauCeti.qPochhammerInf q q ≠ 0 ∧ TauCeti.qPochhammerInf (q ^ M) (q ^ M) ≠ 0 := by
  have hqM : ‖q ^ M‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hM₀
  exact ⟨hqM, TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq,
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqM hqM⟩

private noncomputable abbrev circleUnit (θ : ℝ) : ℂ := Complex.exp (Complex.I * (θ : ℂ))

private lemma circleUnit_ne_zero (θ : ℝ) : circleUnit θ ≠ 0 := exp_ne_zero _

private lemma integral_det_mul_det_zeroTwoPi {n : ℕ} (g f : Fin n → ℝ → ℂ)
    (hfg_int : ∀ i j : Fin n,
      Integrable (fun θ : ℝ ↦ g i θ * f j θ) ProbabilityTheory.zeroTwoPiProbMeasure) :
    (∫ θ : Fin n → ℝ,
      (Matrix.of fun r c : Fin n ↦ g c (θ r)).det *
        (Matrix.of fun r c : Fin n ↦ f c (θ r)).det
      ∂Measure.pi (fun _ ↦ ProbabilityTheory.zeroTwoPiProbMeasure)) =
      (n.factorial : ℂ) *
        (Matrix.of fun i j : Fin n ↦
          ∫ θ : ℝ, g i θ * f j θ ∂ProbabilityTheory.zeroTwoPiProbMeasure).det := by
  have hnfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have ha := ProbabilityTheory.andreief_integral_eq_det_measure_complex hfg_int
  rw [← ha, ← mul_assoc, mul_inv_cancel₀ hnfac, one_mul]

private lemma qSklyaninWhittakerIntegral_eq_det_of_pair
    (G : ClassicalRootType) {n M : ℕ} {q c₀ c_out : ℂ} {w : ℂ → ℂ}
    (hqp2 : TauCeti.qPochhammerInf (q ^ M) (q ^ M) ≠ 0)
    (g f : Fin n → ℝ → ℂ) (E : Fin n → Fin n → ℂ)
    (hfg_int : ∀ i j : Fin n,
      Integrable (fun θ : ℝ ↦ g i θ * f j θ) ProbabilityTheory.zeroTwoPiProbMeasure)
    (hpoint : ∀ θ : Fin n → ℝ,
      qRootProd G q (fun i ↦ circleUnit (θ i)) * ∏ i : Fin n, w (circleUnit (θ i)) =
        c₀ * (TauCeti.qPochhammerInf (q ^ M) (q ^ M) / TauCeti.qPochhammerInf q q) ^ n *
          ((Matrix.of fun r c : Fin n ↦ g c (θ r)).det *
            (Matrix.of fun r c : Fin n ↦ f c (θ r)).det))
    (hentry : ∀ i j : Fin n,
      (∫ θ : ℝ, g i θ * f j θ ∂ProbabilityTheory.zeroTwoPiProbMeasure) =
        (2 * (TauCeti.qPochhammerInf (q ^ M) (q ^ M))⁻¹) * E i j)
    (hscalar : (weylGroupOrder G n : ℂ)⁻¹ * (c₀ * (2 : ℂ) ^ n * (n.factorial : ℂ)) = c_out) :
    qSklyaninWhittakerIntegral G n q w =
      c_out * (TauCeti.qPochhammerInf q q ^ n)⁻¹ * (Matrix.of E).det := by
  rw [qSklyaninWhittakerIntegral_def,
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpoint),
    MeasureTheory.integral_const_mul, integral_det_mul_det_zeroTwoPi g f hfg_int]
  have hmat : (Matrix.of fun i j : Fin n ↦
        ∫ θ : ℝ, g i θ * f j θ ∂ProbabilityTheory.zeroTwoPiProbMeasure) =
      Matrix.of fun i j : Fin n ↦ (2 * (TauCeti.qPochhammerInf (q ^ M) (q ^ M))⁻¹) * E i j := by
    ext i j; exact hentry i j
  rw [hmat, det_of_const_mul]
  have hqp2n : TauCeti.qPochhammerInf (q ^ M) (q ^ M) ^ n ≠ 0 := pow_ne_zero n hqp2
  simp only [mul_pow, div_pow, inv_pow]
  calc (weylGroupOrder G n : ℂ)⁻¹ *
        (c₀ * (TauCeti.qPochhammerInf (q ^ M) (q ^ M) ^ n / TauCeti.qPochhammerInf q q ^ n) *
          ((n.factorial : ℂ) * ((2 ^ n * (TauCeti.qPochhammerInf (q ^ M) (q ^ M) ^ n)⁻¹) *
            (Matrix.of E).det)))
    _ = ((weylGroupOrder G n : ℂ)⁻¹ * (c₀ * (2 : ℂ) ^ n * (n.factorial : ℂ))) *
          ((TauCeti.qPochhammerInf (q ^ M) (q ^ M) ^ n *
            (TauCeti.qPochhammerInf (q ^ M) (q ^ M) ^ n)⁻¹) *
            (TauCeti.qPochhammerInf q q ^ n)⁻¹ * (Matrix.of E).det) := by
        rw [div_eq_mul_inv]; ring
    _ = c_out * (TauCeti.qPochhammerInf q q ^ n)⁻¹ * (Matrix.of E).det := by
        rw [hscalar, mul_inv_cancel₀ hqp2n, one_mul, mul_assoc]

private lemma neg_one_zpow_mul_neg_q_pow_zpow {q : ℂ} (hq₀ : q ≠ 0) (M k : ℕ) (m : ℤ) :
    (-1 : ℂ) ^ m * (q ^ M) ^ (m * (m - 1) / 2) * (-q ^ k) ^ m =
      q ^ ((k : ℤ) * m + (M : ℤ) * (m * (m - 1) / 2)) := by
  have hneg : (-q ^ k) ^ m = (-1 : ℂ) ^ m * (q ^ k) ^ m := by
    rw [neg_eq_neg_one_mul, mul_zpow]
  rw [hneg, ← zpow_natCast q M, ← zpow_natCast q k, ← _root_.zpow_mul, ← _root_.zpow_mul]
  calc (-1 : ℂ) ^ m * q ^ ((M : ℤ) * (m * (m - 1) / 2)) * ((-1 : ℂ) ^ m * q ^ ((k : ℤ) * m))
    _ = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) *
          (q ^ ((k : ℤ) * m) * q ^ ((M : ℤ) * (m * (m - 1) / 2))) := by ring
    _ = 1 * q ^ ((k : ℤ) * m + (M : ℤ) * (m * (m - 1) / 2)) := by
        rw [← mul_zpow (-1 : ℂ) (-1 : ℂ) m, show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num,
          one_zpow, ← zpow_add₀ hq₀]
    _ = _ := one_mul _

/-- **Proposition 2.13(b)**: Toeplitz--Hankel determinantal formula for type $B_n$
(eq. 2.38b, `1 ≤ n`, even Fourier coefficients, period $2n - 1$ repaired from $2n + 1$). -/
theorem qSklyaninWhittakerIntegral_B_eq_det {n : ℕ} (hn : 1 ≤ n) {q : ℂ}
    (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    {w : ℂ → ℂ} {wCoeff : ℤ → ℂ}
    (hw_even : ∀ r : ℤ, wCoeff (-r) = wCoeff r)
    (hw_sum : ∀ θ : ℝ,
      HasSum (fun r : ℤ ↦ wCoeff r * Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ)))
        (w (Complex.exp (Complex.I * (θ : ℂ)))))
    (hw_abs : Summable fun r : ℤ ↦ ‖wCoeff r‖) :
    qSklyaninWhittakerIntegral .B n q w =
      (1 / 2 : ℂ) * (TauCeti.qPochhammerInf q q ^ n)⁻¹ *
        (Matrix.of fun i j : Fin n ↦
          ∑' m : ℤ, (-1 : ℂ) ^ m *
            q ^ ((j.1 : ℤ) * m + ((2 * n - 1 : ℕ) : ℤ) * (m * (m - 1) / 2)) *
            (wCoeff ((i.1 : ℤ) - (j.1 : ℤ) - ((2 * n - 1 : ℕ) : ℤ) * m) -
              wCoeff (((2 * n - 1 : ℕ) : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) -
                ((2 * n - 1 : ℕ) : ℤ) * m))).det := by
  let M : ℕ := 2 * n - 1
  have hM : 1 ≤ M := by omega
  obtain ⟨hqM, hqp1, hqp2⟩ := qPow_norm_lt_one_and_qPochhammerInf_ne_zero hq (by omega : M ≠ 0)
  let μ := ProbabilityTheory.zeroTwoPiProbMeasure
  let g : Fin n → ℝ → ℂ := fun i θ ↦
    (circleUnit θ) ^ ((n - 1 - i.1 : ℕ) : ℤ) + (-1 : ℂ) * (circleUnit θ) ^ (-((n - i.1 : ℕ) : ℤ))
  let f : Fin n → ℝ → ℂ := fun j θ ↦
    w (circleUnit θ) *
      ((circleUnit θ) ^ (-((n - 1 - j.1 : ℕ) : ℤ)) *
          thetaQ (q ^ M) (q ^ j.1 * (circleUnit θ) ^ (M : ℤ)) +
        (-1 : ℂ) * (circleUnit θ) ^ ((n - j.1 : ℕ) : ℤ) *
          thetaQ (q ^ M) (q ^ j.1 * (circleUnit θ) ^ (-(M : ℤ))))
  have hfg_int (i j : Fin n) : Integrable (fun θ : ℝ ↦ g i θ * f j θ) μ :=
    integrable_zeroTwoPi_pair_thetaQ hqM hw_sum hw_abs _ _ _ _ (M : ℤ) (-1) (-1)
  have hpoint (θ : Fin n → ℝ) :
      qRootProd .B q (fun i ↦ circleUnit (θ i)) * ∏ i : Fin n, w (circleUnit (θ i)) =
      (2 : ℂ)⁻¹ *
        (TauCeti.qPochhammerInf (q ^ M) (q ^ M) / TauCeti.qPochhammerInf q q) ^ n *
        ((Matrix.of fun r c : Fin n ↦ g c (θ r)).det *
          (Matrix.of fun r c : Fin n ↦ f c (θ r)).det) := by
    rw [qRootProd_eq_mul_thetaQ .B hq]
    dsimp only
    rw [prod_thetaQ_B_eq_det q fun i ↦ circleUnit_ne_zero (θ i)]
    have hrs := rosengren_schlosser_B hn hq hq₀ (fun i ↦ circleUnit_ne_zero (θ i))
    have hW_eq : ellipticVandermondeB q (fun i ↦ circleUnit (θ i)) =
        (2 : ℂ)⁻¹ *
          (TauCeti.qPochhammerInf (q ^ M) (q ^ M) / TauCeti.qPochhammerInf q q) ^ n *
          (Matrix.of fun r c : Fin n ↦
            (circleUnit (θ r)) ^ (-((n - 1 - c.1 : ℕ) : ℤ)) *
              thetaQ (q ^ M) (q ^ c.1 * (circleUnit (θ r)) ^ M) -
            (circleUnit (θ r)) ^ ((n - c.1 : ℕ) : ℤ) *
              thetaQ (q ^ M) (q ^ c.1 * (circleUnit (θ r)) ^ (-(M : ℤ)))).det := by
      dsimp only [M] at hqp2 ⊢
      rw [hrs, div_pow, div_pow]
      field_simp [hqp1, hqp2]
    rw [hW_eq]
    have hg_eq : (Matrix.of fun r c : Fin n ↦
          (circleUnit (θ r)) ^ ((n - 1 - c.1 : ℕ) : ℤ) -
            (circleUnit (θ r)) ^ (-((n - c.1 : ℕ) : ℤ))) =
        Matrix.of fun r c : Fin n ↦ g c (θ r) := by
      ext r c; simp [g, sub_eq_add_neg]
    have hdet_f : (∏ i : Fin n, w (circleUnit (θ i))) *
        (Matrix.of fun r c : Fin n ↦
          (circleUnit (θ r)) ^ (-((n - 1 - c.1 : ℕ) : ℤ)) *
            thetaQ (q ^ M) (q ^ c.1 * (circleUnit (θ r)) ^ M) -
          (circleUnit (θ r)) ^ ((n - c.1 : ℕ) : ℤ) *
            thetaQ (q ^ M) (q ^ c.1 * (circleUnit (θ r)) ^ (-(M : ℤ)))).det =
        (Matrix.of fun r c : Fin n ↦ f c (θ r)).det := by
      rw [← Matrix.det_mul_column]
      congr 1; ext r c; simp [f, zpow_natCast, sub_eq_add_neg]
    rw [hg_eq, ← hdet_f]; ring
  have hentry (i j : Fin n) :
      (∫ θ : ℝ, g i θ * f j θ ∂μ) =
        (2 * (TauCeti.qPochhammerInf (q ^ M) (q ^ M))⁻¹) *
          ∑' m : ℤ, (-1 : ℂ) ^ m *
            q ^ ((j.1 : ℤ) * m + ((2 * n - 1 : ℕ) : ℤ) * (m * (m - 1) / 2)) *
            (wCoeff ((i.1 : ℤ) - (j.1 : ℤ) - ((2 * n - 1 : ℕ) : ℤ) * m) -
              wCoeff (((2 * n - 1 : ℕ) : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) -
                ((2 * n - 1 : ℕ) : ℤ) * m)) := by
    rw [integral_zeroTwoPi_pair_thetaQ_eq hqM (pow_ne_zero _ hq₀) hw_sum hw_abs _ _ _ _ (M : ℤ)
      (-1) (-1)]
    have hi : i.1 < n := i.2; have hj : j.1 < n := j.2
    dsimp only [M]
    rw [mul_assoc 2, mul_left_comm 2]
    congr 1; rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
    have hqpow : (q ^ (2 * n - 1)) ^ (m * (m - 1) / 2) * (q ^ j.1) ^ m =
        q ^ ((j.1 : ℤ) * m + ((2 * n - 1 : ℕ) : ℤ) * (m * (m - 1) / 2)) := by
      rw [← zpow_natCast q (2 * n - 1), ← zpow_natCast q j.1, ← _root_.zpow_mul,
        ← _root_.zpow_mul, ← zpow_add₀ hq₀]; congr 1; ring
    have he1 : -((n - 1 - i.1 : ℕ) : ℤ) - -((n - 1 - j.1 : ℕ) : ℤ) - ((2 * n - 1 : ℕ) : ℤ) * m =
        (i.1 : ℤ) - (j.1 : ℤ) - ((2 * n - 1 : ℕ) : ℤ) * m := by omega
    have he2 : -((n - 1 - i.1 : ℕ) : ℤ) - ((n - j.1 : ℕ) : ℤ) + ((2 * n - 1 : ℕ) : ℤ) * m =
        -(((2 * n - 1 : ℕ) : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) - ((2 * n - 1 : ℕ) : ℤ) * m) := by omega
    have he3 : -(-((n - i.1 : ℕ) : ℤ)) - -((n - 1 - j.1 : ℕ) : ℤ) - ((2 * n - 1 : ℕ) : ℤ) * m =
        ((2 * n - 1 : ℕ) : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) - ((2 * n - 1 : ℕ) : ℤ) * m := by omega
    have he4 : -(-((n - i.1 : ℕ) : ℤ)) - ((n - j.1 : ℕ) : ℤ) + ((2 * n - 1 : ℕ) : ℤ) * m =
        -((i.1 : ℤ) - (j.1 : ℤ) - ((2 * n - 1 : ℕ) : ℤ) * m) := by omega
    rw [he1, he2, he3, he4, hw_even, hw_even]
    calc (-1 : ℂ) ^ m * (q ^ (2 * n - 1)) ^ (m * (m - 1) / 2) * (q ^ j.1) ^ m *
          (wCoeff ((i.1 : ℤ) - (j.1 : ℤ) - ((2 * n - 1 : ℕ) : ℤ) * m) +
            -1 * wCoeff (((2 * n - 1 : ℕ) : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) -
              ((2 * n - 1 : ℕ) : ℤ) * m) +
            -1 * wCoeff (((2 * n - 1 : ℕ) : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) -
              ((2 * n - 1 : ℕ) : ℤ) * m) +
            -1 * -1 * wCoeff ((i.1 : ℤ) - (j.1 : ℤ) - ((2 * n - 1 : ℕ) : ℤ) * m))
      _ = 2 * ((-1 : ℂ) ^ m * ((q ^ (2 * n - 1)) ^ (m * (m - 1) / 2) * (q ^ j.1) ^ m) *
            (wCoeff ((i.1 : ℤ) - (j.1 : ℤ) - ((2 * n - 1 : ℕ) : ℤ) * m) -
              wCoeff (((2 * n - 1 : ℕ) : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) -
                ((2 * n - 1 : ℕ) : ℤ) * m))) := by ring
      _ = _ := by rw [hqpow]
  refine qSklyaninWhittakerIntegral_eq_det_of_pair .B hqp2 g f _ hfg_int hpoint hentry ?_
  have hnfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2pow : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  simp only [weylGroupOrder_def, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp [hnfac, h2pow]

/-- **Proposition 2.13(c)**: Toeplitz--Hankel determinantal formula for type $C_n$
(eq. 2.38c, `1 ≤ n`, even Fourier coefficients). -/
theorem qSklyaninWhittakerIntegral_C_eq_det {n : ℕ} (hn : 1 ≤ n) {q : ℂ}
    (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    {w : ℂ → ℂ} {wCoeff : ℤ → ℂ}
    (hw_even : ∀ r : ℤ, wCoeff (-r) = wCoeff r)
    (hw_sum : ∀ θ : ℝ,
      HasSum (fun r : ℤ ↦ wCoeff r * Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ)))
        (w (Complex.exp (Complex.I * (θ : ℂ)))))
    (hw_abs : Summable fun r : ℤ ↦ ‖wCoeff r‖) :
    qSklyaninWhittakerIntegral .C n q w =
      (TauCeti.qPochhammerInf q q ^ n)⁻¹ *
        (Matrix.of fun i j : Fin n ↦
          ∑' m : ℤ,
            q ^ (((j.1 + 1 : ℕ) : ℤ) * m + ((2 * n + 2 : ℕ) : ℤ) * (m * (m - 1) / 2)) *
            (wCoeff ((i.1 : ℤ) - (j.1 : ℤ) - ((2 * n + 2 : ℕ) : ℤ) * m) -
              wCoeff (2 * (n : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) -
                ((2 * n + 2 : ℕ) : ℤ) * m))).det := by
  let M : ℕ := 2 * n + 2
  obtain ⟨hqM, hqp1, hqp2⟩ := qPow_norm_lt_one_and_qPochhammerInf_ne_zero hq (by omega : M ≠ 0)
  let μ := ProbabilityTheory.zeroTwoPiProbMeasure
  let g : Fin n → ℝ → ℂ := fun i θ ↦
    (circleUnit θ) ^ ((n - i.1 : ℕ) : ℤ) + (-1 : ℂ) * (circleUnit θ) ^ (-((n - i.1 : ℕ) : ℤ))
  let f : Fin n → ℝ → ℂ := fun j θ ↦
    w (circleUnit θ) *
      ((circleUnit θ) ^ (-((n - j.1 : ℕ) : ℤ)) *
          thetaQ (q ^ M) (-q ^ (j.1 + 1) * (circleUnit θ) ^ (M : ℤ)) +
        (-1 : ℂ) * (circleUnit θ) ^ ((n - j.1 : ℕ) : ℤ) *
          thetaQ (q ^ M) (-q ^ (j.1 + 1) * (circleUnit θ) ^ (-(M : ℤ))))
  have hfg_int (i j : Fin n) : Integrable (fun θ : ℝ ↦ g i θ * f j θ) μ :=
    integrable_zeroTwoPi_pair_thetaQ hqM hw_sum hw_abs _ _ _ _ (M : ℤ) (-1) (-1)
  have hpoint (θ : Fin n → ℝ) :
      qRootProd .C q (fun i ↦ circleUnit (θ i)) * ∏ i : Fin n, w (circleUnit (θ i)) =
      (TauCeti.qPochhammerInf (q ^ M) (q ^ M) / TauCeti.qPochhammerInf q q) ^ n *
        ((Matrix.of fun r c : Fin n ↦ g c (θ r)).det *
          (Matrix.of fun r c : Fin n ↦ f c (θ r)).det) := by
    rw [qRootProd_eq_mul_thetaQ .C hq]
    dsimp only
    rw [prod_thetaQ_C_eq_det q fun i ↦ circleUnit_ne_zero (θ i)]
    have hrs := rosengren_schlosser_C hn hq hq₀ (fun i ↦ circleUnit_ne_zero (θ i))
    have hW_eq : ellipticVandermondeC q (fun i ↦ circleUnit (θ i)) =
        (TauCeti.qPochhammerInf (q ^ M) (q ^ M) / TauCeti.qPochhammerInf q q) ^ n *
          (Matrix.of fun r c : Fin n ↦
            (circleUnit (θ r)) ^ (-((n - c.1 : ℕ) : ℤ)) *
              thetaQ (q ^ M) (-q ^ (c.1 + 1) * (circleUnit (θ r)) ^ M) -
            (circleUnit (θ r)) ^ ((n - c.1 : ℕ) : ℤ) *
              thetaQ (q ^ M) (-q ^ (c.1 + 1) * (circleUnit (θ r)) ^ (-(M : ℤ)))).det := by
      dsimp only [M] at hqp2 ⊢
      rw [hrs, div_pow, div_pow]
      field_simp [hqp1, hqp2]
    rw [hW_eq]
    have hg_eq : (Matrix.of fun r c : Fin n ↦
          (circleUnit (θ r)) ^ ((n - c.1 : ℕ) : ℤ) -
            (circleUnit (θ r)) ^ (-((n - c.1 : ℕ) : ℤ))) =
        Matrix.of fun r c : Fin n ↦ g c (θ r) := by
      ext r c; simp [g, sub_eq_add_neg]
    have hdet_f : (∏ i : Fin n, w (circleUnit (θ i))) *
        (Matrix.of fun r c : Fin n ↦
          (circleUnit (θ r)) ^ (-((n - c.1 : ℕ) : ℤ)) *
            thetaQ (q ^ M) (-q ^ (c.1 + 1) * (circleUnit (θ r)) ^ M) -
          (circleUnit (θ r)) ^ ((n - c.1 : ℕ) : ℤ) *
            thetaQ (q ^ M) (-q ^ (c.1 + 1) * (circleUnit (θ r)) ^ (-(M : ℤ)))).det =
        (Matrix.of fun r c : Fin n ↦ f c (θ r)).det := by
      rw [← Matrix.det_mul_column]
      congr 1; ext r c; simp [f, zpow_natCast, sub_eq_add_neg]
    rw [hg_eq, ← hdet_f]; ring
  have hpoint1 (θ : Fin n → ℝ) :
      qRootProd .C q (fun i ↦ circleUnit (θ i)) * ∏ i : Fin n, w (circleUnit (θ i)) =
      1 * (TauCeti.qPochhammerInf (q ^ M) (q ^ M) / TauCeti.qPochhammerInf q q) ^ n *
        ((Matrix.of fun r c : Fin n ↦ g c (θ r)).det *
          (Matrix.of fun r c : Fin n ↦ f c (θ r)).det) := by
    rw [one_mul]; exact hpoint θ
  have hentry (i j : Fin n) :
      (∫ θ : ℝ, g i θ * f j θ ∂μ) =
        (2 * (TauCeti.qPochhammerInf (q ^ M) (q ^ M))⁻¹) *
          ∑' m : ℤ,
            q ^ (((j.1 + 1 : ℕ) : ℤ) * m + ((2 * n + 2 : ℕ) : ℤ) * (m * (m - 1) / 2)) *
            (wCoeff ((i.1 : ℤ) - (j.1 : ℤ) - ((2 * n + 2 : ℕ) : ℤ) * m) -
              wCoeff (2 * (n : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) -
                ((2 * n + 2 : ℕ) : ℤ) * m)) := by
    rw [integral_zeroTwoPi_pair_thetaQ_eq hqM (neg_ne_zero.mpr (pow_ne_zero _ hq₀))
      hw_sum hw_abs _ _ _ _ (M : ℤ) (-1) (-1)]
    have hi : i.1 < n := i.2; have hj : j.1 < n := j.2
    dsimp only [M]
    rw [mul_assoc 2, mul_left_comm 2]
    congr 1; rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
    have he1 : -((n - i.1 : ℕ) : ℤ) - -((n - j.1 : ℕ) : ℤ) - ((2 * n + 2 : ℕ) : ℤ) * m =
        (i.1 : ℤ) - (j.1 : ℤ) - ((2 * n + 2 : ℕ) : ℤ) * m := by omega
    have he2 : -((n - i.1 : ℕ) : ℤ) - ((n - j.1 : ℕ) : ℤ) + ((2 * n + 2 : ℕ) : ℤ) * m =
        -(2 * (n : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) - ((2 * n + 2 : ℕ) : ℤ) * m) := by omega
    have he3 : -(-((n - i.1 : ℕ) : ℤ)) - -((n - j.1 : ℕ) : ℤ) - ((2 * n + 2 : ℕ) : ℤ) * m =
        2 * (n : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) - ((2 * n + 2 : ℕ) : ℤ) * m := by omega
    have he4 : -(-((n - i.1 : ℕ) : ℤ)) - ((n - j.1 : ℕ) : ℤ) + ((2 * n + 2 : ℕ) : ℤ) * m =
        -((i.1 : ℤ) - (j.1 : ℤ) - ((2 * n + 2 : ℕ) : ℤ) * m) := by omega
    rw [he1, he2, he3, he4, hw_even, hw_even]
    calc (-1 : ℂ) ^ m * (q ^ (2 * n + 2)) ^ (m * (m - 1) / 2) * (-q ^ (j.1 + 1)) ^ m *
          (wCoeff ((i.1 : ℤ) - (j.1 : ℤ) - ((2 * n + 2 : ℕ) : ℤ) * m) +
            -1 * wCoeff (2 * (n : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) - ((2 * n + 2 : ℕ) : ℤ) * m) +
            -1 * wCoeff (2 * (n : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) - ((2 * n + 2 : ℕ) : ℤ) * m) +
            -1 * -1 * wCoeff ((i.1 : ℤ) - (j.1 : ℤ) - ((2 * n + 2 : ℕ) : ℤ) * m))
      _ = 2 * (((-1 : ℂ) ^ m * (q ^ (2 * n + 2)) ^ (m * (m - 1) / 2) * (-q ^ (j.1 + 1)) ^ m) *
            (wCoeff ((i.1 : ℤ) - (j.1 : ℤ) - ((2 * n + 2 : ℕ) : ℤ) * m) -
              wCoeff (2 * (n : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) -
                ((2 * n + 2 : ℕ) : ℤ) * m))) := by ring
      _ = _ := by rw [neg_one_zpow_mul_neg_q_pow_zpow hq₀ (2 * n + 2) (j.1 + 1) m]
  have hmain := qSklyaninWhittakerIntegral_eq_det_of_pair (c_out := 1) .C hqp2 g f _
    hfg_int hpoint1 hentry (by
      have hnfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have h2pow : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      simp only [weylGroupOrder_def, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, one_mul]
      exact inv_mul_cancel₀ (mul_ne_zero h2pow hnfac))
  simpa only [one_mul] using hmain

/-- **Proposition 2.13(d)**: Toeplitz--Hankel determinantal formula for type $D_n$
(eq. 2.38d, `2 ≤ n`, even Fourier coefficients). -/
theorem qSklyaninWhittakerIntegral_D_eq_det {n : ℕ} (hn : 2 ≤ n) {q : ℂ}
    (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    {w : ℂ → ℂ} {wCoeff : ℤ → ℂ}
    (hw_even : ∀ r : ℤ, wCoeff (-r) = wCoeff r)
    (hw_sum : ∀ θ : ℝ,
      HasSum (fun r : ℤ ↦ wCoeff r * Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ)))
        (w (Complex.exp (Complex.I * (θ : ℂ)))))
    (hw_abs : Summable fun r : ℤ ↦ ‖wCoeff r‖) :
    qSklyaninWhittakerIntegral .D n q w =
      (1 / 4 : ℂ) * (TauCeti.qPochhammerInf q q ^ n)⁻¹ *
        (Matrix.of fun i j : Fin n ↦
          ∑' m : ℤ,
            q ^ ((j.1 : ℤ) * m + ((2 * n - 2 : ℕ) : ℤ) * (m * (m - 1) / 2)) *
            (wCoeff ((i.1 : ℤ) - (j.1 : ℤ) - ((2 * n - 2 : ℕ) : ℤ) * m) +
              wCoeff (((2 * n - 2 : ℕ) : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) -
                ((2 * n - 2 : ℕ) : ℤ) * m))).det := by
  let M : ℕ := 2 * n - 2
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hqM, hqp1, hqp2⟩ := qPow_norm_lt_one_and_qPochhammerInf_ne_zero hq (by omega : M ≠ 0)
  let μ := ProbabilityTheory.zeroTwoPiProbMeasure
  let g : Fin n → ℝ → ℂ := fun i θ ↦
    (circleUnit θ) ^ ((n - 1 - i.1 : ℕ) : ℤ) +
      (1 : ℂ) * (circleUnit θ) ^ (-((n - 1 - i.1 : ℕ) : ℤ))
  let f : Fin n → ℝ → ℂ := fun j θ ↦
    w (circleUnit θ) *
      ((circleUnit θ) ^ (-((n - 1 - j.1 : ℕ) : ℤ)) *
          thetaQ (q ^ M) (-q ^ j.1 * (circleUnit θ) ^ (M : ℤ)) +
        (1 : ℂ) * (circleUnit θ) ^ ((n - 1 - j.1 : ℕ) : ℤ) *
          thetaQ (q ^ M) (-q ^ j.1 * (circleUnit θ) ^ (-(M : ℤ))))
  have hfg_int (i j : Fin n) : Integrable (fun θ : ℝ ↦ g i θ * f j θ) μ :=
    integrable_zeroTwoPi_pair_thetaQ hqM hw_sum hw_abs _ _ _ _ (M : ℤ) 1 1
  have hpoint (θ : Fin n → ℝ) :
      qRootProd .D q (fun i ↦ circleUnit (θ i)) * ∏ i : Fin n, w (circleUnit (θ i)) =
      (1 / 8 : ℂ) *
        (TauCeti.qPochhammerInf (q ^ M) (q ^ M) / TauCeti.qPochhammerInf q q) ^ n *
        ((Matrix.of fun r c : Fin n ↦ g c (θ r)).det *
          (Matrix.of fun r c : Fin n ↦ f c (θ r)).det) := by
    rw [qRootProd_eq_mul_thetaQ .D hq]
    dsimp only
    rw [prod_thetaQ_D_eq_det hn1 q fun i ↦ circleUnit_ne_zero (θ i)]
    have hrs := rosengren_schlosser_D hn hq hq₀ (fun i ↦ circleUnit_ne_zero (θ i))
    have hW_eq : ellipticVandermondeD q (fun i ↦ circleUnit (θ i)) =
        (1 / 4 : ℂ) *
          (TauCeti.qPochhammerInf (q ^ M) (q ^ M) / TauCeti.qPochhammerInf q q) ^ n *
          (Matrix.of fun r c : Fin n ↦
            (circleUnit (θ r)) ^ (-((n - 1 - c.1 : ℕ) : ℤ)) *
              thetaQ (q ^ M) (-q ^ c.1 * (circleUnit (θ r)) ^ M) +
            (circleUnit (θ r)) ^ ((n - 1 - c.1 : ℕ) : ℤ) *
              thetaQ (q ^ M) (-q ^ c.1 * (circleUnit (θ r)) ^ (-(M : ℤ)))).det := by
      dsimp only [M] at hqp2 ⊢
      rw [hrs, div_pow, div_pow]
      field_simp [hqp1, hqp2]
    rw [hW_eq]
    have hg_eq : (Matrix.of fun r c : Fin n ↦
          (circleUnit (θ r)) ^ ((n - 1 - c.1 : ℕ) : ℤ) +
            (circleUnit (θ r)) ^ (-((n - 1 - c.1 : ℕ) : ℤ))) =
        Matrix.of fun r c : Fin n ↦ g c (θ r) := by
      ext r c; simp [g]
    have hdet_f : (∏ i : Fin n, w (circleUnit (θ i))) *
        (Matrix.of fun r c : Fin n ↦
          (circleUnit (θ r)) ^ (-((n - 1 - c.1 : ℕ) : ℤ)) *
            thetaQ (q ^ M) (-q ^ c.1 * (circleUnit (θ r)) ^ M) +
          (circleUnit (θ r)) ^ ((n - 1 - c.1 : ℕ) : ℤ) *
            thetaQ (q ^ M) (-q ^ c.1 * (circleUnit (θ r)) ^ (-(M : ℤ)))).det =
        (Matrix.of fun r c : Fin n ↦ f c (θ r)).det := by
      rw [← Matrix.det_mul_column]
      congr 1; ext r c; simp [f, zpow_natCast]
    rw [hg_eq, ← hdet_f]; ring
  have hentry (i j : Fin n) :
      (∫ θ : ℝ, g i θ * f j θ ∂μ) =
        (2 * (TauCeti.qPochhammerInf (q ^ M) (q ^ M))⁻¹) *
          ∑' m : ℤ,
            q ^ ((j.1 : ℤ) * m + ((2 * n - 2 : ℕ) : ℤ) * (m * (m - 1) / 2)) *
            (wCoeff ((i.1 : ℤ) - (j.1 : ℤ) - ((2 * n - 2 : ℕ) : ℤ) * m) +
              wCoeff (((2 * n - 2 : ℕ) : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) -
                ((2 * n - 2 : ℕ) : ℤ) * m)) := by
    rw [integral_zeroTwoPi_pair_thetaQ_eq hqM (neg_ne_zero.mpr (pow_ne_zero _ hq₀))
      hw_sum hw_abs _ _ _ _ (M : ℤ) 1 1]
    have hi : i.1 < n := i.2; have hj : j.1 < n := j.2
    dsimp only [M]
    rw [mul_assoc 2, mul_left_comm 2]
    congr 1; rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
    have he1 : -((n - 1 - i.1 : ℕ) : ℤ) - -((n - 1 - j.1 : ℕ) : ℤ) - ((2 * n - 2 : ℕ) : ℤ) * m =
        (i.1 : ℤ) - (j.1 : ℤ) - ((2 * n - 2 : ℕ) : ℤ) * m := by omega
    have he2 : -((n - 1 - i.1 : ℕ) : ℤ) - ((n - 1 - j.1 : ℕ) : ℤ) + ((2 * n - 2 : ℕ) : ℤ) * m =
        -(((2 * n - 2 : ℕ) : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) - ((2 * n - 2 : ℕ) : ℤ) * m) := by omega
    have he3 : -(-((n - 1 - i.1 : ℕ) : ℤ)) - -((n - 1 - j.1 : ℕ) : ℤ) -
        ((2 * n - 2 : ℕ) : ℤ) * m =
        ((2 * n - 2 : ℕ) : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) - ((2 * n - 2 : ℕ) : ℤ) * m := by omega
    have he4 : -(-((n - 1 - i.1 : ℕ) : ℤ)) - ((n - 1 - j.1 : ℕ) : ℤ) + ((2 * n - 2 : ℕ) : ℤ) * m =
        -((i.1 : ℤ) - (j.1 : ℤ) - ((2 * n - 2 : ℕ) : ℤ) * m) := by omega
    rw [he1, he2, he3, he4, hw_even, hw_even]
    calc (-1 : ℂ) ^ m * (q ^ (2 * n - 2)) ^ (m * (m - 1) / 2) * (-q ^ j.1) ^ m *
          (wCoeff ((i.1 : ℤ) - (j.1 : ℤ) - ((2 * n - 2 : ℕ) : ℤ) * m) +
            1 * wCoeff (((2 * n - 2 : ℕ) : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) -
              ((2 * n - 2 : ℕ) : ℤ) * m) +
            1 * wCoeff (((2 * n - 2 : ℕ) : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) -
              ((2 * n - 2 : ℕ) : ℤ) * m) +
            1 * 1 * wCoeff ((i.1 : ℤ) - (j.1 : ℤ) - ((2 * n - 2 : ℕ) : ℤ) * m))
      _ = 2 * (((-1 : ℂ) ^ m * (q ^ (2 * n - 2)) ^ (m * (m - 1) / 2) * (-q ^ j.1) ^ m) *
            (wCoeff ((i.1 : ℤ) - (j.1 : ℤ) - ((2 * n - 2 : ℕ) : ℤ) * m) +
              wCoeff (((2 * n - 2 : ℕ) : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) -
                ((2 * n - 2 : ℕ) : ℤ) * m))) := by ring
      _ = _ := by rw [neg_one_zpow_mul_neg_q_pow_zpow hq₀ (2 * n - 2) j.1 m]
  refine qSklyaninWhittakerIntegral_eq_det_of_pair .D hqp2 g f _ hfg_int hpoint hentry ?_
  have hnfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2pow : (2 : ℂ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2split : (2 : ℂ) ^ n = 2 * (2 : ℂ) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn1]
  simp only [weylGroupOrder_def, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, h2split]
  field_simp [hnfac, h2pow]
  ring

/-- **Eq. (2.40)**: classical Cartan torus limit of $Z_G^{(q)}$ at $q = 0$. -/
theorem qSklyaninWhittakerIntegral_zero (G : ClassicalRootType) (n : ℕ) (w : ℂ → ℂ) :
    qSklyaninWhittakerIntegral G n 0 w =
      (weylGroupOrder G n : ℂ)⁻¹ *
        ∫ θ : Fin n → ℝ,
          (let z : Fin n → ℂ := fun i ↦ Complex.exp (Complex.I * (θ i : ℂ))
          match G with
          | .A => ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - z i / z j) * (1 - z j / z i)
          | .B => (∏ i : Fin n, (1 - z i) * (1 - (z i)⁻¹)) *
              ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
                (1 - z i / z j) * (1 - z j / z i) * (1 - z i * z j) * (1 - (z i * z j)⁻¹)
          | .C => (∏ i : Fin n, (1 - z i ^ 2) * (1 - (z i ^ 2)⁻¹)) *
              ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
                (1 - z i / z j) * (1 - z j / z i) * (1 - z i * z j) * (1 - (z i * z j)⁻¹)
          | .D => ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
              (1 - z i / z j) * (1 - z j / z i) * (1 - z i * z j) * (1 - (z i * z j)⁻¹)) *
            ∏ i : Fin n, w (Complex.exp (Complex.I * (θ i : ℂ)))
          ∂Measure.pi (fun _ ↦ ProbabilityTheory.zeroTwoPiProbMeasure) := by
  rw [qSklyaninWhittakerIntegral_def]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  cases G <;> simp [qRootProd_def]

end Papers.arxiv_2603_12438
