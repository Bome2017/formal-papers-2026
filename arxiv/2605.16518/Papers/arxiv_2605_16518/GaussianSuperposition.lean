module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan A. Cañas, Daniel A. Bonilla, J.
   Bernal, A. Martín-Ruiz, "Exact classical emergence from high-energy quantum superpositions",
   arXiv:2605.16518 (v1), https://arxiv.org/abs/2605.16518, DOI:
   https://doi.org/10.1016/j.physleta.2026.131810. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16518.Defs
public import Papers.arxiv_2605_16518.FormalismAndEigenstates
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Gaussian Superposition Wave Packet and Static Density Limit (`arxiv-2605.16518`, Section 5)

Formalization of the normalized Gaussian wave packet $\Psi(x)$ in Eq. (656), its unit $L^2$
normalization on $[0, L]$, the exact Poisson summation identity for the Gaussian superposition
sum in Eq. (661), and the Case-2 refutation showing that for every interior point $x \in (0, L)$
the density $\rho(x)$ in Eq. (661) converges to $0$ rather than the classical density $1 / L$
as $\sigma \to \infty$.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2605_16518

open Real Complex Filter Topology MeasureTheory intervalIntegral

/-! ### Gaussian Wave Packet Definition and Summability -/

/-- Normalized Gaussian superposition wave packet summing over `k ≥ 1`. -/
noncomputable def gaussianWavePacket (L sigma : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (Real.sqrt (∑' k : ℕ, Real.exp (-((k + 1 : ℝ) - (n : ℝ)) ^ 2 / (2 * sigma ^ 2))))⁻¹ *
    ∑' k : ℕ, Real.exp (-((k + 1 : ℝ) - (n : ℝ)) ^ 2 / (4 * sigma ^ 2)) *
      iswEigenfn L (k + 1) x

lemma gaussianWavePacket_def (L sigma : ℝ) (n : ℕ) (x : ℝ) :
    gaussianWavePacket L sigma n x =
      (Real.sqrt (∑' k : ℕ, Real.exp (-((k + 1 : ℝ) - (n : ℝ)) ^ 2 / (2 * sigma ^ 2))))⁻¹ *
        ∑' k : ℕ, Real.exp (-((k + 1 : ℝ) - (n : ℝ)) ^ 2 / (4 * sigma ^ 2)) *
          iswEigenfn L (k + 1) x := by rfl

/-- Outside the open well `(0, L)`, `gaussianWavePacket` vanishes identically. -/
lemma gaussianWavePacket_of_not_mem_Ioo {L x : ℝ} (hx : x ≤ 0 ∨ L ≤ x) (sigma : ℝ) (n : ℕ) :
    gaussianWavePacket L sigma n x = 0 := by
  rw [gaussianWavePacket_def]
  simp [iswEigenfn_of_not_mem_Ioo hx]

/-- Summability of the Gaussian weights `exp(-((k + 1) - n)² / a)` for `0 < a`. -/
theorem gaussian_coeff_summable {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Summable (fun k : ℕ ↦ Real.exp (-((k + 1 : ℝ) - (n : ℝ)) ^ 2 / a)) := by
  rw [← summable_nat_add_iff n]
  have hgeom : Summable (fun k : ℕ ↦ (Real.exp (-1 / a)) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos neg_one_lt_zero ha))
  refine hgeom.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun k ↦ ?_
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.mpr ?_
  have hsq : (k : ℝ) ≤ (((k + n : ℕ) + 1 : ℝ) - (n : ℝ)) ^ 2 := by
    have hdiff : (((k + n : ℕ) + 1 : ℝ) - (n : ℝ)) = (k : ℝ) + 1 := by push_cast; ring
    rw [hdiff]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  calc -((((k + n : ℕ) + 1 : ℝ) - (n : ℝ)) ^ 2) / a
      ≤ -((k : ℝ)) / a := div_le_div_of_nonneg_right (neg_le_neg hsq) ha.le
    _ = (k : ℝ) * (-1 / a) := by ring

/-- Pointwise summability of the Gaussian wave-packet eigenfunction series. -/
theorem gaussianWavePacket_summable {sigma : ℝ} (hsigma : 0 < sigma) (L : ℝ) (n : ℕ) (x : ℝ) :
    Summable
      (fun k : ℕ ↦
        Real.exp (-((k + 1 : ℝ) - (n : ℝ)) ^ 2 / (4 * sigma ^ 2)) * iswEigenfn L (k + 1) x) := by
  have hcoeff : Summable (fun k : ℕ ↦ |Real.sqrt (2 / L)| *
      Real.exp (-((k + 1 : ℝ) - (n : ℝ)) ^ 2 / (4 * sigma ^ 2))) :=
    (gaussian_coeff_summable (by positivity : 0 < 4 * sigma ^ 2) n).mul_left _
  refine hcoeff.of_norm_bounded fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [iswEigenfn_def, abs_mul, abs_mul, abs_mul]
  have hsin : |Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * x / L)| ≤ 1 := Real.abs_sin_le_one _
  have h1 : |heaviside x| ≤ 1 := by
    rw [heaviside_def]; split_ifs <;> norm_num
  have h2 : |heaviside (L - x)| ≤ 1 := by
    rw [heaviside_def]; split_ifs <;> norm_num
  calc |Real.sqrt (2 / L)| * |Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * x / L)| *
          |heaviside x| * |heaviside (L - x)|
      ≤ |Real.sqrt (2 / L)| * 1 * 1 * 1 := by gcongr
    _ = |Real.sqrt (2 / L)| := by ring

private lemma gaussian_sq_sum_pos {sigma : ℝ} (hsigma : 0 < sigma) (n : ℕ) :
    0 < ∑' k : ℕ, Real.exp (-((k + 1 : ℝ) - (n : ℝ)) ^ 2 / (2 * sigma ^ 2)) := by
  have hs := gaussian_coeff_summable (by positivity : 0 < 2 * sigma ^ 2) n
  exact lt_of_lt_of_le (Real.exp_pos _) (hs.le_tsum 0 fun k _ ↦ (Real.exp_pos _).le)

private lemma abs_iswEigenfn_le_sqrt {L : ℝ} (hL : 0 < L) (m : ℕ) (x : ℝ) :
    |iswEigenfn L m x| ≤ Real.sqrt (2 / L) := by
  rw [iswEigenfn_def, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg (2 / L))]
  have hsin : |Real.sin ((m : ℝ) * Real.pi * x / L)| ≤ 1 := Real.abs_sin_le_one _
  have h1 : |heaviside x| ≤ 1 := by
    rw [heaviside_def]; split_ifs <;> norm_num
  have h2 : |heaviside (L - x)| ≤ 1 := by
    rw [heaviside_def]; split_ifs <;> norm_num
  calc Real.sqrt (2 / L) * |Real.sin ((m : ℝ) * Real.pi * x / L)| *
          |heaviside x| * |heaviside (L - x)|
      ≤ Real.sqrt (2 / L) * 1 * 1 * 1 := by gcongr
    _ = Real.sqrt (2 / L) := by ring

/-! ### Unit `L²` Normalization of the Gaussian Wave Packet -/

/-- Unit `L²` normalization `∫₀^L (gaussianWavePacket L sigma n x)² dx = 1` for
`0 < L` and `0 < sigma`. -/
theorem gaussianWavePacket_integral_sq_eq_one {L sigma : ℝ} (hL : 0 < L) (hsigma : 0 < sigma)
    (n : ℕ) :
    ∫ x in (0 : ℝ)..L, (gaussianWavePacket L sigma n x) ^ 2 = 1 := by
  let c : ℕ → ℝ := fun k ↦ Real.exp (-((k + 1 : ℝ) - (n : ℝ)) ^ 2 / (4 * sigma ^ 2))
  let N2 : ℝ := ∑' k : ℕ, Real.exp (-((k + 1 : ℝ) - (n : ℝ)) ^ 2 / (2 * sigma ^ 2))
  have hN2_pos : 0 < N2 := gaussian_sq_sum_pos hsigma n
  have hc_nonneg : ∀ k : ℕ, 0 ≤ c k := fun k ↦ (Real.exp_pos _).le
  have hc_sum : Summable c := gaussian_coeff_summable (by positivity : 0 < 4 * sigma ^ 2) n
  have hc_sq : ∀ k : ℕ, c k ^ 2 = Real.exp (-((k + 1 : ℝ) - (n : ℝ)) ^ 2 / (2 * sigma ^ 2)) := by
    intro k
    dsimp [c]
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hprod_sum : Summable (fun p : ℕ × ℕ ↦ c p.1 * c p.2) :=
    hc_sum.mul_of_nonneg hc_sum hc_nonneg hc_nonneg
  let F : ℕ × ℕ → ℝ → ℝ := fun p x ↦
    (c p.1 * iswEigenfn L (p.1 + 1) x) * (c p.2 * iswEigenfn L (p.2 + 1) x)
  have hF_pointwise : ∀ x : ℝ,
      (gaussianWavePacket L sigma n x) ^ 2 = N2⁻¹ * ∑' p : ℕ × ℕ, F p x := by
    intro x
    rw [gaussianWavePacket_def]
    change ((Real.sqrt N2)⁻¹ * ∑' k : ℕ, c k * iswEigenfn L (k + 1) x) ^ 2 =
      N2⁻¹ * ∑' p : ℕ × ℕ, F p x
    rw [mul_pow, inv_pow, Real.sq_sqrt hN2_pos.le, sq]
    congr 1
    have hterm : Summable (fun k : ℕ ↦ c k * iswEigenfn L (k + 1) x) :=
      gaussianWavePacket_summable hsigma L n x
    have hF_sum_x : Summable (fun p : ℕ × ℕ ↦ F p x) := by
      refine (hprod_sum.mul_right (2 / L)).of_norm_bounded fun p ↦ ?_
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (hc_nonneg p.1), abs_of_nonneg (hc_nonneg p.2)]
      calc c p.1 * |iswEigenfn L (p.1 + 1) x| * (c p.2 * |iswEigenfn L (p.2 + 1) x|)
          ≤ c p.1 * Real.sqrt (2 / L) * (c p.2 * Real.sqrt (2 / L)) := by
            gcongr
            · exact abs_iswEigenfn_le_sqrt hL (p.1 + 1) x
            · exact abs_iswEigenfn_le_sqrt hL (p.2 + 1) x
        _ = c p.1 * c p.2 * (Real.sqrt (2 / L) * Real.sqrt (2 / L)) := by ring
        _ = c p.1 * c p.2 * (2 / L) := by rw [Real.mul_self_sqrt (by positivity)]
    exact hterm.tsum_mul_tsum hterm hF_sum_x
  have hF_int : ∀ p : ℕ × ℕ, Integrable (F p) (volume.restrict (Set.Ioc 0 L)) := by
    intro p
    let G : ℝ → ℝ := fun x ↦
      (c p.1 * (Real.sqrt (2 / L) * Real.sin (((p.1 + 1 : ℕ) : ℝ) * Real.pi * x / L))) *
        (c p.2 * (Real.sqrt (2 / L) * Real.sin (((p.2 + 1 : ℕ) : ℝ) * Real.pi * x / L)))
    have hG_int : IntegrableOn G (Set.Ioc 0 L) := by
      have hG_cont : Continuous G := by
        dsimp only [G]
        fun_prop
      exact hG_cont.integrableOn_Ioc
    refine hG_int.congr ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton L)] with x hxL hmem
    have hxoo : x ∈ Set.Ioo 0 L :=
      ⟨hmem.1, lt_of_le_of_ne hmem.2 (by simpa using hxL)⟩
    dsimp only [F, G]
    rw [iswEigenfn_of_mem_Ioo hxoo.1 hxoo.2 (p.1 + 1),
      iswEigenfn_of_mem_Ioo hxoo.1 hxoo.2 (p.2 + 1)]
  have hF_norm_sum : Summable (fun p : ℕ × ℕ ↦ ∫ x in Set.Ioc 0 L, ‖F p x‖) := by
    refine ((hprod_sum.mul_right (2 / L)).mul_left L).of_nonneg_of_le
      (fun p ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun p ↦ ?_
    have hbound : ∀ x : ℝ, ‖F p x‖ ≤ c p.1 * c p.2 * (2 / L) := by
      intro x
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (hc_nonneg p.1), abs_of_nonneg (hc_nonneg p.2)]
      calc c p.1 * |iswEigenfn L (p.1 + 1) x| * (c p.2 * |iswEigenfn L (p.2 + 1) x|)
          ≤ c p.1 * Real.sqrt (2 / L) * (c p.2 * Real.sqrt (2 / L)) := by
            gcongr
            · exact abs_iswEigenfn_le_sqrt hL (p.1 + 1) x
            · exact abs_iswEigenfn_le_sqrt hL (p.2 + 1) x
        _ = c p.1 * c p.2 * (Real.sqrt (2 / L) * Real.sqrt (2 / L)) := by ring
        _ = c p.1 * c p.2 * (2 / L) := by rw [Real.mul_self_sqrt (by positivity)]
    calc ∫ x in Set.Ioc 0 L, ‖F p x‖
        ≤ ∫ _ in Set.Ioc 0 L, (c p.1 * c p.2 * (2 / L)) :=
          setIntegral_mono_on (hF_int p).norm (integrableOn_const (by simp))
            measurableSet_Ioc fun x _ ↦ hbound x
      _ = L * (c p.1 * c p.2 * (2 / L)) := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le hL.le, sub_zero, smul_eq_mul]
  have hterm_int : ∀ p : ℕ × ℕ,
      (∫ x in (0 : ℝ)..L, F p x) = if p.1 = p.2 then c p.1 ^ 2 else 0 := by
    intro p
    have hmul :
        (∫ x in (0 : ℝ)..L, F p x) =
          (c p.1 * c p.2) * ∫ x in (0 : ℝ)..L, iswEigenfn L (p.1 + 1) x * iswEigenfn L (p.2 +
            1) x := by
      have hfn : (fun x : ℝ ↦ F p x) =
          fun x : ℝ ↦ (c p.1 * c p.2) * (iswEigenfn L (p.1 + 1) x * iswEigenfn L (p.2 + 1) x) := by
        funext x
        dsimp only [F]
        ring
      rw [hfn, intervalIntegral.integral_const_mul]
    rw [hmul, iswEigenfn_orthonormal hL (by omega) (by omega)]
    simp only [Nat.add_right_cancel_iff]
    split_ifs with hp12
    · rw [hp12]
      ring
    · simp
  have htsum_eq : ∑' p : ℕ × ℕ, (∫ x in (0 : ℝ)..L, F p x) = N2 := by
    simp_rw [hterm_int]
    have hsumm : Summable (fun p : ℕ × ℕ ↦ if p.1 = p.2 then c p.1 ^ 2 else 0) := by
      refine hprod_sum.of_nonneg_of_le (fun p ↦ by split_ifs <;> positivity) fun p ↦ ?_
      split_ifs with h12
      · rw [h12, sq]
      · exact mul_nonneg (hc_nonneg p.1) (hc_nonneg p.2)
    rw [hsumm.tsum_prod]
    have hinner : ∀ i : ℕ, (∑' j : ℕ, if i = j then c i ^ 2 else 0) = c i ^ 2 := by
      intro i
      simp_rw [eq_comm (a := i)]
      exact tsum_ite_eq i (fun _ ↦ c i ^ 2)
    simp_rw [hinner, hc_sq]
    rfl
  calc ∫ x in (0 : ℝ)..L, (gaussianWavePacket L sigma n x) ^ 2
      = ∫ x in (0 : ℝ)..L, N2⁻¹ * ∑' p : ℕ × ℕ, F p x :=
        intervalIntegral.integral_congr fun x _ ↦ hF_pointwise x
    _ = N2⁻¹ * ∫ x in (0 : ℝ)..L, ∑' p : ℕ × ℕ, F p x :=
        intervalIntegral.integral_const_mul _ _
    _ = N2⁻¹ * ∫ x in Set.Ioc 0 L, ∑' p : ℕ × ℕ, F p x := by
        rw [intervalIntegral.integral_of_le hL.le]
    _ = N2⁻¹ * ∑' p : ℕ × ℕ, ∫ x in Set.Ioc 0 L, F p x := by
        rw [MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_norm_sum]
    _ = N2⁻¹ * ∑' p : ℕ × ℕ, ∫ x in (0 : ℝ)..L, F p x := by
        simp_rw [← intervalIntegral.integral_of_le hL.le]
    _ = N2⁻¹ * N2 := by rw [htsum_eq]
    _ = 1 := inv_mul_cancel₀ hN2_pos.ne'

/-! ### Poisson Summation Identity for the Gaussian Superposition Sum -/

private lemma summable_exp_neg_int_sq {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ ↦ Real.exp (-a * (n : ℝ) ^ 2)) := by
  have hnat : Summable (fun n : ℕ ↦ Real.exp (-a * (n : ℝ) ^ 2)) := by
    have hgeom : Summable (fun n : ℕ ↦ (Real.exp (-a)) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
    refine hgeom.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun n ↦ ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases n with _ | n
      · simp
      · push_cast; nlinarith
    nlinarith [ha]
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, ?_⟩
  simpa using hnat

/-- Poisson summation identity for the cosine series in the Gaussian superposition density. -/
theorem gaussianSuperpositionSum_eq_poisson {L sigma x : ℝ} (hL : 0 < L) (hsigma : 0 < sigma) :
    1 + 2 * ∑' alpha : ℕ,
        Real.exp (-((alpha + 1 : ℝ) ^ 2) / (8 * sigma ^ 2)) *
          Real.cos (Real.pi * (alpha + 1 : ℝ) * x / L) =
      Real.sqrt (8 * Real.pi) * sigma *
        ∑' k : ℤ, Real.exp (-2 * Real.pi ^ 2 * sigma ^ 2 * (2 * (k : ℝ) - x / L) ^ 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hL0 : L ≠ 0 := hL.ne'
  have hsigma0 : sigma ≠ 0 := hsigma.ne'
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  let r : ℝ := 1 / (8 * Real.pi * sigma ^ 2)
  have hr_pos : 0 < r := by positivity
  let a : ℂ := (r : ℂ)
  let b : ℂ := Complex.I * ((x / (2 * L) : ℝ) : ℂ)
  have ha_re : 0 < a.re := by simpa [a] using hr_pos
  let f : ℤ → ℂ := fun n ↦
    Complex.exp (-(Real.pi : ℂ) * a * (n : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * b * (n : ℂ))
  have hf_eq : ∀ n : ℤ,
      f n = Complex.exp (((-((n : ℝ) ^ 2) / (8 * sigma ^ 2) : ℝ) : ℂ) +
        ((Real.pi * (n : ℝ) * x / L : ℝ) : ℂ) * Complex.I) := by
    intro n
    dsimp only [f, a, b, r]
    congr 1
    push_cast
    field_simp [hpi0, hsigma0, hL0]
  have hf_sum : Summable f := by
    have hnorm : Summable (fun n : ℤ ↦ Real.exp (-(1 / (8 * sigma ^ 2)) * (n : ℝ) ^ 2)) :=
      summable_exp_neg_int_sq (by positivity)
    refine hnorm.of_norm_bounded fun n ↦ ?_
    rw [hf_eq n, Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, add_zero]
    refine le_of_eq (congrArg Real.exp ?_)
    ring
  have hre_lhs :
      (∑' n : ℤ, f n).re =
        1 + 2 * ∑' alpha : ℕ,
          Real.exp (-((alpha + 1 : ℝ) ^ 2) / (8 * sigma ^ 2)) *
            Real.cos (Real.pi * (alpha + 1 : ℝ) * x / L) := by
    have hns := hf_sum.hasSum.nat_add_neg
    rw [← hasSum_nat_add_iff' 1] at hns
    have hf0 : f 0 = 1 := by simp [f]
    have hrange1 : (∑ i ∈ Finset.range 1, (f (i : ℤ) + f (-(i : ℤ)))) = 2 := by
      simp [hf0]
      ring
    rw [hrange1, hf0] at hns
    have hsum_eq : (∑' n : ℤ, f n) + 1 - 2 = (∑' n : ℤ, f n) - 1 := by ring
    rw [hsum_eq] at hns
    have hpair : ∀ alpha : ℕ,
        f ((alpha + 1 : ℕ) : ℤ) + f (-((alpha + 1 : ℕ) : ℤ)) =
          ((2 * (Real.exp (-((alpha + 1 : ℝ) ^ 2) / (8 * sigma ^ 2)) *
            Real.cos (Real.pi * (alpha + 1 : ℝ) * x / L)) : ℝ) : ℂ) := by
      intro alpha
      let u : ℝ := -((alpha + 1 : ℝ) ^ 2) / (8 * sigma ^ 2)
      let θ : ℝ := Real.pi * (alpha + 1 : ℝ) * x / L
      have h1 : f ((alpha + 1 : ℕ) : ℤ) =
          ((Real.exp u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [hf_eq, Complex.exp_add, ← Complex.ofReal_exp]
        congr 1
        · congr 2; push_cast; dsimp [u]
        · congr 1; congr 1; dsimp [θ]; push_cast; ring
      have h2 : f (-((alpha + 1 : ℕ) : ℤ)) =
          ((Real.exp u : ℝ) : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) := by
        rw [hf_eq, Complex.exp_add, ← Complex.ofReal_exp]
        congr 1
        · congr 2; push_cast; dsimp [u]; ring
        · rw [← neg_mul]
          congr 1
          dsimp [θ]; push_cast; ring
      have hcos :
          Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I)) =
            2 * ((Real.cos θ : ℝ) : ℂ) := by
        rw [Complex.ofReal_cos, Complex.cos]
        ring
      rw [h1, h2, ← mul_add, hcos]
      exact_mod_cast (by dsimp [u, θ]; ring :
        Real.exp u * (2 * Real.cos θ) =
          2 * (Real.exp (-((alpha + 1 : ℝ) ^ 2) / (8 * sigma ^ 2)) *
            Real.cos (Real.pi * (alpha + 1 : ℝ) * x / L)))
    have hns' :
        HasSum
          (fun alpha : ℕ ↦
            ((2 * (Real.exp (-((alpha + 1 : ℝ) ^ 2) / (8 * sigma ^ 2)) *
              Real.cos (Real.pi * (alpha + 1 : ℝ) * x / L)) : ℝ) : ℂ))
          (∑' n : ℤ, f n - 1) :=
      hns.congr_fun fun alpha ↦ (hpair alpha).symm
    have hns_re := Complex.reCLM.hasSum hns'
    simp only [Complex.reCLM_apply, Complex.ofReal_re, Complex.sub_re, Complex.one_re] at hns_re
    have htsum_re := hns_re.tsum_eq
    rw [tsum_mul_left] at htsum_re
    linarith
  have hpois := Complex.tsum_exp_neg_quadratic ha_re b
  have hpref : 1 / a ^ (1 / 2 : ℂ) = ((Real.sqrt (8 * Real.pi) * sigma : ℝ) : ℂ) := by
    have hcpow : a ^ (1 / 2 : ℂ) = ((r ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      dsimp only [a]
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.ofReal_cpow hr_pos.le]
    rw [hcpow, ← Real.sqrt_eq_rpow]
    have hsqrt : Real.sqrt r = (Real.sqrt (8 * Real.pi) * sigma)⁻¹ := by
      dsimp only [r]
      rw [one_div, Real.sqrt_inv, Real.sqrt_mul (by positivity),
        Real.sqrt_sq hsigma.le]
    rw [hsqrt]
    push_cast
    rw [one_div, inv_inv]
  have hrhs_term : ∀ k : ℤ,
      Complex.exp (-(Real.pi : ℂ) / a * ((k : ℂ) + Complex.I * b) ^ 2) =
        ((Real.exp (-2 * Real.pi ^ 2 * sigma ^ 2 * (2 * (k : ℝ) - x / L) ^ 2) : ℝ) : ℂ) := by
    intro k
    rw [Complex.ofReal_exp]
    congr 1
    dsimp only [a, b, r]
    have hI2 : Complex.I * (Complex.I * ((x / (2 * L) : ℝ) : ℂ)) =
        -((x / (2 * L) : ℝ) : ℂ) := by
      calc Complex.I * (Complex.I * ((x / (2 * L) : ℝ) : ℂ))
          = (Complex.I * Complex.I) * ((x / (2 * L) : ℝ) : ℂ) := by ring
        _ = (-1) * ((x / (2 * L) : ℝ) : ℂ) := by rw [Complex.I_mul_I]
        _ = -((x / (2 * L) : ℝ) : ℂ) := by ring
    rw [hI2]
    push_cast
    field_simp [hpi0, hsigma0, hL0]
    ring
  have hpois_real :
      (∑' n : ℤ, f n) =
        ((Real.sqrt (8 * Real.pi) * sigma *
          ∑' k : ℤ, Real.exp (-2 * Real.pi ^ 2 * sigma ^ 2 * (2 * (k : ℝ) -
            x / L) ^ 2) : ℝ) : ℂ) := by
    calc ∑' n : ℤ, f n
        = 1 / a ^ (1 / 2 : ℂ) *
            ∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) / a * ((k : ℂ) + Complex.I * b) ^ 2) := hpois
      _ = ((Real.sqrt (8 * Real.pi) * sigma : ℝ) : ℂ) *
            ∑' k : ℤ,
              ((Real.exp (-2 * Real.pi ^ 2 * sigma ^ 2 * (2 * (k : ℝ) - x / L) ^ 2) : ℝ) : ℂ) := by
          rw [hpref]
          simp_rw [hrhs_term]
      _ = ((Real.sqrt (8 * Real.pi) * sigma : ℝ) : ℂ) *
            ((∑' k : ℤ,
              Real.exp (-2 * Real.pi ^ 2 * sigma ^ 2 * (2 * (k : ℝ) - x / L) ^ 2) : ℝ) : ℂ) := by
          rw [Complex.ofReal_tsum]
      _ = ((Real.sqrt (8 * Real.pi) * sigma *
            ∑' k : ℤ, Real.exp (-2 * Real.pi ^ 2 * sigma ^ 2 * (2 * (k : ℝ) -
              x / L) ^ 2) : ℝ) : ℂ) := by
          push_cast
          ring
  have hre := congrArg Complex.re hpois_real
  rw [hre_lhs, Complex.ofReal_re] at hre
  exact hre

/-- Exact Poisson-resummed representation of `gaussianSuperpositionPDF` on `(0, L)`. -/
theorem gaussianSuperpositionPDF_eq_poisson {L sigma x : ℝ} (hL : 0 < L) (hsigma : 0 < sigma)
    (hx : x ∈ Set.Ioo 0 L) :
    gaussianSuperpositionPDF L sigma x =
      (Real.sqrt (8 * Real.pi) * sigma / L) *
        ∑' k : ℤ, Real.exp (-2 * Real.pi ^ 2 * sigma ^ 2 * (2 * (k : ℝ) - x / L) ^ 2) := by
  rw [gaussianSuperpositionPDF_def, heaviside_box_eq_one hx.1 hx.2,
    gaussianSuperpositionSum_eq_poisson hL hsigma]
  have hnonneg :
      0 ≤ Real.sqrt (8 * Real.pi) * sigma *
        ∑' k : ℤ, Real.exp (-2 * Real.pi ^ 2 * sigma ^ 2 * (2 * (k : ℝ) - x / L) ^ 2) := by
    refine mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hsigma.le) ?_
    exact tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  rw [abs_of_nonneg hnonneg]
  ring

/-! ### Case-2 Refutation of the Static Gaussian Classical-Emergence Claim -/

private lemma dist_two_mul_int_sub_bounds {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (k : ℤ) :
    min u (2 - u) ≤ |2 * (k : ℝ) - u| ∧ |(k : ℝ)| ≤ |2 * (k : ℝ) - u| := by
  rcases le_or_gt k 0 with hk0 | hk1
  · have hkR : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hk0
    have hneg : 2 * (k : ℝ) - u < 0 := by linarith
    rw [abs_of_neg hneg, abs_of_nonpos hkR]
    refine ⟨?_, ?_⟩
    · exact le_trans (min_le_left _ _) (by linarith)
    · linarith
  · have hk1' : (1 : ℤ) ≤ k := hk1
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1'
    have hpos : 0 < 2 * (k : ℝ) - u := by linarith
    rw [abs_of_pos hpos, abs_of_pos (by linarith : (0 : ℝ) < (k : ℝ))]
    refine ⟨?_, ?_⟩
    · exact le_trans (min_le_right _ _) (by linarith)
    · linarith

/-- For every interior point `x ∈ (0, L)`, `gaussianSuperpositionPDF L sigma x → 0` as
`sigma → ∞`. -/
theorem tendsto_gaussianSuperpositionPDF_zero {L x : ℝ} (hL : 0 < L) (hx : x ∈ Set.Ioo 0 L) :
    Tendsto (fun sigma : ℝ ↦ gaussianSuperpositionPDF L sigma x) atTop (𝓝 0) := by
  let u : ℝ := x / L
  have hu0 : 0 < u := div_pos hx.1 hL
  have hu1 : u < 1 := (div_lt_one hL).mpr hx.2
  let d : ℝ := min u (2 - u)
  have hd_pos : 0 < d := lt_min hu0 (by linarith)
  let c : ℝ := Real.pi ^ 2 * d ^ 2
  have hc_pos : 0 < c := by positivity
  let S0 : ℝ := ∑' k : ℤ, Real.exp (-Real.pi ^ 2 * (k : ℝ) ^ 2)
  have hS0_sum : Summable (fun k : ℤ ↦ Real.exp (-Real.pi ^ 2 * (k : ℝ) ^ 2)) :=
    summable_exp_neg_int_sq (by positivity)
  have hS0_nonneg : 0 ≤ S0 := tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  let C : ℝ := (Real.sqrt (8 * Real.pi) / L) * S0
  have hC_nonneg : 0 ≤ C := mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hL.le) hS0_nonneg
  have hlim_core : Tendsto (fun sigma : ℝ ↦ sigma * Real.exp (-c * sigma ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun sigma : ℝ ↦ (1 : ℝ) / (c * sigma)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hc_pos)
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with sigma hsigma
      positivity
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with sigma hsigma
      have hcs : 0 < c * sigma ^ 2 := by positivity
      have hexp : c * sigma ^ 2 ≤ Real.exp (c * sigma ^ 2) := by
        linarith [Real.add_one_le_exp (c * sigma ^ 2)]
      calc sigma * Real.exp (-c * sigma ^ 2)
          = sigma * (Real.exp (c * sigma ^ 2))⁻¹ := by rw [neg_mul, Real.exp_neg]
        _ ≤ sigma * (c * sigma ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ hcs hexp) hsigma.le
        _ = (1 : ℝ) / (c * sigma) := by
            field_simp [hc_pos.ne', hsigma.ne']
  have hlim_upper :
      Tendsto (fun sigma : ℝ ↦ C * (sigma * Real.exp (-c * sigma ^ 2))) atTop (𝓝 0) := by
    simpa using hlim_core.const_mul C
  refine squeeze_zero' ?_ ?_ hlim_upper
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with sigma hsigma
    rw [gaussianSuperpositionPDF_eq_poisson hL hsigma hx]
    refine mul_nonneg (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hsigma.le) hL.le) ?_
    exact tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with sigma hsigma1
    have hsigma_pos : 0 < sigma := lt_of_lt_of_le zero_lt_one hsigma1
    have hsigma_sq : 1 ≤ sigma ^ 2 := by nlinarith
    rw [gaussianSuperpositionPDF_eq_poisson hL hsigma_pos hx]
    have hterm_le : ∀ k : ℤ,
        Real.exp (-2 * Real.pi ^ 2 * sigma ^ 2 * (2 * (k : ℝ) - u) ^ 2) ≤
          Real.exp (-c * sigma ^ 2) * Real.exp (-Real.pi ^ 2 * (k : ℝ) ^ 2) := by
      intro k
      rcases dist_two_mul_int_sub_bounds hu0 hu1 k with ⟨hd_le, hk_le⟩
      have hd_sq : d ^ 2 ≤ (2 * (k : ℝ) - u) ^ 2 := by
        calc d ^ 2 ≤ |2 * (k : ℝ) - u| ^ 2 := pow_le_pow_left₀ hd_pos.le hd_le 2
          _ = (2 * (k : ℝ) - u) ^ 2 := sq_abs _
      have hk_sq : (k : ℝ) ^ 2 ≤ (2 * (k : ℝ) - u) ^ 2 := by
        calc (k : ℝ) ^ 2 = |(k : ℝ)| ^ 2 := (sq_abs _).symm
          _ ≤ |2 * (k : ℝ) - u| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hk_le 2
          _ = (2 * (k : ℝ) - u) ^ 2 := sq_abs _
      have hquad : d ^ 2 + (k : ℝ) ^ 2 ≤ 2 * (2 * (k : ℝ) - u) ^ 2 := by linarith
      have hpi_sig : 0 ≤ Real.pi ^ 2 * sigma ^ 2 := by positivity
      have hk_nonneg : 0 ≤ Real.pi ^ 2 * (k : ℝ) ^ 2 := by positivity
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hexp1 :
          -2 * Real.pi ^ 2 * sigma ^ 2 * (2 * (k : ℝ) - u) ^ 2 ≤
            -(Real.pi ^ 2 * sigma ^ 2) * (d ^ 2 + (k : ℝ) ^ 2) := by
        calc -2 * Real.pi ^ 2 * sigma ^ 2 * (2 * (k : ℝ) - u) ^ 2
            = -(Real.pi ^ 2 * sigma ^ 2) * (2 * (2 * (k : ℝ) - u) ^ 2) := by ring
          _ ≤ -(Real.pi ^ 2 * sigma ^ 2) * (d ^ 2 + (k : ℝ) ^ 2) := by nlinarith
      have hexp2 :
          -(Real.pi ^ 2 * sigma ^ 2) * (d ^ 2 + (k : ℝ) ^ 2) ≤
            -c * sigma ^ 2 + -Real.pi ^ 2 * (k : ℝ) ^ 2 := by
        dsimp only [c]
        have hstep : Real.pi ^ 2 * (k : ℝ) ^ 2 ≤ Real.pi ^ 2 * (k : ℝ) ^ 2 * sigma ^ 2 := by
          nlinarith
        linarith [show -(Real.pi ^ 2 * sigma ^ 2) * (d ^ 2 + (k : ℝ) ^ 2) =
          -(Real.pi ^ 2 * d ^ 2) * sigma ^ 2 - Real.pi ^ 2 * (k : ℝ) ^ 2 * sigma ^ 2 by ring]
      exact hexp1.trans hexp2
    have hsum_le :
        (∑' k : ℤ, Real.exp (-2 * Real.pi ^ 2 * sigma ^ 2 * (2 * (k : ℝ) - u) ^ 2)) ≤
          S0 * Real.exp (-c * sigma ^ 2) := by
      have hrhs_sum :
          Summable (fun k : ℤ ↦ Real.exp (-c * sigma ^ 2) * Real.exp (-Real.pi ^ 2 * (k : ℝ) ^ 2))
            :=
        hS0_sum.mul_left _
      have hlhs_sum :
          Summable (fun k : ℤ ↦ Real.exp (-2 * Real.pi ^ 2 * sigma ^ 2 * (2 * (k : ℝ) - u) ^ 2)) :=
        hrhs_sum.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hterm_le
      calc (∑' k : ℤ, Real.exp (-2 * Real.pi ^ 2 * sigma ^ 2 * (2 * (k : ℝ) - u) ^ 2))
          ≤ ∑' k : ℤ, Real.exp (-c * sigma ^ 2) * Real.exp (-Real.pi ^ 2 * (k : ℝ) ^ 2) :=
            hlhs_sum.tsum_le_tsum hterm_le hrhs_sum
        _ = Real.exp (-c * sigma ^ 2) * S0 := tsum_mul_left
        _ = S0 * Real.exp (-c * sigma ^ 2) := mul_comm _ _
    have hpref_nonneg : 0 ≤ Real.sqrt (8 * Real.pi) * sigma / L := by positivity
    calc (Real.sqrt (8 * Real.pi) * sigma / L) *
            ∑' k : ℤ, Real.exp (-2 * Real.pi ^ 2 * sigma ^ 2 * (2 * (k : ℝ) - x / L) ^ 2)
        ≤ (Real.sqrt (8 * Real.pi) * sigma / L) * (S0 * Real.exp (-c * sigma ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_le hpref_nonneg
      _ = C * (sigma * Real.exp (-c * sigma ^ 2)) := by
          dsimp only [C]
          ring

/-- Case-2 refutation: at every interior point `x ∈ (0, L)`, `gaussianSuperpositionPDF L sigma x`
does not converge to `classicalDensity L x` as `sigma → ∞`. -/
theorem not_tendsto_gaussianSuperpositionPDF_classicalDensity {L x : ℝ} (hL : 0 < L)
    (hx : x ∈ Set.Ioo 0 L) :
    ¬ Tendsto (fun sigma : ℝ ↦ gaussianSuperpositionPDF L sigma x) atTop
        (𝓝 (classicalDensity L x)) := by
  intro hcl
  have h0 : classicalDensity L x = 0 :=
    tendsto_nhds_unique hcl (tendsto_gaussianSuperpositionPDF_zero hL hx)
  rw [classicalDensity_of_mem_Ioo hx.1 hx.2] at h0
  exact one_div_ne_zero hL.ne' h0

/-! ### Non-Vacuity Witness on `BoxParams.canonical` -/

/-- Joint non-vacuity witness on `BoxParams.canonical`: the Gaussian wave packet has unit `L²`
norm and its density fails to converge to `classicalDensity` at `x = 1 / 2`. -/
theorem gaussianSuperposition_nonvacuity :
    0 < BoxParams.canonical.L ∧
      (1 / 2 : ℝ) ∈ Set.Ioo 0 BoxParams.canonical.L ∧
      ∫ x in (0 : ℝ)..BoxParams.canonical.L,
        (gaussianWavePacket BoxParams.canonical.L 1 1 x) ^ 2 = 1 ∧
      ¬ Tendsto (fun sigma : ℝ ↦ gaussianSuperpositionPDF BoxParams.canonical.L sigma (1 / 2))
          atTop (𝓝 (classicalDensity BoxParams.canonical.L (1 / 2))) := by
  have hx : (1 / 2 : ℝ) ∈ Set.Ioo 0 BoxParams.canonical.L := by
    simp [Set.mem_Ioo]
    norm_num
  exact ⟨BoxParams.canonical.hL, hx,
    gaussianWavePacket_integral_sq_eq_one BoxParams.canonical.hL zero_lt_one 1,
    not_tendsto_gaussianSuperpositionPDF_classicalDensity BoxParams.canonical.hL hx⟩

end Papers.arxiv_2605_16518
