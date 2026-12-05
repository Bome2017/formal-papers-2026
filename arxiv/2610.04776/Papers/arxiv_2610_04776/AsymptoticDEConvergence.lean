module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehua Li, Raviraj Adve, Israfil Bahceci,
   Yahia Ahmed, "Scalable Distortion-Aware Clustering for Fronthaul-Limited Cell-Free MIMO
   Networks", arXiv:2610.04776 (v1), https://arxiv.org/abs/2610.04776. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2610_04776.AsymptoticConcentration
public import Papers.arxiv_2610_04776.AsymptoticDE
public import Papers.arxiv_2610_04776.SystemModel
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Almost-Sure Convergence of MRC SIQNR and Achievable Rate to Deterministic Equivalents

This module proves the first half of the Section 3 asymptotic convergence results of Li, Adve,
Bahceci, and Ahmed (`arXiv:2610.04776v1`), passing from the single-snapshot concentration bounds
of `AsymptoticDE.lean` to almost-sure convergence under summable inverse-square dimension
schedules (`AsymptoticRateConvergence.lean` establishes `L¹`/expected-rate convergence and the
fronthaul-rate specialization):

* Simultaneous almost-sure convergence `tendsto_ae_mrc_components_sub_de` of all eight normalized
  MRC SIQNR terms (`sgnlStoch - sgnlDE` through `qn4Stoch - qn4DE`) to `0` under
  `Summable (fun n ↦ (((M n * (C n).card : ℕ) : ℝ) ^ 2)⁻¹)`.
* Almost-sure SIQNR convergence `γ_u - γ_u^o → 0` (`tendsto_ae_siqnr_sub_siqnrDE`, Eq. (454)) and
  almost-sure rate convergence `R_u - R_u^o → 0` (`tendsto_ae_achievableRate_sub_rateDE`, L507).

## Main declarations

* `Papers.arxiv_2610_04776.abs_achievableRate_sub_le`: global Lipschitz bound on
  `achievableRate` with constant `(Real.log 2)⁻¹`.
* `Papers.arxiv_2610_04776.tendsto_ae_mrc_components_sub_de`: a.s. convergence of all 8 terms.
* `Papers.arxiv_2610_04776.tendsto_ae_siqnr_sub_siqnrDE`: a.s. convergence `γ_u - γ_u^o → 0`.
* `Papers.arxiv_2610_04776.tendsto_ae_achievableRate_sub_rateDE`: a.s. rate convergence.

## Source correspondence

* `GC2026_FINAL_Oct2.tex`:
  - Section 3 (`\label{eqn:de_siqnr}`–`\label{eq:QN4u}`, L413–508): almost-sure convergence
    `γ_u ≍ γ_u^o` (Eq. (454)) and `R_u ≍ R_u^o` (L507).

## Formalization Notes

* Eq. (457) omits `p_u` in `sgnlDE`; Eq. (503) omits `∑_{r ∈ C_u}` in `qn4DE`; all convergence
  theorems use the repaired definitions in `SystemModel.lean`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix TauCeti TauCeti.Probability
open scoped ComplexConjugate ComplexOrder ENNReal Matrix.Norms.L2Operator MatrixOrder NNReal
open scoped Topology

namespace Papers.arxiv_2610_04776

section ConvergenceHelpers

private lemma eventually_lt_abs_of_summable_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {ε : ℝ}
    (hsum : Summable (fun n ↦ P.real {ω | ε ≤ |X n ω|})) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, |X n ω| < ε := by
  have hae : ∀ᵐ ω ∂P, ω ∉ limsup (fun n ↦ {ω | ε ≤ |X n ω|}) atTop := by
    rw [ae_iff]
    simpa [Set.compl_ofPred] using measure_limsup_eq_zero_of_summable_measureReal hsum
  filter_upwards [hae] with ω hω
  rw [limsup_eq_iInf_iSup_of_nat] at hω
  simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
    not_forall, not_exists, Set.mem_ofPred_eq, not_le] at hω
  exact eventually_atTop.mpr hω

private lemma integrable_pow_four_of_memLp_four_real {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 4 P) :
    Integrable (fun ω ↦ f ω ^ 4) P := by
  let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have h2 : MemLp (fun ω ↦ ‖f ω‖ ^ 2) 2 P := by simpa only [sq] using hf.norm.fun_mul hf.norm
  have hsq := (memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).1 h2
  refine hsq.congr (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, ← pow_mul, show 2 * 2 = 4 from rfl,
    show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]

private lemma tendsto_ae_zero_of_integral_pow_four_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {N : ℕ → ℝ} {C : ℝ}
    (hN : ∀ n, 0 < N n) (hsum : Summable (fun n ↦ (N n ^ 2)⁻¹))
    (hmem : ∀ n, MemLp (X n) 4 P) (hbd : ∀ n, ∫ ω, X n ω ^ 4 ∂P ≤ C / N n ^ 2) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 0) := by
  have hC_nn : 0 ≤ C := by
    have h0 : 0 ≤ C / N 0 ^ 2 :=
      (integral_nonneg fun ω ↦ by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; exact sq_nonneg _)
        |>.trans (hbd 0)
    exact (div_nonneg_iff.mp h0).elim (fun h ↦ h.1) fun h ↦
      False.elim ((sq_pos_of_pos (hN 0)).not_ge h.2)
  have hae_eps (m : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, |X n ω| < ((m + 1 : ℕ) : ℝ)⁻¹ := by
    set ε : ℝ := ((m + 1 : ℕ) : ℝ)⁻¹
    have hε : 0 < ε := by positivity
    refine eventually_lt_abs_of_summable_ae ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      (hsum.mul_left (C / ε ^ 4))
    have hint := integrable_pow_four_of_memLp_four_real (hmem n)
    have hmk := mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω ↦ by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; exact sq_nonneg _) hint (ε ^ 4)
    have hset : {ω | ε ^ 4 ≤ X n ω ^ 4} = {ω | ε ≤ |X n ω|} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      have hpow : X n ω ^ 4 = |X n ω| ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
      rw [hpow]
      exact pow_le_pow_iff_left₀ hε.le (abs_nonneg _) (by norm_num)
    rw [hset] at hmk
    have hdiv : P.real {ω | ε ≤ |X n ω|} ≤ (C / N n ^ 2) / ε ^ 4 :=
      (le_div_iff₀' (pow_pos hε 4)).mpr (hmk.trans (hbd n))
    exact hdiv.trans_eq (by ring)
  filter_upwards [ae_all_iff.mpr hae_eps] with ω hω
  rw [Metric.tendsto_atTop]
  intro r hr
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
  rcases eventually_atTop.mp (hω m) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact (hN₀ n hn).trans (by simpa [one_div] using hm)

private lemma tendsto_ae_zero_of_integral_norm_pow_four_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℂ} {N : ℕ → ℝ} {C : ℝ}
    (hN : ∀ n, 0 < N n) (hsum : Summable (fun n ↦ (N n ^ 2)⁻¹))
    (hmem : ∀ n, MemLp (f n) 4 P) (hbd : ∀ n, ∫ ω, ‖f n ω‖ ^ 4 ∂P ≤ C / N n ^ 2) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ‖f n ω‖) atTop (𝓝 0) := by
  have hmem_norm : ∀ n, MemLp (fun ω ↦ ‖f n ω‖) 4 P := fun n ↦ (hmem n).norm
  exact tendsto_ae_zero_of_integral_pow_four_le hN hsum hmem_norm hbd

private lemma tendsto_ae_zero_of_integral_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {N : ℕ → ℝ} {C : ℝ}
    (hN : ∀ n, 0 < N n) (hsum : Summable (fun n ↦ (N n ^ 2)⁻¹))
    (hmem : ∀ n, MemLp (X n) 2 P) (hbd : ∀ n, ∫ ω, X n ω ^ 2 ∂P ≤ C / N n ^ 2) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 0) := by
  have hC_nn : 0 ≤ C := by
    have h0 : 0 ≤ C / N 0 ^ 2 := (integral_nonneg fun _ ↦ sq_nonneg _).trans (hbd 0)
    exact (div_nonneg_iff.mp h0).elim (fun h ↦ h.1) fun h ↦
      False.elim ((sq_pos_of_pos (hN 0)).not_ge h.2)
  have hae_eps (m : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, |X n ω| < ((m + 1 : ℕ) : ℝ)⁻¹ := by
    set ε : ℝ := ((m + 1 : ℕ) : ℝ)⁻¹
    have hε : 0 < ε := by positivity
    refine eventually_lt_abs_of_summable_ae ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      (hsum.mul_left (C / ε ^ 2))
    have hint : Integrable (fun ω ↦ X n ω ^ 2) P :=
      ((memLp_two_iff_integrable_sq_norm (hmem n).aestronglyMeasurable).1 (hmem n)).congr
        (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])
    have hmk := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) hint (ε ^ 2)
    have hset : {ω | ε ^ 2 ≤ X n ω ^ 2} = {ω | ε ≤ |X n ω|} := by
      ext ω; simp only [Set.mem_ofPred_eq, sq_le_sq, abs_of_pos hε]
    rw [hset] at hmk
    have hdiv : P.real {ω | ε ≤ |X n ω|} ≤ (C / N n ^ 2) / ε ^ 2 :=
      (le_div_iff₀' (pow_pos hε 2)).mpr (hmk.trans (hbd n))
    exact hdiv.trans_eq (by ring)
  filter_upwards [ae_all_iff.mpr hae_eps] with ω hω
  rw [Metric.tendsto_atTop]
  intro r hr
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
  rcases eventually_atTop.mp (hω m) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact (hN₀ n hn).trans (by simpa [one_div] using hm)

/-- Global `(Real.log 2)⁻¹`-Lipschitz bound for `achievableRate` on `[0, ∞)`. -/
lemma abs_achievableRate_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |achievableRate x - achievableRate y| ≤ (Real.log 2)⁻¹ * |x - y| := by
  wlog hxy : x ≤ y
  · simpa only [abs_sub_comm] using this hy hx (le_of_not_ge hxy)
  have hx1 : 0 < 1 + x := by linarith
  have hy1 : 0 < 1 + y := by linarith
  have hlog_sub : Real.log (1 + y) - Real.log (1 + x) = Real.log ((1 + y) / (1 + x)) :=
    (Real.log_div hy1.ne' hx1.ne').symm
  have hlog_nn : 0 ≤ Real.log (1 + y) - Real.log (1 + x) :=
    sub_nonneg.mpr (Real.log_le_log hx1 (by linarith))
  have hlog_le : Real.log ((1 + y) / (1 + x)) ≤ y - x := by
    refine (Real.log_le_sub_one_of_pos (div_pos hy1 hx1)).trans ?_
    have heq : (1 + y) / (1 + x) - 1 = (y - x) / (1 + x) := by field_simp [hx1.ne']; ring
    rw [heq]
    exact div_le_self (sub_nonneg.mpr hxy) (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [achievableRate_def, achievableRate_def, Real.logb, Real.logb,
    abs_sub_comm (Real.log (1 + x) / Real.log 2) (Real.log (1 + y) / Real.log 2),
    ← sub_div, abs_sub_comm x y, abs_of_nonneg (div_nonneg hlog_nn hlog2.le),
    abs_of_nonneg (sub_nonneg.mpr hxy), div_eq_mul_inv, mul_comm _ (Real.log 2)⁻¹]
  exact mul_le_mul_of_nonneg_left (hlog_sub ▸ hlog_le) (inv_nonneg.mpr hlog2.le)

end ConvergenceHelpers

section AlmostSureAsymptotics

/-- Simultaneous almost-sure convergence of all eight normalized MRC SIQNR components
(`Sgnl_u`, `Ns_u`, `Impf_u`, `Intf_u`, `QN_{1,u}`–`QN_{4,u}`) to their deterministic equivalents
under a summable inverse-square dimension schedule `Summable (fun n ↦ (N_n ^ 2)⁻¹)`. -/
theorem tendsto_ae_mrc_components_sub_de {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R U : ℕ → Type*} [∀ n, DecidableEq (R n)]
    [∀ n, Fintype (U n)] [∀ n, DecidableEq (U n)] (M : ℕ → ℕ) (C : ∀ n, Finset (R n))
    (Ψ Ψtilde : ∀ n, R n → U n → Matrix (Fin (M n)) (Fin (M n)) ℂ)
    (noiseCov : ∀ n, R n → Matrix (Fin (M n)) (Fin (M n)) ℂ)
    (κ : ∀ n, R n → ℝ) (p : ∀ n, U n → ℝ) (u : ∀ n, U n)
    (z : ∀ n, U n → Ω → Fin (M n) × ↥(C n) → ℂ)
    {KΨ KΨt Kn Kκ Kp ρ : ℝ} (hM : ∀ n, 0 < M n) (hC : ∀ n, (C n).Nonempty)
    (hKΨ : 0 ≤ KΨ) (hKΨt : 0 ≤ KΨt) (hKn : 0 ≤ Kn) (hKκ : 0 ≤ Kκ) (hKp : 0 ≤ Kp)
    (hΨ_psd : ∀ n, ∀ r ∈ C n, ∀ u', (Ψ n r u').PosSemidef)
    (hΨ_op : ∀ n, ∀ r ∈ C n, ∀ u', ‖Ψ n r u'‖ ≤ KΨ)
    (hΨt_op : ∀ n, ∀ r ∈ C n, ∀ u', ‖Ψtilde n r u'‖ ≤ KΨt)
    (hN_op : ∀ n, ∀ r ∈ C n, ‖noiseCov n r‖ ≤ Kn)
    (hκ_abs : ∀ n, ∀ r ∈ C n, |κ n r| ≤ Kκ)
    (hp_nn : ∀ n u', 0 ≤ p n u') (hp_le : ∀ n u', p n u' ≤ Kp)
    (hcard : ∀ n, (Fintype.card (U n) : ℝ) ≤ ρ * ((M n * (C n).card : ℕ) : ℝ))
    (hindep : ∀ n, iIndepFun (z n) P)
    (hz : ∀ n u', HasLaw (z n u') (properComplexGaussianMeasure (0 : Fin (M n) × ↥(C n) → ℂ)
      ((Complex.ofReal ((M n * (C n).card : ℕ) : ℝ)⁻¹) • 1)) P)
    (hsum : Summable (fun n ↦ (((M n * (C n).card : ℕ) : ℝ) ^ 2)⁻¹)) :
    let b := fun n ω u' ↦ mrcNormalizedChannel (C n) (fun r ↦ Ψ n r u') (z n u' ω)
    (∀ᵐ ω ∂P, Tendsto (fun n ↦
        sgnlStoch (C n) (b n ω) (p n) (u n) - sgnlDE (M n) (C n) (Ψ n) (p n) (u n))
      atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n ↦
        nsStoch (M n) (C n) (b n ω) (noiseCov n) (u n) -
          nsDE (M n) (C n) (Ψ n) (noiseCov n) (u n))
      atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n ↦
        impfStoch (M n) (C n) (b n ω) (Ψtilde n) (p n) (u n) -
          impfDE (M n) (C n) (Ψ n) (Ψtilde n) (p n) (u n))
      atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n ↦
        intfStoch (C n) (b n ω) (p n) (u n) - intfDE (M n) (C n) (Ψ n) (p n) (u n))
      atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n ↦
        qn1Stoch (M n) (C n) (b n ω) (κ n) (noiseCov n) (u n) -
          qn1DE (M n) (C n) (Ψ n) (κ n) (noiseCov n) (u n))
      atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n ↦
        qn2Stoch (M n) (C n) (b n ω) (Ψtilde n) (κ n) (p n) (u n) -
          qn2DE (M n) (C n) (Ψ n) (Ψtilde n) (κ n) (p n) (u n))
      atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n ↦
        qn3Stoch (C n) (b n ω) (κ n) (p n) (u n) -
          qn3DE (M n) (C n) (Ψ n) (κ n) (p n) (u n))
      atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n ↦
        qn4Stoch (C n) (b n ω) (κ n) (p n) (u n) -
          qn4DE (M n) (C n) (Ψ n) (κ n) (p n) (u n))
      atTop (𝓝 0)) := by
  dsimp only
  let N : ℕ → ℝ := fun n ↦ ((M n * (C n).card : ℕ) : ℝ)
  have hN_pos : ∀ n, 0 < N n := fun n ↦ Nat.cast_pos.mpr (mul_pos (hM n) (hC n).card_pos)
  have hsgnl : ∀ᵐ ω ∂P, Tendsto (fun n ↦
      sgnlStoch (C n) (fun u' ↦ mrcNormalizedChannel (C n) (fun r ↦ Ψ n r u') (z n u' ω))
        (p n) (u n) - sgnlDE (M n) (C n) (Ψ n) (p n) (u n)) atTop (𝓝 0) := by
    let f : ∀ n, Ω → ℂ := fun n ω ↦
      star (mrcNormalizedChannel (C n) (fun r ↦ Ψ n r (u n)) (z n (u n) ω)) ⬝ᵥ
          mrcNormalizedChannel (C n) (fun r ↦ Ψ n r (u n)) (z n (u n) ω) -
        (Complex.ofReal (N n)⁻¹) * (clusterBlockDiag (C n) (fun r ↦ Ψ n r (u n))).trace
    have hm : ∀ n, MemLp (f n) 4 P := fun n ↦
      (sgnl_linear_fluctuation_moments (M n) (C n) (Ψ n) (p n) (u n) (z n) hKΨ
        (fun r hr ↦ hΨ_psd n r hr (u n)) (fun r hr ↦ hΨ_op n r hr (u n))
        (hp_nn n (u n)) (hp_le n (u n)) (hz n (u n))).1
    have h4 : ∀ n, ∫ ω, ‖f n ω‖ ^ 4 ∂P ≤ 131392 * KΨ ^ 4 / N n ^ 2 := fun n ↦
      (sgnl_linear_fluctuation_moments (M n) (C n) (Ψ n) (p n) (u n) (z n) hKΨ
        (fun r hr ↦ hΨ_psd n r hr (u n)) (fun r hr ↦ hΨ_op n r hr (u n))
        (hp_nn n (u n)) (hp_le n (u n)) (hz n (u n))).2.1
    have hpt : ∀ n ω,
        |sgnlStoch (C n) (fun u' ↦ mrcNormalizedChannel (C n) (fun r ↦ Ψ n r u') (z n u' ω))
          (p n) (u n) - sgnlDE (M n) (C n) (Ψ n) (p n) (u n)| ≤
          Kp * (‖f n ω‖ ^ 2 + 2 * KΨ * ‖f n ω‖) := fun n ω ↦ by
      have h0 := (sgnl_linear_fluctuation_moments (M n) (C n) (Ψ n) (p n) (u n) (z n) hKΨ
        (fun r hr ↦ hΨ_psd n r hr (u n)) (fun r hr ↦ hΨ_op n r hr (u n))
        (hp_nn n (u n)) (hp_le n (u n)) (hz n (u n))).2.2.2 ω
      dsimp only at h0
      rw [sgnlStoch_def] at h0 ⊢
      exact h0
    filter_upwards [tendsto_ae_zero_of_integral_norm_pow_four_le hN_pos hsum hm h4] with ω hω
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hlim_rhs : Tendsto (fun n ↦ Kp * (‖f n ω‖ ^ 2 + 2 * KΨ * ‖f n ω‖)) atTop (𝓝 0) := by
      have h2 := hω.pow 2
      have h1 := tendsto_const_nhds.mul hω (a := 2 * KΨ)
      have hadd := tendsto_const_nhds.mul (h2.add h1) (a := Kp)
      simpa using hadd
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
      (.of_forall fun _ ↦ abs_nonneg _) (.of_forall fun n ↦ hpt n ω)
  have hns : ∀ᵐ ω ∂P, Tendsto (fun n ↦
      nsStoch (M n) (C n) (fun u' ↦ mrcNormalizedChannel (C n) (fun r ↦ Ψ n r u') (z n u' ω))
        (noiseCov n) (u n) - nsDE (M n) (C n) (Ψ n) (noiseCov n) (u n)) atTop (𝓝 0) :=
    tendsto_ae_zero_of_integral_pow_four_le hN_pos hsum
      (fun n ↦ (ns_fluctuation_bounds (M n) (C n) (Ψ n) (noiseCov n) (u n) (z n) (hM n) (hC n)
        hKΨ hKn (fun r hr ↦ hΨ_psd n r hr (u n)) (fun r hr ↦ hΨ_op n r hr (u n)) (hN_op n)
        (hz n (u n))).1)
      (fun n ↦ (ns_fluctuation_bounds (M n) (C n) (Ψ n) (noiseCov n) (u n) (z n) (hM n) (hC n)
        hKΨ hKn (fun r hr ↦ hΨ_psd n r hr (u n)) (fun r hr ↦ hΨ_op n r hr (u n)) (hN_op n)
        (hz n (u n))).2.1)
  have himpf : ∀ᵐ ω ∂P, Tendsto (fun n ↦
      impfStoch (M n) (C n) (fun u' ↦ mrcNormalizedChannel (C n) (fun r ↦ Ψ n r u') (z n u' ω))
        (Ψtilde n) (p n) (u n) -
        impfDE (M n) (C n) (Ψ n) (Ψtilde n) (p n) (u n)) atTop (𝓝 0) :=
    tendsto_ae_zero_of_integral_pow_four_le hN_pos hsum
      (fun n ↦ (impf_fluctuation_bounds (M n) (C n) (Ψ n) (Ψtilde n) (p n) (u n) (z n)
        (hM n) (hC n) hKΨ hKΨt hKp (fun r hr ↦ hΨ_psd n r hr (u n))
        (fun r hr ↦ hΨ_op n r hr (u n)) (hΨt_op n) (hp_nn n) (hp_le n) (hcard n)
        (hz n (u n))).1)
      (fun n ↦ (impf_fluctuation_bounds (M n) (C n) (Ψ n) (Ψtilde n) (p n) (u n) (z n)
        (hM n) (hC n) hKΨ hKΨt hKp (fun r hr ↦ hΨ_psd n r hr (u n))
        (fun r hr ↦ hΨ_op n r hr (u n)) (hΨt_op n) (hp_nn n) (hp_le n) (hcard n)
        (hz n (u n))).2.1)
  have hintf : ∀ᵐ ω ∂P, Tendsto (fun n ↦
      intfStoch (C n) (fun u' ↦ mrcNormalizedChannel (C n) (fun r ↦ Ψ n r u') (z n u' ω))
        (p n) (u n) - intfDE (M n) (C n) (Ψ n) (p n) (u n)) atTop (𝓝 0) :=
    tendsto_ae_zero_of_integral_pow_four_le hN_pos hsum
      (fun n ↦ (intf_fluctuation_bounds (M n) (C n) (Ψ n) (p n) (u n) (z n) (hM n) (hC n)
        hKΨ hKp (hΨ_psd n) (hΨ_op n) (hp_nn n) (hp_le n) (hcard n) (hindep n) (hz n)).1)
      (fun n ↦ (intf_fluctuation_bounds (M n) (C n) (Ψ n) (p n) (u n) (z n) (hM n) (hC n)
        hKΨ hKp (hΨ_psd n) (hΨ_op n) (hp_nn n) (hp_le n) (hcard n) (hindep n) (hz n)).2.1)
  have hqn1 : ∀ᵐ ω ∂P, Tendsto (fun n ↦
      qn1Stoch (M n) (C n) (fun u' ↦ mrcNormalizedChannel (C n) (fun r ↦ Ψ n r u') (z n u' ω))
        (κ n) (noiseCov n) (u n) -
        qn1DE (M n) (C n) (Ψ n) (κ n) (noiseCov n) (u n)) atTop (𝓝 0) :=
    tendsto_ae_zero_of_integral_pow_four_le hN_pos hsum
      (fun n ↦ (qn1_fluctuation_bounds (M n) (C n) (Ψ n) (κ n) (noiseCov n) (u n) (z n)
        (hM n) (hC n) hKΨ hKκ hKn (fun r hr ↦ hΨ_psd n r hr (u n))
        (fun r hr ↦ hΨ_op n r hr (u n)) (hκ_abs n) (hN_op n) (hz n (u n))).1)
      (fun n ↦ (qn1_fluctuation_bounds (M n) (C n) (Ψ n) (κ n) (noiseCov n) (u n) (z n)
        (hM n) (hC n) hKΨ hKκ hKn (fun r hr ↦ hΨ_psd n r hr (u n))
        (fun r hr ↦ hΨ_op n r hr (u n)) (hκ_abs n) (hN_op n) (hz n (u n))).2.1)
  have hqn2 : ∀ᵐ ω ∂P, Tendsto (fun n ↦
      qn2Stoch (M n) (C n) (fun u' ↦ mrcNormalizedChannel (C n) (fun r ↦ Ψ n r u') (z n u' ω))
        (Ψtilde n) (κ n) (p n) (u n) -
        qn2DE (M n) (C n) (Ψ n) (Ψtilde n) (κ n) (p n) (u n)) atTop (𝓝 0) :=
    tendsto_ae_zero_of_integral_pow_four_le hN_pos hsum
      (fun n ↦ (qn2_fluctuation_bounds (M n) (C n) (Ψ n) (Ψtilde n) (κ n) (p n) (u n) (z n)
        (hM n) (hC n) hKΨ hKΨt hKκ hKp (fun r hr ↦ hΨ_psd n r hr (u n))
        (fun r hr ↦ hΨ_op n r hr (u n)) (hΨt_op n) (hκ_abs n) (hp_nn n) (hp_le n) (hcard n)
        (hz n (u n))).1)
      (fun n ↦ (qn2_fluctuation_bounds (M n) (C n) (Ψ n) (Ψtilde n) (κ n) (p n) (u n) (z n)
        (hM n) (hC n) hKΨ hKΨt hKκ hKp (fun r hr ↦ hΨ_psd n r hr (u n))
        (fun r hr ↦ hΨ_op n r hr (u n)) (hΨt_op n) (hκ_abs n) (hp_nn n) (hp_le n) (hcard n)
        (hz n (u n))).2.1)
  have hqn3 : ∀ᵐ ω ∂P, Tendsto (fun n ↦
      qn3Stoch (C n) (fun u' ↦ mrcNormalizedChannel (C n) (fun r ↦ Ψ n r u') (z n u' ω))
        (κ n) (p n) (u n) - qn3DE (M n) (C n) (Ψ n) (κ n) (p n) (u n)) atTop (𝓝 0) :=
    tendsto_ae_zero_of_integral_pow_four_le hN_pos hsum
      (fun n ↦ (qn3_fluctuation_bounds (M n) (C n) (Ψ n) (κ n) (p n) (u n) (z n) (hM n) (hC n)
        hKΨ hKκ hKp (hΨ_psd n) (hΨ_op n) (hκ_abs n) (hp_nn n) (hp_le n) (hcard n) (hindep n)
        (hz n)).1)
      (fun n ↦ (qn3_fluctuation_bounds (M n) (C n) (Ψ n) (κ n) (p n) (u n) (z n) (hM n) (hC n)
        hKΨ hKκ hKp (hΨ_psd n) (hΨ_op n) (hκ_abs n) (hp_nn n) (hp_le n) (hcard n) (hindep n)
        (hz n)).2.1)
  have hqn4 : ∀ᵐ ω ∂P, Tendsto (fun n ↦
      qn4Stoch (C n) (fun u' ↦ mrcNormalizedChannel (C n) (fun r ↦ Ψ n r u') (z n u' ω))
        (κ n) (p n) (u n) - qn4DE (M n) (C n) (Ψ n) (κ n) (p n) (u n)) atTop (𝓝 0) :=
    tendsto_ae_zero_of_integral_sq_le hN_pos hsum
      (fun n ↦ (qn4_fluctuation_bounds (M n) (C n) (Ψ n) (κ n) (p n) (u n) (z n) (hM n) (hC n)
        hKΨ hKκ (fun r hr ↦ hΨ_psd n r hr (u n)) (fun r hr ↦ hΨ_op n r hr (u n)) (hκ_abs n)
        (hp_nn n (u n)) (hp_le n (u n)) (hz n (u n))).1)
      (fun n ↦ (qn4_fluctuation_bounds (M n) (C n) (Ψ n) (κ n) (p n) (u n) (z n) (hM n) (hC n)
        hKΨ hKκ (fun r hr ↦ hΨ_psd n r hr (u n)) (fun r hr ↦ hΨ_op n r hr (u n)) (hκ_abs n)
        (hp_nn n (u n)) (hp_le n (u n)) (hz n (u n))).2.1)
  exact ⟨hsgnl, hns, himpf, hintf, hqn1, hqn2, hqn3, hqn4⟩

/-- Almost-sure convergence of instantaneous MRC SIQNR to its deterministic equivalent:
`γ_u - γ_u^o → 0` a.s. (Section 3, Eq. (454)). -/
theorem tendsto_ae_siqnr_sub_siqnrDE {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R U : ℕ → Type*} [∀ n, DecidableEq (R n)]
    [∀ n, Fintype (U n)] [∀ n, DecidableEq (U n)] (M : ℕ → ℕ) (C : ∀ n, Finset (R n))
    (Ψ Ψtilde : ∀ n, R n → U n → Matrix (Fin (M n)) (Fin (M n)) ℂ)
    (noiseCov : ∀ n, R n → Matrix (Fin (M n)) (Fin (M n)) ℂ)
    (κ : ∀ n, R n → ℝ) (p : ∀ n, U n → ℝ) (u : ∀ n, U n)
    (z : ∀ n, U n → Ω → Fin (M n) × ↥(C n) → ℂ)
    {KΨ KΨt Kn Kκ Kp ρ c_den : ℝ} (hM : ∀ n, 0 < M n) (hC : ∀ n, (C n).Nonempty)
    (hKΨ : 0 ≤ KΨ) (hKΨt : 0 ≤ KΨt) (hKn : 0 ≤ Kn) (hKκ : 0 ≤ Kκ) (hKp : 0 ≤ Kp)
    (hΨ_psd : ∀ n, ∀ r ∈ C n, ∀ u', (Ψ n r u').PosSemidef)
    (hΨ_op : ∀ n, ∀ r ∈ C n, ∀ u', ‖Ψ n r u'‖ ≤ KΨ)
    (hΨt_op : ∀ n, ∀ r ∈ C n, ∀ u', ‖Ψtilde n r u'‖ ≤ KΨt)
    (hN_op : ∀ n, ∀ r ∈ C n, ‖noiseCov n r‖ ≤ Kn)
    (hκ_abs : ∀ n, ∀ r ∈ C n, |κ n r| ≤ Kκ)
    (hp_nn : ∀ n u', 0 ≤ p n u') (hp_le : ∀ n u', p n u' ≤ Kp)
    (hcard : ∀ n, (Fintype.card (U n) : ℝ) ≤ ρ * ((M n * (C n).card : ℕ) : ℝ))
    (hindep : ∀ n, iIndepFun (z n) P)
    (hz : ∀ n u', HasLaw (z n u') (properComplexGaussianMeasure (0 : Fin (M n) × ↥(C n) → ℂ)
      ((Complex.ofReal ((M n * (C n).card : ℕ) : ℝ)⁻¹) • 1)) P)
    (hsum : Summable (fun n ↦ (((M n * (C n).card : ℕ) : ℝ) ^ 2)⁻¹))
    (hc_den : 0 < c_den)
    (hden_lb : ∀ n, c_den ≤ nsDE (M n) (C n) (Ψ n) (noiseCov n) (u n) +
      impfDE (M n) (C n) (Ψ n) (Ψtilde n) (p n) (u n) +
      intfDE (M n) (C n) (Ψ n) (p n) (u n) +
      qn1DE (M n) (C n) (Ψ n) (κ n) (noiseCov n) (u n) +
      qn2DE (M n) (C n) (Ψ n) (Ψtilde n) (κ n) (p n) (u n) +
      qn3DE (M n) (C n) (Ψ n) (κ n) (p n) (u n) +
      qn4DE (M n) (C n) (Ψ n) (κ n) (p n) (u n)) :
    let hHat := fun n ω r u' ↦
      mrcEstimatedChannel (M n) (C n) (fun r' ↦ Ψ n r' u') (z n u' ω) r
    let w := fun n ω r ↦ hHat n ω r (u n)
    let quantCov := fun n ω r ↦ distortionCov (κ n r) (fun u' ↦ hHat n ω r u')
      (fun u' ↦ Ψtilde n r u') (noiseCov n r) (p n)
    ∀ᵐ ω ∂P, Tendsto (fun n ↦
      siqnr (C n) (w n ω) (hHat n ω) (noiseCov n) (quantCov n ω) (Ψtilde n) (p n) (u n) -
        siqnrDE (M n) (C n) (Ψ n) (Ψtilde n) (κ n) (noiseCov n) (p n) (u n))
      atTop (𝓝 0) := by
  dsimp only
  obtain ⟨hs, hns, himpf, hintf, hqn1, hqn2, hqn3, hqn4⟩ :=
    tendsto_ae_mrc_components_sub_de M C Ψ Ψtilde noiseCov κ p u z hM hC hKΨ hKΨt hKn hKκ hKp
      hΨ_psd hΨ_op hΨt_op hN_op hκ_abs hp_nn hp_le hcard hindep hz hsum
  filter_upwards [hs, hns, himpf, hintf, hqn1, hqn2, hqn3, hqn4]
    with ω hω_s hω_ns hω_impf hω_intf hω_qn1 hω_qn2 hω_qn3 hω_qn4
  let b := fun n u' ↦ mrcNormalizedChannel (C n) (fun r ↦ Ψ n r u') (z n u' ω)
  let num := fun n ↦ sgnlStoch (C n) (b n) (p n) (u n)
  let numDE := fun n ↦ sgnlDE (M n) (C n) (Ψ n) (p n) (u n)
  let den := fun n ↦ nsStoch (M n) (C n) (b n) (noiseCov n) (u n) +
    impfStoch (M n) (C n) (b n) (Ψtilde n) (p n) (u n) +
    intfStoch (C n) (b n) (p n) (u n) +
    qn1Stoch (M n) (C n) (b n) (κ n) (noiseCov n) (u n) +
    qn2Stoch (M n) (C n) (b n) (Ψtilde n) (κ n) (p n) (u n) +
    qn3Stoch (C n) (b n) (κ n) (p n) (u n) +
    qn4Stoch (C n) (b n) (κ n) (p n) (u n)
  let denDE := fun n ↦ nsDE (M n) (C n) (Ψ n) (noiseCov n) (u n) +
    impfDE (M n) (C n) (Ψ n) (Ψtilde n) (p n) (u n) +
    intfDE (M n) (C n) (Ψ n) (p n) (u n) +
    qn1DE (M n) (C n) (Ψ n) (κ n) (noiseCov n) (u n) +
    qn2DE (M n) (C n) (Ψ n) (Ψtilde n) (κ n) (p n) (u n) +
    qn3DE (M n) (C n) (Ψ n) (κ n) (p n) (u n) +
    qn4DE (M n) (C n) (Ψ n) (κ n) (p n) (u n)
  have hden_lim : Tendsto (fun n ↦ den n - denDE n) atTop (𝓝 0) := by
    have hsum7 : (fun n ↦ den n - denDE n) = fun n ↦
        (nsStoch (M n) (C n) (b n) (noiseCov n) (u n) -
          nsDE (M n) (C n) (Ψ n) (noiseCov n) (u n)) +
        (impfStoch (M n) (C n) (b n) (Ψtilde n) (p n) (u n) -
          impfDE (M n) (C n) (Ψ n) (Ψtilde n) (p n) (u n)) +
        (intfStoch (C n) (b n) (p n) (u n) - intfDE (M n) (C n) (Ψ n) (p n) (u n)) +
        (qn1Stoch (M n) (C n) (b n) (κ n) (noiseCov n) (u n) -
          qn1DE (M n) (C n) (Ψ n) (κ n) (noiseCov n) (u n)) +
        (qn2Stoch (M n) (C n) (b n) (Ψtilde n) (κ n) (p n) (u n) -
          qn2DE (M n) (C n) (Ψ n) (Ψtilde n) (κ n) (p n) (u n)) +
        (qn3Stoch (C n) (b n) (κ n) (p n) (u n) -
          qn3DE (M n) (C n) (Ψ n) (κ n) (p n) (u n)) +
        (qn4Stoch (C n) (b n) (κ n) (p n) (u n) -
          qn4DE (M n) (C n) (Ψ n) (κ n) (p n) (u n)) := by
      ext n; dsimp only [den, denDE]; ring
    rw [hsum7]
    simpa using ((((((hω_ns.add hω_impf).add hω_intf).add hω_qn1).add hω_qn2).add
      hω_qn3).add hω_qn4)
  have hnum_ub : ∀ n, |numDE n| ≤ Kp * KΨ ^ 2 := fun n ↦ by
    have hnn := sgnlDE_nonneg (M n) (C n) (Ψ n) (u n) (hp_nn n (u n))
    have hub := (mrc_num_den_l2_bounds (M n) (C n) (Ψ n) (Ψtilde n) (noiseCov n) (κ n) (p n)
      (u n) (z n) (hM n) (hC n) hKΨ hKΨt hKn hKκ hKp (hΨ_psd n) (hΨ_op n) (hΨt_op n) (hN_op n)
      (hκ_abs n) (hp_nn n) (hp_le n) (hcard n) (hindep n) (hz n)).2.2.2.2
    rw [abs_of_nonneg hnn]
    exact hub
  have hden_ev : ∀ᶠ n in atTop, c_den / 2 ≤ den n := by
    have hden_abs : Tendsto (fun n ↦ |den n - denDE n|) atTop (𝓝 0) := by
      simpa using hden_lim.abs
    have hlt := hden_abs.eventually (gt_mem_nhds (half_pos hc_den))
    refine hlt.mono fun n hn ↦ ?_
    have h1 := (abs_lt.mp hn).1
    linarith [hden_lb n]
  have hbound : ∀ᶠ n in atTop,
      |num n / den n - numDE n / denDE n| ≤
        (2 / c_den) * |num n - numDE n| + (2 * (Kp * KΨ ^ 2) / c_den ^ 2) * |den n - denDE n| :=
    hden_ev.mono fun n hn ↦ by
      have hdn : 0 < den n := lt_of_lt_of_le (half_pos hc_den) hn
      have hdd : 0 < denDE n := lt_of_lt_of_le hc_den (hden_lb n)
      have heq : num n / den n - numDE n / denDE n =
          (num n - numDE n) / den n - (numDE n / denDE n) * (den n - denDE n) / den n := by
        field_simp [hdn.ne', hdd.ne']
        ring
      rw [heq]
      have h1 : |(num n - numDE n) / den n| ≤ (2 / c_den) * |num n - numDE n| := by
        rw [abs_div, abs_of_pos hdn, div_eq_mul_inv, mul_comm]
        exact mul_le_mul_of_nonneg_right
          ((inv_anti₀ (half_pos hc_den) hn).trans_eq (by ring)) (abs_nonneg _)
      have h2 : |(numDE n / denDE n) * (den n - denDE n) / den n| ≤
          (2 * (Kp * KΨ ^ 2) / c_den ^ 2) * |den n - denDE n| := by
        rw [abs_div, abs_mul, abs_div, abs_of_pos hdn, abs_of_pos hdd]
        have hq : |numDE n| / denDE n ≤ Kp * KΨ ^ 2 / c_den :=
          div_le_div₀ (by positivity) (hnum_ub n) hc_den (hden_lb n)
        have hi : (den n)⁻¹ ≤ 2 / c_den := (inv_anti₀ (half_pos hc_den) hn).trans_eq (by ring)
        rw [div_eq_mul_inv]
        calc (|numDE n| / denDE n * |den n - denDE n|) * (den n)⁻¹
            ≤ ((Kp * KΨ ^ 2 / c_den) * |den n - denDE n|) * (2 / c_den) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hq (abs_nonneg _)) hi (inv_nonneg.mpr hdn.le)
                (mul_nonneg (by positivity) (abs_nonneg _))
          _ = (2 * (Kp * KΨ ^ 2) / c_den ^ 2) * |den n - denDE n| := by ring
      exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hsiq_eq : ∀ n, siqnr (C n) (fun r ↦ mrcEstimatedChannel (M n) (C n)
      (fun r' ↦ Ψ n r' (u n)) (z n (u n) ω) r)
      (fun r u' ↦ mrcEstimatedChannel (M n) (C n) (fun r' ↦ Ψ n r' u') (z n u' ω) r)
      (noiseCov n) (fun r ↦ distortionCov (κ n r)
        (fun u' ↦ mrcEstimatedChannel (M n) (C n) (fun r' ↦ Ψ n r' u') (z n u' ω) r)
        (fun u' ↦ Ψtilde n r u') (noiseCov n r) (p n))
      (Ψtilde n) (p n) (u n) -
      siqnrDE (M n) (C n) (Ψ n) (Ψtilde n) (κ n) (noiseCov n) (p n) (u n) =
      num n / den n - numDE n / denDE n := fun n ↦ by
    rw [siqnr_mrc_eq_stochasticRatio (M n) (C n) (Ψ n) (Ψtilde n) (noiseCov n) (κ n) (p n)
      (u n) (fun u' ↦ z n u' ω) (hM n) (hC n) (hΨ_psd n), siqnrDE_def]
  simp_rw [hsiq_eq]
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hrhs_lim : Tendsto (fun n ↦
      (2 / c_den) * |num n - numDE n| + (2 * (Kp * KΨ ^ 2) / c_den ^ 2) * |den n - denDE n|)
      atTop (𝓝 0) := by
    have ha := tendsto_const_nhds.mul (by simpa using hω_s.abs :
      Tendsto (fun n ↦ |num n - numDE n|) atTop (𝓝 0)) (a := 2 / c_den)
    have hb := tendsto_const_nhds.mul (by simpa using hden_lim.abs :
      Tendsto (fun n ↦ |den n - denDE n|) atTop (𝓝 0)) (a := 2 * (Kp * KΨ ^ 2) / c_den ^ 2)
    simpa using ha.add hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_lim
    (.of_forall fun _ ↦ abs_nonneg _) hbound

/-- Almost-sure convergence of instantaneous achievable rate to its deterministic equivalent:
`R_u - R_u^o → 0` a.s. (Section 3, L507). -/
theorem tendsto_ae_achievableRate_sub_rateDE {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R U : ℕ → Type*} [∀ n, DecidableEq (R n)]
    [∀ n, Fintype (U n)] [∀ n, DecidableEq (U n)] (M : ℕ → ℕ) (C : ∀ n, Finset (R n))
    (Ψ Ψtilde : ∀ n, R n → U n → Matrix (Fin (M n)) (Fin (M n)) ℂ)
    (noiseCov : ∀ n, R n → Matrix (Fin (M n)) (Fin (M n)) ℂ)
    (κ : ∀ n, R n → ℝ) (p : ∀ n, U n → ℝ) (u : ∀ n, U n)
    (z : ∀ n, U n → Ω → Fin (M n) × ↥(C n) → ℂ)
    {KΨ KΨt Kn Kκ Kp ρ c_den : ℝ} (hM : ∀ n, 0 < M n) (hC : ∀ n, (C n).Nonempty)
    (hKΨ : 0 ≤ KΨ) (hKΨt : 0 ≤ KΨt) (hKn : 0 ≤ Kn) (hKκ : 0 ≤ Kκ) (hKp : 0 ≤ Kp)
    (hΨ_psd : ∀ n, ∀ r ∈ C n, ∀ u', (Ψ n r u').PosSemidef)
    (hΨt_psd : ∀ n, ∀ r ∈ C n, ∀ u', (Ψtilde n r u').PosSemidef)
    (hN_psd : ∀ n, ∀ r ∈ C n, (noiseCov n r).PosSemidef)
    (hΨ_op : ∀ n, ∀ r ∈ C n, ∀ u', ‖Ψ n r u'‖ ≤ KΨ)
    (hΨt_op : ∀ n, ∀ r ∈ C n, ∀ u', ‖Ψtilde n r u'‖ ≤ KΨt)
    (hN_op : ∀ n, ∀ r ∈ C n, ‖noiseCov n r‖ ≤ Kn)
    (hκ_nn : ∀ n, ∀ r ∈ C n, 0 ≤ κ n r)
    (hκ_abs : ∀ n, ∀ r ∈ C n, |κ n r| ≤ Kκ)
    (hp_nn : ∀ n u', 0 ≤ p n u') (hp_le : ∀ n u', p n u' ≤ Kp)
    (hcard : ∀ n, (Fintype.card (U n) : ℝ) ≤ ρ * ((M n * (C n).card : ℕ) : ℝ))
    (hindep : ∀ n, iIndepFun (z n) P)
    (hz : ∀ n u', HasLaw (z n u') (properComplexGaussianMeasure (0 : Fin (M n) × ↥(C n) → ℂ)
      ((Complex.ofReal ((M n * (C n).card : ℕ) : ℝ)⁻¹) • 1)) P)
    (hsum : Summable (fun n ↦ (((M n * (C n).card : ℕ) : ℝ) ^ 2)⁻¹))
    (hc_den : 0 < c_den)
    (hden_lb : ∀ n, c_den ≤ nsDE (M n) (C n) (Ψ n) (noiseCov n) (u n) +
      impfDE (M n) (C n) (Ψ n) (Ψtilde n) (p n) (u n) +
      intfDE (M n) (C n) (Ψ n) (p n) (u n) +
      qn1DE (M n) (C n) (Ψ n) (κ n) (noiseCov n) (u n) +
      qn2DE (M n) (C n) (Ψ n) (Ψtilde n) (κ n) (p n) (u n) +
      qn3DE (M n) (C n) (Ψ n) (κ n) (p n) (u n) +
      qn4DE (M n) (C n) (Ψ n) (κ n) (p n) (u n)) :
    let hHat := fun n ω r u' ↦
      mrcEstimatedChannel (M n) (C n) (fun r' ↦ Ψ n r' u') (z n u' ω) r
    let w := fun n ω r ↦ hHat n ω r (u n)
    let quantCov := fun n ω r ↦ distortionCov (κ n r) (fun u' ↦ hHat n ω r u')
      (fun u' ↦ Ψtilde n r u') (noiseCov n r) (p n)
    ∀ᵐ ω ∂P, Tendsto (fun n ↦
      achievableRate (siqnr (C n) (w n ω) (hHat n ω) (noiseCov n) (quantCov n ω)
        (Ψtilde n) (p n) (u n)) -
        rateDE (M n) (C n) (Ψ n) (Ψtilde n) (κ n) (noiseCov n) (p n) (u n))
      atTop (𝓝 0) := by
  dsimp only
  have hae := tendsto_ae_siqnr_sub_siqnrDE M C Ψ Ψtilde noiseCov κ p u z hM hC hKΨ hKΨt hKn hKκ
    hKp hΨ_psd hΨ_op hΨt_op hN_op hκ_abs hp_nn hp_le hcard hindep hz hsum hc_den hden_lb
  filter_upwards [hae] with ω hω
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hbd : ∀ n, |achievableRate (siqnr (C n) (fun r ↦ mrcEstimatedChannel (M n) (C n)
        (fun r' ↦ Ψ n r' (u n)) (z n (u n) ω) r)
        (fun r u' ↦ mrcEstimatedChannel (M n) (C n) (fun r' ↦ Ψ n r' u') (z n u' ω) r)
        (noiseCov n) (fun r ↦ distortionCov (κ n r)
          (fun u' ↦ mrcEstimatedChannel (M n) (C n) (fun r' ↦ Ψ n r' u') (z n u' ω) r)
          (fun u' ↦ Ψtilde n r u') (noiseCov n r) (p n))
        (Ψtilde n) (p n) (u n)) -
      rateDE (M n) (C n) (Ψ n) (Ψtilde n) (κ n) (noiseCov n) (p n) (u n)| ≤
      (Real.log 2)⁻¹ * |siqnr (C n) (fun r ↦ mrcEstimatedChannel (M n) (C n)
        (fun r' ↦ Ψ n r' (u n)) (z n (u n) ω) r)
        (fun r u' ↦ mrcEstimatedChannel (M n) (C n) (fun r' ↦ Ψ n r' u') (z n u' ω) r)
        (noiseCov n) (fun r ↦ distortionCov (κ n r)
          (fun u' ↦ mrcEstimatedChannel (M n) (C n) (fun r' ↦ Ψ n r' u') (z n u' ω) r)
          (fun u' ↦ Ψtilde n r u') (noiseCov n r) (p n))
        (Ψtilde n) (p n) (u n) -
      siqnrDE (M n) (C n) (Ψ n) (Ψtilde n) (κ n) (noiseCov n) (p n) (u n)| := fun n ↦ by
    rw [rateDE_def]
    refine abs_achievableRate_sub_le ?_ ?_
    · exact siqnr_nonneg _ _ _ (hN_psd n) (fun r hr ↦ distortionCov_posSemidef (hκ_nn n r hr)
        _ (hΨt_psd n r hr) (hN_psd n r hr) (hp_nn n)) (hΨt_psd n) (hp_nn n) (u n)
    · exact siqnrDE_nonneg (M n) (C n) (u n) (hΨ_psd n) (hΨt_psd n) (hN_psd n)
        (hκ_nn n) (hp_nn n)
  have h_abs : Tendsto (fun n ↦ |siqnr (C n) (fun r ↦ mrcEstimatedChannel (M n) (C n)
      (fun r' ↦ Ψ n r' (u n)) (z n (u n) ω) r)
      (fun r u' ↦ mrcEstimatedChannel (M n) (C n) (fun r' ↦ Ψ n r' u') (z n u' ω) r)
      (noiseCov n) (fun r ↦ distortionCov (κ n r)
        (fun u' ↦ mrcEstimatedChannel (M n) (C n) (fun r' ↦ Ψ n r' u') (z n u' ω) r)
        (fun u' ↦ Ψtilde n r u') (noiseCov n r) (p n))
      (Ψtilde n) (p n) (u n) -
      siqnrDE (M n) (C n) (Ψ n) (Ψtilde n) (κ n) (noiseCov n) (p n) (u n)|) atTop (𝓝 0) := by
    simpa using hω.abs
  have hrhs : Tendsto (fun n ↦ (Real.log 2)⁻¹ * |siqnr (C n) (fun r ↦ mrcEstimatedChannel
      (M n) (C n) (fun r' ↦ Ψ n r' (u n)) (z n (u n) ω) r)
      (fun r u' ↦ mrcEstimatedChannel (M n) (C n) (fun r' ↦ Ψ n r' u') (z n u' ω) r)
      (noiseCov n) (fun r ↦ distortionCov (κ n r)
        (fun u' ↦ mrcEstimatedChannel (M n) (C n) (fun r' ↦ Ψ n r' u') (z n u' ω) r)
        (fun u' ↦ Ψtilde n r u') (noiseCov n r) (p n))
      (Ψtilde n) (p n) (u n) -
      siqnrDE (M n) (C n) (Ψ n) (Ψtilde n) (κ n) (noiseCov n) (p n) (u n)|) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul h_abs (a := (Real.log 2)⁻¹)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (.of_forall fun _ ↦ abs_nonneg _) (.of_forall hbd)

end AlmostSureAsymptotics

end Papers.arxiv_2610_04776
