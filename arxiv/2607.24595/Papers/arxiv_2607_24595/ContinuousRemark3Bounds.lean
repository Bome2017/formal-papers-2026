module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kang-Kang Zhang, Emilia Fridman, Pengfei
   Wang, "Fixed-time stabilization of systems with nilpotent matrices in the presence of large
   unknown delays", arXiv:2607.24595 (v3), https://arxiv.org/abs/2607.24595. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.DelayContraction
public import Papers.arxiv_2607_24595.ContinuousDefs

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Perturbed Continuous-Time Delay Stabilization: Remark 3 Thresholds and Decay-Rate Bounds

Formalization of Section 2.2 perturbation thresholds (Remark 3 / `\label{remark_1}`) and
almost fixed-time decay-rate divergence for `arXiv:2607.24595v3` (*Fixed-time stabilization of
systems with nilpotent matrices in the presence of large unknown delays*), parameterized by an
admissible weighting function `S : ℝ → ℝ` and nilpotency index `q : ℕ`, proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Perturbation block and nilpotent transition convergence**:
  `Papers.arxiv_2607_24595.tendsto_ctThetaBlock_three_mul_zero`,
  `Papers.arxiv_2607_24595.tendsto_norm_ctF_pow_zero`, and
  `Papers.arxiv_2607_24595.exists_small_thresholds_ctRho`.
* **Computable Remark 3 constants and contraction bounds**:
  `Papers.arxiv_2607_24595.ctF0`, `Papers.arxiv_2607_24595.ctCThetaIntegrand`,
  `Papers.arxiv_2607_24595.ctCTheta`, `Papers.arxiv_2607_24595.ctM`,
  `Papers.arxiv_2607_24595.ctEtaBar`, `Papers.arxiv_2607_24595.ctAlpha1Bar`,
  `Papers.arxiv_2607_24595.ctRemark3_norm_ctF_pow_q_le`,
  `Papers.arxiv_2607_24595.ctRemark3_norm_ctF_pow_ge_le`,
  `Papers.arxiv_2607_24595.ctRemark3_tsum_norm_ctF_pow_le`, and
  `Papers.arxiv_2607_24595.ctRemark3_thresholds_sufficient`.
* **Small-perturbation decay-rate divergence**:
  `Papers.arxiv_2607_24595.ctRemark3_exists_ctRho_lt`,
  `Papers.arxiv_2607_24595.ctRemark3_ctRho_tendsto_zero`,
  `Papers.arxiv_2607_24595.ctRemark3_decay_rate_tendsto_atTop`, and
  `Papers.arxiv_2607_24595.ctRemark3_rate_tendsto_atTop`.
-/

public section

namespace Papers.arxiv_2607_24595

open Filter MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator Topology

private lemma continuousOn_matMul {p q r : ℕ} {s : Set ℝ}
    {f : ℝ → Matrix (Fin p) (Fin q) ℝ} {g : ℝ → Matrix (Fin q) (Fin r) ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) : ContinuousOn (fun t ↦ f t * g t) s := by
  let L : Matrix (Fin p) (Fin q) ℝ →ₗ[ℝ]
      (Matrix (Fin q) (Fin r) ℝ →L[ℝ] Matrix (Fin p) (Fin r) ℝ) :=
    { toFun := fun M ↦ LinearMap.toContinuousLinearMap
        { toFun := fun N ↦ M * N
          map_add' := fun _ _ ↦ Matrix.mul_add M _ _
          map_smul' := fun c N ↦ by
            ext i j; simp [Matrix.mul_apply, mul_left_comm, Finset.mul_sum] }
      map_add' := fun M₁ M₂ ↦ ContinuousLinearMap.ext fun N ↦ Matrix.add_mul M₁ M₂ N
      map_smul' := fun c M ↦ ContinuousLinearMap.ext fun N ↦ Matrix.smul_mul c M N }
  exact (L.continuous_of_finiteDimensional.comp_continuousOn hf).clm_apply hg

private lemma continuous_matMul {p q r : ℕ}
    {f : ℝ → Matrix (Fin p) (Fin q) ℝ} {g : ℝ → Matrix (Fin q) (Fin r) ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun s ↦ f s * g s :=
  continuousOn_univ.mp (continuousOn_matMul hf.continuousOn hg.continuousOn)

section Remark3Thresholds

private lemma l2_opNorm_mul4 {p q r s t : ℕ} (M₁ : Matrix (Fin p) (Fin q) ℝ)
    (M₂ : Matrix (Fin q) (Fin r) ℝ) (M₃ : Matrix (Fin r) (Fin s) ℝ)
    (M₄ : Matrix (Fin s) (Fin t) ℝ) :
    ‖M₁ * M₂ * M₃ * M₄‖ ≤ ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖ :=
  (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ((Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))) (norm_nonneg _))

private lemma norm_exp_neg_le_three_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {h s : ℝ}
    (hs0 : 0 ≤ s) (hs3 : s ≤ 3 * h) :
    ‖NormedSpace.exp ((-s) • A)‖ ≤ Real.exp (3 * ‖A‖ * h) :=
  (l2_opNorm_exp_smul_le A (-s)).trans (Real.exp_le_exp.mpr
    (by rw [abs_neg, abs_of_nonneg hs0]; nlinarith [norm_nonneg A]))

private lemma summable_pow_of_pow_q_le_half {n q : ℕ} (hq1 : 1 ≤ q)
    (M : Matrix (Fin n) (Fin n) ℝ) {C : ℝ} (hC1 : 1 ≤ C) (hMC : ‖M‖ ≤ C)
    (hMq : ‖M ^ q‖ ≤ 1 / 2) :
    Summable (fun i : ℕ ↦ ‖M ^ i‖) ∧ (∑' i : ℕ, ‖M ^ i‖) ≤ 2 * ∑ j ∈ Finset.range q, C ^ j := by
  let r : ℝ := (1 / 2 : ℝ) ^ (1 / (q : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_lt : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hterm : ∀ i : ℕ, ‖M ^ i‖ ≤ 2 * C ^ q * r ^ i := fun i ↦ by
    have hdiv_ge : (i : ℝ) / (q : ℝ) - 1 ≤ ((i / q : ℕ) : ℝ) := by
      have hlt : (i : ℝ) < (q : ℝ) * (((i / q : ℕ) : ℝ) + 1) := by
        exact_mod_cast (by have := Nat.lt_div_mul_add hq1 (a := i); linarith)
      rw [sub_le_iff_le_add, div_le_iff₀ (Nat.cast_pos.mpr hq1)]; linarith
    have hhalf_le : (1 / 2 : ℝ) ^ (i / q) ≤ 2 * r ^ i := by
      rw [← Real.rpow_natCast (1 / 2 : ℝ) (i / q)]
      refine (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hdiv_ge).trans_eq ?_
      dsimp only [r]; rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ (1 / (q : ℝ))) i,
        ← Real.rpow_mul (by norm_num), one_div_mul_eq_div, Real.rpow_sub (by norm_num),
        Real.rpow_one]; ring
    have h1 := (l2_opNorm_pow_le (M ^ q) (i / q)).trans (pow_le_pow_left₀ (norm_nonneg _) hMq _)
    have h2 : ‖M ^ (i % q)‖ ≤ C ^ q := (l2_opNorm_pow_le _ _).trans
      ((pow_le_pow_left₀ (norm_nonneg _) hMC _).trans (pow_le_pow_right₀ hC1 (Nat.mod_lt i hq1).le))
    rw [show M ^ i =
      (M ^ q) ^ (i / q) * M ^ (i % q) by rw [← pow_mul, ← pow_add, Nat.div_add_mod i q]]
    exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans
      ((mul_le_mul_of_nonneg_right hhalf_le (by positivity)).trans_eq (by ring)))
  have hsumm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
    ((summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left (2 * C ^ q))
  refine ⟨hsumm, hsumm.tsum_le_of_sum_le fun s ↦ ?_⟩
  obtain ⟨K, hK⟩ := s.exists_nat_subset_range
  have hle_Kq : (∑ i ∈ s, ‖M ^ i‖) ≤ ∑ i ∈ Finset.range (K * q), ‖M ^ i‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (hK.trans (Finset.range_mono (Nat.le_mul_of_pos_right K hq1))) fun _ _ _ ↦ norm_nonneg _
  have hblock : ∀ m : ℕ, (∑ i ∈ Finset.range (m * q), ‖M ^ i‖) ≤
      (∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k) * ∑ j ∈ Finset.range q, C ^ j := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, add_mul]
      refine add_le_add ih ?_; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [show M ^ (m * q + j) = (M ^ q) ^ m * M ^ j by rw [← pow_mul, mul_comm q m, ← pow_add]]
      have h1 := (l2_opNorm_pow_le (M ^ q) m).trans (pow_le_pow_left₀ (norm_nonneg _) hMq _)
      exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul h1
        ((l2_opNorm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hMC _))
        (norm_nonneg _) (by positivity))
  have hgeom_K : (∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k) ≤ 2 :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum (Finset.range K)
      fun _ _ ↦ by positivity).trans_eq (by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)
  exact hle_Kq.trans ((hblock K).trans (mul_le_mul_of_nonneg_right hgeom_K
    (Finset.sum_nonneg fun _ _ ↦ by positivity)))

private noncomputable def ctThetaNormConst {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h τ₀ : ℝ) : ℝ :=
  ctWeightMax S h * Real.exp (3 * ‖A‖ * h) *
    (Real.exp (3 * ‖A‖ * h) * ‖B₀ᵀ‖ * Real.exp (3 * ‖Aᵀ‖ * h) * h) *
    ‖(ctGramian A B₀ S h)⁻¹‖ * Real.exp (|τ₀| * ‖A‖)

private lemma ctThetaNormConst_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) {h : ℝ} (τ₀ : ℝ) (hh : 0 ≤ h) :
    0 ≤ ctThetaNormConst A B₀ S h τ₀ := by
  have hw := ctWeightMax_nonneg S h
  dsimp only [ctThetaNormConst]; positivity

private lemma norm_ctThetaBlock_le_of_mem_act {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h τ₀ r : ℝ}
    (hS : IsAdmissibleWeight h S) (hr : r ∈ Set.Icc (2 * h) (3 * h)) :
    ‖ctThetaBlock A B₀ dB S h τ₀ r‖ ≤ ctThetaNormConst A B₀ S h τ₀ * ‖dB‖ := by
  have hh := hS.pos_h; have hw := ctWeightMax_nonneg S h; rw [ctThetaBlock_def, norm_neg]
  have he_rs1 : 1 ≤ Real.exp (3 * ‖A‖ * h) := Real.one_le_exp (by positivity)
  have he_τ : ‖NormedSpace.exp ((-τ₀) • A)‖ ≤ Real.exp (|τ₀| * ‖A‖) := by
    simpa [abs_neg] using l2_opNorm_exp_smul_le A (-τ₀)
  have hconst : ∀ s ∈ Set.uIoc (2 * h) r,
      ‖NormedSpace.exp ((r - s) • A) * dB * (S s • ctGainBlock A B₀ S h s) *
          NormedSpace.exp ((s - h - τ₀) • A)‖ ≤
        ctWeightMax S h * Real.exp (3 * ‖A‖ * h) *
          (Real.exp (3 * ‖A‖ * h) * ‖B₀ᵀ‖ * Real.exp (3 * ‖Aᵀ‖ * h)) *
          ‖(ctGramian A B₀ S h)⁻¹‖ * Real.exp (|τ₀| * ‖A‖) * ‖dB‖ := fun s hs ↦ by
    rw [Set.uIoc_of_le hr.1] at hs
    have hs_act : s ∈ Set.Icc (2 * h) (3 * h) := ⟨hs.1.le, hs.2.trans hr.2⟩
    have hrs : |r - s| ≤ 3 * h :=
      abs_le.mpr ⟨by linarith [hr.1, hs_act.2], by linarith [hr.2, hs_act.1]⟩
    have he_rs : ‖NormedSpace.exp ((r - s) • A)‖ ≤ Real.exp (3 * ‖A‖ * h) :=
      (l2_opNorm_exp_smul_le A (r - s)).trans (Real.exp_le_exp.mpr (by nlinarith [norm_nonneg A]))
    have he_sT := norm_exp_neg_le_three_mul Aᵀ (by linarith [hs_act.1]) hs_act.2
    have hgain : ‖(S s • ctGainBlock A B₀ S h s) * NormedSpace.exp ((s - h - τ₀) • A)‖ ≤
        ctWeightMax S h * (‖B₀ᵀ‖ * Real.exp (3 * ‖Aᵀ‖ * h) * ‖(ctGramian A B₀ S h)⁻¹‖ *
          Real.exp (|τ₀| * ‖A‖)) := by
      rw [Matrix.smul_mul, norm_smul, Real.norm_eq_abs, ctGainBlock_mul_exp]
      exact mul_le_mul (hS.abs_le_ctWeightMax hs_act) ((l2_opNorm_mul4 _ _ _ _).trans (by gcongr))
        (norm_nonneg _) (ctWeightMax_nonneg S h)
    have hleft : ‖NormedSpace.exp ((r - s) • A) * dB‖ ≤
        Real.exp (3 * ‖A‖ * h) * (Real.exp (3 * ‖A‖ * h) * ‖dB‖) :=
      (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul_of_nonneg_right
        (he_rs.trans (le_mul_of_one_le_left (Real.exp_pos _).le he_rs1))
        (norm_nonneg dB)).trans_eq (mul_assoc _ _ _))
    rw [Matrix.mul_assoc (NormedSpace.exp ((r - s) • A) * dB)]
    exact ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul hleft hgain (norm_nonneg _) (by positivity))).trans_eq (by ring)
  have hr2h : |r - 2 * h| ≤ h := abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hconst).trans
    ((mul_le_mul_of_nonneg_left hr2h (by positivity)).trans_eq
      (by dsimp only [ctThetaNormConst]; ring))

/-- **Remark 3 (`\label{remark_1}`, perturbation block convergence)**: as `dB → 0`,
`ctThetaBlock A B₀ dB S h τ₀ (3 * h) → 0`. -/
theorem tendsto_ctThetaBlock_three_mul_zero {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h : ℝ} (τ₀ : ℝ)
    (hS : IsAdmissibleWeight h S) :
    Tendsto (fun dB : Matrix (Fin n) (Fin m) ℝ ↦ ctThetaBlock A B₀ dB S h τ₀ (3 * h))
      (𝓝 0) (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun dB ↦ norm_ctThetaBlock_le_of_mem_act A B₀ dB hS ⟨by linarith [hS.pos_h], le_rfl⟩)
    (by simpa using (tendsto_const_nhds (x := ctThetaNormConst A B₀ S h τ₀)).mul tendsto_norm_zero))

/-- **Remark 3 (`\label{remark_1}`, transition power convergence)**: under `A ^ q = 0` and
`q ≤ l`, `‖ctF A B₀ dB S h τ₀ ^ l‖ → 0` as `dB → 0`. -/
theorem tendsto_norm_ctF_pow_zero {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (B₀ : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h : ℝ} (τ₀ : ℝ) {l : ℕ}
    (hS : IsAdmissibleWeight h S) (hA : A ^ q = 0) (hl : q ≤ l) :
    Tendsto (fun dB : Matrix (Fin n) (Fin m) ℝ ↦ ‖ctF A B₀ dB S h τ₀ ^ l‖) (𝓝 0) (𝓝 0) := by
  have hF : Tendsto (fun dB : Matrix (Fin n) (Fin m) ℝ ↦ ctF A B₀ dB S h τ₀)
      (𝓝 0) (𝓝 (ctF A B₀ 0 S h τ₀)) := by
    rw [show (fun dB : Matrix (Fin n) (Fin m) ℝ ↦ ctF A B₀ dB S h τ₀) =
        fun dB ↦ NormedSpace.exp ((3 * h) • A) * (1 - NormedSpace.exp ((-τ₀) • A)) +
          ctThetaBlock A B₀ dB S h τ₀ (3 * h) from funext fun dB ↦ ctF_def A B₀ dB S h τ₀,
      ctF_def, ctThetaBlock_zero_dB]
    exact tendsto_const_nhds.add (tendsto_ctThetaBlock_three_mul_zero A B₀ τ₀ hS)
  have hpow := hF.pow l
  rw [ctF_pow_eq_zero_of_zero_dB B₀ S h τ₀ hA hl] at hpow
  exact tendsto_zero_iff_norm_tendsto_zero.mp hpow

private lemma ctEta_le_of_norm_le_one {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h : ℝ} (τ₀ : ℝ)
    (hS : IsAdmissibleWeight h S) (hdB : ‖dB‖ ≤ 1) :
    ctEta A B₀ dB S h τ₀ ≤ ctEta A B₀ 0 S h τ₀ + ctThetaNormConst A B₀ S h τ₀ := by
  rw [ctEta_def]
  refine Real.sSup_le ?_ (add_nonneg (ctEta_nonneg A B₀ 0 S h τ₀)
    (ctThetaNormConst_nonneg A B₀ S τ₀ hS.pos_h.le))
  rintro _ ⟨r, hr, rfl⟩
  have h0 := norm_delta_theta_le_ctEta A B₀ 0 τ₀ hS hr
  rw [ctThetaBlock_zero_dB, norm_zero, add_zero] at h0
  linarith [(norm_ctThetaBlock_le_of_mem_act A B₀ dB hS hr).trans
    (mul_le_of_le_one_right (ctThetaNormConst_nonneg A B₀ S τ₀ hS.pos_h.le) hdB)]

private lemma ctAlpha1_le_of_bound {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h τ₀ B_bd τ_lo : ℝ}
    (hS : IsAdmissibleWeight h S) (hτ_lo : τ_lo ≤ τ₀) (hτh : τ₀ ≤ h) (hB : ‖B₀ + dB‖ ≤ B_bd) :
    ctAlpha1 A B₀ (B₀ + dB) S h τ₀ ≤
      (∫ s in (2 * h)..(3 * h),
        ‖NormedSpace.exp ((-s) • A)‖ * B_bd * ‖S s • ctGainBlock A B₀ S h s‖ *
          (∫ u in (0 : ℝ)..(s - h - τ_lo), ‖NormedSpace.exp (u • A)‖)) +
        ∫ s in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * s) := by
  rw [ctAlpha1_def]; gcongr
  have hprim := intervalIntegral.continuous_primitive
    (fun a b ↦ ((continuous_exp_smul A).norm.intervalIntegrable a b (μ := volume))) 0
  have h3_l : Continuous fun s : ℝ ↦
      ∫ r in (0 : ℝ)..(s - h - τ₀), ‖NormedSpace.exp ((s - h - τ₀ - r) • A)‖ := by
    rw [show (fun s : ℝ ↦
        ∫ r in (0 : ℝ)..(s - h - τ₀), ‖NormedSpace.exp ((s - h - τ₀ - r) • A)‖) =
        fun s : ℝ ↦ ∫ u in (0 : ℝ)..(s - h - τ₀), ‖NormedSpace.exp (u • A)‖ from funext fun s ↦ by
      rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ ‖NormedSpace.exp (u • A)‖)]; simp]
    exact hprim.comp ((continuous_id.sub continuous_const).sub continuous_const)
  have h3_r : Continuous fun s : ℝ ↦ ∫ u in (0 : ℝ)..(s - h - τ_lo), ‖NormedSpace.exp (u • A)‖ :=
    hprim.comp ((continuous_id.sub continuous_const).sub continuous_const)
  have hS_gain : ContinuousOn (fun s ↦ S s • ctGainBlock A B₀ S h s) (Set.Icc (2 * h) (3 * h)) :=
    hS.continuousOn_act.smul (continuous_ctGainBlock A B₀ S h).continuousOn
  have hcont_l : ContinuousOn (fun s ↦
      ‖NormedSpace.exp ((-s) • A) * (B₀ + dB) * (S s • ctGainBlock A B₀ S h s)‖ *
        (∫ r in (0 : ℝ)..(s - h - τ₀), ‖NormedSpace.exp ((s - h - τ₀ - r) • A)‖))
      (Set.Icc (2 * h) (3 * h)) :=
    ((continuousOn_matMul (continuousOn_matMul ((continuous_exp_smul A).comp
      continuous_neg).continuousOn continuousOn_const) hS_gain).norm).mul h3_l.continuousOn
  have hcont_r : ContinuousOn (fun s ↦
      ‖NormedSpace.exp ((-s) • A)‖ * B_bd * ‖S s • ctGainBlock A B₀ S h s‖ *
        (∫ u in (0 : ℝ)..(s - h - τ_lo), ‖NormedSpace.exp (u • A)‖))
      (Set.Icc (2 * h) (3 * h)) :=
    ((((((continuous_exp_smul A).comp continuous_neg).continuousOn.norm).mul
      continuousOn_const).mul hS_gain.norm).mul h3_r.continuousOn)
  have h23 : 2 * h ≤ 3 * h := by linarith [hS.pos_h]
  refine intervalIntegral.integral_mono_on h23 (hcont_l.intervalIntegrable_of_Icc h23)
    (hcont_r.intervalIntegrable_of_Icc h23) fun s hs ↦ ?_
  have hsτ : 0 ≤ s - h - τ₀ := by linarith [hs.1]
  have hinter : (∫ r in (0 : ℝ)..(s - h - τ₀), ‖NormedSpace.exp ((s - h - τ₀ - r) • A)‖) ≤
      ∫ u in (0 : ℝ)..(s - h - τ_lo), ‖NormedSpace.exp (u • A)‖ := by
    rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ ‖NormedSpace.exp (u • A)‖), sub_self,
      sub_zero]
    exact intervalIntegral.integral_mono_interval le_rfl hsτ (by linarith)
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((continuous_exp_smul A).norm.intervalIntegrable 0 (s - h - τ_lo))
  have hleft : ‖NormedSpace.exp ((-s) • A) * (B₀ + dB) * (S s • ctGainBlock A B₀ S h s)‖ ≤
      ‖NormedSpace.exp ((-s) • A)‖ * B_bd * ‖S s • ctGainBlock A B₀ S h s‖ :=
    ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))).trans (by gcongr)
  exact mul_le_mul hleft hinter (intervalIntegral.integral_nonneg hsτ fun _ _ ↦ norm_nonneg _)
    (by have : 0 ≤ B_bd := (norm_nonneg _).trans hB; positivity)

private lemma ctRho1_pos {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) {h τ₀ : ℝ} (hh : 0 < h) (hτ : τ₀ ≤ h) :
    0 < ctRho1 A B₀ dB S h τ₀ := by
  rw [ctRho1_def]
  have ha1 := ctAlpha1_nonneg A B₀ (B₀ + dB) S hh.le hτ
  have heta := ctEta_nonneg A B₀ dB S h τ₀
  have hsup : 0 ≤ sSup (Set.range fun l : ℕ ↦
      ∑ i ∈ Finset.range l, ‖ctF A B₀ dB S h τ₀ ^ i‖ * Real.exp (3 * ‖A‖ * h)) :=
    Real.sSup_nonneg <| by rintro _ ⟨l, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ by positivity
  have hint_pos : 0 < ∫ s in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * s) :=
    intervalIntegral.integral_pos (by linarith)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
      (fun _ _ ↦ (Real.exp_pos _).le) ⟨0, ⟨le_rfl, by linarith⟩, Real.exp_pos _⟩
  have h2 : 0 < Real.exp (3 * ‖A‖ * h) * (∫ s in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * s)) :=
    mul_pos (Real.exp_pos _) hint_pos
  positivity

private lemma ctRho_pos_of_pos_f0 {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) {h τ₀ f₀ : ℝ} (l : ℕ)
    (hh : 0 < h) (hτ : τ₀ ≤ h) (hf₀ : 0 < f₀) :
    0 < ctRho A B₀ dB S h τ₀ l f₀ := by
  rw [ctRho_def]
  exact add_pos_of_nonneg_of_pos (ctRho0_nonneg A B₀ dB S h τ₀ l)
    (mul_pos (ctRho1_pos A B₀ dB S hh hτ) hf₀)

/-- **Remark 3 (`\label{remark_1}`, existence of small perturbation & sector thresholds)**: under
nilpotency `A ^ q = 0`, admissible weight `S`, and `τ₀ ≤ τM ≤ h` with `0 < τM`, there exist
`ε₀ > 0`, `f₀_max > 0`, and `ρ_bar ∈ (0, 1)` such that whenever `‖dB‖ ≤ ε₀` and `0 < f₀ ≤ f₀_max`,
`∑' i, ‖ctF A B₀ dB S h τ₀ ^ i‖` is summable and `0 < ctRho A B₀ dB S h τ₀ l f₀ ≤ ρ_bar` for all
`l ≥ q`. -/
theorem exists_small_thresholds_ctRho {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (B₀ : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h τ₀ τM : ℝ}
    (hS : IsAdmissibleWeight h S) (hA : A ^ q = 0)
    (hτM : 0 < τM) (hτ₀_le : τ₀ ≤ τM) (hh : τM ≤ h) :
    ∃ ε₀ > 0, ∃ f₀_max > 0, ∃ ρ_bar : ℝ, 0 < ρ_bar ∧ ρ_bar < 1 ∧
      ∀ (dB : Matrix (Fin n) (Fin m) ℝ) (f₀ : ℝ),
        ‖dB‖ ≤ ε₀ → 0 < f₀ → f₀ ≤ f₀_max →
          Summable (fun i : ℕ ↦ ‖ctF A B₀ dB S h τ₀ ^ i‖) ∧
          ∀ l : ℕ, q ≤ l →
            0 < ctRho A B₀ dB S h τ₀ l f₀ ∧ ctRho A B₀ dB S h τ₀ l f₀ ≤ ρ_bar := by
  have hh_pos : 0 < h := hS.pos_h; have hτ_le_h : τ₀ ≤ h := hτ₀_le.trans hh
  let η_max : ℝ := ctEta A B₀ 0 S h τ₀ + ctThetaNormConst A B₀ S h τ₀
  let α₁_bd : ℝ := (∫ s in (2 * h)..(3 * h),
    ‖NormedSpace.exp ((-s) • A)‖ * (‖B₀‖ + 1) * ‖S s • ctGainBlock A B₀ S h s‖ *
      (∫ u in (0 : ℝ)..(s - h - τ₀), ‖NormedSpace.exp (u • A)‖)) +
    ∫ s in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * s)
  let α₁_max : ℝ := max 0 α₁_bd
  have hα₁_nonneg : 0 ≤ α₁_max := le_max_left _ _
  have hint_exp_nonneg : 0 ≤ ∫ s in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * s) :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ (Real.exp_pos _).le
  rcases Nat.eq_zero_or_pos q with rfl | hq1
  · let ρ₁_max : ℝ := Real.exp (3 * ‖A‖ * h) * (∫ s in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * s)) +
        Real.exp (3 * ‖A‖ * h) * α₁_max
    have hρ₁_nonneg : 0 ≤ ρ₁_max := by dsimp only [ρ₁_max]; positivity
    refine ⟨1, zero_lt_one, 1 / (2 * (ρ₁_max + 1)), by positivity, 1 / 2, by norm_num,
      by norm_num, fun dB f₀ hdB hf₀_pos hf₀_le ↦ ?_⟩
    have h10 : (1 : Matrix (Fin n) (Fin n) ℝ) = 0 := by simpa using hA
    have hF_zero : ∀ i : ℕ, ctF A B₀ dB S h τ₀ ^ i = 0 := fun i ↦ by
      rw [← mul_one (ctF A B₀ dB S h τ₀ ^ i), h10, mul_zero]
    refine ⟨by simp [hF_zero], fun l _ ↦ ?_⟩
    have hr : (Set.range fun k : ℕ ↦
        ∑ i ∈ Finset.range k, ‖ctF A B₀ dB S h τ₀ ^ i‖ * Real.exp (3 * ‖A‖ * h)) = {0} := by
      ext x; simp [hF_zero]
    have hρ1_le : ctRho1 A B₀ dB S h τ₀ ≤ ρ₁_max := by
      rw [ctRho1_def, hr, csSup_singleton, mul_zero, zero_add]
      have ha1 := (ctAlpha1_le_of_bound (B_bd := ‖B₀‖ + 1) A B₀ dB hS le_rfl hτ_le_h
        ((norm_add_le B₀ dB).trans (by linarith))).trans (le_max_right 0 _)
      dsimp only [ρ₁_max]; gcongr
    rw [ctRho_def, ctRho0_def, hF_zero l, norm_zero, mul_zero, zero_add]
    exact ⟨mul_pos (ctRho1_pos A B₀ dB S hh_pos hτ_le_h) hf₀_pos,
      (mul_le_mul hρ1_le hf₀_le hf₀_pos.le hρ₁_nonneg).trans
        (by rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)⟩
  · let M_F : ℝ := ‖ctF A B₀ 0 S h τ₀‖ + ctThetaNormConst A B₀ S h τ₀ + 1
    let S_max : ℝ := 2 * ∑ j ∈ Finset.range q, M_F ^ j
    let ρ₁_max : ℝ := α₁_max * η_max * (S_max * Real.exp (3 * ‖A‖ * h)) +
        Real.exp (3 * ‖A‖ * h) * (∫ s in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * s)) +
        Real.exp (3 * ‖A‖ * h) * α₁_max
    have hθ_nonneg := ctThetaNormConst_nonneg A B₀ S τ₀ hh_pos.le
    have hη_max_nonneg : 0 ≤ η_max := add_nonneg (ctEta_nonneg A B₀ 0 S h τ₀) hθ_nonneg
    have hMF_ge_one : 1 ≤ M_F := by dsimp only [M_F]; linarith [norm_nonneg (ctF A B₀ 0 S h τ₀)]
    have hS_max_nonneg : 0 ≤ S_max :=
      mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (by linarith) _)
    have hρ₁_nonneg : 0 ≤ ρ₁_max := by dsimp only [ρ₁_max]; positivity
    let δ_q : ℝ := min (1 / 2) (1 / (4 * (η_max + 1) * (S_max + 1)))
    have hδ_pos : 0 < δ_q := lt_min (by norm_num) (by positivity)
    obtain ⟨ε₁, hε₁_pos, hε₁_ball⟩ := Metric.eventually_nhds_iff.mp
      ((Metric.tendsto_nhds.mp (tendsto_norm_ctF_pow_zero B₀ τ₀ hS hA le_rfl)) δ_q hδ_pos)
    refine ⟨min 1 (ε₁ / 2), lt_min zero_lt_one (half_pos hε₁_pos),
      1 / (4 * (ρ₁_max + 1)), by positivity, 1 / 2, by norm_num, by norm_num,
      fun dB f₀ hdB hf₀_pos hf₀_le ↦ ?_⟩
    have hdB1 : ‖dB‖ ≤ 1 := hdB.trans (min_le_left _ _)
    have hFq_lt : ‖ctF A B₀ dB S h τ₀ ^ q‖ < δ_q := by
      have hdist := hε₁_ball (by
        rw [dist_zero_right]
        exact hdB.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hε₁_pos)))
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
    have hF_le_MF : ‖ctF A B₀ dB S h τ₀‖ ≤ M_F := by
      dsimp only [M_F]
      rw [ctF_def A B₀ dB S h τ₀, ctF_def A B₀ 0 S h τ₀, ctThetaBlock_zero_dB, add_zero]
      have hθ := (norm_ctThetaBlock_le_of_mem_act A B₀ dB hS ⟨by linarith, le_rfl⟩).trans
        (mul_le_of_le_one_right hθ_nonneg hdB1)
      linarith [norm_add_le (NormedSpace.exp ((3 * h) • A) * (1 - NormedSpace.exp ((-τ₀) • A)))
        (ctThetaBlock A B₀ dB S h τ₀ (3 * h))]
    obtain ⟨hsumm, htsum_lt⟩ := summable_pow_of_pow_q_le_half hq1 (ctF A B₀ dB S h τ₀)
      hMF_ge_one hF_le_MF (hFq_lt.le.trans (min_le_left _ _))
    have heta_le := ctEta_le_of_norm_le_one A B₀ dB τ₀ hS hdB1
    have hρ1_le : ctRho1 A B₀ dB S h τ₀ ≤ ρ₁_max := by
      rw [ctRho1_def]
      have ha1_le := (ctAlpha1_le_of_bound (B_bd := ‖B₀‖ + 1) A B₀ dB hS le_rfl hτ_le_h
        ((norm_add_le B₀ dB).trans (by linarith))).trans (le_max_right 0 _)
      have hsup_le : sSup (Set.range fun l : ℕ ↦
          ∑ i ∈ Finset.range l, ‖ctF A B₀ dB S h τ₀ ^ i‖ * Real.exp (3 * ‖A‖ * h)) ≤
          S_max * Real.exp (3 * ‖A‖ * h) := by
        refine Real.sSup_le ?_ (by positivity)
        rintro _ ⟨l, rfl⟩; dsimp only; rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right
          ((hsumm.sum_le_tsum _ fun _ _ ↦ norm_nonneg _).trans htsum_lt) (Real.exp_pos _).le
      have ha1_nonneg := ctAlpha1_nonneg A B₀ (B₀ + dB) S hh_pos.le hτ_le_h
      have heta_nonneg := ctEta_nonneg A B₀ dB S h τ₀
      have hsup_nonneg : 0 ≤ sSup (Set.range fun l : ℕ ↦
          ∑ i ∈ Finset.range l, ‖ctF A B₀ dB S h τ₀ ^ i‖ * Real.exp (3 * ‖A‖ * h)) :=
        Real.sSup_nonneg <| by rintro _ ⟨l, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ by positivity
      dsimp only [ρ₁_max]; gcongr
    refine ⟨hsumm, fun l hl ↦ ?_⟩
    have hFl_le : ‖ctF A B₀ dB S h τ₀ ^ l‖ ≤ δ_q * S_max := by
      rw [show ctF A B₀ dB S h τ₀ ^ l = ctF A B₀ dB S h τ₀ ^ q * ctF A B₀ dB S h τ₀ ^ (l - q) by
        rw [← pow_add, Nat.add_sub_of_le hl]]
      exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hFq_lt.le
        ((hsumm.le_tsum (l - q) fun _ _ ↦ norm_nonneg _).trans htsum_lt) (norm_nonneg _) hδ_pos.le)
    have hρ0_le : ctRho0 A B₀ dB S h τ₀ l ≤ 1 / 4 := by
      rw [ctRho0_def]
      refine (mul_le_mul heta_le hFl_le (norm_nonneg _) hη_max_nonneg).trans ?_
      refine (mul_le_mul (show η_max ≤ η_max + 1 by linarith) (mul_le_mul (min_le_right _ _)
        (show S_max ≤ S_max + 1 by linarith) hS_max_nonneg (by positivity))
        (by positivity) (by positivity)).trans_eq ?_
      field_simp [show η_max + 1 ≠ 0 by linarith, show S_max + 1 ≠ 0 by linarith]
    rw [ctRho_def]
    have h1 : ctRho1 A B₀ dB S h τ₀ * f₀ ≤ 1 / 4 :=
      (mul_le_mul hρ1_le hf₀_le hf₀_pos.le hρ₁_nonneg).trans
        (by rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
    have hpos0 := ctRho0_nonneg A B₀ dB S h τ₀ l
    have hpos1 := mul_pos (ctRho1_pos A B₀ dB S hh_pos hτ_le_h) hf₀_pos
    exact ⟨by linarith, by linarith⟩

/-- Nominal closed-loop period transition matrix $F_0(\tau_0) = e^{3hA}(I_n - e^{-\tau_0 A})$
from Remark 3. -/
noncomputable def ctF0 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h τ₀ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  NormedSpace.exp ((3 * h) • A) * (1 - NormedSpace.exp ((-τ₀) • A))

/-- Defining equation for `ctF0`. -/
theorem ctF0_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h τ₀ : ℝ) :
    ctF0 A h τ₀ = NormedSpace.exp ((3 * h) • A) * (1 - NormedSpace.exp ((-τ₀) • A)) := by rfl

/-- When `dB = 0`, `ctF` equals `ctF0`. -/
theorem ctF_zero_dB_eq_ctF0 {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h τ₀ : ℝ) :
    ctF A B₀ 0 S h τ₀ = ctF0 A h τ₀ := by rw [ctF_zero_dB, ctF0_def]

/-- Nilpotency `A ^ q = 0` implies `ctF0 A h τ₀ ^ q = 0`. -/
theorem ctF0_pow_eq_zero {n q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h τ₀ : ℝ)
    (hA : A ^ q = 0) : ctF0 A h τ₀ ^ q = 0 :=
  Matrix.exp_smul_mul_one_sub_exp_smul_pow_eq_zero_of_pow_eq_zero hA (3 * h) (-τ₀)

/-- Integral inside Remark 3 constant $c_\Theta$ at $(\theta, \tau_0)$. -/
noncomputable def ctCThetaIntegrand {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h τ₀ θ : ℝ) : ℝ :=
  ∫ σ in (2 * h)..θ,
    ‖NormedSpace.exp ((θ - σ) • A)‖ * S σ * ‖ctGainBlock A B₀ S h σ‖ *
      ‖NormedSpace.exp ((σ - h - τ₀) • A)‖

/-- Defining equation for `ctCThetaIntegrand`. -/
theorem ctCThetaIntegrand_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h τ₀ θ : ℝ) :
    ctCThetaIntegrand A B₀ S h τ₀ θ = ∫ σ in (2 * h)..θ,
      ‖NormedSpace.exp ((θ - σ) • A)‖ * S σ * ‖ctGainBlock A B₀ S h σ‖ *
        ‖NormedSpace.exp ((σ - h - τ₀) • A)‖ := by rfl

/-- Computable perturbation sensitivity constant $c_\Theta$ from Remark 3. -/
noncomputable def ctCTheta {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h τM : ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ ctCThetaIntegrand A B₀ S h p.2 p.1) ''
    (Set.Icc (2 * h) (3 * h) ×ˢ Set.Icc 0 τM))

/-- Defining equation for `ctCTheta`. -/
theorem ctCTheta_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ)
    (S : ℝ → ℝ) (h τM : ℝ) :
    ctCTheta A B₀ S h τM = sSup ((fun p : ℝ × ℝ ↦ ctCThetaIntegrand A B₀ S h p.2 p.1) ''
      (Set.Icc (2 * h) (3 * h) ×ˢ Set.Icc 0 τM)) := by rfl

private lemma continuousOn_ctThetaScalarIntegrand {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h : ℝ} (hS : IsAdmissibleWeight h S)
    (τ₀ θ : ℝ) :
    ContinuousOn (fun σ : ℝ ↦ ‖NormedSpace.exp ((θ - σ) • A)‖ * S σ *
      ‖ctGainBlock A B₀ S h σ‖ * ‖NormedSpace.exp ((σ - h - τ₀) • A)‖) (Set.Icc (2 * h) (3 * h)) :=
  (((((continuous_exp_smul A).comp ((continuous_const (y := θ)).sub
    continuous_id)).continuousOn.norm).mul hS.continuousOn_act).mul
    (continuous_ctGainBlock A B₀ S h).continuousOn.norm).mul
    (((continuous_exp_smul A).comp ((continuous_id.sub continuous_const).sub
      continuous_const)).continuousOn.norm)

/-- Nonnegativity of `ctCTheta` for an admissible weight `S`. -/
theorem ctCTheta_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h : ℝ} (τM : ℝ)
    (hS : IsAdmissibleWeight h S) : 0 ≤ ctCTheta A B₀ S h τM := by
  rw [ctCTheta_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨⟨θ, τ₀⟩, ⟨hθ, _⟩, rfl⟩
  exact intervalIntegral.integral_nonneg hθ.1 fun σ hσ ↦ by
    have := hS.nonneg_on_act σ ⟨hσ.1, hσ.2.trans hθ.2⟩; positivity

/-- Boundedness above of the supremum set defining `ctCTheta`. -/
theorem ctCTheta_bddAbove {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h τM : ℝ}
    (hS : IsAdmissibleWeight h S) (hτM : 0 ≤ τM) :
    BddAbove ((fun p : ℝ × ℝ ↦ ctCThetaIntegrand A B₀ S h p.2 p.1) ''
      (Set.Icc (2 * h) (3 * h) ×ˢ Set.Icc 0 τM)) := by
  let C_K : ℝ := ‖B₀ᵀ‖ * Real.exp (3 * ‖Aᵀ‖ * h) * ‖(ctGramian A B₀ S h)⁻¹‖ *
    Real.exp (3 * ‖A‖ * h)
  let C : ℝ := Real.exp (3 * ‖A‖ * h) * ctWeightMax S h * C_K * Real.exp ((2 * h + τM) * ‖A‖)
  have hw := ctWeightMax_nonneg S h; have hh := hS.pos_h
  refine ⟨h * C, ?_⟩
  rintro _ ⟨⟨θ, τ₀⟩, ⟨hθ, hτ₀⟩, rfl⟩
  dsimp only at hθ hτ₀ ⊢
  rw [ctCThetaIntegrand_def]
  have hint : IntervalIntegrable (fun σ ↦ ‖NormedSpace.exp ((θ - σ) • A)‖ * S σ *
      ‖ctGainBlock A B₀ S h σ‖ * ‖NormedSpace.exp ((σ - h - τ₀) • A)‖) volume (2 * h) θ :=
    ((continuousOn_ctThetaScalarIntegrand A B₀ hS τ₀ θ).mono
      (Set.Icc_subset_Icc_right hθ.2)).intervalIntegrable_of_Icc hθ.1
  have hmono := intervalIntegral.integral_mono_on hθ.1 hint
    (intervalIntegrable_const (c := C)) fun σ hσ ↦ by
      have hσ_act : σ ∈ Set.Icc (2 * h) (3 * h) := ⟨hσ.1, hσ.2.trans hθ.2⟩
      have h1 : ‖NormedSpace.exp ((θ - σ) • A)‖ ≤ Real.exp (3 * ‖A‖ * h) :=
        (l2_opNorm_exp_smul_le A (θ - σ)).trans (Real.exp_le_exp.mpr
          (by rw [abs_of_nonneg (by linarith [hσ.2])]
              nlinarith [norm_nonneg A, hθ.2, hσ_act.1]))
      have h2 : S σ ≤ ctWeightMax S h :=
        (abs_of_nonneg (hS.nonneg_on_act σ hσ_act)).symm.trans_le (hS.abs_le_ctWeightMax hσ_act)
      have h3 : ‖ctGainBlock A B₀ S h σ‖ ≤ C_K := by
        rw [ctGainBlock_def]
        have heT := norm_exp_neg_le_three_mul Aᵀ (h := h) (s := σ)
          (by linarith [hσ_act.1]) hσ_act.2
        have hesh := norm_exp_neg_le_three_mul A (h := h) (s := σ - h)
          (by linarith [hσ_act.1]) (by linarith [hσ_act.2])
        exact (l2_opNorm_mul4 _ _ _ _).trans (by dsimp only [C_K]; gcongr)
      have h4 : ‖NormedSpace.exp ((σ - h - τ₀) • A)‖ ≤ Real.exp ((2 * h + τM) * ‖A‖) :=
        (l2_opNorm_exp_smul_le A (σ - h - τ₀)).trans (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [hσ_act.1, hτ₀.2],
            by linarith [hσ_act.2, hτ₀.1]⟩) (norm_nonneg A)))
      exact mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (hS.nonneg_on_act σ hσ_act)
        (Real.exp_pos _).le) h3 (norm_nonneg _) (by positivity)) h4 (norm_nonneg _)
        (by dsimp only [C_K]; positivity)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  exact hmono.trans (mul_le_mul_of_nonneg_right (by linarith [hθ.2])
    (by dsimp only [C, C_K]; positivity))

/-- Strict positivity `0 < ctCTheta` when `1 ≤ n`, `(A, B₀)` is controllable, `S` is admissible,
and `0 ≤ τM`. -/
theorem ctCTheta_pos {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {B₀ : Matrix (Fin n) (Fin m) ℝ}
    {S : ℝ → ℝ} {h τM : ℝ} (hn : 1 ≤ n) (hctrl : Matrix.IsControllable A B₀)
    (hS : IsAdmissibleWeight h S) (hτM : 0 ≤ τM) : 0 < ctCTheta A B₀ S h τM := by
  let g : ℝ → ℝ := fun σ ↦ ‖NormedSpace.exp ((3 * h - σ) • A)‖ * S σ *
    ‖ctGainBlock A B₀ S h σ‖ * ‖NormedSpace.exp ((σ - h - 0) • A)‖
  have hg_cont := continuousOn_ctThetaScalarIntegrand A B₀ hS 0 (3 * h)
  have hg_nn : ∀ σ ∈ Set.Icc (2 * h) (3 * h), 0 ≤ g σ := fun σ hσ ↦ by
    have := hS.nonneg_on_act σ hσ; dsimp only [g]; positivity
  have hex_pos : ∃ σ₀ ∈ Set.Icc (2 * h) (3 * h), 0 < g σ₀ := by
    by_contra hnone; push Not at hnone
    have hg0 : ∀ σ ∈ Set.Icc (2 * h) (3 * h), g σ = 0 := fun σ hσ ↦
      le_antisymm (hnone σ hσ) (hg_nn σ hσ)
    have hexp_pos : ∀ t : ℝ, 0 < ‖NormedSpace.exp (t • A)‖ := fun t ↦ by
      have h1 : 1 ≤ ‖NormedSpace.exp (t • A)‖ * ‖NormedSpace.exp ((-t) • A)‖ := by
        rw [← l2_opNorm_one_eq_one hn, ← exp_smul_mul_exp_neg_smul A t]
        exact Matrix.l2_opNorm_mul _ _
      exact lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ by
        rw [← h0, zero_mul] at h1; linarith
    have hq_zero : ∀ σ ∈ Set.Icc (2 * h) (3 * h),
        S σ • (NormedSpace.exp ((-σ) • A) * B₀ * B₀ᵀ * NormedSpace.exp ((-σ) • Aᵀ)) = 0 := by
      intro σ hσ; have hprod := hg0 σ hσ; dsimp only [g] at hprod
      rcases mul_eq_zero.mp hprod with h12 | h4
      · rcases mul_eq_zero.mp h12 with h12a | h3
        · rcases mul_eq_zero.mp h12a with h1a | h2
          · exact absurd h1a (hexp_pos _).ne'
          · rw [h2, zero_smul]
        · rw [norm_eq_zero] at h3
          have hmul := congrArg (· * (NormedSpace.exp ((σ - h) • A) * ctGramian A B₀ S h)) h3
          rw [ctGainBlock_def, Matrix.zero_mul, Matrix.mul_assoc, Matrix.mul_assoc,
            Matrix.mul_assoc, ← Matrix.mul_assoc (NormedSpace.exp (-(σ - h) • A)),
            exp_neg_smul_mul_exp_smul, Matrix.one_mul, inv_mul_ctGramian hctrl hS,
            Matrix.mul_one] at hmul
          rw [Matrix.mul_assoc (NormedSpace.exp ((-σ) • A) * B₀), hmul, Matrix.mul_zero, smul_zero]
      · exact absurd h4 (hexp_pos _).ne'
    have hgram0 : ctGramian A B₀ S h = 0 := by
      rw [ctGramian_def, Matrix.weightedControllabilityGramian_def,
        intervalIntegral.integral_congr (g := fun _ ↦ (0 : Matrix (Fin n) (Fin n) ℝ)) fun σ hσ ↦
          by rw [Set.uIcc_of_le (by linarith [hS.pos_h])] at hσ; exact hq_zero σ hσ,
        intervalIntegral.integral_zero]
    obtain ⟨u, hu⟩ := isUnit_ctGramian_of_isControllable hctrl hS
    have h10 : (1 : Matrix (Fin n) (Fin n) ℝ) = 0 := by rw [← u.mul_inv, hu, hgram0, zero_mul]
    have hdiag := congr_fun (congr_fun h10 ⟨0, hn⟩) ⟨0, hn⟩; simp at hdiag
  have hint_pos : 0 < ctCThetaIntegrand A B₀ S h 0 (3 * h) :=
    intervalIntegral.integral_pos (by linarith [hS.pos_h]) hg_cont
      (fun σ hσ ↦ hg_nn σ ⟨hσ.1.le, hσ.2⟩) hex_pos
  exact hint_pos.trans_le (le_csSup (ctCTheta_bddAbove A B₀ hS hτM)
    ⟨(3 * h, 0), ⟨⟨by linarith [hS.pos_h], le_rfl⟩, ⟨le_rfl, hτM⟩⟩, rfl⟩)

/-- **Remark 3**: `‖Θ_blk(s)‖ ≤ c_Θ ‖ΔB‖` for `s ∈ [2h, 3h]` and
`τ₀ ∈ [0, τM]`. -/
theorem norm_ctThetaBlock_le_ctCTheta {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h τM τ₀ s : ℝ}
    (hS : IsAdmissibleWeight h S) (hτ₀ : τ₀ ∈ Set.Icc 0 τM)
    (hs : s ∈ Set.Icc (2 * h) (3 * h)) :
    ‖ctThetaBlock A B₀ dB S h τ₀ s‖ ≤ ctCTheta A B₀ S h τM * ‖dB‖ := by
  have hint : IntervalIntegrable (fun σ : ℝ ↦ NormedSpace.exp ((s - σ) • A) * dB *
      (S σ • ctGainBlock A B₀ S h σ) * NormedSpace.exp ((σ - h - τ₀) • A)) volume (2 * h) s := by
    refine (continuousOn_matMul (continuousOn_matMul (continuousOn_matMul
      ((continuous_exp_smul A).comp ((continuous_const (y := s)).sub continuous_id)).continuousOn
      continuousOn_const) ((hS.continuousOn_act.mono (Set.Icc_subset_Icc_right hs.2)).smul
        (continuous_ctGainBlock A B₀ S h).continuousOn))
      ((continuous_exp_smul A).comp ((continuous_id.sub continuous_const).sub
        continuous_const)).continuousOn).intervalIntegrable_of_Icc hs.1
  have hint_c : IntervalIntegrable (fun σ : ℝ ↦ ‖NormedSpace.exp ((s - σ) • A)‖ * S σ *
      ‖ctGainBlock A B₀ S h σ‖ * ‖NormedSpace.exp ((σ - h - τ₀) • A)‖ * ‖dB‖)
      volume (2 * h) s :=
    (((continuousOn_ctThetaScalarIntegrand A B₀ hS τ₀ s).mono
      (Set.Icc_subset_Icc_right hs.2)).mul continuousOn_const).intervalIntegrable_of_Icc hs.1
  have hle_int : ‖ctThetaBlock A B₀ dB S h τ₀ s‖ ≤ ctCThetaIntegrand A B₀ S h τ₀ s * ‖dB‖ := by
    rw [ctThetaBlock_def, norm_neg, ctCThetaIntegrand_def, ← intervalIntegral.integral_mul_const]
    refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans
      (intervalIntegral.integral_mono_on hs.1 hint.norm hint_c fun σ hσ ↦ ?_)
    have hS_nn := hS.nonneg_on_act σ ⟨hσ.1, hσ.2.trans hs.2⟩
    calc
      ‖NormedSpace.exp ((s - σ) • A) * dB * (S σ • ctGainBlock A B₀ S h σ) *
          NormedSpace.exp ((σ - h - τ₀) • A)‖
        ≤ ‖NormedSpace.exp ((s - σ) • A)‖ * ‖dB‖ * ‖S σ • ctGainBlock A B₀ S h σ‖ *
            ‖NormedSpace.exp ((σ - h - τ₀) • A)‖ := l2_opNorm_mul4 _ _ _ _
      _ = ‖NormedSpace.exp ((s - σ) • A)‖ * S σ * ‖ctGainBlock A B₀ S h σ‖ *
            ‖NormedSpace.exp ((σ - h - τ₀) • A)‖ * ‖dB‖ := by
          rw [norm_smul, Real.norm_of_nonneg hS_nn]; ring
  exact hle_int.trans (mul_le_mul_of_nonneg_right
    (le_csSup (ctCTheta_bddAbove A B₀ hS (hτ₀.1.trans hτ₀.2)) ⟨(s, τ₀), ⟨hs, hτ₀⟩, rfl⟩)
    (norm_nonneg _))

/-- **Remark 3**: `‖F - F₀(τ₀)‖ ≤ c_Θ ‖ΔB‖` for `τ₀ ∈ [0, τM]`. -/
theorem norm_ctF_sub_ctF0_le {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h τM τ₀ : ℝ}
    (hS : IsAdmissibleWeight h S) (hτ₀ : τ₀ ∈ Set.Icc 0 τM) :
    ‖ctF A B₀ dB S h τ₀ - ctF0 A h τ₀‖ ≤ ctCTheta A B₀ S h τM * ‖dB‖ := by
  rw [ctF_def, ctF0_def, add_sub_cancel_left]
  exact norm_ctThetaBlock_le_ctCTheta A B₀ dB hS hτ₀ ⟨by linarith [hS.pos_h], le_rfl⟩

/-- Remark 3 uniform matrix bound $M = 1 + \sup_{\tau_0 \in [0, \tau_M]} |F_0(\tau_0)|$. -/
noncomputable def ctM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h τM : ℝ) : ℝ :=
  1 + sSup ((fun τ₀ ↦ ‖ctF0 A h τ₀‖) '' Set.Icc 0 τM)

/-- Defining equation for `ctM`. -/
theorem ctM_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h τM : ℝ) :
    ctM A h τM = 1 + sSup ((fun τ₀ ↦ ‖ctF0 A h τ₀‖) '' Set.Icc 0 τM) := by rfl

private lemma bddAbove_ctF0_Icc {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h τM : ℝ) :
    BddAbove ((fun τ₀ ↦ ‖ctF0 A h τ₀‖) '' Set.Icc 0 τM) :=
  isCompact_Icc.bddAbove_image (by
    rw [show ctF0 A h = fun τ₀ ↦ NormedSpace.exp ((3 * h) • A) *
        (1 - NormedSpace.exp ((-τ₀) • A)) from funext (ctF0_def A h)]
    exact (continuous_matMul continuous_const
      (continuous_const.sub ((continuous_exp_smul A).comp continuous_neg))).continuousOn.norm)

/-- `1 ≤ ctM A h τM`. -/
theorem one_le_ctM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h τM : ℝ) : 1 ≤ ctM A h τM := by
  rw [ctM_def]; linarith [Real.sSup_nonneg (s := (fun τ₀ ↦ ‖ctF0 A h τ₀‖) '' Set.Icc 0 τM)
    (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)]

/-- `‖ctF0 A h τ₀‖ ≤ ctM A h τM` for `τ₀ ∈ [0, τM]`. -/
theorem norm_ctF0_le_ctM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {h τM τ₀ : ℝ}
    (hτ₀ : τ₀ ∈ Set.Icc 0 τM) : ‖ctF0 A h τ₀‖ ≤ ctM A h τM := by
  rw [ctM_def]; linarith [le_csSup (bddAbove_ctF0_Icc A h τM) ⟨τ₀, hτ₀, rfl⟩]

/-- **Remark 3**: `‖ctF A B₀ dB S h τ₀‖ ≤ ctM A h τM` whenever `c_Θ ‖dB‖ ≤ 1` and `τ₀ ∈ [0, τM]`. -/
theorem norm_ctF_le_ctM {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h τM τ₀ : ℝ}
    (hS : IsAdmissibleWeight h S) (hτ₀ : τ₀ ∈ Set.Icc 0 τM)
    (hdB : ctCTheta A B₀ S h τM * ‖dB‖ ≤ 1) :
    ‖ctF A B₀ dB S h τ₀‖ ≤ ctM A h τM := by
  have h1 := norm_add_le (ctF0 A h τ₀) (ctF A B₀ dB S h τ₀ - ctF0 A h τ₀)
  rw [add_sub_cancel] at h1
  have h2 := le_csSup (bddAbove_ctF0_Icc A h τM) ⟨τ₀, hτ₀, rfl⟩
  have h3 := (norm_ctF_sub_ctF0_le A B₀ dB hS hτ₀).trans hdB
  rw [ctM_def]; linarith

private lemma pow_sub_pow_eq_sum {n : ℕ} (F F₀ : Matrix (Fin n) (Fin n) ℝ) :
    ∀ q : ℕ, F ^ q - F₀ ^ q = ∑ j ∈ Finset.range q, F ^ (q - 1 - j) * (F - F₀) * F₀ ^ j
  | 0 => by simp
  | q + 1 => by
    rw [Finset.sum_range_succ', Nat.sub_zero, pow_zero, Matrix.mul_one]
    have hshift : (∑ j ∈ Finset.range q, F ^ (q - (j + 1)) * (F - F₀) * F₀ ^ (j + 1)) =
        (∑ j ∈ Finset.range q, F ^ (q - 1 - j) * (F - F₀) * F₀ ^ j) * F₀ := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show q - (j + 1) = q - 1 - j by omega, pow_succ]
      simp only [Matrix.mul_assoc]
    rw [Nat.add_sub_cancel, hshift, ← pow_sub_pow_eq_sum F F₀ q, pow_succ, pow_succ]; noncomm_ring

/-- **Remark 3**: `‖F^q‖ ≤ q M^{q-1} c_Θ ε` under `A^q = 0`, `‖dB‖ ≤ ε`, `c_Θ ε ≤ 1`. -/
theorem ctRemark3_norm_ctF_pow_q_le {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h τM τ₀ ε : ℝ}
    (hS : IsAdmissibleWeight h S) (hA : A ^ q = 0) (hτ₀ : τ₀ ∈ Set.Icc 0 τM)
    (hdB : ‖dB‖ ≤ ε) (hε : ctCTheta A B₀ S h τM * ε ≤ 1) :
    ‖ctF A B₀ dB S h τ₀ ^ q‖ ≤ (q : ℝ) * ctM A h τM ^ (q - 1) * ctCTheta A B₀ S h τM * ε := by
  have hcΘ := ctCTheta_nonneg A B₀ τM hS
  have hε₀ : 0 ≤ ε := (norm_nonneg dB).trans hdB
  have hM0 : 0 ≤ ctM A h τM := zero_le_one.trans (one_le_ctM A h τM)
  have hF_M := norm_ctF_le_ctM A B₀ dB hS hτ₀ ((mul_le_mul_of_nonneg_left hdB hcΘ).trans hε)
  have hdiff := (norm_ctF_sub_ctF0_le A B₀ dB hS hτ₀).trans (mul_le_mul_of_nonneg_left hdB hcΘ)
  rw [← sub_zero (ctF A B₀ dB S h τ₀ ^ q), ← ctF0_pow_eq_zero h τ₀ hA, pow_sub_pow_eq_sum]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ j ∈ Finset.range q,
      ‖ctF A B₀ dB S h τ₀ ^ (q - 1 - j) * (ctF A B₀ dB S h τ₀ - ctF0 A h τ₀) *
          ctF0 A h τ₀ ^ j‖ ≤
        ctM A h τM ^ (q - 1) * (ctCTheta A B₀ S h τM * ε) := fun j hj ↦ by
    have hq1j : q - 1 - j + j = q - 1 := by have := Finset.mem_range.mp hj; omega
    have h1 := (l2_opNorm_pow_le (ctF A B₀ dB S h τ₀) (q - 1 - j)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hF_M _)
    have h2 := (l2_opNorm_pow_le (ctF0 A h τ₀) j).trans
      (pow_le_pow_left₀ (norm_nonneg _) (norm_ctF0_le_ctM A hτ₀) _)
    exact ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul h1 hdiff (norm_nonneg _) (by positivity))) h2 (norm_nonneg _)
      (by positivity))).trans_eq (by
        rw [mul_right_comm, ← pow_add, hq1j])
  calc
    ∑ j ∈ Finset.range q,
        ‖ctF A B₀ dB S h τ₀ ^ (q - 1 - j) * (ctF A B₀ dB S h τ₀ - ctF0 A h τ₀) *
            ctF0 A h τ₀ ^ j‖
      ≤ ∑ _j ∈ Finset.range q, ctM A h τM ^ (q - 1) * (ctCTheta A B₀ S h τM * ε) :=
        Finset.sum_le_sum hterm
    _ = (q : ℝ) * ctM A h τM ^ (q - 1) * ctCTheta A B₀ S h τM * ε := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- **Remark 3**: for `q ≤ l` and `‖ctF^q‖ ≤ 1`, `‖ctF^l‖ ≤ q M^{2q-2} c_Θ ε`. -/
theorem ctRemark3_norm_ctF_pow_ge_le {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h τM τ₀ ε : ℝ} {l : ℕ}
    (hS : IsAdmissibleWeight h S) (hA : A ^ q = 0) (hq1 : 1 ≤ q) (hl : q ≤ l)
    (hτ₀ : τ₀ ∈ Set.Icc 0 τM) (hdB : ‖dB‖ ≤ ε) (hε : ctCTheta A B₀ S h τM * ε ≤ 1)
    (hFq1 : ‖ctF A B₀ dB S h τ₀ ^ q‖ ≤ 1) :
    ‖ctF A B₀ dB S h τ₀ ^ l‖ ≤
      (q : ℝ) * ctM A h τM ^ (2 * q - 2) * ctCTheta A B₀ S h τM * ε := by
  have hcΘ := ctCTheta_nonneg A B₀ τM hS; have hM1 := one_le_ctM A h τM
  have hε₀ : 0 ≤ ε := (norm_nonneg dB).trans hdB
  have hM0 : 0 ≤ ctM A h τM := zero_le_one.trans hM1
  have hF_M := norm_ctF_le_ctM A B₀ dB hS hτ₀ ((mul_le_mul_of_nonneg_left hdB hcΘ).trans hε)
  let k : ℕ := l / q; let j : ℕ := l % q
  have hk1 : 1 ≤ k := (Nat.le_div_iff_mul_le hq1).mpr (by simpa using hl)
  have hj_lt : j < q := Nat.mod_lt l hq1
  have hj_le : j ≤ q - 1 := by omega
  have hk' : q + q * (k - 1) = q * k := by
    have hk_eq : k = 1 + (k - 1) := by omega
    conv_rhs => rw [hk_eq, Nat.mul_add, Nat.mul_one]
  have hdiv : l = q + q * (k - 1) + j := by
    rw [hk']; exact (Nat.div_add_mod l q).symm
  have hpow1 : ‖ctF A B₀ dB S h τ₀ ^ q‖ ≤
      (q : ℝ) * ctM A h τM ^ (q - 1) * ctCTheta A B₀ S h τM * ε :=
    ctRemark3_norm_ctF_pow_q_le B₀ dB hS hA hτ₀ hdB hε
  have hpow2 : ‖(ctF A B₀ dB S h τ₀ ^ q) ^ (k - 1)‖ ≤ 1 :=
    (l2_opNorm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hFq1)
  have hpow3 : ‖ctF A B₀ dB S h τ₀ ^ j‖ ≤ ctM A h τM ^ (q - 1) :=
    (l2_opNorm_pow_le _ _).trans
      ((pow_le_pow_left₀ (norm_nonneg _) hF_M _).trans (pow_le_pow_right₀ hM1 hj_le))
  calc
    ‖ctF A B₀ dB S h τ₀ ^ l‖
      = ‖ctF A B₀ dB S h τ₀ ^ q * (ctF A B₀ dB S h τ₀ ^ q) ^ (k - 1) *
          ctF A B₀ dB S h τ₀ ^ j‖ := by
        rw [hdiv, pow_add, pow_add, pow_mul]
    _ ≤ ‖ctF A B₀ dB S h τ₀ ^ q * (ctF A B₀ dB S h τ₀ ^ q) ^ (k - 1)‖ *
          ‖ctF A B₀ dB S h τ₀ ^ j‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖ctF A B₀ dB S h τ₀ ^ q‖ * ‖(ctF A B₀ dB S h τ₀ ^ q) ^ (k - 1)‖) *
          ‖ctF A B₀ dB S h τ₀ ^ j‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (((q : ℝ) * ctM A h τM ^ (q - 1) * ctCTheta A B₀ S h τM * ε) * 1) *
          ctM A h τM ^ (q - 1) :=
        mul_le_mul (mul_le_mul hpow1 hpow2 (norm_nonneg _) (by positivity))
          hpow3 (norm_nonneg _) (by positivity)
    _ = (q : ℝ) * ctM A h τM ^ (2 * q - 2) * ctCTheta A B₀ S h τM * ε := by
        have hqpow : ctM A h τM ^ (q - 1) * ctM A h τM ^ (q - 1) = ctM A h τM ^ (2 * q - 2) := by
          rw [← pow_add, show q - 1 + (q - 1) = 2 * q - 2 by omega]
        calc
          ((q : ℝ) * ctM A h τM ^ (q - 1) * ctCTheta A B₀ S h τM * ε * 1) *
              ctM A h τM ^ (q - 1)
            = (q : ℝ) * (ctM A h τM ^ (q - 1) * ctM A h τM ^ (q - 1)) *
                ctCTheta A B₀ S h τM * ε := by ring
          _ = (q : ℝ) * ctM A h τM ^ (2 * q - 2) * ctCTheta A B₀ S h τM * ε := by
                rw [hqpow]

/-- **Remark 3**: when `1 ≤ q` and `‖F^q‖ ≤ 1/2`, the geometric norm series is summable
with `∑' i, ‖F^i‖ ≤ 2 * ∑ j ∈ range q, M^j`. -/
theorem ctRemark3_tsum_norm_ctF_pow_le {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h τM τ₀ : ℝ}
    (hq1 : 1 ≤ q) (hS : IsAdmissibleWeight h S) (hτ₀ : τ₀ ∈ Set.Icc 0 τM)
    (hdB : ctCTheta A B₀ S h τM * ‖dB‖ ≤ 1) (hFq : ‖ctF A B₀ dB S h τ₀ ^ q‖ ≤ 1 / 2) :
    Summable (fun i : ℕ ↦ ‖ctF A B₀ dB S h τ₀ ^ i‖) ∧
      (∑' i : ℕ, ‖ctF A B₀ dB S h τ₀ ^ i‖) ≤ 2 * ∑ j ∈ Finset.range q, ctM A h τM ^ j :=
  summable_pow_of_pow_q_le_half hq1 (ctF A B₀ dB S h τ₀) (one_le_ctM A h τM)
    (norm_ctF_le_ctM A B₀ dB hS hτ₀ hdB) hFq

/-- Computable uniform upper bound $\bar{\eta}$ on `ctEta` over $\tau_0 \in [0, \tau_M]$ and
$\|\Delta B\| \le 1/c_\Theta$. -/
noncomputable def ctEtaBar {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h τM : ℝ) : ℝ :=
  sSup ((fun τ₀ ↦ ctEta A B₀ 0 S h τ₀) '' Set.Icc 0 τM) + 1

/-- Defining equation for `ctEtaBar`. -/
theorem ctEtaBar_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ)
    (S : ℝ → ℝ) (h τM : ℝ) :
    ctEtaBar A B₀ S h τM = sSup ((fun τ₀ ↦ ctEta A B₀ 0 S h τ₀) '' Set.Icc 0 τM) + 1 := by rfl

private lemma bddAbove_ctEta_zero_Icc {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h : ℝ} (τM : ℝ) (hS : IsAdmissibleWeight h S) :
    BddAbove ((fun τ₀ ↦ ctEta A B₀ 0 S h τ₀) '' Set.Icc 0 τM) := by
  let D_max : ℝ := 1 +
    (∫ s in (2 * h)..(3 * h), ‖S s • (NormedSpace.exp ((-s) • A) * B₀ * B₀ᵀ *
      NormedSpace.exp ((-s) • Aᵀ))‖) * ‖(ctGramian A B₀ S h)⁻¹‖ * Real.exp (τM * ‖A‖)
  have hint_nn : 0 ≤ ∫ s in (2 * h)..(3 * h), ‖S s • (NormedSpace.exp ((-s) • A) * B₀ * B₀ᵀ *
      NormedSpace.exp ((-s) • Aᵀ))‖ :=
    intervalIntegral.integral_nonneg (by linarith [hS.pos_h]) fun _ _ ↦ norm_nonneg _
  have hD_nn : 0 ≤ D_max := by dsimp only [D_max]; positivity
  refine ⟨Real.exp (3 * ‖A‖ * h) + Real.exp (3 * ‖A‖ * h) * D_max, ?_⟩
  rintro _ ⟨τ₀, hτ₀, rfl⟩; dsimp only; rw [ctEta_def]
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨r, hr, rfl⟩; dsimp only; rw [ctThetaBlock_zero_dB, norm_zero, add_zero]
  have hq_int : IntervalIntegrable (fun s ↦ S s • (NormedSpace.exp ((-s) • A) * B₀ * B₀ᵀ *
      NormedSpace.exp ((-s) • Aᵀ))) volume (2 * h) (3 * h) :=
    (hS.continuousOn_act.smul (continuous_matMul (continuous_matMul (continuous_matMul
      ((continuous_exp_smul A).comp continuous_neg) (continuous_const (y := B₀)))
      (continuous_const (y := B₀ᵀ))) ((continuous_exp_smul Aᵀ).comp continuous_neg)).continuousOn
      ).intervalIntegrable_of_Icc (by linarith [hS.pos_h])
  have hint_le : ‖∫ s in (2 * h)..r, S s • (NormedSpace.exp ((-s) • A) * B₀ * B₀ᵀ *
      NormedSpace.exp ((-s) • Aᵀ))‖ ≤
      ∫ s in (2 * h)..(3 * h), ‖S s • (NormedSpace.exp ((-s) • A) * B₀ * B₀ᵀ *
        NormedSpace.exp ((-s) • Aᵀ))‖ :=
    (intervalIntegral.norm_integral_le_integral_norm hr.1).trans
      (intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hq_int.norm)
  have he_τ : ‖NormedSpace.exp ((-τ₀) • A)‖ ≤ Real.exp (τM * ‖A‖) :=
    (l2_opNorm_exp_smul_le A (-τ₀)).trans (Real.exp_le_exp.mpr
      (by rw [abs_neg,
        abs_of_nonneg hτ₀.1]; exact mul_le_mul_of_nonneg_right hτ₀.2 (norm_nonneg _)))
  have hΔ : ‖ctDeltaBlock A B₀ S h τ₀ r‖ ≤ D_max := by
    rw [ctDeltaBlock_def]
    refine (norm_sub_le _ _).trans (add_le_add Matrix.l2_opNorm_one_le ?_)
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right hint_le (norm_nonneg _))) he_τ (norm_nonneg _)
      (mul_nonneg hint_nn (norm_nonneg _)))
  gcongr

/-- `1 ≤ ctEtaBar A B₀ S h τM`. -/
theorem one_le_ctEtaBar {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h τM : ℝ) : 1 ≤ ctEtaBar A B₀ S h τM := by
  rw [ctEtaBar_def]; linarith [Real.sSup_nonneg (s :=
    (fun τ₀ ↦ ctEta A B₀ 0 S h τ₀) '' Set.Icc 0 τM)
    (by rintro _ ⟨_, _, rfl⟩; exact ctEta_nonneg A B₀ 0 S h _)]

/-- **Remark 3**: `ctEta A B₀ dB S h τ₀ ≤ ctEtaBar A B₀ S h τM` whenever `τ₀ ∈ [0, τM]` and
`c_Θ ‖dB‖ ≤ 1`. -/
theorem ctEta_le_ctEtaBar {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h τM τ₀ : ℝ}
    (hS : IsAdmissibleWeight h S) (hτ₀ : τ₀ ∈ Set.Icc 0 τM)
    (hdB : ctCTheta A B₀ S h τM * ‖dB‖ ≤ 1) :
    ctEta A B₀ dB S h τ₀ ≤ ctEtaBar A B₀ S h τM := by
  have h1 : ctEta A B₀ dB S h τ₀ ≤ ctEta A B₀ 0 S h τ₀ + 1 := by
    rw [ctEta_def]
    refine Real.sSup_le ?_ (by positivity [ctEta_nonneg A B₀ 0 S h τ₀])
    rintro _ ⟨r, hr, rfl⟩
    have h0 := norm_delta_theta_le_ctEta A B₀ 0 τ₀ hS hr
    rw [ctThetaBlock_zero_dB, norm_zero, add_zero] at h0
    linarith [(norm_ctThetaBlock_le_ctCTheta A B₀ dB hS hτ₀ hr).trans hdB]
  have hsup : ctEta A B₀ 0 S h τ₀ ≤ sSup ((fun τ₀ ↦ ctEta A B₀ 0 S h τ₀) '' Set.Icc 0 τM) :=
    le_csSup (bddAbove_ctEta_zero_Icc A B₀ τM hS) ⟨τ₀, hτ₀, rfl⟩
  rw [ctEtaBar_def]; linarith

/-- Computable uniform upper bound $\bar{\alpha}_1$ on `ctAlpha1` over $\tau_0 \in [0, \tau_M]$ and
$\|\Delta B\| \le 1/c_\Theta$. -/
noncomputable def ctAlpha1Bar {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h τM : ℝ) : ℝ :=
  (∫ s in (2 * h)..(3 * h),
    ‖NormedSpace.exp ((-s) • A)‖ * (‖B₀‖ + (ctCTheta A B₀ S h τM)⁻¹) *
      ‖S s • ctGainBlock A B₀ S h s‖ * (∫ u in (0 : ℝ)..(s - h), ‖NormedSpace.exp (u • A)‖)) +
    ∫ s in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * s)

/-- Defining equation for `ctAlpha1Bar`. -/
theorem ctAlpha1Bar_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h τM : ℝ) :
    ctAlpha1Bar A B₀ S h τM =
      (∫ s in (2 * h)..(3 * h),
        ‖NormedSpace.exp ((-s) • A)‖ * (‖B₀‖ + (ctCTheta A B₀ S h τM)⁻¹) *
          ‖S s • ctGainBlock A B₀ S h s‖ *
          (∫ u in (0 : ℝ)..(s - h), ‖NormedSpace.exp (u • A)‖)) +
        ∫ s in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * s) := by rfl

/-- Strict positivity `0 < ctAlpha1Bar` for an admissible weight `S`. -/
theorem ctAlpha1Bar_pos {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h : ℝ} (τM : ℝ)
    (hS : IsAdmissibleWeight h S) : 0 < ctAlpha1Bar A B₀ S h τM := by
  have hh := hS.pos_h; have hcΘ := ctCTheta_nonneg A B₀ τM hS; rw [ctAlpha1Bar_def]
  have h1 : 0 ≤ ∫ s in (2 * h)..(3 * h),
      ‖NormedSpace.exp ((-s) • A)‖ * (‖B₀‖ + (ctCTheta A B₀ S h τM)⁻¹) *
        ‖S s • ctGainBlock A B₀ S h s‖ * (∫ u in (0 : ℝ)..(s - h), ‖NormedSpace.exp (u • A)‖) := by
    refine intervalIntegral.integral_nonneg (by linarith) fun s hs ↦ ?_
    have hi : 0 ≤ ∫ u in (0 : ℝ)..(s - h), ‖NormedSpace.exp (u • A)‖ :=
      intervalIntegral.integral_nonneg (by linarith [hs.1]) fun _ _ ↦ norm_nonneg _
    have hinv : 0 ≤ (ctCTheta A B₀ S h τM)⁻¹ := inv_nonneg.mpr hcΘ
    positivity
  have h2 : 0 < ∫ s in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * s) :=
    intervalIntegral.integral_pos (by linarith)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
      (fun _ _ ↦ (Real.exp_pos _).le) ⟨0, ⟨le_rfl, by linarith⟩, Real.exp_pos _⟩
  linarith

/-- **Remark 3**: `ctAlpha1 A B₀ (B₀ + dB) S h τ₀ ≤ ctAlpha1Bar A B₀ S h τM` whenever
`τ₀ ∈ [0, τM]`, `τM ≤ h`, and `‖dB‖ ≤ 1/c_Θ`. -/
theorem ctAlpha1_le_ctAlpha1Bar {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h τM τ₀ : ℝ}
    (hS : IsAdmissibleWeight h S) (hτ₀ : τ₀ ∈ Set.Icc 0 τM) (hh : τM ≤ h)
    (hdB : ‖dB‖ ≤ (ctCTheta A B₀ S h τM)⁻¹) :
    ctAlpha1 A B₀ (B₀ + dB) S h τ₀ ≤ ctAlpha1Bar A B₀ S h τM := by
  simpa [ctAlpha1Bar_def, sub_zero] using
    ctAlpha1_le_of_bound A B₀ dB hS hτ₀.1 (hτ₀.2.trans hh) ((norm_add_le B₀ dB).trans (by linarith))

private lemma ctRemark3_D_pos {n m q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h τM : ℝ}
    (hS : IsAdmissibleWeight h S) :
    0 < Real.exp (3 * ‖A‖ * h) *
      (2 * ctAlpha1Bar A B₀ S h τM * ctEtaBar A B₀ S h τM *
        (∑ j ∈ Finset.range q, ctM A h τM ^ j) +
        (∫ s in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * s)) + ctAlpha1Bar A B₀ S h τM) := by
  have hE3 : 0 < Real.exp (3 * ‖A‖ * h) := Real.exp_pos _
  have hα₁ := ctAlpha1Bar_pos A B₀ τM hS
  have hη1 := one_le_ctEtaBar A B₀ S h τM
  have hM1 := one_le_ctM A h τM
  have hSM : 0 ≤ ∑ j ∈ Finset.range q, ctM A h τM ^ j :=
    Finset.sum_nonneg fun _ _ ↦ pow_nonneg (by linarith) _
  have hJ0 : 0 ≤ ∫ s in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * s) :=
    intervalIntegral.integral_nonneg (by linarith [hS.pos_h]) fun _ _ ↦ (Real.exp_pos _).le
  positivity

private lemma ctRemark3_linear_bound {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (B₀ : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h τM ε f₀ : ℝ}
    (hn : 1 ≤ n) (hctrl : Matrix.IsControllable A B₀) (hS : IsAdmissibleWeight h S)
    (hA : A ^ q = 0) (hτM : 0 ≤ τM) (hh : τM ≤ h) (hε₀ : 0 ≤ ε)
    (hε_lt : ε < 1 / (2 * (q : ℝ) * ctM A h τM ^ (q - 1) * ctCTheta A B₀ S h τM))
    (hf₀_nn : 0 ≤ f₀) :
    ∀ τ₀ ∈ Set.Icc 0 τM, ∀ dB : Matrix (Fin n) (Fin m) ℝ, ‖dB‖ ≤ ε →
      ‖ctF A B₀ dB S h τ₀ ^ q‖ < 1 / 2 ∧
      Summable (fun i : ℕ ↦ ‖ctF A B₀ dB S h τ₀ ^ i‖) ∧
      ∀ l : ℕ, q ≤ l →
        ctRho A B₀ dB S h τ₀ l f₀ ≤
          ctEtaBar A B₀ S h τM * (q : ℝ) * ctM A h τM ^ (2 * q - 2) *
            ctCTheta A B₀ S h τM * ε +
          Real.exp (3 * ‖A‖ * h) *
            (2 * ctAlpha1Bar A B₀ S h τM * ctEtaBar A B₀ S h τM *
              (∑ j ∈ Finset.range q, ctM A h τM ^ j) +
              (∫ s in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * s)) +
              ctAlpha1Bar A B₀ S h τM) * f₀ := by
  have hq1 : 1 ≤ q := by
    by_contra hq0; have hq_eq : q = 0 := by omega
    rw [hq_eq, pow_zero] at hA
    have hdiag := congr_fun (congr_fun hA ⟨0, hn⟩) ⟨0, hn⟩; simp at hdiag
  set cΘ := ctCTheta A B₀ S h τM; set M := ctM A h τM
  set ηBar := ctEtaBar A B₀ S h τM; set α₁Bar := ctAlpha1Bar A B₀ S h τM
  set E3 := Real.exp (3 * ‖A‖ * h); set J0 := ∫ s in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * s)
  set S_M := ∑ j ∈ Finset.range q, M ^ j
  have hcΘ := ctCTheta_pos hn hctrl hS hτM; have hM1 := one_le_ctM A h τM
  have hη1 := one_le_ctEtaBar A B₀ S h τM; have hα₁ := ctAlpha1Bar_pos A B₀ τM hS
  have hE3 : 0 < E3 := Real.exp_pos _
  have hJ0 : 0 ≤ J0 := intervalIntegral.integral_nonneg (by linarith [hS.pos_h])
    fun _ _ ↦ (Real.exp_pos _).le
  have hSM : 0 ≤ S_M := Finset.sum_nonneg fun _ _ ↦ pow_nonneg (by linarith) _
  have hden1 : 0 < 2 * (q : ℝ) * M ^ (q - 1) * cΘ := by positivity
  have hqM_ge : (1 : ℝ) ≤ 2 * (q : ℝ) * M ^ (q - 1) := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have : (1 : ℝ) ≤ M ^ (q - 1) := one_le_pow₀ hM1
    nlinarith
  have hcΘε_lt : cΘ * ε < 1 := by
    have h1 := (lt_div_iff₀ hden1).mp hε_lt
    nlinarith [mul_le_mul_of_nonneg_right hqM_ge (mul_nonneg hcΘ.le hε₀)]
  intro τ₀ hτ₀ dB hdB
  have hcΘdB : cΘ * ‖dB‖ ≤ 1 := (mul_le_mul_of_nonneg_left hdB hcΘ.le).trans hcΘε_lt.le
  have hFq_lt : ‖ctF A B₀ dB S h τ₀ ^ q‖ < 1 / 2 := by
    have h1 := ctRemark3_norm_ctF_pow_q_le B₀ dB hS hA hτ₀ hdB hcΘε_lt.le
    have h2 := (lt_div_iff₀ hden1).mp hε_lt; linarith
  obtain ⟨hsumm, htsum⟩ := ctRemark3_tsum_norm_ctF_pow_le B₀ dB hq1 hS hτ₀ hcΘdB hFq_lt.le
  refine ⟨hFq_lt, hsumm, fun l hl ↦ ?_⟩
  have hη_le := ctEta_le_ctEtaBar A B₀ dB hS hτ₀ hcΘdB
  have hα₁_le := ctAlpha1_le_ctAlpha1Bar A B₀ dB hS hτ₀ hh
    (by rw [← one_div, le_div_iff₀ hcΘ]; linarith)
  have hFl_le := ctRemark3_norm_ctF_pow_ge_le B₀ dB hS hA hq1 hl hτ₀ hdB hcΘε_lt.le
    (hFq_lt.le.trans (by norm_num))
  have hρ₀_le : ctRho0 A B₀ dB S h τ₀ l ≤ ηBar * (q : ℝ) * M ^ (2 * q - 2) * cΘ * ε := by
    rw [ctRho0_def]
    exact (mul_le_mul hη_le hFl_le (norm_nonneg _) (by linarith)).trans_eq (by ring)
  have hsup_le : sSup (Set.range fun k : ℕ ↦
      ∑ i ∈ Finset.range k, ‖ctF A B₀ dB S h τ₀ ^ i‖ * E3) ≤ (2 * S_M) * E3 := by
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨k, rfl⟩; dsimp only; rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right ((hsumm.sum_le_tsum _ fun _ _ ↦ norm_nonneg _).trans htsum)
      hE3.le
  have hρ₁_le : ctRho1 A B₀ dB S h τ₀ ≤ E3 * (2 * α₁Bar * ηBar * S_M + J0 + α₁Bar) := by
    have ha1_nn := ctAlpha1_nonneg A B₀ (B₀ + dB) S hS.pos_h.le (hτ₀.2.trans hh)
    have heta_nn := ctEta_nonneg A B₀ dB S h τ₀
    have hsup_nn : 0 ≤ sSup (Set.range fun k : ℕ ↦
        ∑ i ∈ Finset.range k, ‖ctF A B₀ dB S h τ₀ ^ i‖ * E3) :=
      Real.sSup_nonneg <| by rintro _ ⟨k, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ by positivity
    rw [ctRho1_def]
    exact (add_le_add (add_le_add (mul_le_mul (mul_le_mul hα₁_le hη_le heta_nn (by positivity))
      hsup_le hsup_nn (by positivity)) le_rfl) (mul_le_mul_of_nonneg_left hα₁_le hE3.le)).trans_eq
      (by ring)
  rw [ctRho_def]
  exact add_le_add hρ₀_le (mul_le_mul_of_nonneg_right hρ₁_le hf₀_nn)

/-- **Remark 3**: explicit computable sufficient conditions on `ε` and `f₀`
guaranteeing `‖ctF^q‖ < 1/2`, summability of `‖ctF^i‖`, and `ctRho A B₀ dB S h τ₀ l f₀ < 1`
uniformly for all `τ₀ ∈ [0, τM]`, `‖dB‖ ≤ ε`, and `l ≥ q`. -/
theorem ctRemark3_thresholds_sufficient {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (B₀ : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h τM ε f₀ : ℝ}
    (hn : 1 ≤ n) (hctrl : Matrix.IsControllable A B₀) (hS : IsAdmissibleWeight h S)
    (hA : A ^ q = 0) (hτM : 0 ≤ τM) (hh : τM ≤ h) (hε₀ : 0 ≤ ε)
    (hε_lt : ε < min (1 / (2 * (q : ℝ) * ctM A h τM ^ (q - 1) * ctCTheta A B₀ S h τM))
      (1 / (ctEtaBar A B₀ S h τM * (q : ℝ) * ctM A h τM ^ (2 * q - 2) * ctCTheta A B₀ S h τM)))
    (hf₀_nn : 0 ≤ f₀)
    (hf₀_lt : f₀ <
      (1 - ctEtaBar A B₀ S h τM * (q : ℝ) * ctM A h τM ^ (2 * q - 2) *
          ctCTheta A B₀ S h τM * ε) /
        (Real.exp (3 * ‖A‖ * h) *
          (2 * ctAlpha1Bar A B₀ S h τM * ctEtaBar A B₀ S h τM *
            (∑ j ∈ Finset.range q, ctM A h τM ^ j) +
            (∫ s in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * s)) + ctAlpha1Bar A B₀ S h τM))) :
    ∀ τ₀ ∈ Set.Icc 0 τM, ∀ dB : Matrix (Fin n) (Fin m) ℝ, ‖dB‖ ≤ ε →
      ‖ctF A B₀ dB S h τ₀ ^ q‖ < 1 / 2 ∧
      Summable (fun i : ℕ ↦ ‖ctF A B₀ dB S h τ₀ ^ i‖) ∧
      ∀ l : ℕ, q ≤ l → ctRho A B₀ dB S h τ₀ l f₀ < 1 := by
  have hD_pos := ctRemark3_D_pos A B₀ (q := q) (τM := τM) hS
  have hlin := ctRemark3_linear_bound B₀ hn hctrl hS hA hτM hh hε₀
    (hε_lt.trans_le (min_le_left _ _)) hf₀_nn
  intro τ₀ hτ₀ dB hdB
  obtain ⟨hFq, hsumm, hρ⟩ := hlin τ₀ hτ₀ dB hdB
  refine ⟨hFq, hsumm, fun l hl ↦ ?_⟩
  linarith [hρ l hl, (lt_div_iff₀ hD_pos).mp hf₀_lt]

/-- **Remark 3 (`paper.tex:673-679`, small contraction bound)**: for any positive threshold
`δ > 0`, sufficiently small positive uncertainty bounds `ε₀ > 0` and `f₀_max > 0` enforce
`0 < ctRho A B₀ dB S h τ₀ l f₀ < δ` uniformly for all `τ₀ ∈ [0, τM]`, `‖dB‖ ≤ ε₀`,
`0 < f₀ ≤ f₀_max`, and `l ≥ q`. -/
theorem ctRemark3_exists_ctRho_lt {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (B₀ : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h τM : ℝ}
    (hn : 1 ≤ n) (hctrl : Matrix.IsControllable A B₀) (hS : IsAdmissibleWeight h S)
    (hA : A ^ q = 0) (hτM : 0 ≤ τM) (hh : τM ≤ h) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∃ f₀_max > 0,
      ∀ τ₀ ∈ Set.Icc 0 τM, ∀ (dB : Matrix (Fin n) (Fin m) ℝ) (f₀ : ℝ),
        ‖dB‖ ≤ ε₀ → 0 < f₀ → f₀ ≤ f₀_max →
          Summable (fun i : ℕ ↦ ‖ctF A B₀ dB S h τ₀ ^ i‖) ∧
          ∀ l : ℕ, q ≤ l →
            0 < ctRho A B₀ dB S h τ₀ l f₀ ∧ ctRho A B₀ dB S h τ₀ l f₀ < δ := by
  set cΘ := ctCTheta A B₀ S h τM; set M := ctM A h τM
  set ηBar := ctEtaBar A B₀ S h τM
  have hcΘ := ctCTheta_pos hn hctrl hS hτM; have hM1 := one_le_ctM A h τM
  have hη1 := one_le_ctEtaBar A B₀ S h τM
  set Kε := ηBar * (q : ℝ) * M ^ (2 * q - 2) * cΘ
  have hKε_pos : 0 < Kε := by
    have hq1 : 1 ≤ q := by
      by_contra hq0; have hq_eq : q = 0 := by omega
      rw [hq_eq, pow_zero] at hA
      have hdiag := congr_fun (congr_fun hA ⟨0, hn⟩) ⟨0, hn⟩; simp at hdiag
    positivity
  set D := Real.exp (3 * ‖A‖ * h) *
    (2 * ctAlpha1Bar A B₀ S h τM * ηBar * (∑ j ∈ Finset.range q, M ^ j) +
      (∫ s in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * s)) + ctAlpha1Bar A B₀ S h τM)
  have hD_pos : 0 < D := ctRemark3_D_pos A B₀ (q := q) (τM := τM) hS
  let ε₁ := 1 / (4 * (q : ℝ) * M ^ (q - 1) * cΘ)
  let ε₀ : ℝ := min ε₁ (δ / (3 * Kε))
  let f₀_max : ℝ := δ / (3 * D)
  have hq1 : 1 ≤ q := by
    by_contra hq0; have hq_eq : q = 0 := by omega
    rw [hq_eq, pow_zero] at hA
    have hdiag := congr_fun (congr_fun hA ⟨0, hn⟩) ⟨0, hn⟩; simp at hdiag
  have hε_lt : ε₀ < 1 / (2 * (q : ℝ) * M ^ (q - 1) * cΘ) := by
    refine (min_le_left _ _).trans_lt ?_
    dsimp only [ε₁]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : 0 < (q : ℝ) * M ^ (q - 1) * cΘ := by positivity
    linarith
  refine ⟨ε₀, lt_min (div_pos one_pos (by positivity)) (div_pos hδ (by positivity)),
    f₀_max, div_pos hδ (by positivity), fun τ₀ hτ₀ dB f₀ hdB hf₀_pos hf₀_le ↦ ?_⟩
  have hlin := ctRemark3_linear_bound B₀ hn hctrl hS hA hτM hh
    (lt_min (div_pos one_pos (by positivity)) (div_pos hδ (by positivity))).le hε_lt hf₀_pos.le
    τ₀ hτ₀ dB hdB
  have hKε_prod : Kε * ε₀ ≤ δ / 3 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hKε_pos.le).trans
      (by field_simp [hKε_pos.ne']; rfl)
  have hD_prod : D * f₀ ≤ δ / 3 :=
    (mul_le_mul_of_nonneg_left hf₀_le hD_pos.le).trans
      (by dsimp only [f₀_max]; field_simp [hD_pos.ne']; rfl)
  refine ⟨hlin.2.1, fun l hl ↦ ⟨ctRho_pos_of_pos_f0 A B₀ dB S l hS.pos_h (hτ₀.2.trans hh) hf₀_pos,
    (hlin.2.2 l hl).trans_lt (by linarith)⟩⟩

/-- **Remark 3 (`paper.tex:673-679`, `paper.tex:732-735`, right-limit convergence to zero)**:
for every `τ₀ ∈ [0, τM]`, `ctRho A B₀ dB S h τ₀ q f₀ → 0⁺` as `dB → 0` and `f₀ → 0⁺`. -/
theorem ctRemark3_ctRho_tendsto_zero {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (B₀ : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h τM τ₀ : ℝ}
    (hn : 1 ≤ n) (hctrl : Matrix.IsControllable A B₀) (hS : IsAdmissibleWeight h S)
    (hA : A ^ q = 0) (hτM : 0 ≤ τM) (hτ₀ : τ₀ ∈ Set.Icc 0 τM) (hh : τM ≤ h) :
    Tendsto (fun p : Matrix (Fin n) (Fin m) ℝ × ℝ ↦ ctRho A B₀ p.1 S h τ₀ q p.2)
      (𝓝 0 ×ˢ 𝓝[>] 0) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_, ?_⟩
  · obtain ⟨ε₀, hε₀, f₀_max, hf₀_max, hbound⟩ :=
      ctRemark3_exists_ctRho_lt B₀ hn hctrl hS hA hτM hh hδ
    have hmem : (Metric.ball (0 : Matrix (Fin n) (Fin m) ℝ) ε₀) ×ˢ Set.Ioc 0 f₀_max ∈
        𝓝 0 ×ˢ 𝓝[>] 0 :=
      Filter.prod_mem_prod (Metric.ball_mem_nhds 0 hε₀) (Ioc_mem_nhdsGT hf₀_max)
    filter_upwards [hmem] with p hp
    have hdB : ‖p.1‖ ≤ ε₀ := by
      simpa [dist_zero_right] using (Metric.mem_ball.mp hp.1).le
    obtain ⟨hpos, hlt⟩ := (hbound τ₀ hτ₀ p.1 p.2 hdB hp.2.1 hp.2.2).2 q le_rfl
    simpa [Real.dist_eq, abs_of_pos hpos] using hlt
  · have hmem : (Set.univ : Set (Matrix (Fin n) (Fin m) ℝ)) ×ˢ Set.Ioi (0 : ℝ) ∈
        𝓝 0 ×ˢ 𝓝[>] 0 :=
      Filter.prod_mem_prod Filter.univ_mem self_mem_nhdsWithin
    filter_upwards [hmem] with p hp
    exact ctRho_pos_of_pos_f0 A B₀ p.1 S q hS.pos_h (hτ₀.2.trans hh) hp.2

/-- **Remark 3 & Theorem 2 almost fixed-time decay-rate divergence (`paper.tex:673-679`,
`paper.tex:732-735`)**: for any target decay rate `R : ℝ`, sufficiently small positive uncertainty
bounds `ε₀ > 0` and `f₀_max > 0` ensure uniformly for all `τ₀ ∈ [0, τM]`, `‖dB‖ ≤ ε₀`, and
`0 < f₀ ≤ f₀_max` that `0 < ctRho A B₀ dB S h τ₀ q f₀ < 1` and
`R ≤ -Real.log (ctRho A B₀ dB S h τ₀ q f₀) / (3 * ((q : ℝ) + 1) * h)`. -/
theorem ctRemark3_decay_rate_tendsto_atTop {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (B₀ : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h τM : ℝ}
    (hn : 1 ≤ n) (hctrl : Matrix.IsControllable A B₀) (hS : IsAdmissibleWeight h S)
    (hA : A ^ q = 0) (hτM : 0 ≤ τM) (hh : τM ≤ h) (R : ℝ) :
    ∃ ε₀ > 0, ∃ f₀_max > 0,
      ∀ τ₀ ∈ Set.Icc 0 τM, ∀ (dB : Matrix (Fin n) (Fin m) ℝ) (f₀ : ℝ),
        ‖dB‖ ≤ ε₀ → 0 < f₀ → f₀ ≤ f₀_max →
          0 < ctRho A B₀ dB S h τ₀ q f₀ ∧
          ctRho A B₀ dB S h τ₀ q f₀ < 1 ∧
          R ≤ -Real.log (ctRho A B₀ dB S h τ₀ q f₀) / (3 * ((q : ℝ) + 1) * h) := by
  have hq1 : 1 ≤ q := by
    by_contra hq0; have hq_eq : q = 0 := by omega
    rw [hq_eq, pow_zero] at hA
    have hdiag := congr_fun (congr_fun hA ⟨0, hn⟩) ⟨0, hn⟩; simp at hdiag
  set cΘ := ctCTheta A B₀ S h τM; set M := ctM A h τM
  set ηBar := ctEtaBar A B₀ S h τM
  have hcΘ := ctCTheta_pos hn hctrl hS hτM; have hM1 := one_le_ctM A h τM
  have hη1 := one_le_ctEtaBar A B₀ S h τM
  let W : ℝ := 3 * ((q : ℝ) + 1) * h
  have hW_pos : 0 < W := by have := hS.pos_h; dsimp only [W]; positivity
  let target : ℝ := Real.exp (-max R 1 * W)
  have htarget_pos : 0 < target := Real.exp_pos _
  have htarget_lt_one : target < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [le_max_right R 1])
  set Kε := ηBar * (q : ℝ) * M ^ (2 * q - 2) * cΘ
  have hKε_pos : 0 < Kε := by positivity
  set D := Real.exp (3 * ‖A‖ * h) *
    (2 * ctAlpha1Bar A B₀ S h τM * ηBar * (∑ j ∈ Finset.range q, M ^ j) +
      (∫ s in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * s)) + ctAlpha1Bar A B₀ S h τM)
  have hD_pos : 0 < D := ctRemark3_D_pos A B₀ (q := q) (τM := τM) hS
  let ε₁ := 1 / (4 * (q : ℝ) * M ^ (q - 1) * cΘ)
  let ε₀ : ℝ := min ε₁ (target / (2 * Kε))
  let f₀_max : ℝ := target / (2 * D)
  have hε_lt : ε₀ < 1 / (2 * (q : ℝ) * M ^ (q - 1) * cΘ) := by
    refine (min_le_left _ _).trans_lt ?_
    dsimp only [ε₁]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : 0 < (q : ℝ) * M ^ (q - 1) * cΘ := by positivity
    linarith
  refine ⟨ε₀, lt_min (div_pos one_pos (by positivity)) (div_pos htarget_pos (by positivity)),
    f₀_max, div_pos htarget_pos (by positivity), fun τ₀ hτ₀ dB f₀ hdB hf₀_pos hf₀_le ↦ ?_⟩
  have hlin := ctRemark3_linear_bound B₀ hn hctrl hS hA hτM hh
    (lt_min (div_pos one_pos (by positivity)) (div_pos htarget_pos (by positivity))).le
    hε_lt hf₀_pos.le τ₀ hτ₀ dB hdB
  have hρ_pos := ctRho_pos_of_pos_f0 A B₀ dB S q hS.pos_h (hτ₀.2.trans hh) hf₀_pos
  have hKε_prod : Kε * ε₀ ≤ target / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hKε_pos.le).trans
      (by field_simp [hKε_pos.ne']; rfl)
  have hD_prod : D * f₀ ≤ target / 2 :=
    (mul_le_mul_of_nonneg_left hf₀_le hD_pos.le).trans
      (by dsimp only [f₀_max]; field_simp [hD_pos.ne']; rfl)
  have hρ_le_target : ctRho A B₀ dB S h τ₀ q f₀ ≤ target :=
    (hlin.2.2 q le_rfl).trans (by linarith)
  have hlog : Real.log (ctRho A B₀ dB S h τ₀ q f₀) ≤ -max R 1 * W :=
    (Real.log_le_log hρ_pos hρ_le_target).trans_eq (Real.log_exp _)
  refine ⟨hρ_pos, hρ_le_target.trans_lt htarget_lt_one, ?_⟩
  rw [le_div_iff₀ hW_pos]; dsimp only [W] at hlog ⊢; nlinarith [le_max_left R 1]

/-- **Remark 3 & Theorem 2 (`Filter.Tendsto` form)**: for every `τ₀ ∈ [0, τM]`, the exponential
decay rate `-Real.log (ctRho A B₀ dB S h τ₀ q f₀) / (3 * ((q : ℝ) + 1) * h)` tends to `+∞` as
`dB → 0` and `f₀ → 0⁺`. -/
theorem ctRemark3_rate_tendsto_atTop {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (B₀ : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h τM τ₀ : ℝ}
    (hn : 1 ≤ n) (hctrl : Matrix.IsControllable A B₀) (hS : IsAdmissibleWeight h S)
    (hA : A ^ q = 0) (hτM : 0 ≤ τM) (hτ₀ : τ₀ ∈ Set.Icc 0 τM) (hh : τM ≤ h) :
    Tendsto (fun p : Matrix (Fin n) (Fin m) ℝ × ℝ ↦
        -Real.log (ctRho A B₀ p.1 S h τ₀ q p.2) / (3 * ((q : ℝ) + 1) * h))
      (𝓝 0 ×ˢ 𝓝[>] 0) atTop := by
  rw [tendsto_atTop]
  intro R
  obtain ⟨ε₀, hε₀, f₀_max, hf₀_max, hrate⟩ :=
    ctRemark3_decay_rate_tendsto_atTop B₀ hn hctrl hS hA hτM hh R
  have hmem : (Metric.ball (0 : Matrix (Fin n) (Fin m) ℝ) ε₀) ×ˢ Set.Ioc 0 f₀_max ∈
      𝓝 0 ×ˢ 𝓝[>] 0 :=
    Filter.prod_mem_prod (Metric.ball_mem_nhds 0 hε₀) (Ioc_mem_nhdsGT hf₀_max)
  filter_upwards [hmem] with p hp
  have hdB : ‖p.1‖ ≤ ε₀ := by
    simpa [dist_zero_right] using (Metric.mem_ball.mp hp.1).le
  exact (hrate τ₀ hτ₀ p.1 p.2 hdB hp.2.1 hp.2.2).2.2

end Remark3Thresholds

end Papers.arxiv_2607_24595
