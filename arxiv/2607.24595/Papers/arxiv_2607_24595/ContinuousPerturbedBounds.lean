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
public import Papers.arxiv_2607_24595.ContinuousRemark3Bounds

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Perturbed Continuous-Time Delay Stabilization: Appendix A1 and Contraction Bounds

Formalization of Appendix A1 integral/trajectory bounds (`\label{the_4}`,
`paper.tex:1797-1939`) for `arXiv:2607.24595v3` (*Fixed-time stabilization of systems with
nilpotent matrices in the presence of large unknown delays*), parameterized by an admissible
weighting function `S : ℝ → ℝ` and nilpotency index `q : ℕ`, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Section 2.2 Remark 3 thresholds are imported and
re-exported from `Papers.arxiv_2607_24595.ContinuousRemark3Bounds`.

## Main declarations

* **Appendix A1 integral equations and period bounds**:
  `Papers.arxiv_2607_24595.ctSol_eq_on_wait`, `Papers.arxiv_2607_24595.ctPiW`,
  `Papers.arxiv_2607_24595.norm_waitIntegral_le`, `Papers.arxiv_2607_24595.ctActKernel`,
  `Papers.arxiv_2607_24595.integral_norm_ctActKernel_mul_le`,
  `Papers.arxiv_2607_24595.integral_norm_ctActKernel_le`,
  `Papers.arxiv_2607_24595.intervalIntegrable_zero_control_wait`,
  `Papers.arxiv_2607_24595.ctSol_eq_on_act`,
  `Papers.arxiv_2607_24595.ctSol_period_step`,
  `Papers.arxiv_2607_24595.ctSol_period_pow_eq`,
  `Papers.arxiv_2607_24595.norm_ctSol_period_le`,
  `Papers.arxiv_2607_24595.ctRho_deltaGain_combine`,
  `Papers.arxiv_2607_24595.norm_ctSol_le_origin_of_bounds`, and
  `Papers.arxiv_2607_24595.norm_ctSol_le_origin`.
* **Theorem 2 moving-window restart (`paper.tex:1906-1915`)**:
  `Papers.arxiv_2607_24595.bddAbove_ctF_pow_of_ctRho_lt_one`,
  `Papers.arxiv_2607_24595.bddAbove_ctF_pow_of_zero_dB`,
  `Papers.arxiv_2607_24595.isCtSol_shift_three_mul`,
  `Papers.arxiv_2607_24595.norm_ctSol_delay_contraction_window_of_bounds`, and
  `Papers.arxiv_2607_24595.norm_ctSol_delay_contraction_window`.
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

private lemma uIcc_subset_uIcc_of_le {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hca : c ≤ a) (hbd : b ≤ d) : Set.uIcc a b ⊆ Set.uIcc c d := by
  rw [Set.uIcc_of_le hab, Set.uIcc_of_le hcd]; exact Set.Icc_subset_Icc hca hbd

private lemma intervalIntegrable_exp_sub_matMulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {g : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ} (c : ℝ)
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun s ↦ matMulVec (NormedSpace.exp ((c - s) • A)) (g s)) volume a b :=
  intervalIntegrable_continuousOn_matMulVec
    ((continuous_exp_smul A).comp ((continuous_const (y := c)).sub continuous_id)).continuousOn hg

private lemma intervalIntegrable_shift_sub_const {n : ℕ}
    {w : ℝ → EuclideanSpace ℝ (Fin n)} {a b c : ℝ} (hab : a ≤ b) (hac : 0 ≤ a - c)
    (hw : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w volume 0 s) :
    IntervalIntegrable (fun s ↦ w (s - c)) volume a b := by
  simpa [sub_eq_add_neg] using
    ((hw (a - c) hac).symm.trans (hw (b - c) (by linarith))).comp_add_right (-c)

section AppendixA1Bounds

private noncomputable def evalAtVecCLM {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ( { toFun := fun M ↦ matMulVec M v
      map_add' := fun M₁ M₂ ↦ add_matMulVec M₁ M₂ v
      map_smul' := fun c M ↦ smul_matMulVec c M v } :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).toContinuousLinearMap

private lemma matMulVec_integral {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) {a b : ℝ} (hM : IntervalIntegrable M volume a b) :
    matMulVec (∫ s in a..b, M s) v = ∫ s in a..b, matMulVec (M s) v := by
  simpa [evalAtVecCLM] using ((evalAtVecCLM v).intervalIntegral_comp_comm hM).symm

/-- **Appendix A1 (wait-phase integral equation)**: on `[3lh, (3l+2)h]`, `ctControl` vanishes
and `x` satisfies
`x(t) = e^{A(t - 3lh)} x(3lh) + ∫_{3lh}^t e^{A(t - s)} (f(s, x(s)) + w₁(s)) ds`. -/
theorem ctSol_eq_on_wait {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ B : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h : ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsCtSol A B (ctControl A B₀ S h y) f w₁ x) (hh : 0 < h) (l : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc (((3 * l : ℕ) : ℝ) * h) (((3 * l + 2 : ℕ) : ℝ) * h)) :
    x t = matMulVec (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A)) (x (((3 * l : ℕ) : ℝ) * h)) +
      ∫ s in (((3 * l : ℕ) : ℝ) * h)..t,
        matMulVec (NormedSpace.exp ((t - s) • A)) (f s (x s) + w₁ s) := by
  let t₀ : ℝ := ((3 * l : ℕ) : ℝ) * h; let a : ℝ := ((3 * l + 2 : ℕ) : ℝ) * h
  have ht₀_nonneg : 0 ≤ t₀ := mul_nonneg (Nat.cast_nonneg _) hh.le
  have ht₀a : t₀ ≤ a := by dsimp only [t₀, a]; push_cast; linarith
  have hu_zero : ∀ s ∈ Set.Icc t₀ a, matMulVec B (ctControl A B₀ S h y s) = 0 := fun s hs ↦ by
    rw [ctControl_eq_zero_of_mem_Icc A B₀ S y hh hs, matMulVec_zero]
  have hu_cont : ContinuousOn (fun s ↦ matMulVec B (ctControl A B₀ S h y s)) (Set.uIcc t₀ a) := by
    rw [Set.uIcc_of_le ht₀a]; exact continuousOn_const.congr fun s hs ↦ hu_zero s hs
  have hvoc := hx.eq_variationOfConstants_forced ht₀_nonneg ht₀a hu_cont.intervalIntegrable t ht
  have hmid : (∫ s in t₀..t,
      matMulVec (NormedSpace.exp ((t - s) • A)) (matMulVec B (ctControl A B₀ S h y s))) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : EuclideanSpace ℝ (Fin n))) fun s hs ↦ ?_,
      intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le ht.1] at hs; rw [hu_zero s ⟨hs.1, hs.2.trans ht.2⟩, matMulVec_zero]
  rw [hvoc, hmid, add_zero, show t - t₀ = t - 3 * (l : ℝ) * h by dsimp only [t₀]; push_cast; ring]

/-- Disturbance and nonlinearity forcing block $\Pi_w(t)$ in Appendix A1. -/
noncomputable def ctPiW {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ B : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h τ₀ : ℝ) (l : ℕ)
    (lam1 w₂ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  let t₀ : ℝ := ((3 * l : ℕ) : ℝ) * h; let a : ℝ := ((3 * l + 2 : ℕ) : ℝ) * h;
  -(∫ s in a..t,
      matMulVec (NormedSpace.exp ((t₀ - s) • A) * B *
        (S s • ctGainBlock A B₀ S h (s - t₀))) (w₂ (s - h))) +
    (∫ s in t₀..t, matMulVec (NormedSpace.exp ((t₀ - s) • A)) (lam1 s)) -
    (∫ s in a..t,
      matMulVec (NormedSpace.exp ((t₀ - s) • A) * B *
        (S s • ctGainBlock A B₀ S h (s - t₀)))
        (∫ r in t₀..(s - h - τ₀), matMulVec (NormedSpace.exp ((s - h - τ₀ - r) • A)) (lam1 r)))

/-- Defining equation for `ctPiW`. -/
theorem ctPiW_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B₀ B : Matrix (Fin n) (Fin m) ℝ)
    (S : ℝ → ℝ) (h τ₀ : ℝ) (l : ℕ) (lam1 w₂ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ctPiW A B₀ B S h τ₀ l lam1 w₂ t =
      let t₀ : ℝ := ((3 * l : ℕ) : ℝ) * h; let a : ℝ := ((3 * l + 2 : ℕ) : ℝ) * h;
      -(∫ s in a..t,
          matMulVec (NormedSpace.exp ((t₀ - s) • A) * B *
            (S s • ctGainBlock A B₀ S h (s - t₀))) (w₂ (s - h))) +
        (∫ s in t₀..t, matMulVec (NormedSpace.exp ((t₀ - s) • A)) (lam1 s)) -
        (∫ s in a..t,
          matMulVec (NormedSpace.exp ((t₀ - s) • A) * B *
            (S s • ctGainBlock A B₀ S h (s - t₀)))
            (∫ r in t₀..(s - h - τ₀),
              matMulVec (NormedSpace.exp ((s - h - τ₀ - r) • A)) (lam1 r))) := by rfl

private lemma continuousOn_intervalIntegral_primitive {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    ContinuousOn (fun u ↦ ∫ r in a..u, f r) (Set.Icc a b) := by
  refine (intervalIntegral.continuousOn_primitive_Icc
    (hf.1.congr_set_ae MeasureTheory.Ioc_ae_eq_Icc.symm)).congr fun u hu ↦ ?_
  dsimp only; rw [intervalIntegral.integral_of_le hu.1, integral_Icc_eq_integral_Ioc]

private lemma norm_exp_forcing_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {t₀ t t_ref lam1Max : ℝ} {lam1 : ℝ → EuclideanSpace ℝ (Fin n)} (ht₀t : t₀ ≤ t)
    (hlam1_bound : ∀ s ∈ Set.Icc t₀ t, ‖lam1 s‖ ≤ lam1Max)
    (hlam1_int : IntervalIntegrable lam1 volume t₀ t) :
    ‖∫ s in t₀..t, matMulVec (NormedSpace.exp ((t_ref - s) • A)) (lam1 s)‖ ≤
      (∫ s in t₀..t, Real.exp (‖A‖ * |t_ref - s|)) * lam1Max := by
  have hint := intervalIntegrable_exp_sub_matMulVec A t_ref hlam1_int
  have hcont : Continuous fun s : ℝ ↦ Real.exp (‖A‖ * |t_ref - s|) :=
    Real.continuous_exp.comp (continuous_const.mul ((continuous_const (y := t_ref)).sub
      continuous_id).abs)
  refine (intervalIntegral.norm_integral_le_integral_norm ht₀t).trans ?_
  rw [← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on ht₀t hint.norm
    ((hcont.mul continuous_const).intervalIntegrable t₀ t) fun s hs ↦ ?_
  have he : ‖NormedSpace.exp ((t_ref - s) • A)‖ ≤ Real.exp (‖A‖ * |t_ref - s|) :=
    (l2_opNorm_exp_smul_le A (t_ref - s)).trans (Real.exp_le_exp.mpr (by rw [mul_comm]))
  exact (norm_matMulVec_le _ _).trans
    (mul_le_mul he (hlam1_bound s hs) (norm_nonneg _) (Real.exp_pos _).le)

/-- Integral norm bound on `∫_{t₀}^t exp((t₀ - s) A) lam1(s) ds` when `t₀ ≤ t ≤ t₀ + 3h`. -/
theorem norm_waitIntegral_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {h t₀ t lam1Max : ℝ} {lam1 : ℝ → EuclideanSpace ℝ (Fin n)}
    (ht₀t : t₀ ≤ t) (htb : t ≤ t₀ + 3 * h) (hΛ₁ : 0 ≤ lam1Max)
    (hlam1_bound : ∀ s ∈ Set.Icc t₀ t, ‖lam1 s‖ ≤ lam1Max)
    (hlam1_int : IntervalIntegrable lam1 volume t₀ t) :
    ‖∫ s in t₀..t, matMulVec (NormedSpace.exp ((t₀ - s) • A)) (lam1 s)‖ ≤
      (∫ σ in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * σ)) * lam1Max := by
  refine (norm_exp_forcing_le A ht₀t hlam1_bound hlam1_int).trans
    (mul_le_mul_of_nonneg_right ?_ hΛ₁)
  rw [intervalIntegral.integral_congr (g := fun s ↦ Real.exp (‖A‖ * (s - t₀))) fun s hs ↦ by
      rw [Set.uIcc_of_le ht₀t] at hs; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.1)],
    ← show (∫ s in t₀..(t₀ + 3 * h), Real.exp (‖A‖ * (s - t₀))) =
        ∫ σ in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * σ) by
      rw [intervalIntegral.integral_comp_sub_right (fun s ↦ Real.exp (‖A‖ * s)) t₀,
        sub_self, add_sub_cancel_left]]
  exact intervalIntegral.integral_mono_interval le_rfl ht₀t htb
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub
      continuous_const))).intervalIntegrable t₀ (t₀ + 3 * h))

private lemma norm_waitIntegral_end_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {h t₀ t lam1Max : ℝ} {lam1 : ℝ → EuclideanSpace ℝ (Fin n)}
    (ht₀t : t₀ ≤ t) (htb : t ≤ t₀ + 3 * h) (hΛ₁ : 0 ≤ lam1Max)
    (hlam1_bound : ∀ s ∈ Set.Icc t₀ t, ‖lam1 s‖ ≤ lam1Max)
    (hlam1_int : IntervalIntegrable lam1 volume t₀ t) :
    ‖∫ s in t₀..t, matMulVec (NormedSpace.exp ((t - s) • A)) (lam1 s)‖ ≤
      (∫ σ in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * σ)) * lam1Max := by
  refine (norm_exp_forcing_le A ht₀t hlam1_bound hlam1_int).trans
    (mul_le_mul_of_nonneg_right ?_ hΛ₁)
  rw [intervalIntegral.integral_congr (g := fun s ↦ Real.exp (‖A‖ * (t - s))) fun s hs ↦ by
      rw [Set.uIcc_of_le ht₀t] at hs; rw [abs_of_nonneg (sub_nonneg.mpr hs.2)],
    ← show (∫ s in (t - 3 * h)..t, Real.exp (‖A‖ * (t - s))) =
        ∫ σ in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * σ) by
      rw [intervalIntegral.integral_comp_sub_left (fun σ ↦ Real.exp (‖A‖ * σ)) t,
        sub_self, sub_sub_cancel]]
  exact intervalIntegral.integral_mono_interval (by linarith) ht₀t le_rfl
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    ((Real.continuous_exp.comp (continuous_const.mul ((continuous_const (y := t)).sub
      continuous_id))).intervalIntegrable (t - 3 * h) t)

private lemma ctDoubleLam1_intervalIntegrable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} {lam1 : ℝ → EuclideanSpace ℝ (Fin n)}
    {t₀ a b t τ₀ h : ℝ} (hM : ContinuousOn M (Set.Icc a b)) (ht₀a : t₀ ≤ a) (hab : a ≤ b)
    (ht : t ∈ Set.Icc a b) (ha_lo : t₀ ≤ a - h - τ₀) (hb_hi : b - h - τ₀ ≤ b)
    (hlam1 : IntervalIntegrable lam1 volume t₀ b) :
    IntervalIntegrable
      (fun s ↦ matMulVec (M s)
        (∫ r in t₀..(s - h - τ₀), matMulVec (NormedSpace.exp ((s - h - τ₀ - r) • A)) (lam1 r)))
      volume a t := by
  have hexp_int : IntervalIntegrable
      (fun r ↦ matMulVec (NormedSpace.exp ((-r) • A)) (lam1 r)) volume t₀ b :=
    intervalIntegrable_continuousOn_matMulVec
      ((continuous_exp_smul A).comp continuous_neg).continuousOn hlam1
  have hmaps : Set.MapsTo (fun s : ℝ ↦ s - h - τ₀) (Set.Icc a b) (Set.Icc t₀ b) :=
    fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsh_cont : ContinuousOn (fun s : ℝ ↦ s - h - τ₀) (Set.Icc a b) :=
    (continuousOn_id.sub continuousOn_const).sub continuousOn_const
  have hcont : ContinuousOn (fun s ↦ matMulVec (M s)
      (∫ r in t₀..(s - h - τ₀), matMulVec (NormedSpace.exp ((s - h - τ₀ - r) • A)) (lam1 r)))
      (Set.Icc a b) :=
    ContinuousOn.congr (continuous_matMulVec_uncurry.comp_continuousOn (hM.prodMk
      (continuous_matMulVec_uncurry.comp_continuousOn
        (((continuous_exp_smul A).continuousOn.comp hsh_cont (Set.mapsTo_univ _ _)).prodMk
          ((continuousOn_intervalIntegral_primitive hexp_int).comp hsh_cont hmaps)))))
      fun s hs ↦ by
        have hs_mem := hmaps hs
        dsimp only [Function.comp_def]
        rw [matMulVec_intervalIntegral (NormedSpace.exp ((s - h - τ₀) • A)) (hexp_int.mono_set
          (uIcc_subset_uIcc_of_le hs_mem.1 (ht₀a.trans hab) le_rfl hs_mem.2))]
        congr 1; refine intervalIntegral.integral_congr fun r _ ↦ ?_
        rw [matMulVec_matMulVec, ← exp_smul_add, sub_eq_add_neg]
  exact (hcont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1

/-- Active-phase matrix kernel `exp((t₀ - s) A) B (S(s) K_gain(s - t₀))`. -/
noncomputable def ctActKernel {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ B : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h t₀ s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  NormedSpace.exp ((t₀ - s) • A) * B * (S s • ctGainBlock A B₀ S h (s - t₀))

/-- Defining equation for `ctActKernel`. -/
theorem ctActKernel_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ B : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h t₀ s : ℝ) :
    ctActKernel A B₀ B S h t₀ s =
      NormedSpace.exp ((t₀ - s) • A) * B * (S s • ctGainBlock A B₀ S h (s - t₀)) := by rfl

/-- Continuity of the active-phase kernel `ctActKernel A B₀ B S h t₀` on `[0, ∞)`. -/
theorem continuousOn_ctActKernel {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ B : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h : ℝ} (t₀ : ℝ)
    (hS : IsAdmissibleWeight h S) :
    ContinuousOn (ctActKernel A B₀ B S h t₀) (Set.Ici 0) :=
  continuousOn_matMul
    (continuousOn_matMul ((continuous_exp_smul A).comp (continuous_const.sub
      continuous_id)).continuousOn continuousOn_const)
    (hS.continuousOn.smul ((continuous_ctGainBlock A B₀ S h).comp
      (continuous_id.sub continuous_const)).continuousOn)

private lemma norm_ctActKernel_shift {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ B : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h : ℝ}
    (hS : IsAdmissibleWeight h S) (l : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) :
    ‖ctActKernel A B₀ B S h (((3 * l : ℕ) : ℝ) * h) (σ + ((3 * l : ℕ) : ℝ) * h)‖ =
      ‖NormedSpace.exp ((-σ) • A) * B * (S σ • ctGainBlock A B₀ S h σ)‖ := by
  dsimp only [ctActKernel]
  rw [sub_add_cancel_right, add_sub_cancel_right,
    show σ + ((3 * l : ℕ) : ℝ) * h = σ + 3 * (l : ℝ) * h by push_cast; ring,
    hS.add_three_mul l hσ]

/-- Weighted active-phase integral bound shifting `[(3l+2)h, t]` to `[2h, 3h]`. -/
theorem integral_norm_ctActKernel_mul_le {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ B : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h t : ℝ} (l : ℕ) {g : ℝ → ℝ}
    (hS : IsAdmissibleWeight h S)
    (ht : t ∈ Set.Icc (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h))
    (hg_cont : Continuous g) (hg_nonneg : ∀ s, (((3 * l + 2 : ℕ) : ℝ) * h) ≤ s → 0 ≤ g s) :
    (∫ s in (((3 * l + 2 : ℕ) : ℝ) * h)..t,
      ‖ctActKernel A B₀ B S h (((3 * l : ℕ) : ℝ) * h) s‖ * g s) ≤
    ∫ σ in (2 * h)..(3 * h),
      ‖NormedSpace.exp ((-σ) • A) * B * (S σ • ctGainBlock A B₀ S h σ)‖ *
        g (σ + ((3 * l : ℕ) : ℝ) * h) := by
  have hh := hS.pos_h; let t₀ : ℝ := ((3 * l : ℕ) : ℝ) * h
  let a : ℝ := ((3 * l + 2 : ℕ) : ℝ) * h; let b : ℝ := ((3 * l + 3 : ℕ) : ℝ) * h
  have hab : a ≤ b := by dsimp only [a, b]; push_cast; linarith
  have hcont : ContinuousOn (fun s ↦ ‖ctActKernel A B₀ B S h t₀ s‖ * g s) (Set.Icc a b) :=
    ((continuousOn_ctActKernel A B₀ B t₀ hS).mono fun _ (hs : _ ∈ Set.Icc a b) ↦
      (mul_nonneg (Nat.cast_nonneg _) hh.le).trans hs.1).norm.mul hg_cont.continuousOn
  refine (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
      mul_nonneg (norm_nonneg _) (hg_nonneg s hs.1.le))
    (hcont.intervalIntegrable_of_Icc hab)).trans_eq ?_
  rw [show (((3 * l + 2 : ℕ) : ℝ) * h) = 2 * h + t₀ by dsimp only [t₀]; push_cast; ring,
    show (((3 * l + 3 : ℕ) : ℝ) * h) = 3 * h + t₀ by dsimp only [t₀]; push_cast; ring,
    ← intervalIntegral.integral_comp_add_right
      (fun s ↦ ‖ctActKernel A B₀ B S h t₀ s‖ * g s) t₀]
  refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
  rw [Set.uIcc_of_le (by linarith)] at hσ
  rw [norm_ctActKernel_shift A B₀ B hS l (by linarith [hσ.1])]

/-- Active-phase kernel integral bound `∫_{(3l+2)h}^t ‖ctActKernel ... s‖ ds ≤ ctAlpha2`. -/
theorem integral_norm_ctActKernel_le {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ B : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h t : ℝ} (l : ℕ)
    (hS : IsAdmissibleWeight h S)
    (ht : t ∈ Set.Icc (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h)) :
    (∫ s in (((3 * l + 2 : ℕ) : ℝ) * h)..t,
      ‖ctActKernel A B₀ B S h (((3 * l : ℕ) : ℝ) * h) s‖) ≤ ctAlpha2 A B₀ B S h := by
  simpa [ctAlpha2_def] using
    integral_norm_ctActKernel_mul_le A B₀ B l (g := fun _ ↦ 1) hS ht continuous_const
      (fun _ _ ↦ zero_le_one)

private lemma norm_ctPiW_le {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ B : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h τ₀ lam1Max w₂Max t : ℝ} (l : ℕ)
    {lam1 w₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hS : IsAdmissibleWeight h S) (hτ₀ : 0 ≤ τ₀) (hτh : τ₀ ≤ h)
    (ht : t ∈ Set.Icc (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h))
    (hΛ₁ : 0 ≤ lam1Max) (hw₂_nonneg : 0 ≤ w₂Max)
    (hlam1_bound : ∀ s ∈ Set.Icc (((3 * l : ℕ) : ℝ) * h) t, ‖lam1 s‖ ≤ lam1Max)
    (hw₂_bound : ∀ s ∈ Set.Icc (((3 * l : ℕ) : ℝ) * h) t, ‖w₂ s‖ ≤ w₂Max)
    (hlam1_int : IntervalIntegrable lam1 volume (((3 * l : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h))
    (hw₂_int : IntervalIntegrable (fun s ↦ w₂ (s - h)) volume
      (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h)) :
    ‖ctPiW A B₀ B S h τ₀ l lam1 w₂ t‖ ≤
      ctAlpha1 A B₀ B S h τ₀ * lam1Max + ctAlpha2 A B₀ B S h * w₂Max := by
  have hh := hS.pos_h; let t₀ : ℝ := ((3 * l : ℕ) : ℝ) * h
  let a : ℝ := ((3 * l + 2 : ℕ) : ℝ) * h; let b : ℝ := ((3 * l + 3 : ℕ) : ℝ) * h
  let M := ctActKernel A B₀ B S h t₀
  have ht₀a : t₀ ≤ a := by dsimp only [t₀, a]; push_cast; linarith
  have hab : a ≤ b := by dsimp only [a, b]; push_cast; linarith
  have hM_cont : ContinuousOn M (Set.Icc a b) := (continuousOn_ctActKernel A B₀ B t₀ hS).mono
    fun _ hs ↦ (mul_nonneg (Nat.cast_nonneg _) hh.le).trans hs.1
  have ht₀t : t₀ ≤ t := ht₀a.trans ht.1
  have hb_eq : b = 3 * h + t₀ := by dsimp only [b, t₀]; push_cast; ring
  have ha_lo : t₀ ≤ a - h - τ₀ := by
    have : a - h - h = t₀ := by dsimp only [a, t₀]; push_cast; ring
    linarith
  have hterm1 : ‖-(∫ s in a..t, matMulVec (M s) (w₂ (s - h)))‖ ≤ ctAlpha2 A B₀ B S h * w₂Max := by
    rw [norm_neg]
    have h2 : (∫ s in a..t, ‖matMulVec (M s) (w₂ (s - h))‖) ≤ (∫ s in a..t, ‖M s‖) * w₂Max := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_mono_on ht.1
        ((intervalIntegrable_continuousOn_matMulVec (hM_cont.mono (by
          rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2)) (hw₂_int.mono_set
            (uIcc_subset_uIcc_of_le ht.1 hab le_rfl ht.2))).norm)
        (((hM_cont.mono (Set.Icc_subset_Icc_right ht.2)).norm.mul
          continuousOn_const).intervalIntegrable_of_Icc ht.1) fun s hs ↦ ?_
      have : a - h - h = t₀ := by dsimp only [a, t₀]; push_cast; ring
      exact (norm_matMulVec_le (M s) (w₂ (s - h))).trans (mul_le_mul_of_nonneg_left
        (hw₂_bound (s - h) ⟨by linarith [hs.1], by linarith [hs.2]⟩) (norm_nonneg _))
    exact (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
      (h2.trans (mul_le_mul_of_nonneg_right (integral_norm_ctActKernel_le A B₀ B l hS ht)
        hw₂_nonneg))
  have hterm2 := norm_waitIntegral_le A (h := h) ht₀t (by linarith [ht.2, hb_eq]) hΛ₁ hlam1_bound
    (hlam1_int.mono_set (uIcc_subset_uIcc_of_le ht₀t (ht₀a.trans hab) le_rfl ht.2))
  let g_inner : ℝ → ℝ := fun s ↦ ∫ r in t₀..(s - h - τ₀), ‖NormedSpace.exp ((s - h - τ₀ - r) • A)‖
  have hg_inner_shift : ∀ σ : ℝ, g_inner (σ + t₀) =
      ∫ u in (0 : ℝ)..(σ - h - τ₀), ‖NormedSpace.exp ((σ - h - τ₀ - u) • A)‖ := fun σ ↦ by
    dsimp only [g_inner]
    rw [show (fun r : ℝ ↦ ‖NormedSpace.exp ((σ + t₀ - h - τ₀ - r) • A)‖) =
        fun r ↦ ‖NormedSpace.exp ((σ - h - τ₀ - (r - t₀)) • A)‖ from funext fun r ↦
          congrArg (fun c : ℝ ↦ ‖NormedSpace.exp (c • A)‖) (by ring),
      intervalIntegral.integral_comp_sub_right
        (fun u : ℝ ↦ ‖NormedSpace.exp ((σ - h - τ₀ - u) • A)‖) t₀, sub_self,
      show σ + t₀ - h - τ₀ - t₀ = σ - h - τ₀ by ring_nf]
  have hg_inner_cont : Continuous g_inner := by
    have hprim := intervalIntegral.continuous_primitive
      (fun a₁ b₁ ↦ ((continuous_exp_smul A).norm.intervalIntegrable a₁ b₁ (μ := volume))) 0
    rw [show g_inner = fun s ↦
        ∫ u in (0 : ℝ)..(s - h - τ₀ - t₀), ‖NormedSpace.exp (u • A)‖ from funext fun s ↦ by
      dsimp only [g_inner]; rw [intervalIntegral.integral_comp_sub_left
        (fun u : ℝ ↦ ‖NormedSpace.exp (u • A)‖) (s - h - τ₀), sub_self]]
    exact hprim.comp
      (((continuous_id.sub continuous_const).sub continuous_const).sub continuous_const)
  let F₃ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ matMulVec (M s)
    (∫ r in t₀..(s - h - τ₀), matMulVec (NormedSpace.exp ((s - h - τ₀ - r) • A)) (lam1 r))
  have hF₃_int :=
    ctDoubleLam1_intervalIntegrable A hM_cont ht₀a hab ht ha_lo (by linarith) hlam1_int
  have hterm3 : ‖∫ s in a..t, F₃ s‖ ≤
      (∫ σ in (2 * h)..(3 * h), ‖NormedSpace.exp ((-σ) • A) * B * (S σ • ctGainBlock A B₀ S h σ)‖ *
        (∫ u in (0 : ℝ)..(σ - h - τ₀), ‖NormedSpace.exp ((σ - h - τ₀ - u) • A)‖)) * lam1Max := by
    have h2 : (∫ s in a..t, ‖F₃ s‖) ≤ (∫ s in a..t, ‖M s‖ * g_inner s) * lam1Max := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_mono_on ht.1 hF₃_int.norm
        ((((hM_cont.mono (Set.Icc_subset_Icc_right ht.2)).norm.mul
          hg_inner_cont.continuousOn).mul continuousOn_const).intervalIntegrable_of_Icc ht.1)
        fun s hs ↦ ?_
      have hs_lo : t₀ ≤ s - h - τ₀ := by linarith [hs.1, ha_lo]
      have hs_hi : s - h - τ₀ ≤ t := by linarith [hs.2]
      have hinner_int := (intervalIntegrable_exp_sub_matMulVec A (s - h - τ₀) hlam1_int).mono_set
        (uIcc_subset_uIcc_of_le hs_lo (ht₀a.trans hab) le_rfl (hs_hi.trans ht.2))
      have hinner : ‖∫ r in t₀..(s - h - τ₀),
          matMulVec (NormedSpace.exp ((s - h - τ₀ - r) • A)) (lam1 r)‖ ≤ g_inner s * lam1Max := by
        refine (intervalIntegral.norm_integral_le_integral_norm hs_lo).trans ?_
        rw [← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_mono_on (a := t₀) (b := s - h - τ₀) hs_lo hinner_int.norm
          ((((continuous_exp_smul A).comp ((continuous_const (y := s - h - τ₀)).sub
            continuous_id)).norm.mul continuous_const).intervalIntegrable t₀ (s - h - τ₀))
          fun r hr ↦ (norm_matMulVec_le _ _).trans
            (mul_le_mul_of_nonneg_left (hlam1_bound r ⟨hr.1, hr.2.trans hs_hi⟩) (norm_nonneg _))
      exact (norm_matMulVec_le _ _).trans
        ((mul_le_mul_of_nonneg_left hinner (norm_nonneg _)).trans_eq (by ring))
    have h4 := (integral_norm_ctActKernel_mul_le A B₀ B l hS ht hg_inner_cont
      (fun s hs ↦ intervalIntegral.integral_nonneg (by linarith [hs, ha_lo])
        fun _ _ ↦ norm_nonneg _)).trans_eq
      (intervalIntegral.integral_congr fun σ _ ↦ by rw [hg_inner_shift σ])
    exact (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
      (h2.trans (mul_le_mul_of_nonneg_right h4 hΛ₁))
  dsimp only [ctPiW]; rw [ctAlpha1_def]
  exact ((norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hterm1 hterm2)) hterm3)).trans_eq (by ring)

/-- Interval integrability of `s ↦ B * ctControl A B₀ S h y s` on the wait interval
`[3lh, (3l+2)h]`, where `ctControl` vanishes identically. -/
theorem intervalIntegrable_zero_control_wait {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ B : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) {h : ℝ} (l : ℕ)
    (y : ℝ → EuclideanSpace ℝ (Fin n)) (hh : 0 < h) :
    IntervalIntegrable (fun s ↦ matMulVec B (ctControl A B₀ S h y s)) volume
      (((3 * l : ℕ) : ℝ) * h) (((3 * l + 2 : ℕ) : ℝ) * h) := by
  have ht₀a : ((3 * l : ℕ) : ℝ) * h ≤ ((3 * l + 2 : ℕ) : ℝ) * h := by push_cast; linarith
  refine ((continuousOn_const (c := (0 : EuclideanSpace ℝ (Fin n)))).intervalIntegrable).congr_ae ?_
  rw [Set.uIoc_of_le ht₀a]
  exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
    dsimp only; rw [ctControl_eq_zero_of_mem_Icc A B₀ S y hh ⟨hs.1.le, hs.2⟩, matMulVec_zero]

private lemma ctActControl_intervalIntegrable {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h τ₀ : ℝ} (l : ℕ)
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hS : IsAdmissibleWeight h S) (hτh : τ₀ ≤ h)
    (hx : IsCtSol A (B₀ + dB) (ctControl A B₀ S h (ctMeasConst τ₀ x w₂)) f w₁ x)
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s) :
    let t₀ : ℝ := ((3 * l : ℕ) : ℝ) * h
    let a : ℝ := ((3 * l + 2 : ℕ) : ℝ) * h
    let b : ℝ := ((3 * l + 3 : ℕ) : ℝ) * h
    IntervalIntegrable (fun s ↦ w₂ (s - h)) volume a b ∧
      IntervalIntegrable
        (fun s ↦ matMulVec (B₀ + dB) (ctControl A B₀ S h (ctMeasConst τ₀ x w₂) s)) volume a b ∧
      IntervalIntegrable (fun s ↦ f s (x s) + w₁ s) volume t₀ b := by
  have hh := hS.pos_h; intro t₀ a b
  have ht₀_nn : 0 ≤ t₀ := mul_nonneg (Nat.cast_nonneg _) hh.le
  have ht₀a : t₀ ≤ a := by dsimp only [t₀, a]; push_cast; linarith
  have hab : a ≤ b := by dsimp only [a, b]; push_cast; linarith
  have ha_h : 0 ≤ a - h := by
    rw [show a - h = ((3 * l + 1 : ℕ) : ℝ) * h by dsimp only [a]; push_cast; ring]
    exact mul_nonneg (Nat.cast_nonneg _) hh.le
  have hw₂_sh := intervalIntegrable_shift_sub_const hab ha_h hw₂_int
  have hx_del : ContinuousOn (fun s ↦ x (s - h - τ₀)) (Set.Icc a b) :=
    hx.continuousOn.comp
      (((continuous_id.sub (continuous_const (y := h))).sub
        (continuous_const (y := τ₀))).continuousOn)
      fun s hs ↦ by
        have : a - h - h = t₀ := by dsimp only [a, t₀]; push_cast; ring
        change 0 ≤ s - h - τ₀; linarith [hs.1]
  have hmeas_int : IntervalIntegrable (fun s ↦ ctMeasConst τ₀ x w₂ (s - h)) volume a b := by
    refine ((hx_del.intervalIntegrable_of_Icc hab).add hw₂_sh).congr_ae ?_
    rw [Set.uIoc_of_le hab]
    exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
      (ctMeasConst_of_pos (by linarith [ha_h, hs.1])).symm
  have hu_int := intervalIntegrable_continuousOn_matMulVec (continuousOn_const (c := B₀ + dB))
    (intervalIntegrable_ctControl A B₀ _ hS (ht₀_nn.trans ht₀a) hab hmeas_int)
  exact ⟨hw₂_sh, hu_int, hx.intervalIntegrable_forcing_of_control ht₀_nn (ht₀a.trans hab)
    ((intervalIntegrable_zero_control_wait A B₀ (B₀ + dB) S l _ hh).trans hu_int)⟩

private lemma ctActControlIntegral_eq {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h τ₀ t : ℝ} (l : ℕ)
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hS : IsAdmissibleWeight h S) (hτ₀ : 0 ≤ τ₀) (hτh : τ₀ ≤ h)
    (hx : IsCtSol A (B₀ + dB) (ctControl A B₀ S h (ctMeasConst τ₀ x w₂)) f w₁ x)
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s)
    (ht : t ∈ Set.Icc (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h)) :
    let t₀ : ℝ := ((3 * l : ℕ) : ℝ) * h; let a : ℝ := ((3 * l + 2 : ℕ) : ℝ) * h
    let lam1 : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ f s (x s) + w₁ s
    (∫ s in a..t,
      matMulVec (NormedSpace.exp ((t - s) • A))
        (matMulVec (B₀ + dB) (ctControl A B₀ S h (ctMeasConst τ₀ x w₂) s))) =
      matMulVec (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A) *
        (ctDelta A B₀ S h τ₀ l t - 1) + ctTheta A B₀ dB S h τ₀ l t) (x t₀) +
      matMulVec (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A))
        (-(∫ s in a..t, matMulVec (ctActKernel A B₀ (B₀ + dB) S h t₀ s) (w₂ (s - h))) -
          ∫ s in a..t, matMulVec (ctActKernel A B₀ (B₀ + dB) S h t₀ s)
            (∫ r in t₀..(s - h - τ₀),
              matMulVec (NormedSpace.exp ((s - h - τ₀ - r) • A)) (lam1 r))) := by
  have hh := hS.pos_h; intro t₀ a lam1
  let b : ℝ := ((3 * l + 3 : ℕ) : ℝ) * h
  have ht₀a : t₀ ≤ a := by dsimp only [t₀, a]; push_cast; linarith
  have hab : a ≤ b := by dsimp only [a, b]; push_cast; linarith
  have ha0 : ∀ s ∈ Set.Icc a b, (0 : ℝ) ≤ s := fun _ hs ↦
    (mul_nonneg (Nat.cast_nonneg _) hh.le).trans hs.1
  obtain ⟨hw₂_sh, _, hlam1_int⟩ := ctActControl_intervalIntegrable A B₀ dB l hS hτh hx hw₂_int
  let M := ctActKernel A B₀ (B₀ + dB) S h t₀
  have hM_cont : ContinuousOn M (Set.Icc a b) :=
    (continuousOn_ctActKernel A B₀ (B₀ + dB) t₀ hS).mono ha0
  let M_blk : Matrix (Fin n) (Fin m) ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ := fun K s ↦
    -(NormedSpace.exp ((t - s) • A) * K * (S s • ctGainBlock A B₀ S h (s - t₀)) *
      NormedSpace.exp ((s - h - τ₀ - t₀) • A))
  have hMb_cont : ∀ K, ContinuousOn (M_blk K) (Set.Icc a b) := fun K ↦
    (continuousOn_matMul (continuousOn_matMul (continuousOn_matMul
      ((continuous_exp_smul A).comp (continuous_const.sub continuous_id)).continuousOn
      continuousOn_const) ((hS.continuousOn.mono ha0).smul
      ((continuous_ctGainBlock A B₀ S h).comp (continuous_id.sub continuous_const)).continuousOn))
      ((continuous_exp_smul A).comp
        (((continuous_id.sub continuous_const).sub continuous_const).sub
          continuous_const)).continuousOn).neg
  let T₁ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ matMulVec (M_blk B₀ s) (x t₀)
  let T₂ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ matMulVec (M_blk dB s) (x t₀)
  let T₃ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
    matMulVec (NormedSpace.exp ((t - t₀) • A)) (-matMulVec (M s) (w₂ (s - h)))
  let T₄ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
    matMulVec (NormedSpace.exp ((t - t₀) • A))
      (-matMulVec (M s) (∫ r in t₀..(s - h - τ₀),
        matMulVec (NormedSpace.exp ((s - h - τ₀ - r) • A)) (lam1 r)))
  have hT₁_int : IntervalIntegrable T₁ volume a t :=
    (continuous_matMulVec_uncurry.comp_continuousOn
      (((hMb_cont B₀).mono (Set.Icc_subset_Icc_right ht.2)).prodMk
        continuousOn_const)).intervalIntegrable_of_Icc ht.1
  have hT₂_int : IntervalIntegrable T₂ volume a t :=
    (continuous_matMulVec_uncurry.comp_continuousOn
      (((hMb_cont dB).mono (Set.Icc_subset_Icc_right ht.2)).prodMk
        continuousOn_const)).intervalIntegrable_of_Icc ht.1
  have ha_lo : t₀ ≤ a - h - τ₀ := by
    have : a - h - h = t₀ := by dsimp only [a, t₀]; push_cast; ring
    linarith
  have hMw_int := (intervalIntegrable_continuousOn_matMulVec
    (hM_cont.mono (Set.uIcc_of_le hab).subset) hw₂_sh).mono_set
    (uIcc_subset_uIcc_of_le ht.1 hab le_rfl ht.2)
  have hMin_int :=
    ctDoubleLam1_intervalIntegrable A hM_cont ht₀a hab ht ha_lo (by linarith) hlam1_int
  have hT₃_int : IntervalIntegrable T₃ volume a t := intervalIntegrable_continuousOn_matMulVec
    (continuousOn_const (c := NormedSpace.exp ((t - t₀) • A))) hMw_int.neg
  have hT₄_int : IntervalIntegrable T₄ volume a t := intervalIntegrable_continuousOn_matMulVec
    (continuousOn_const (c := NormedSpace.exp ((t - t₀) • A))) hMin_int.neg
  have ht₀_cast : t₀ = 3 * (l : ℝ) * h := by dsimp only [t₀]; push_cast; ring
  have hae_eq : (fun s ↦ matMulVec (NormedSpace.exp ((t - s) • A))
        (matMulVec (B₀ + dB) (ctControl A B₀ S h (ctMeasConst τ₀ x w₂) s))) =ᶠ[
          ae (volume.restrict (Set.uIoc a t))] (fun s ↦ T₁ s + T₂ s + T₃ s + T₄ s) := by
    rw [Set.uIoc_of_le ht.1]
    refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_; dsimp only
    have hs_ioc : s ∈ Set.Ioc a b := ⟨hs.1, hs.2.trans ht.2⟩
    rw [ctControl_eq_block_measConst A B₀ x w₂ hS hs_ioc, ← ht₀_cast]
    have hdelay_mem : s - h - τ₀ ∈ Set.Icc t₀ a := by
      have : a - h - h = t₀ := by dsimp only [a, t₀]; push_cast; ring
      have : b - h = a := by dsimp only [b, a]; push_cast; ring
      exact ⟨by linarith [hs.1], by linarith [hs_ioc.2]⟩
    have hx_del := ctSol_eq_on_wait hx hh l hdelay_mem
    rw [← ht₀_cast] at hx_del
    dsimp only [T₁, T₂, T₃, T₄, M_blk, M, ctActKernel, lam1]
    rw [hx_del, show NormedSpace.exp ((t - s) • A) =
        NormedSpace.exp ((t - t₀) • A) * NormedSpace.exp ((t₀ - s) • A) by
      rw [← exp_smul_add, show (t - t₀) + (t₀ - s) = t - s by ring]]
    have hmat_neg : ∀ (P : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)),
        matMulVec (-P) v = -matMulVec P v := fun P v ↦ by
      rw [← neg_one_smul ℝ P, smul_matMulVec, neg_one_smul]
    simp only [matMulVec_add, add_matMulVec, Matrix.add_mul, Matrix.mul_add, matMulVec_matMulVec,
      Matrix.mul_smul, Matrix.smul_mul, neg_smul, smul_add, smul_matMulVec, Matrix.mul_assoc]
    simp_rw [hmat_neg, matMulVec_neg, matMulVec_smul, smul_matMulVec, matMulVec_matMulVec,
      Matrix.mul_assoc]
    simp only [matMulVec_add, matMulVec_smul, matMulVec_matMulVec]; abel
  have hint_split : (∫ s in a..t, matMulVec (NormedSpace.exp ((t - s) • A))
        (matMulVec (B₀ + dB) (ctControl A B₀ S h (ctMeasConst τ₀ x w₂) s))) =
      (∫ s in a..t, T₁ s) + (∫ s in a..t, T₂ s) + (∫ s in a..t, T₃ s) + (∫ s in a..t, T₄ s) := by
    rw [intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict hae_eq),
      intervalIntegral.integral_add ((hT₁_int.add hT₂_int).add hT₃_int) hT₄_int,
      intervalIntegral.integral_add (hT₁_int.add hT₂_int) hT₃_int,
      intervalIntegral.integral_add hT₁_int hT₂_int]
  have ht_cast : t - t₀ = t - 3 * (l : ℝ) * h := by dsimp only [t₀]; push_cast; ring
  have ht_lo_2h : 2 * h ≤ t - 3 * (l : ℝ) * h := by have := ht.1; push_cast at this; linarith
  have ht_hi_3h : t - 3 * (l : ℝ) * h ≤ 3 * h := by have := ht.2; push_cast at this; linarith
  have hI_blk : ∀ K : Matrix (Fin n) (Fin m) ℝ, (∫ s in a..t, M_blk K s) =
      -(∫ σ in (2 * h)..(t - 3 * (l : ℝ) * h),
        NormedSpace.exp ((t - 3 * (l : ℝ) * h - σ) • A) * K *
          (S σ • ctGainBlock A B₀ S h σ) * NormedSpace.exp ((σ - h - τ₀) • A)) := fun K ↦ by
    conv_lhs => rw [show a = 2 * h + t₀ by dsimp only [a, t₀]; push_cast; ring,
      show t = (t - t₀) + t₀ from (sub_add_cancel t t₀).symm,
      ← intervalIntegral.integral_comp_add_right (M_blk K) t₀]
    rw [← intervalIntegral.integral_neg, ht_cast]
    refine intervalIntegral.integral_congr fun σ hσ ↦ ?_; dsimp only [M_blk]
    rw [Set.uIcc_of_le ht_lo_2h] at hσ
    rw [show t - (σ + t₀) = (t - 3 * (l : ℝ) * h) - σ by dsimp only [t₀]; push_cast; ring,
      add_sub_cancel_right, show σ + t₀ = σ + 3 * (l : ℝ) * h by dsimp only [t₀]; push_cast; ring,
      hS.add_three_mul l (by linarith [hσ.1]),
      show σ + 3 * (l : ℝ) * h - h - τ₀ - t₀ = σ - h - τ₀ by dsimp only [t₀]; push_cast; ring]
  have hI₁_eq : (∫ s in a..t, T₁ s) =
      matMulVec (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A) * (ctDelta A B₀ S h τ₀ l t - 1))
        (x t₀) := by
    dsimp only [T₁]
    rw [← matMulVec_integral (M_blk B₀) (x t₀)
        ((hMb_cont B₀).mono (Set.Icc_subset_Icc_right ht.2) |>.intervalIntegrable_of_Icc ht.1),
      hI_blk B₀, ctDelta_def, ctDeltaBlock_def]; congr 1
    let q_mat : ℝ → Matrix (Fin n) (Fin n) ℝ := fun σ ↦
      S σ • (NormedSpace.exp ((-σ) • A) * B₀ * B₀ᵀ * NormedSpace.exp ((-σ) • Aᵀ))
    have hq_int : IntervalIntegrable q_mat volume (2 * h) (t - 3 * (l : ℝ) * h) :=
      ((hS.continuousOn_act.mono (Set.Icc_subset_Icc_right ht_hi_3h)).smul
        (continuous_matMul (continuous_matMul (continuous_matMul
          ((continuous_exp_smul A).comp continuous_neg) (continuous_const (y := B₀)))
          (continuous_const (y :=
            B₀ᵀ))) ((continuous_exp_smul Aᵀ).comp continuous_neg)).continuousOn
        ).intervalIntegrable_of_Icc ht_lo_2h
    have hcongr : (∫ σ in (2 * h)..(t - 3 * (l : ℝ) * h),
        NormedSpace.exp ((t - 3 * (l : ℝ) * h - σ) • A) * B₀ *
          (S σ • ctGainBlock A B₀ S h σ) * NormedSpace.exp ((σ - h - τ₀) • A)) =
        ∫ σ in (2 * h)..(t - 3 * (l : ℝ) * h), NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A) *
          q_mat σ * ((ctGramian A B₀ S h)⁻¹ * NormedSpace.exp ((-τ₀) • A)) := by
      refine intervalIntegral.integral_congr fun σ _ ↦ ?_; dsimp only [q_mat]
      rw [sub_eq_add_neg, exp_smul_add, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc _ (ctGainBlock A B₀ S h σ), ctGainBlock_mul_exp]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    let L := (LinearMap.mulLeft ℝ (NormedSpace.exp ((t -
      3 * (l : ℝ) * h) • A))).toContinuousLinearMap
    let R := (LinearMap.mulRight ℝ
      ((ctGramian A B₀ S h)⁻¹ * NormedSpace.exp ((-τ₀) • A))).toContinuousLinearMap
    rw [hcongr, show (∫ σ in (2 * h)..(t - 3 * (l : ℝ) * h),
        NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A) * q_mat σ *
          ((ctGramian A B₀ S h)⁻¹ * NormedSpace.exp ((-τ₀) • A))) =
        R (L (∫ σ in (2 * h)..(t - 3 * (l : ℝ) * h), q_mat σ)) by
      change (∫ σ in (2 * h)..(t - 3 * (l : ℝ) * h), R (L (q_mat σ))) = _
      rw [R.intervalIntegral_comp_comm ⟨L.integrable_comp hq_int.1,
          L.integrable_comp hq_int.2⟩]
      congr 1; exact L.intervalIntegral_comp_comm hq_int]
    dsimp only [L, R, q_mat]
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, sub_sub_cancel_left, Matrix.mul_neg, Matrix.mul_assoc]
  have hI₂_eq : (∫ s in a..t, T₂ s) = matMulVec (ctTheta A B₀ dB S h τ₀ l t) (x t₀) := by
    dsimp only [T₂]; rw [← matMulVec_integral (M_blk dB) (x t₀)
      ((hMb_cont dB).mono (Set.Icc_subset_Icc_right ht.2) |>.intervalIntegrable_of_Icc ht.1),
      hI_blk dB, ctTheta_def, ctThetaBlock_def]
  have hpull_neg : ∀ {g : ℝ → EuclideanSpace ℝ (Fin n)}, IntervalIntegrable g volume a t →
      (∫ s in a..t, matMulVec (NormedSpace.exp ((t - t₀) • A)) (-g s)) =
        matMulVec (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A)) (-(∫ s in a..t, g s)) := by
    intro g hg; simp_rw [matMulVec_neg]
    rw [intervalIntegral.integral_neg, ← matMulVec_intervalIntegral _ hg, ht_cast]
  rw [hint_split, hI₁_eq, hI₂_eq, hpull_neg hMw_int, hpull_neg hMin_int,
    add_assoc (matMulVec _ (x t₀) + matMulVec _ (x t₀)) _ _, ← add_matMulVec, ← matMulVec_add,
    ← sub_eq_add_neg]

/-- **Appendix A1 (active-phase integral equation)**: on `[(3l+2)h, (3l+3)h]`,
`x(t) = (e^{A(t - 3lh)} Δ(t) + Θ(t)) x(3lh) + e^{A(t - 3lh)} Π_w(t)`. -/
theorem ctSol_eq_on_act {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ dB : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h τ₀ t : ℝ} (l : ℕ)
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hS : IsAdmissibleWeight h S) (hτ₀ : 0 ≤ τ₀) (hτh : τ₀ ≤ h)
    (hx : IsCtSol A (B₀ + dB) (ctControl A B₀ S h (ctMeasConst τ₀ x w₂)) f w₁ x)
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s)
    (ht : t ∈ Set.Icc (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h)) :
    x t = matMulVec (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A) *
        ctDelta A B₀ S h τ₀ l t + ctTheta A B₀ dB S h τ₀ l t) (x (((3 * l : ℕ) : ℝ) * h)) +
      matMulVec (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A))
        (ctPiW A B₀ (B₀ + dB) S h τ₀ l (fun s ↦ f s (x s) + w₁ s) w₂ t) := by
  have hh := hS.pos_h; let t₀ : ℝ := ((3 * l : ℕ) : ℝ) * h
  let a : ℝ := ((3 * l + 2 : ℕ) : ℝ) * h; let b : ℝ := ((3 * l + 3 : ℕ) : ℝ) * h
  let lam1 : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ f s (x s) + w₁ s
  have ht₀_nn : 0 ≤ t₀ := mul_nonneg (Nat.cast_nonneg _) hh.le
  have ht₀a : t₀ ≤ a := by dsimp only [t₀, a]; push_cast; linarith
  have hab : a ≤ b := by dsimp only [a, b]; push_cast; linarith
  obtain ⟨_, hu_int, hlam1_int⟩ := ctActControl_intervalIntegrable A B₀ dB l hS hτh hx hw₂_int
  have hsub1 := uIcc_subset_uIcc_of_le ht₀a (ht₀a.trans hab) le_rfl hab
  have hsub2 := uIcc_subset_uIcc_of_le ht.1 (ht₀a.trans hab) ht₀a ht.2
  have hint_all := intervalIntegrable_exp_sub_matMulVec A t₀ hlam1_int
  have hint_a := intervalIntegrable_exp_sub_matMulVec A a (hlam1_int.mono_set hsub1)
  have hfirst : matMulVec (NormedSpace.exp ((t - a) • A)) (x a) =
      matMulVec (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A)) (x t₀) +
      matMulVec (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A))
        (∫ s in t₀..a, matMulVec (NormedSpace.exp ((t₀ - s) • A)) (lam1 s)) := by
    rw [ctSol_eq_on_wait hx hh l ⟨ht₀a, le_rfl⟩, matMulVec_add, matMulVec_matMulVec, ← exp_smul_add,
      show (t - a) + (a - 3 * (l : ℝ) * h) = t - 3 * (l : ℝ) * h by ring]
    congr 1; rw [matMulVec_intervalIntegral _ hint_a,
      matMulVec_intervalIntegral _ (hint_all.mono_set hsub1)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [matMulVec_matMulVec, ← exp_smul_add, matMulVec_matMulVec, ← exp_smul_add]
    refine congrArg (fun M ↦ matMulVec M _) (congrArg (fun c : ℝ ↦ NormedSpace.exp (c • A)) ?_)
    dsimp only [t₀]; push_cast; ring
  have hthird : (∫ s in a..t, matMulVec (NormedSpace.exp ((t - s) • A)) (lam1 s)) =
      matMulVec (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A))
        (∫ s in a..t, matMulVec (NormedSpace.exp ((t₀ - s) • A)) (lam1 s)) := by
    rw [matMulVec_intervalIntegral _ (hint_all.mono_set hsub2)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [matMulVec_matMulVec, ← exp_smul_add]
    refine congrArg (fun M ↦ matMulVec M _) (congrArg (fun c : ℝ ↦ NormedSpace.exp (c • A)) ?_)
    dsimp only [t₀]; push_cast; ring
  have hcombine_lam1 := intervalIntegral.integral_add_adjacent_intervals
    (hint_all.mono_set hsub1) (hint_all.mono_set hsub2)
  have hctrl_int := ctActControlIntegral_eq A B₀ dB l hS hτ₀ hτh hx hw₂_int ht
  simp only [ctActKernel_def] at hctrl_int
  dsimp only [ctPiW]; dsimp only [t₀, a, lam1] at hfirst hthird hcombine_lam1 ⊢
  have hmat :
      matMulVec (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A)) (x (↑(3 * l) * h)) +
        matMulVec (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A) *
          (ctDelta A B₀ S h τ₀ l t - 1) + ctTheta A B₀ dB S h τ₀ l t) (x (↑(3 * l) * h)) =
      matMulVec (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A) *
        ctDelta A B₀ S h τ₀ l t + ctTheta A B₀ dB S h τ₀ l t) (x (↑(3 * l) * h)) := by
    rw [← add_matMulVec, Matrix.mul_sub, Matrix.mul_one]; congr 1; abel
  rw [hx.eq_variationOfConstants_forced (ht₀_nn.trans ht₀a) hab hu_int t ht, hfirst, hctrl_int,
    hthird, add_assoc (matMulVec (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A)) (x (↑(3 * l) * h))),
    add_left_comm (matMulVec (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A))
      (∫ s in (↑(3 * l) * h)..(↑(3 * l + 2) * h), _)),
    ← add_assoc (matMulVec (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A)) (x (↑(3 * l) * h))),
    hmat, add_assoc]
  congr 1; rw [← matMulVec_add, ← matMulVec_add]; congr 1
  rw [← hcombine_lam1, sub_eq_add_neg, add_comm (∫ s in (↑(3 * l) * h)..(↑(3 * l + 2) * h), _),
    add_right_comm (-∫ s in (↑(3 * l + 2) * h)..t, _),
    add_right_comm ((-∫ s in (↑(3 * l + 2) * h)..t, _) + _),
    ← add_assoc (-∫ s in (↑(3 * l + 2) * h)..t, _), ← sub_eq_add_neg]

/-- **Appendix A1 (period-epoch recurrence)**: at `t = 3(l+1)h`,
`x(3(l+1)h) = F x(3lh) + e^{3hA} Π_w(3(l+1)h)`. -/
theorem ctSol_period_step {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ dB : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h τ₀ : ℝ} (l : ℕ)
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hctrl : Matrix.IsControllable A B₀) (hS : IsAdmissibleWeight h S)
    (hτ₀ : 0 ≤ τ₀) (hτh : τ₀ ≤ h)
    (hx : IsCtSol A (B₀ + dB) (ctControl A B₀ S h (ctMeasConst τ₀ x w₂)) f w₁ x)
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s) :
    x (((3 * (l + 1) : ℕ) : ℝ) * h) =
      matMulVec (ctF A B₀ dB S h τ₀) (x (((3 * l : ℕ) : ℝ) * h)) +
      matMulVec (NormedSpace.exp ((3 * h) • A))
        (ctPiW A B₀ (B₀ + dB) S h τ₀ l (fun s ↦ f s (x s) + w₁ s) w₂
          (((3 * (l + 1) : ℕ) : ℝ) * h)) := by
  have ht_mem : (((3 * (l + 1) : ℕ) : ℝ) * h) ∈
      Set.Icc (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h) := by
    rw [show ((3 * (l + 1) : ℕ) : ℝ) * h = ((3 * l + 3 : ℕ) : ℝ) * h by push_cast; ring]
    exact ⟨by push_cast; linarith [hS.pos_h], le_rfl⟩
  have hsub : ((3 * (l + 1) : ℕ) : ℝ) * h - 3 * (l : ℝ) * h = 3 * h := by push_cast; ring
  rw [ctSol_eq_on_act l hS hτ₀ hτh hx hw₂_int ht_mem, ctDelta_def, ctTheta_def, hsub,
    ctDeltaBlock_three_mul τ₀ hctrl hS, ctF_def]

/-- **Appendix A1 (closed-form period-epoch expansion)**: for every `l : ℕ`,
`x(3lh) = F^l x(0) + ∑_{i=0}^{l-1} F^{l-1-i} e^{3hA} Π_w(3(i+1)h)`. -/
theorem ctSol_period_pow_eq {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ dB : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h τ₀ : ℝ} (l : ℕ)
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hctrl : Matrix.IsControllable A B₀) (hS : IsAdmissibleWeight h S)
    (hτ₀ : 0 ≤ τ₀) (hτh : τ₀ ≤ h)
    (hx : IsCtSol A (B₀ + dB) (ctControl A B₀ S h (ctMeasConst τ₀ x w₂)) f w₁ x)
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s) :
    x (((3 * l : ℕ) : ℝ) * h) =
      matMulVec (ctF A B₀ dB S h τ₀ ^ l) (x 0) +
      ∑ i ∈ Finset.range l,
        matMulVec (ctF A B₀ dB S h τ₀ ^ (l - 1 - i) * NormedSpace.exp ((3 * h) • A))
          (ctPiW A B₀ (B₀ + dB) S h τ₀ i (fun s ↦ f s (x s) + w₁ s) w₂
            (((3 * (i + 1) : ℕ) : ℝ) * h)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [ctSol_period_step l hctrl hS hτ₀ hτh hx hw₂_int, ih, matMulVec_add,
      matMulVec_matMulVec, ← pow_succ', Finset.sum_range_succ, add_assoc]
    congr 1; simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mul]
    rw [show matMulVec (ctF A B₀ dB S h τ₀)
        (∑ i ∈ Finset.range l,
          matMulVec (ctF A B₀ dB S h τ₀ ^ (l - 1 - i) * NormedSpace.exp ((3 * h) • A))
            (ctPiW A B₀ (B₀ + dB) S h τ₀ i (fun s ↦ f s (x s) + w₁ s) w₂
              (((3 * (i + 1) : ℕ) : ℝ) * h))) =
        ∑ i ∈ Finset.range l,
          matMulVec (ctF A B₀ dB S h τ₀)
            (matMulVec (ctF A B₀ dB S h τ₀ ^ (l - 1 - i) * NormedSpace.exp ((3 * h) • A))
              (ctPiW A B₀ (B₀ + dB) S h τ₀ i (fun s ↦ f s (x s) + w₁ s) w₂
                (((3 * (i + 1) : ℕ) : ℝ) * h))) by
      simpa only [matMulVecCLM_apply] using
        @map_sum ℕ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
          (matMulVecCLM (ctF A B₀ dB S h τ₀))
          (fun i ↦ matMulVec (ctF A B₀ dB S h τ₀ ^ (l - 1 - i) * NormedSpace.exp ((3 * h) • A))
            (ctPiW A B₀ (B₀ + dB) S h τ₀ i (fun s ↦ f s (x s) + w₁ s) w₂
              (((3 * (i + 1) : ℕ) : ℝ) * h))) (Finset.range l)]
    congr 1; refine Finset.sum_congr (M := EuclideanSpace ℝ (Fin n)) rfl fun i hi ↦ ?_
    have hil : i < l := Finset.mem_range.mp hi
    rw [matMulVec_matMulVec, ← Matrix.mul_assoc, ← pow_succ', show l - 1 - i + 1 = l - i by omega]

/-- **Appendix A1 (period-epoch norm bound)**: bound on `‖x(3lh)‖` matching Eq. `(x_3lh_1)`. -/
theorem norm_ctSol_period_le {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ dB : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h τ₀ lam1Max w₂Max : ℝ} (l : ℕ)
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hctrl : Matrix.IsControllable A B₀) (hS : IsAdmissibleWeight h S)
    (hτ₀ : 0 ≤ τ₀) (hτh : τ₀ ≤ h)
    (hx : IsCtSol A (B₀ + dB) (ctControl A B₀ S h (ctMeasConst τ₀ x w₂)) f w₁ x)
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s)
    (hΛ₁ : 0 ≤ lam1Max) (hw₂_nonneg : 0 ≤ w₂Max)
    (hlam1_bound : ∀ s ∈ Set.Icc 0 (((3 * l : ℕ) : ℝ) * h), ‖f s (x s) + w₁ s‖ ≤ lam1Max)
    (hw₂_bound : ∀ s ∈ Set.Icc 0 (((3 * l : ℕ) : ℝ) * h), ‖w₂ s‖ ≤ w₂Max) :
    ‖x (((3 * l : ℕ) : ℝ) * h)‖ ≤
      ‖ctF A B₀ dB S h τ₀ ^ l‖ * ‖x 0‖ +
      (∑ j ∈ Finset.range l, ‖ctF A B₀ dB S h τ₀ ^ j‖) * Real.exp (3 * ‖A‖ * h) *
        (ctAlpha1 A B₀ (B₀ + dB) S h τ₀ * lam1Max + ctAlpha2 A B₀ (B₀ + dB) S h * w₂Max) := by
  have hh := hS.pos_h; rw [ctSol_period_pow_eq l hctrl hS hτ₀ hτh hx hw₂_int]
  have hexp3 : ‖NormedSpace.exp ((3 * h) • A)‖ ≤ Real.exp (3 * ‖A‖ * h) :=
    (l2_opNorm_exp_smul_le A (3 * h)).trans (Real.exp_le_exp.mpr
      (by rw [abs_of_nonneg (by positivity)]; ring_nf; rfl))
  have hterm : ∀ i ∈ Finset.range l,
      ‖matMulVec (ctF A B₀ dB S h τ₀ ^ (l - 1 - i) * NormedSpace.exp ((3 * h) • A))
        (ctPiW A B₀ (B₀ + dB) S h τ₀ i (fun s ↦ f s (x s) + w₁ s) w₂
          (((3 * (i + 1) : ℕ) : ℝ) * h))‖ ≤
      ‖ctF A B₀ dB S h τ₀ ^ (l - 1 - i)‖ * (Real.exp (3 * ‖A‖ * h) *
        (ctAlpha1 A B₀ (B₀ + dB) S h τ₀ * lam1Max + ctAlpha2 A B₀ (B₀ + dB) S h * w₂Max)) :=
    fun i hi ↦ by
      have hil : i + 1 ≤ l := Finset.mem_range.mp hi
      obtain ⟨hw₂_i, _, hlam1_i⟩ := ctActControl_intervalIntegrable A B₀ dB i hS hτh hx hw₂_int
      have ht_mem : (((3 * (i + 1) : ℕ) : ℝ) * h) ∈
          Set.Icc (((3 * i + 2 : ℕ) : ℝ) * h) (((3 * i + 3 : ℕ) : ℝ) * h) := by
        rw [show ((3 * (i + 1) : ℕ) : ℝ) * h = ((3 * i + 3 : ℕ) : ℝ) * h by push_cast; ring]
        exact ⟨by push_cast; linarith, le_rfl⟩
      have hsub : ∀ s ∈ Set.Icc (((3 * i : ℕ) : ℝ) * h) (((3 * (i + 1) : ℕ) : ℝ) * h),
          s ∈ Set.Icc 0 (((3 * l : ℕ) : ℝ) * h) := fun s hs ↦
        ⟨(mul_nonneg (Nat.cast_nonneg _) hh.le).trans hs.1,
          hs.2.trans (mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.mul_le_mul_left 3 hil) hh.le)⟩
      have hpi := norm_ctPiW_le A B₀ (B₀ + dB) i hS hτ₀ hτh ht_mem hΛ₁ hw₂_nonneg
        (fun s hs ↦ hlam1_bound s (hsub s hs)) (fun s hs ↦ hw₂_bound s (hsub s hs)) hlam1_i hw₂_i
      exact (norm_matMulVec_le _ _).trans ((mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_left hexp3 (norm_nonneg _))) hpi (norm_nonneg _)
        (by positivity)).trans_eq (by ring))
  have hsum_le := (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans_eq (by
    rw [← Finset.sum_mul, Finset.sum_range_reflect (fun j ↦ ‖ctF A B₀ dB S h τ₀ ^ j‖) l,
      ← mul_assoc]))
  exact (norm_add_le _ _).trans (add_le_add (norm_matMulVec_le _ _) hsum_le)

/-- Algebraic combination assembling `ctRho` and `ctDeltaGain` from period-epoch and
inter-sample bounds. -/
theorem ctRho_deltaGain_combine {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ dB : Matrix (Fin n) (Fin m) ℝ} (S : ℝ → ℝ) {h τ₀ f₀ w₁Max w₂Max M_x xNorm : ℝ} {l : ℕ}
    (hh : 0 ≤ h) (hτh : τ₀ ≤ h) (hf₀ : 0 ≤ f₀) (hw₁ : 0 ≤ w₁Max) (hw₂ : 0 ≤ w₂Max)
    (hMx : 0 ≤ M_x)
    (hbdd_F : BddAbove (Set.range fun k : ℕ ↦ ∑ i ∈ Finset.range k, ‖ctF A B₀ dB S h τ₀ ^ i‖))
    (hbound : xNorm ≤
      ctEta A B₀ dB S h τ₀ * (‖ctF A B₀ dB S h τ₀ ^ l‖ * M_x +
        sSup (Set.range fun k : ℕ ↦ ∑ i ∈ Finset.range k, ‖ctF A B₀ dB S h τ₀ ^ i‖) *
          Real.exp (3 * ‖A‖ * h) *
          (ctAlpha1 A B₀ (B₀ + dB) S h τ₀ * (f₀ * M_x + w₁Max) +
            ctAlpha2 A B₀ (B₀ + dB) S h * w₂Max)) +
      Real.exp (3 * ‖A‖ * h) * (∫ s in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * s)) *
        (f₀ * M_x + w₁Max) +
      Real.exp (3 * ‖A‖ * h) *
        (ctAlpha1 A B₀ (B₀ + dB) S h τ₀ * (f₀ * M_x + w₁Max) +
          ctAlpha2 A B₀ (B₀ + dB) S h * w₂Max)) :
    xNorm ≤ ctRho A B₀ dB S h τ₀ l f₀ * M_x + ctDeltaGain A B₀ dB S h τ₀ * (w₁Max + w₂Max) := by
  set η : ℝ := ctEta A B₀ dB S h τ₀; set α₁ : ℝ := ctAlpha1 A B₀ (B₀ + dB) S h τ₀
  set α₂ : ℝ := ctAlpha2 A B₀ (B₀ + dB) S h; set E3 : ℝ := Real.exp (3 * ‖A‖ * h)
  set J0 : ℝ := ∫ s in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * s)
  set S_F : ℝ := sSup (Set.range fun k : ℕ ↦ ∑ i ∈ Finset.range k, ‖ctF A B₀ dB S h τ₀ ^ i‖)
  set SF_exp : ℝ := sSup (Set.range fun k : ℕ ↦
    ∑ i ∈ Finset.range k, ‖ctF A B₀ dB S h τ₀ ^ i‖ * Real.exp (3 * ‖A‖ * h))
  set Fl : ℝ := ‖ctF A B₀ dB S h τ₀ ^ l‖
  have hSF_nn : 0 ≤ S_F :=
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans (le_csSup hbdd_F ⟨0, rfl⟩)
  have ha1_nn := ctAlpha1_nonneg A B₀ (B₀ + dB) S hh hτh
  have ha2_nn := ctAlpha2_nonneg A B₀ (B₀ + dB) S hh
  have heta_nn := ctEta_nonneg A B₀ dB S h τ₀; have hE3_nn : 0 ≤ E3 := (Real.exp_pos _).le
  have hJ0_nn : 0 ≤ J0 :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ (Real.exp_pos _).le
  have hFl_nn : 0 ≤ Fl := norm_nonneg _
  have hbdd_F_exp : BddAbove (Set.range fun k : ℕ ↦
      ∑ i ∈ Finset.range k, ‖ctF A B₀ dB S h τ₀ ^ i‖ * Real.exp (3 * ‖A‖ * h)) :=
    ⟨S_F * E3, by
      rintro _ ⟨k, rfl⟩; dsimp only; rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (le_csSup hbdd_F ⟨k, rfl⟩) hE3_nn⟩
  have hSF_exp_le : S_F * E3 ≤ SF_exp := by
    have hE3_pos : 0 < E3 := Real.exp_pos _
    rw [← le_div_iff₀ hE3_pos]; refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨k, rfl⟩; dsimp only; rw [le_div_iff₀ hE3_pos, Finset.sum_mul]
    exact le_csSup hbdd_F_exp ⟨k, rfl⟩
  rw [ctRho_def, ctRho0_def, ctRho1_def, ctDeltaGain_def]
  change xNorm ≤ (η * Fl + (α₁ * η * SF_exp + E3 * J0 + E3 * α₁) * f₀) * M_x +
    (η * S_F * E3 * (α₁ + α₂) + E3 * J0 + E3 * (α₁ + α₂)) * (w₁Max + w₂Max)
  change 0 ≤ η at heta_nn; change 0 ≤ α₁ at ha1_nn; change 0 ≤ α₂ at ha2_nn
  clear_value η α₁ α₂ E3 J0 S_F SF_exp Fl
  have h1 : (α₁ * η * (S_F * E3)) * (f₀ * M_x) ≤ (α₁ * η * SF_exp) * (f₀ * M_x) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSF_exp_le (by positivity))
      (by positivity)
  have hw_gain : (η * S_F * E3 * α₁ + E3 * J0 + E3 * α₁) * w₁Max +
      (η * S_F * E3 * α₂ + E3 * α₂) * w₂Max ≤
      (η * S_F * E3 * (α₁ + α₂) + E3 * J0 + E3 * (α₁ + α₂)) * (w₁Max + w₂Max) := by
    have : 0 ≤ η * S_F * E3 * α₁ * w₂Max + E3 * J0 * w₂Max + E3 * α₁ * w₂Max +
        η * S_F * E3 * α₂ * w₁Max + E3 * α₂ * w₁Max := by positivity
    linarith
  linarith

/-- **Appendix A1 (pointwise trajectory bound on `[0, t]` with explicit bounds)**: combining
Eqs. `(x_11)` and `(x_22)` on the wait and active intervals gives
`‖x(t)‖ ≤ ρ(⌊t/(3h)⌋) sup_{[0,t]} ‖x‖ + δ(w₁Max + w₂Max)`. -/
theorem norm_ctSol_le_origin_of_bounds {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ dB : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h τ₀ f₀ w₁Max w₂Max t : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hctrl : Matrix.IsControllable A B₀) (hS : IsAdmissibleWeight h S)
    (hτ₀ : 0 ≤ τ₀) (hτh : τ₀ ≤ h) (hf₀ : 0 ≤ f₀) (hw₁ : 0 ≤ w₁Max) (hw₂ : 0 ≤ w₂Max)
    (hbdd_F : BddAbove (Set.range fun k : ℕ ↦ ∑ i ∈ Finset.range k, ‖ctF A B₀ dB S h τ₀ ^ i‖))
    (hx : IsCtSol A (B₀ + dB) (ctControl A B₀ S h (ctMeasConst τ₀ x w₂)) f w₁ x)
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s)
    (hf_bound : ∀ s ∈ Set.Icc 0 t, ‖f s (x s)‖ ≤ f₀ * ‖x s‖)
    (hw₁_bound : ∀ s ∈ Set.Icc 0 t, ‖w₁ s‖ ≤ w₁Max)
    (hw₂_bound : ∀ s ∈ Set.Icc 0 t, ‖w₂ s‖ ≤ w₂Max) (ht : 0 ≤ t) :
    ‖x t‖ ≤
      ctRho A B₀ dB S h τ₀ (Nat.floor (t / (3 * h))) f₀ * intervalSupNorm x 0 t +
        ctDeltaGain A B₀ dB S h τ₀ * (w₁Max + w₂Max) := by
  have hh := hS.pos_h; let l : ℕ := Nat.floor (t / (3 * h))
  let t₀ : ℝ := ((3 * l : ℕ) : ℝ) * h; let a : ℝ := ((3 * l + 2 : ℕ) : ℝ) * h
  let b : ℝ := ((3 * l + 3 : ℕ) : ℝ) * h; have h3h : 0 < 3 * h := by positivity
  have ht₀_nn : 0 ≤ t₀ := mul_nonneg (Nat.cast_nonneg _) hh.le
  have ht₀_eq : t₀ = 3 * (l : ℝ) * h := by dsimp only [t₀]; push_cast; ring
  have hb_eq : b = 3 * (l : ℝ) * h + 3 * h := by dsimp only [b]; push_cast; ring
  have ht₀t : t₀ ≤ t := by
    have := (le_div_iff₀ h3h).mp (Nat.floor_le (div_nonneg ht h3h.le)); linarith
  have htb : t ≤ b := by have := (div_lt_iff₀ h3h).mp (Nat.lt_floor_add_one (t / (3 * h))); linarith
  let M_x : ℝ := intervalSupNorm x 0 t; let lam1Max : ℝ := f₀ * M_x + w₁Max
  have hMx_nn : 0 ≤ M_x := intervalSupNorm_nonneg x 0 t; have hΛ₁ : 0 ≤ lam1Max := by
    dsimp only [lam1Max]; positivity
  have hx_cont : ContinuousOn x (Set.Icc 0 t) := hx.continuousOn.mono Set.Icc_subset_Ici_self
  have hlam1_bd : ∀ s ∈ Set.Icc 0 t, ‖f s (x s) + w₁ s‖ ≤ lam1Max := fun s hs ↦
    (norm_add_le _ _).trans (by
      have := mul_le_mul_of_nonneg_left (norm_le_intervalSupNorm hx_cont hs) hf₀
      linarith [hf_bound s hs, hw₁_bound s hs])
  have hSF_ge : ∑ j ∈ Finset.range l, ‖ctF A B₀ dB S h τ₀ ^ j‖ ≤
      sSup (Set.range fun k : ℕ ↦ ∑ i ∈ Finset.range k, ‖ctF A B₀ dB S h τ₀ ^ i‖) :=
        le_csSup hbdd_F ⟨l, rfl⟩
  have ha1_nn := ctAlpha1_nonneg A B₀ (B₀ + dB) S hh.le hτh
  have ha2_nn := ctAlpha2_nonneg A B₀ (B₀ + dB) S hh.le
  have heta_nn := ctEta_nonneg A B₀ dB S h τ₀; have hE3_ge1 : 1 ≤ Real.exp (3 * ‖A‖ * h) :=
    Real.one_le_exp (by positivity)
  have hJ0_nn : 0 ≤ ∫ s in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * s) :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ (Real.exp_pos _).le
  have hx0 : ‖x 0‖ ≤ M_x := norm_le_intervalSupNorm hx_cont ⟨le_rfl, ht⟩
  have hx_per : ‖x t₀‖ ≤ ‖ctF A B₀ dB S h τ₀ ^ l‖ * M_x +
      sSup (Set.range fun k : ℕ ↦ ∑ i ∈ Finset.range k, ‖ctF A B₀ dB S h τ₀ ^ i‖) *
        Real.exp (3 * ‖A‖ * h) *
        (ctAlpha1 A B₀ (B₀ + dB) S h τ₀ * lam1Max + ctAlpha2 A B₀ (B₀ + dB) S h * w₂Max) :=
    (norm_ctSol_period_le l hctrl hS hτ₀ hτh hx hw₂_int hΛ₁ hw₂
      (fun s hs ↦ hlam1_bd s ⟨hs.1, hs.2.trans ht₀t⟩)
      (fun s hs ↦ hw₂_bound s ⟨hs.1, hs.2.trans ht₀t⟩)).trans (by gcongr)
  refine ctRho_deltaGain_combine S hh.le hτh hf₀ hw₁ hw₂ hMx_nn hbdd_F ?_
  obtain ⟨hw₂_l, _, hlam1_b⟩ := ctActControl_intervalIntegrable A B₀ dB l hS hτh hx hw₂_int
  have hr_mem : t - 3 * (l : ℝ) * h ∈ Set.Icc (0 : ℝ) (3 * h) := ⟨by linarith, by linarith⟩
  have he_ts : ‖NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A)‖ ≤ Real.exp (3 * ‖A‖ * h) :=
    (l2_opNorm_exp_smul_le A (t - 3 * (l : ℝ) * h)).trans (Real.exp_le_exp.mpr
      (by rw [abs_of_nonneg hr_mem.1]; nlinarith [norm_nonneg A, hr_mem.2]))
  rcases le_or_gt t a with hta | hat
  · have hint_w := norm_waitIntegral_end_le A (h := h) ht₀t (by linarith) hΛ₁
      (fun s hs ↦ hlam1_bd s ⟨ht₀_nn.trans hs.1, hs.2⟩)
      (hlam1_b.mono_set (uIcc_subset_uIcc_of_le ht₀t (ht₀t.trans htb) le_rfl htb))
    have hx_w : ‖x t‖ ≤ Real.exp (3 * ‖A‖ * h) * ‖x t₀‖ +
        (∫ s in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * s)) * lam1Max := by
      rw [ctSol_eq_on_wait hx hh l ⟨ht₀t, hta⟩]; exact (norm_add_le _ _).trans
        (add_le_add
          ((norm_matMulVec_le _ _).trans (mul_le_mul_of_nonneg_right he_ts (norm_nonneg _)))
          hint_w)
    have h1 := mul_le_mul (exp_three_mul_le_ctEta A B₀ dB τ₀ hS) hx_per (norm_nonneg _) heta_nn
    have h2 := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hJ0_nn hE3_ge1) hΛ₁
    have h3 : 0 ≤ Real.exp (3 * ‖A‖ * h) *
        (ctAlpha1 A B₀ (B₀ + dB) S h τ₀ * lam1Max + ctAlpha2 A B₀ (B₀ + dB) S h * w₂Max) := by
          positivity
    linarith
  · have hpi := norm_ctPiW_le A B₀ (B₀ + dB) l hS hτ₀ hτh ⟨hat.le, htb⟩ hΛ₁ hw₂
      (fun s hs ↦ hlam1_bd s ⟨ht₀_nn.trans hs.1, hs.2⟩)
      (fun s hs ↦ hw₂_bound s ⟨ht₀_nn.trans hs.1, hs.2⟩) hlam1_b hw₂_l
    have hmat_le : ‖NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A) *
        ctDelta A B₀ S h τ₀ l t + ctTheta A B₀ dB S h τ₀ l t‖ ≤ ctEta A B₀ dB S h τ₀ := by
      rw [ctDelta_def, ctTheta_def]
      have hadd := norm_add_le (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A) *
          ctDeltaBlock A B₀ S h τ₀ (t - 3 * (l : ℝ) * h))
        (ctThetaBlock A B₀ dB S h τ₀ (t - 3 * (l : ℝ) * h))
      have hmul := (Matrix.l2_opNorm_mul (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A))
        (ctDeltaBlock A B₀ S h τ₀ (t - 3 * (l : ℝ) * h))).trans
        (mul_le_mul_of_nonneg_right he_ts (norm_nonneg _))
      have h1 : 0 ≤ Real.exp (3 * ‖A‖ * h) := (Real.exp_pos _).le
      have ha_eq : a = 2 * h + 3 * (l : ℝ) * h := by dsimp only [a]; push_cast; ring
      have hb_eq' : b = 3 * h + 3 * (l : ℝ) * h := by dsimp only [b]; push_cast; ring
      have hr_act : t - 3 * (l : ℝ) * h ∈ Set.Icc (2 * h) (3 * h) :=
        ⟨by linarith [hat], by linarith [htb]⟩
      linarith [norm_delta_theta_le_ctEta A B₀ dB τ₀ hS hr_act]
    have hx_a : ‖x t‖ ≤ ctEta A B₀ dB S h τ₀ * ‖x t₀‖ + Real.exp (3 * ‖A‖ * h) *
        (ctAlpha1 A B₀ (B₀ + dB) S h τ₀ * lam1Max + ctAlpha2 A B₀ (B₀ + dB) S h * w₂Max) := by
      rw [ctSol_eq_on_act l hS hτ₀ hτh hx hw₂_int ⟨hat.le, htb⟩]
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_matMulVec_le _ _).trans (mul_le_mul_of_nonneg_right hmat_le (norm_nonneg _)))
        ((norm_matMulVec_le _ _).trans (mul_le_mul he_ts hpi (norm_nonneg _) (by positivity))))
    have h1 := mul_le_mul_of_nonneg_left hx_per heta_nn
    have h2 : 0 ≤ Real.exp (3 * ‖A‖ * h) * (∫ s in (0 : ℝ)..(3 * h),
      Real.exp (‖A‖ * s)) * lam1Max := by
      positivity
    linarith

/-- **Appendix A1 (pointwise trajectory bound with local `[0, t]` disturbance suprema)**: under
local boundedness `IsLocallyBoundedOnIci` of `w₁` and `w₂`,
`‖x(t)‖ ≤ ρ(⌊t/(3h)⌋) |x|_{[0,t]} + δ(|w₁|_{[0,t]} + |w₂|_{[0,t]})`. -/
theorem norm_ctSol_le_origin {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ dB : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h τ₀ f₀ t : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hctrl : Matrix.IsControllable A B₀) (hS : IsAdmissibleWeight h S)
    (hτ₀ : 0 ≤ τ₀) (hτh : τ₀ ≤ h) (hf₀ : 0 ≤ f₀)
    (hbdd_F : BddAbove (Set.range fun k : ℕ ↦ ∑ i ∈ Finset.range k, ‖ctF A B₀ dB S h τ₀ ^ i‖))
    (hx : IsCtSol A (B₀ + dB) (ctControl A B₀ S h (ctMeasConst τ₀ x w₂)) f w₁ x)
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s)
    (hw₁_bdd : IsLocallyBoundedOnIci w₁) (hw₂_bdd : IsLocallyBoundedOnIci w₂)
    (hf_bound : ∀ s ∈ Set.Icc 0 t, ‖f s (x s)‖ ≤ f₀ * ‖x s‖) (ht : 0 ≤ t) :
    ‖x t‖ ≤
      ctRho A B₀ dB S h τ₀ (Nat.floor (t / (3 * h))) f₀ * intervalSupNorm x 0 t +
        ctDeltaGain A B₀ dB S h τ₀ * (intervalSupNorm w₁ 0 t + intervalSupNorm w₂ 0 t) :=
  norm_ctSol_le_origin_of_bounds hctrl hS hτ₀ hτh hf₀ (intervalSupNorm_nonneg w₁ 0 t)
    (intervalSupNorm_nonneg w₂ 0 t) hbdd_F hx hw₂_int hf_bound
    (fun _ hs ↦ hw₁_bdd.norm_le_intervalSupNorm le_rfl hs)
    (fun _ hs ↦ hw₂_bdd.norm_le_intervalSupNorm le_rfl hs) ht

/-- Boundedness of partial power sums of `ctF` whenever `ctRho A B₀ dB S h τ₀ q f₀ < 1`
and `1 ≤ n`. -/
theorem bddAbove_ctF_pow_of_ctRho_lt_one {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ dB : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h τ₀ f₀ : ℝ}
    (hn : 1 ≤ n) (hS : IsAdmissibleWeight h S) (hτh : τ₀ ≤ h) (hf₀ : 0 ≤ f₀)
    (hρ : ctRho A B₀ dB S h τ₀ q f₀ < 1) :
    BddAbove (Set.range fun k : ℕ ↦ ∑ i ∈ Finset.range k, ‖ctF A B₀ dB S h τ₀ ^ i‖) := by
  have hη : 1 ≤ ctEta A B₀ dB S h τ₀ := one_le_ctEta A B₀ dB τ₀ hS
  have hρ1 : 0 ≤ ctRho1 A B₀ dB S h τ₀ * f₀ :=
    mul_nonneg (ctRho1_nonneg A B₀ dB S hS.pos_h.le hτh) hf₀
  have hFq_le : ‖ctF A B₀ dB S h τ₀ ^ q‖ ≤ ctRho A B₀ dB S h τ₀ q f₀ := by
    rw [ctRho_def, ctRho0_def]
    nlinarith [norm_nonneg (ctF A B₀ dB S h τ₀ ^ q)]
  have hq : 1 ≤ q := by
    by_contra hq0
    have hq_eq : q = 0 := by omega
    rw [hq_eq, pow_zero, l2_opNorm_one_eq_one hn] at hFq_le
    rw [hq_eq] at hρ
    linarith
  exact bddAbove_sum_pow_of_pow_le_lt_one (ctF A B₀ dB S h τ₀) hn hq
    (ctRho_nonneg A B₀ dB S q hS.pos_h.le hτh hf₀) hρ hFq_le

/-- Boundedness of partial power sums of `ctF` in the unperturbed case `dB = 0` under
nilpotency `A ^ q = 0` and `1 ≤ n`. -/
theorem bddAbove_ctF_pow_of_zero_dB {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h τ₀ : ℝ)
    (hn : 1 ≤ n) (hA : A ^ q = 0) :
    BddAbove (Set.range fun k : ℕ ↦ ∑ i ∈ Finset.range k, ‖ctF A B₀ 0 S h τ₀ ^ i‖) := by
  have hq : 1 ≤ q := by
    by_contra hq0
    have hq_eq : q = 0 := by omega
    rw [hq_eq, pow_zero] at hA
    have hdiag := congr_fun (congr_fun hA ⟨0, hn⟩) ⟨0, hn⟩; simp at hdiag
  exact bddAbove_sum_pow_of_pow_le_lt_one (ctF A B₀ 0 S h τ₀) hn hq le_rfl zero_lt_one
    (by rw [ctF_pow_eq_zero_of_zero_dB B₀ S h τ₀ hA le_rfl, norm_zero])

private lemma nat_floor_div_three_mul_aux {h t : ℝ} {l : ℕ} (hh : 0 < h)
    (hl : ((3 * l : ℕ) : ℝ) * h ≤ t) (hr : t < ((3 * l + 3 : ℕ) : ℝ) * h) :
    Nat.floor (t / (3 * h)) = l := by
  have h3h : 0 < 3 * h := by positivity
  refine (Nat.floor_eq_iff (div_nonneg ((mul_nonneg (Nat.cast_nonneg _) hh.le).trans hl)
    h3h.le)).mpr ⟨(le_div_iff₀ h3h).mpr ?_, (div_lt_iff₀ h3h).mpr ?_⟩
  · push_cast at hl ⊢; linarith
  · push_cast at hr ⊢; linarith

private lemma ctControl_shift_three_mul {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h τ₀ : ℝ}
    (x w₂ : ℝ → EuclideanSpace ℝ (Fin n)) (hS : IsAdmissibleWeight h S) (k : ℕ)
    {s : ℝ} (hs : 0 ≤ s) :
    ctControl A B₀ S h (ctMeasConst τ₀ x w₂) (((3 * k : ℕ) : ℝ) * h + s) =
      ctControl A B₀ S h
        (ctMeasConst τ₀ (fun r ↦ x (((3 * k : ℕ) : ℝ) * h + r))
          (fun r ↦ w₂ (((3 * k : ℕ) : ℝ) * h + r))) s := by
  set T₀ : ℝ := ((3 * k : ℕ) : ℝ) * h
  have hh := hS.pos_h
  have h3h : 0 < 3 * h := by positivity
  have hT₀_nn : 0 ≤ T₀ := mul_nonneg (Nat.cast_nonneg _) hh.le
  rcases le_or_gt s (2 * h) with hs_wait | hs_act
  · have hs_mem : s ∈ Set.Icc (((3 * 0 : ℕ) : ℝ) * h) (((3 * 0 + 2 : ℕ) : ℝ) * h) :=
      ⟨by simp [hs], by push_cast; linarith⟩
    have hTs_mem : T₀ + s ∈ Set.Icc (((3 * k : ℕ) : ℝ) * h) (((3 * k + 2 : ℕ) : ℝ) * h) := by
      refine ⟨by dsimp only [T₀]; linarith, ?_⟩
      dsimp only [T₀]; push_cast; linarith
    rw [ctControl_eq_zero_of_mem_Icc A B₀ S _ hh hTs_mem,
      ctControl_eq_zero_of_mem_Icc A B₀ S _ hh hs_mem]
  · let l : ℕ := Nat.floor (s / (3 * h))
    have hl_lo : ((3 * l : ℕ) : ℝ) * h ≤ s := by
      have := (le_div_iff₀ h3h).mp (Nat.floor_le (div_nonneg hs h3h.le))
      push_cast; linarith
    have hl_hi : s < ((3 * l + 3 : ℕ) : ℝ) * h := by
      have := (div_lt_iff₀ h3h).mp (Nat.lt_floor_add_one (s / (3 * h)))
      push_cast; linarith
    have hTs_lo : ((3 * (k + l) : ℕ) : ℝ) * h ≤ T₀ + s := by
      dsimp only [T₀]; push_cast at hl_lo ⊢; linarith
    have hTs_hi : T₀ + s < ((3 * (k + l) + 3 : ℕ) : ℝ) * h := by
      dsimp only [T₀]; push_cast at hl_hi ⊢; linarith
    have hfl_Ts : Nat.floor ((T₀ + s) / (3 * h)) = k + l :=
      nat_floor_div_three_mul_aux hh hTs_lo hTs_hi
    have hsw : ctSwitch h (T₀ + s) = ctSwitch h s := by
      rw [ctSwitch_def, ctSwitch_def]; dsimp only
      rw [hfl_Ts, show Nat.floor (s / (3 * h)) = l from rfl]
      have hcast : ((3 * (k + l) + 2 : ℕ) : ℝ) * h = T₀ + ((3 * l + 2 : ℕ) : ℝ) * h := by
        dsimp only [T₀]; push_cast; ring
      by_cases hle : s ≤ ((3 * l + 2 : ℕ) : ℝ) * h
      · have hle' : T₀ + s ≤ ((3 * (k + l) + 2 : ℕ) : ℝ) * h := by linarith
        rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hle' hnot),
          ite_eq_left_iff.mpr (fun hnot ↦ absurd hle hnot)]
      · have hle' : ¬ T₀ + s ≤ ((3 * (k + l) + 2 : ℕ) : ℝ) * h := by linarith
        rw [ite_eq_right_iff.mpr (fun hyes ↦ absurd hyes hle'),
          ite_eq_right_iff.mpr (fun hyes ↦ absurd hyes hle)]
    have hgain : ctGain A B₀ S h (T₀ + s) = ctGain A B₀ S h s := by
      rw [ctGain_eq_block A B₀ S hh ⟨hTs_lo, hTs_hi⟩,
        ctGain_eq_block A B₀ S hh ⟨hl_lo, hl_hi⟩]
      congr 1; dsimp only [T₀]; push_cast; ring
    have hS_eq : S (T₀ + s) = S s := by
      rw [show T₀ + s = s + 3 * (k : ℝ) * h by dsimp only [T₀]; push_cast; ring]
      exact hS.add_three_mul k hs
    have hsh_pos : 0 < s - h := by linarith
    have hTsh_pos : 0 < T₀ + s - h := by linarith
    have hmeas : ctMeasConst τ₀ x w₂ (T₀ + s - h) =
        ctMeasConst τ₀ (fun r ↦ x (T₀ + r)) (fun r ↦ w₂ (T₀ + r)) (s - h) := by
      rw [ctMeasConst_of_pos hTsh_pos, ctMeasConst_of_pos hsh_pos]
      rw [show T₀ + s - h - τ₀ = T₀ + (s - h - τ₀) by ring,
        show T₀ + s - h = T₀ + (s - h) by ring]
    rw [ctControl_def, ctControl_def, hS_eq, hsw, hgain, hmeas]

/-- **Appendix A1 (`paper.tex:1906-1915`, $3kh$-time-shift invariance)**: restarting a
closed-loop trajectory at cycle boundary `T₀ = ((3 * k : ℕ) : ℝ) * h` yields an `IsCtSol`
for the shifted forcing `f (T₀ + ·)` and shifted disturbances `w₁ (T₀ + ·)`, `w₂ (T₀ + ·)`,
using $3h$-periodicity `hS.add_three_mul` of `S`, `ctSwitch`, and `ctGain`. -/
theorem isCtSol_shift_three_mul {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ B : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h τ₀ : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin n)} (hS : IsAdmissibleWeight h S) (k : ℕ)
    (hx : IsCtSol A B (ctControl A B₀ S h (ctMeasConst τ₀ x w₂)) f w₁ x) :
    IsCtSol A B
      (ctControl A B₀ S h
        (ctMeasConst τ₀ (fun s ↦ x (((3 * k : ℕ) : ℝ) * h + s))
          (fun s ↦ w₂ (((3 * k : ℕ) : ℝ) * h + s))))
      (fun s v ↦ f (((3 * k : ℕ) : ℝ) * h + s) v)
      (fun s ↦ w₁ (((3 * k : ℕ) : ℝ) * h + s))
      (fun s ↦ x (((3 * k : ℕ) : ℝ) * h + s)) := by
  let T₀ : ℝ := ((3 * k : ℕ) : ℝ) * h
  have hT₀ : 0 ≤ T₀ := mul_nonneg (Nat.cast_nonneg _) hS.pos_h.le
  let x' : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ x (T₀ + s)
  let w₂' : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ w₂ (T₀ + s)
  let g : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
    matMulVec A (x s) + matMulVec B (ctControl A B₀ S h (ctMeasConst τ₀ x w₂) s) +
      f s (x s) + w₁ s
  let g' : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
    matMulVec A (x' s) + matMulVec B (ctControl A B₀ S h (ctMeasConst τ₀ x' w₂') s) +
      f (T₀ + s) (x' s) + w₁ (T₀ + s)
  have hg_eq : ∀ s : ℝ, 0 ≤ s → g' s = g (T₀ + s) := fun s hs ↦ by
    dsimp only [g', g, x', w₂', T₀]
    rw [ctControl_shift_three_mul A B₀ x w₂ hS k hs]
  rw [isCtSol_iff]
  refine ⟨hx.continuousOn.comp (continuous_const.add continuous_id).continuousOn
      fun s hs ↦ add_nonneg hT₀ hs, ?_, ?_⟩
  · intro t ht
    have hshift : IntervalIntegrable (fun s ↦ g (T₀ + s)) volume 0 t := by
      have hint : IntervalIntegrable g volume (0 + T₀) (t + T₀) := by
        simpa only [zero_add, add_comm t T₀] using hx.intervalIntegrable_on hT₀ (add_nonneg hT₀ ht)
      have hc := hint.comp_add_right T₀
      rw [add_sub_cancel_right, add_sub_cancel_right] at hc
      simpa only [add_comm T₀] using hc
    refine hshift.congr_ae ?_
    rw [Set.uIoc_of_le ht]
    exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ (hg_eq s hs.1.le).symm
  · intro t ht
    have h1 := hx.integral_eq_sub hT₀ (add_nonneg hT₀ ht)
    have h2 : (∫ s in (0 : ℝ)..t, g' s) = ∫ s in T₀..(T₀ + t), g s := by
      calc
        (∫ s in (0 : ℝ)..t, g' s)
          = ∫ s in (0 : ℝ)..t, g (s + T₀) := by
            refine intervalIntegral.integral_congr fun s hs ↦ ?_
            rw [Set.uIcc_of_le ht] at hs
            rw [hg_eq s hs.1, add_comm]
        _ = ∫ s in T₀..(T₀ + t), g s := by
            rw [intervalIntegral.integral_comp_add_right g T₀, zero_add, add_comm t T₀]
    dsimp only [x', g', g] at h1 h2 ⊢
    rw [add_zero, h2, ← h1]

/-- **Appendix A1 (`paper.tex:1906-1915`, moving-window contraction with explicit bounds)**:
restarting from the cycle boundary `T₀ = ((3 * (l - q) : ℕ) : ℝ) * h` (with `l = ⌊t / (3h)⌋`),
for all `t ≥ 3 * (q + 1) * h`,
`‖x(t)‖ ≤ ρ(q) |x|_{[t - 3(q+1)h, t]} + δ(w₁Max + w₂Max)`. -/
theorem norm_ctSol_delay_contraction_window_of_bounds {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ dB : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h τ₀ f₀ w₁Max w₂Max t : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hctrl : Matrix.IsControllable A B₀) (hS : IsAdmissibleWeight h S)
    (hτ₀ : 0 ≤ τ₀) (hτh : τ₀ ≤ h) (hf₀ : 0 ≤ f₀) (hw₁ : 0 ≤ w₁Max) (hw₂ : 0 ≤ w₂Max)
    (hbdd_F : BddAbove (Set.range fun k : ℕ ↦ ∑ i ∈ Finset.range k, ‖ctF A B₀ dB S h τ₀ ^ i‖))
    (hx : IsCtSol A (B₀ + dB) (ctControl A B₀ S h (ctMeasConst τ₀ x w₂)) f w₁ x)
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s)
    (hf_bound : ∀ s ∈ Set.Icc (t - 3 * ((q : ℝ) + 1) * h) t, ‖f s (x s)‖ ≤ f₀ * ‖x s‖)
    (hw₁_bound : ∀ s ∈ Set.Icc (t - 3 * ((q : ℝ) + 1) * h) t, ‖w₁ s‖ ≤ w₁Max)
    (hw₂_bound : ∀ s ∈ Set.Icc (t - 3 * ((q : ℝ) + 1) * h) t, ‖w₂ s‖ ≤ w₂Max)
    (ht : 3 * ((q : ℝ) + 1) * h ≤ t) :
    ‖x t‖ ≤
      ctRho A B₀ dB S h τ₀ q f₀ * intervalSupNorm x (t - 3 * ((q : ℝ) + 1) * h) t +
        ctDeltaGain A B₀ dB S h τ₀ * (w₁Max + w₂Max) := by
  have hh := hS.pos_h
  have h3h : 0 < 3 * h := by positivity
  have hwin_nn : 0 ≤ t - 3 * ((q : ℝ) + 1) * h := sub_nonneg.mpr ht
  have ht_nn : 0 ≤ t := le_trans (by positivity) ht
  let l : ℕ := Nat.floor (t / (3 * h))
  have hl_lo : ((3 * l : ℕ) : ℝ) * h ≤ t := by
    have := (le_div_iff₀ h3h).mp (Nat.floor_le (div_nonneg ht_nn h3h.le))
    push_cast; linarith
  have hl_hi : t < ((3 * l + 3 : ℕ) : ℝ) * h := by
    have := (div_lt_iff₀ h3h).mp (Nat.lt_floor_add_one (t / (3 * h)))
    push_cast; linarith
  have hql : q ≤ l := Nat.le_floor ((le_div_iff₀ h3h).mpr (by nlinarith [hh.le]))
  let k : ℕ := l - q
  let T₀ : ℝ := ((3 * k : ℕ) : ℝ) * h
  have hT₀_nn : 0 ≤ T₀ := mul_nonneg (Nat.cast_nonneg _) hh.le
  have hT₀_eq : T₀ = 3 * (l : ℝ) * h - 3 * (q : ℝ) * h := by
    have hkq : ((k : ℕ) : ℝ) = (l : ℝ) - (q : ℝ) := by dsimp only [k]; rw [Nat.cast_sub hql]
    dsimp only [T₀]; rw [Nat.cast_mul]; push_cast; rw [hkq]; ring
  let t' : ℝ := t - T₀
  have ht'_lo : ((3 * q : ℕ) : ℝ) * h ≤ t' := by
    dsimp only [t']; push_cast at hl_lo ⊢; linarith [hT₀_eq]
  have ht'_hi : t' < ((3 * q + 3 : ℕ) : ℝ) * h := by
    dsimp only [t']; push_cast at hl_hi ⊢; linarith [hT₀_eq]
  have ht'_nn : 0 ≤ t' := (mul_nonneg (Nat.cast_nonneg _) hh.le).trans ht'_lo
  have hfl_t' : Nat.floor (t' / (3 * h)) = q :=
    nat_floor_div_three_mul_aux hh ht'_lo ht'_hi
  have hwin_le_T₀ : t - 3 * ((q : ℝ) + 1) * h ≤ T₀ := by
    push_cast at hl_hi; linarith [hT₀_eq]
  have hT₀_le_t : T₀ ≤ t := sub_nonneg.mp ht'_nn
  have hsub : Set.Icc T₀ t ⊆ Set.Icc (t - 3 * ((q : ℝ) + 1) * h) t :=
    Set.Icc_subset_Icc_left hwin_le_T₀
  let x' : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ x (T₀ + s)
  let w₁' : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ w₁ (T₀ + s)
  let w₂' : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ w₂ (T₀ + s)
  let f' : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun s v ↦ f (T₀ + s) v
  have hx' : IsCtSol A (B₀ + dB) (ctControl A B₀ S h (ctMeasConst τ₀ x' w₂')) f' w₁' x' :=
    isCtSol_shift_three_mul hS k hx
  have hw₂'_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂' volume 0 s := fun s hs ↦ by
    have hint : IntervalIntegrable w₂ volume (0 + T₀) (s + T₀) := by
      simpa only [zero_add, add_comm s T₀] using
        (hw₂_int T₀ hT₀_nn).symm.trans (hw₂_int (T₀ + s) (add_nonneg hT₀_nn hs))
    have hc := hint.comp_add_right T₀
    rw [add_sub_cancel_right, add_sub_cancel_right] at hc
    simpa only [w₂', add_comm T₀] using hc
  have hmem : ∀ s ∈ Set.Icc 0 t', T₀ + s ∈ Set.Icc (t - 3 * ((q : ℝ) + 1) * h) t :=
    fun s hs ↦ hsub ⟨by linarith [hs.1], by dsimp only [t'] at hs; linarith [hs.2]⟩
  have hbound := norm_ctSol_le_origin_of_bounds hctrl hS hτ₀ hτh hf₀ hw₁ hw₂ hbdd_F hx' hw₂'_int
    (fun s hs ↦ hf_bound (T₀ + s) (hmem s hs))
    (fun s hs ↦ hw₁_bound (T₀ + s) (hmem s hs))
    (fun s hs ↦ hw₂_bound (T₀ + s) (hmem s hs)) ht'_nn
  rw [hfl_t'] at hbound
  have hx't' : x' t' = x t := by dsimp only [x', t']; rw [add_sub_cancel]
  have hsup_eq : intervalSupNorm x' 0 t' = intervalSupNorm x T₀ t := by
    dsimp only [x', t']
    rw [intervalSupNorm_comp_add_left, add_zero, add_sub_cancel]
  have hx_cont : ContinuousOn x (Set.Icc (t - 3 * ((q : ℝ) + 1) * h) t) :=
    hx.continuousOn.mono fun _ hs ↦ hwin_nn.trans hs.1
  have hsup_mono : intervalSupNorm x T₀ t ≤ intervalSupNorm x (t - 3 * ((q : ℝ) + 1) * h) t :=
    intervalSupNorm_mono hT₀_le_t hsub hx_cont
  have hρ_nn := ctRho_nonneg A B₀ dB S q hh.le hτh hf₀
  rw [hx't', hsup_eq] at hbound
  linarith [mul_le_mul_of_nonneg_left hsup_mono hρ_nn]

/-- **Appendix A1 (`paper.tex:1906-1915`, moving-window contraction with local suprema)**:
under `IsLocallyBoundedOnIci` for `w₁` and `w₂`, for all `t ≥ 3 * (q + 1) * h`,
`‖x(t)‖ ≤ ρ(q) |x|_{[t - 3(q+1)h, t]} + δ(|w₁|_{[t - 3(q+1)h, t]} + |w₂|_{[t - 3(q+1)h, t]})`. -/
theorem norm_ctSol_delay_contraction_window {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ dB : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h τ₀ f₀ t : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hctrl : Matrix.IsControllable A B₀) (hS : IsAdmissibleWeight h S)
    (hτ₀ : 0 ≤ τ₀) (hτh : τ₀ ≤ h) (hf₀ : 0 ≤ f₀)
    (hbdd_F : BddAbove (Set.range fun k : ℕ ↦ ∑ i ∈ Finset.range k, ‖ctF A B₀ dB S h τ₀ ^ i‖))
    (hx : IsCtSol A (B₀ + dB) (ctControl A B₀ S h (ctMeasConst τ₀ x w₂)) f w₁ x)
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s)
    (hw₁_bdd : IsLocallyBoundedOnIci w₁) (hw₂_bdd : IsLocallyBoundedOnIci w₂)
    (hf_bound : ∀ s ∈ Set.Icc (t - 3 * ((q : ℝ) + 1) * h) t, ‖f s (x s)‖ ≤ f₀ * ‖x s‖)
    (ht : 3 * ((q : ℝ) + 1) * h ≤ t) :
    ‖x t‖ ≤
      ctRho A B₀ dB S h τ₀ q f₀ * intervalSupNorm x (t - 3 * ((q : ℝ) + 1) * h) t +
        ctDeltaGain A B₀ dB S h τ₀ *
          (intervalSupNorm w₁ (t - 3 * ((q : ℝ) + 1) * h) t +
            intervalSupNorm w₂ (t - 3 * ((q : ℝ) + 1) * h) t) := by
  have hwin_nn : 0 ≤ t - 3 * ((q : ℝ) + 1) * h := sub_nonneg.mpr ht
  exact norm_ctSol_delay_contraction_window_of_bounds hctrl hS hτ₀ hτh hf₀
    (intervalSupNorm_nonneg w₁ _ _) (intervalSupNorm_nonneg w₂ _ _) hbdd_F hx hw₂_int
    hf_bound (fun _ hs ↦ hw₁_bdd.norm_le_intervalSupNorm hwin_nn hs)
    (fun _ hs ↦ hw₂_bdd.norm_le_intervalSupNorm hwin_nn hs) ht

end AppendixA1Bounds

end Papers.arxiv_2607_24595
