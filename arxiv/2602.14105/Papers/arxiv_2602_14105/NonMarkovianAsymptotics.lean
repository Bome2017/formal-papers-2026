module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naomichi Hatano, Gonzalo Ordonez,
   "Non-Hermitian Quantum Mechanics of Open Quantum Systems: Revisiting The One-Body Problem",
   arXiv:2602.14105 (v1), https://arxiv.org/abs/2602.14105v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.BesselZero
public import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Papers.arxiv_2602_14105.ContourDynamicsAndBessel
public import Papers.arxiv_2602_14105.TightBindingScattering

import PaperLib.Analysis.SpecialFunctions.ArctanTaylor
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral

/-!
# Non-Markovian Dynamics, Zeno Effect & Saddle-Point Asymptotics (`arXiv:2602.14105`)

Formalization of Sec. 4.1 (`eq1280a`--`eq1310`, `fig18`, `L2308`--`L2316`), Sec. 4.2
(`eq1360`--`eq1425`, `fig19`--`fig20`), App. F (`eqF20`--`eqF30`, `L3287`:
`tendsto_exp_decay_limit`), and App. G (`eqG10`, `figG1`, `L3291`--`L3347`) from Hatano and
Ordonez (`arXiv:2602.14105v1`), including disproof witnesses and repairs for source discrepancies
`L2314`, `L2347`, `L2383`, `eq1420`, `eqG10`, `L3341`, and `L3343`.
-/

public section

namespace Papers.arxiv_2602_14105

open scoped InnerProductSpace Real Topology

noncomputable section

/-! ### 1. Feshbach TDSE & Memory Kernels (`eq1280a`--`eq1310`, `L2308`--`L2316`) -/

/-- Duhamel solution for the Feshbach environment component `Q̂ |Ψ(t)⟩` (`eq1300`). -/
def duhamelEnvSol {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] (H_QP : E₁ →L[ℂ] E₂) (H_QQ : E₂ →L[ℂ] E₂)
    (ℏ : ℝ) (p : ℝ → E₁) (q₀ : E₂) (t : ℝ) : E₂ :=
  timeEvolCLM H_QQ t ℏ q₀ +
    (Complex.I * (ℏ : ℂ))⁻¹ • ∫ τ in (0 : ℝ)..t, timeEvolCLM H_QQ (t - τ) ℏ (H_QP (p τ))

theorem duhamelEnvSol_def {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] (H_QP : E₁ →L[ℂ] E₂) (H_QQ : E₂ →L[ℂ] E₂)
    (ℏ : ℝ) (p : ℝ → E₁) (q₀ : E₂) :
    duhamelEnvSol H_QP H_QQ ℏ p q₀ = fun t ↦ timeEvolCLM H_QQ t ℏ q₀ +
      (Complex.I * (ℏ : ℂ))⁻¹ •
        ∫ τ in (0 : ℝ)..t, timeEvolCLM H_QQ (t - τ) ℏ (H_QP (p τ)) := by rfl

@[simp, grind =]
theorem duhamelEnvSol_apply {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] (H_QP : E₁ →L[ℂ] E₂) (H_QQ : E₂ →L[ℂ] E₂)
    (ℏ : ℝ) (p : ℝ → E₁) (q₀ : E₂) (t : ℝ) :
    duhamelEnvSol H_QP H_QQ ℏ p q₀ t = timeEvolCLM H_QQ t ℏ q₀ +
      (Complex.I * (ℏ : ℂ))⁻¹ •
        ∫ τ in (0 : ℝ)..t, timeEvolCLM H_QQ (t - τ) ℏ (H_QP (p τ)) := by rfl

private def restrictScalarsCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    (E →L[ℂ] E) →L[ℝ] (E →L[ℝ] E) :=
  LinearMap.mkContinuous
    { toFun := ContinuousLinearMap.restrictScalars ℝ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun A ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ A.le_opNorm x)

private lemma hasDerivAt_timeEvolCLM_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (H : E →L[ℂ] E) (t ℏ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ timeEvolCLM H u ℏ)
      ((-(Complex.I / (ℏ : ℂ)) • H) * timeEvolCLM H t ℏ) t := by
  have heq : (fun u : ℝ ↦ timeEvolCLM H u ℏ) =
      fun u : ℝ ↦ NormedSpace.exp (u • (-(Complex.I / (ℏ : ℂ)) • H)) := by
    funext u; rw [timeEvolCLM_def]; congr 1
    rw [← smul_assoc, Complex.real_smul]; congr 1; ring
  have hd := hasDerivAt_exp_smul_const' (-(Complex.I / (ℏ : ℂ)) • H) t
  rw [← heq] at hd
  exact hd.congr_deriv (by rw [← congrFun heq t])

private lemma hasDerivAt_timeEvolCLM_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (H : E →L[ℂ] E) (t ℏ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ timeEvolCLM H (-u) ℏ)
      (timeEvolCLM H (-t) ℏ * ((Complex.I / (ℏ : ℂ)) • H)) t := by
  have heq : (fun u : ℝ ↦ timeEvolCLM H (-u) ℏ) =
      fun u : ℝ ↦ NormedSpace.exp (u • ((Complex.I / (ℏ : ℂ)) • H)) := by
    funext u; rw [timeEvolCLM_def]; congr 1
    rw [← smul_assoc, Complex.real_smul, Complex.ofReal_neg]; congr 1; ring
  have hd := hasDerivAt_exp_smul_const ((Complex.I / (ℏ : ℂ)) • H) t
  rw [← heq] at hd
  exact hd.congr_deriv (by rw [← congrFun heq t])

private lemma continuous_timeEvolCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (H : E →L[ℂ] E) (ℏ : ℝ) : Continuous (fun u : ℝ ↦ timeEvolCLM H u ℏ) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_timeEvolCLM_left H t ℏ).continuousAt

/-- The Duhamel expression `duhamelEnvSol` solves the inhomogeneous environment equation
`i ℏ q'(t) = H_QP (p t) + H_QQ (q t)` for all `t : ℝ` (`eq1280b`, `eq1300`). -/
theorem hasDerivAt_duhamelEnvSol {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂] (H_QP : E₁ →L[ℂ] E₂)
    (H_QQ : E₂ →L[ℂ] E₂) {ℏ : ℝ} (hℏ : ℏ ≠ 0) {p : ℝ → E₁} (hp : Continuous p) (q₀ : E₂)
    (t : ℝ) :
    HasDerivAt (duhamelEnvSol H_QP H_QQ ℏ p q₀)
      ((Complex.I * (ℏ : ℂ))⁻¹ • (H_QP (p t) + H_QQ (duhamelEnvSol H_QP H_QQ ℏ p q₀ t))) t := by
  let g : ℝ → E₂ := fun τ ↦ timeEvolCLM H_QQ (-τ) ℏ (H_QP (p τ))
  have hg_cont : Continuous g :=
    ((continuous_timeEvolCLM H_QQ ℏ).comp continuous_neg).clm_apply (H_QP.continuous.comp hp)
  let v : ℝ → E₂ := fun u ↦ q₀ + (Complex.I * (ℏ : ℂ))⁻¹ • ∫ τ in (0 : ℝ)..u, g τ
  have hv_deriv : HasDerivAt v ((Complex.I * (ℏ : ℂ))⁻¹ • g t) t :=
    ((intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt).const_smul
      (Complex.I * (ℏ : ℂ))⁻¹).const_add q₀
  have hdu_eq : duhamelEnvSol H_QP H_QQ ℏ p q₀ = fun u ↦ timeEvolCLM H_QQ u ℏ (v u) := by
    funext u; rw [duhamelEnvSol_apply, map_add, map_smul]; congr 2
    rw [← (timeEvolCLM H_QQ u ℏ).intervalIntegral_comp_comm (hg_cont.intervalIntegrable 0 u)]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    change timeEvolCLM H_QQ (u - τ) ℏ (H_QP (p τ)) =
      (timeEvolCLM H_QQ u ℏ ∘L timeEvolCLM H_QQ (-τ) ℏ) (H_QP (p τ))
    rw [← timeEvolCLM_add, sub_eq_add_neg]
  rw [hdu_eq]
  have hclm_r : HasDerivAt (fun u ↦ (timeEvolCLM H_QQ u ℏ).restrictScalars ℝ)
      (((-(Complex.I / (ℏ : ℂ)) • H_QQ) * timeEvolCLM H_QQ t ℏ).restrictScalars ℝ) t :=
    (restrictScalarsCLM E₂).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_timeEvolCLM_left H_QQ t ℏ)
  refine (hclm_r.clm_apply hv_deriv).congr_deriv ?_
  have hcomp : timeEvolCLM H_QQ t ℏ (g t) = H_QP (p t) := by
    change (timeEvolCLM H_QQ t ℏ ∘L timeEvolCLM H_QQ (-t) ℏ) (H_QP (p t)) = _
    rw [← timeEvolCLM_add, add_neg_cancel, timeEvolCLM_zero]; rfl
  have hscalar : -(Complex.I / (ℏ : ℂ)) = (Complex.I * (ℏ : ℂ))⁻¹ := by
    have hℏc : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
    field_simp [hℏc, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  change ((-(Complex.I / (ℏ : ℂ)) • H_QQ) (timeEvolCLM H_QQ t ℏ (v t))) +
      timeEvolCLM H_QQ t ℏ ((Complex.I * (ℏ : ℂ))⁻¹ • g t) =
      (Complex.I * (ℏ : ℂ))⁻¹ • (H_QP (p t) + H_QQ (timeEvolCLM H_QQ t ℏ (v t)))
  rw [smul_apply, map_smul, hcomp, hscalar, smul_add, add_comm]

/-- Non-Markovian Feshbach integro-differential equation (`eq1300`, `eq1310`): any differentiable
solution `Ψ(t) = (p(t), q(t))` of `i ℏ Ψ'(t) = blockOp H_PP H_PQ H_QP H_QQ (Ψ t)` with
`q(0) = 0` satisfies `q(t) = duhamelEnvSol H_QP H_QQ ℏ p 0 t` and
`i ℏ p'(t) = H_PP (p t) + (i ℏ)⁻¹ ∫ 0..t, H_PQ (exp(-i H_QQ (t - τ)/ℏ) (H_QP (p τ))) dτ`. -/
theorem nonMarkovian_integroDiffEq {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [CompleteSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    (H_PP : E₁ →L[ℂ] E₁) (H_PQ : E₂ →L[ℂ] E₁) (H_QP : E₁ →L[ℂ] E₂) (H_QQ : E₂ →L[ℂ] E₂)
    {ℏ : ℝ} (hℏ : ℏ ≠ 0) {Ψ Ψ' : ℝ → WithLp 2 (E₁ × E₂)}
    (hderiv : ∀ t, HasDerivAt Ψ (Ψ' t) t)
    (htdse : ∀ t, (Complex.I * (ℏ : ℂ)) • Ψ' t =
      ContinuousLinearMap.blockOp H_PP H_PQ H_QP H_QQ (Ψ t))
    (hq0 : (Ψ 0).snd = 0) (t : ℝ) :
    (Ψ t).snd = duhamelEnvSol H_QP H_QQ ℏ (fun τ ↦ (Ψ τ).fst) 0 t ∧
      HasDerivAt (fun τ ↦ (Ψ τ).fst) (Ψ' t).fst t ∧
      (Complex.I * (ℏ : ℂ)) • (Ψ' t).fst = H_PP ((Ψ t).fst) +
        (Complex.I * (ℏ : ℂ))⁻¹ •
          ∫ τ in (0 : ℝ)..t, H_PQ (timeEvolCLM H_QQ (t - τ) ℏ (H_QP ((Ψ τ).fst))) := by
  have hℏc : (Complex.I * (ℏ : ℂ)) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hℏ)
  let p : ℝ → E₁ := fun τ ↦ (Ψ τ).fst
  let q : ℝ → E₂ := fun τ ↦ (Ψ τ).snd
  have hp_cont : Continuous p := (WithLp.fstL 2 ℂ E₁ E₂).continuous.comp
    (continuous_iff_continuousAt.mpr fun s ↦ (hderiv s).continuousAt)
  have hq_deriv : ∀ τ, HasDerivAt q (Ψ' τ).snd τ := fun τ ↦
    ((WithLp.sndL 2 ℂ E₁ E₂).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt τ (hderiv τ)
  have hq_eq : ∀ τ, (Ψ' τ).snd = (Complex.I * (ℏ : ℂ))⁻¹ • (H_QP (p τ) + H_QQ (q τ)) := fun τ ↦ by
    have hs := congrArg WithLp.snd (htdse τ)
    rw [WithLp.smul_snd, ContinuousLinearMap.snd_blockOp_apply] at hs
    rw [← hs, smul_smul, inv_mul_cancel₀ hℏc, one_smul]
  let du : ℝ → E₂ := fun τ ↦ (Complex.I * (ℏ : ℂ))⁻¹ • timeEvolCLM H_QQ (-τ) ℏ (H_QP (p τ))
  have hu_deriv : ∀ τ, HasDerivAt (fun τ ↦ timeEvolCLM H_QQ (-τ) ℏ (q τ)) (du τ) τ := fun τ ↦ by
    have hclm := (restrictScalarsCLM E₂).hasFDerivAt.comp_hasDerivAt τ
      (hasDerivAt_timeEvolCLM_neg H_QQ τ ℏ)
    refine (hclm.clm_apply (hq_deriv τ)).congr_deriv ?_
    change timeEvolCLM H_QQ (-τ) ℏ (((Complex.I / (ℏ : ℂ)) • H_QQ) (q τ)) +
        timeEvolCLM H_QQ (-τ) ℏ (Ψ' τ).snd = du τ
    rw [hq_eq τ, smul_apply, map_smul, map_smul, map_add, smul_add, add_left_comm, ← add_smul]
    have hc : Complex.I / (ℏ : ℂ) + (Complex.I * (ℏ : ℂ))⁻¹ = 0 := by
      have hℏ0 : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
      field_simp [hℏ0, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
    rw [hc, zero_smul, add_zero]
  have hdu_int : Continuous du := continuous_const.smul
    (((continuous_timeEvolCLM H_QQ ℏ).comp continuous_neg).clm_apply (H_QP.continuous.comp hp_cont))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hu_deriv τ)
    (hdu_int.intervalIntegrable 0 t)
  rw [show timeEvolCLM H_QQ (-0) ℏ (q 0) = 0 by simp [q, hq0], sub_zero] at hint
  have hsol : q t = duhamelEnvSol H_QP H_QQ ℏ p 0 t := by
    have hact := congrArg (timeEvolCLM H_QQ t ℏ) hint.symm
    have hleft : timeEvolCLM H_QQ t ℏ (timeEvolCLM H_QQ (-t) ℏ (q t)) = q t := by
      change (timeEvolCLM H_QQ t ℏ ∘L timeEvolCLM H_QQ (-t) ℏ) (q t) = q t
      rw [← timeEvolCLM_add, add_neg_cancel, timeEvolCLM_zero]; rfl
    rw [hleft] at hact; rw [duhamelEnvSol_apply, map_zero, zero_add, hact]; dsimp only [du]
    have hg_int : IntervalIntegrable (fun τ ↦ timeEvolCLM H_QQ (-τ) ℏ (H_QP (p τ)))
        MeasureTheory.volume 0 t :=
      (((continuous_timeEvolCLM H_QQ ℏ).comp continuous_neg).clm_apply
        (H_QP.continuous.comp hp_cont)).intervalIntegrable 0 t
    rw [intervalIntegral.integral_smul, map_smul,
      ← (timeEvolCLM H_QQ t ℏ).intervalIntegral_comp_comm hg_int]
    congr 1; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    change (timeEvolCLM H_QQ t ℏ ∘L timeEvolCLM H_QQ (-τ) ℏ) (H_QP (p τ)) = _
    rw [← timeEvolCLM_add, ← sub_eq_add_neg]
  refine ⟨hsol,
    ((WithLp.fstL 2 ℂ E₁ E₂).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hderiv t), ?_⟩
  have hf := congrArg WithLp.fst (htdse t)
  rw [WithLp.smul_fst, ContinuousLinearMap.fst_blockOp_apply] at hf
  rw [hf, show (Ψ t).snd = q t from rfl, hsol, duhamelEnvSol_apply, map_zero, zero_add, map_smul]
  congr 2
  have hg : Continuous (fun τ ↦ timeEvolCLM H_QQ (t - τ) ℏ (H_QP (p τ))) :=
    ((continuous_timeEvolCLM H_QQ ℏ).comp (continuous_const.sub continuous_id)).clm_apply
      (H_QP.continuous.comp hp_cont)
  exact (H_PQ.intervalIntegral_comp_comm (hg.intervalIntegrable 0 t)).symm

/-- Specialization of `nonMarkovian_integroDiffEq` to `tbBlockOp tb` (`eq1310`). -/
theorem nonMarkovian_integroDiffEq_tb (tb : TightBindingImpurity) {ℏ : ℝ} (hℏ : ℏ ≠ 0)
    {Ψ Ψ' : ℝ → SplitHilbert} (hderiv : ∀ t, HasDerivAt Ψ (Ψ' t) t)
    (htdse : ∀ t, (Complex.I * (ℏ : ℂ)) • Ψ' t = tbBlockOp tb (Ψ t))
    (hq0 : (Ψ 0).snd = 0) (t : ℝ) :
    (Ψ t).snd = duhamelEnvSol (tbQHP tb) (tbQHQ tb) ℏ (fun τ ↦ (Ψ τ).fst) 0 t ∧
      (Complex.I * (ℏ : ℂ)) • (Ψ' t).fst = tbPHP tb ((Ψ t).fst) +
        (Complex.I * (ℏ : ℂ))⁻¹ •
          ∫ τ in (0 : ℝ)..t, tbPHQ tb (timeEvolCLM (tbQHQ tb) (t - τ) ℏ (tbQHP tb (Ψ τ).fst)) := by
  have h := nonMarkovian_integroDiffEq (tbPHP tb) (tbPHQ tb) (tbQHP tb) (tbQHQ tb) hℏ hderiv
    (fun s ↦ by rw [← tbBlockOp_def]; exact htdse s) hq0 t
  exact ⟨h.1, h.2.2⟩

/-- Bessel recurrence `x (J₀(x) + J₂(x)) = 2 J₁(x)` for all `x : ℝ`. -/
theorem besselJ_zero_add_two (x : ℝ) :
    x * (Real.besselJ 0 x + Real.besselJ 2 x) = 2 * Real.besselJ 1 x := by
  have h0_shift : HasSum (fun k : ℕ ↦ (x / 2) * ((-1 : ℝ) ^ (k + 1) *
      (x / 2) ^ (2 * (k + 1) + 0) / ((k + 1).factorial * ((k + 1) + 0).factorial)))
      ((x / 2) * Real.besselJ 0 x - x / 2) := by
    simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1 (f := fun j : ℕ ↦ (x / 2) *
      ((-1 : ℝ) ^ j * (x / 2) ^ (2 * j + 0) / (j.factorial * (j + 0).factorial)))).mpr
      ((Real.hasSum_besselJ_natCast 0 x).mul_left (x / 2))
  have htail := h0_shift.add ((Real.hasSum_besselJ_natCast 2 x).mul_left (x / 2))
  have hterm : ∀ k : ℕ, (-1 : ℝ) ^ (k + 1) * (x / 2) ^ (2 * (k + 1) + 1) /
        ((k + 1).factorial * ((k + 1) + 1).factorial) =
      (x / 2) * ((-1 : ℝ) ^ (k + 1) * (x / 2) ^ (2 * (k + 1) + 0) /
        ((k + 1).factorial * ((k + 1) + 0).factorial)) +
      (x / 2) * ((-1 : ℝ) ^ k * (x / 2) ^ (2 * k + 2) / (k.factorial * (k + 2).factorial)) := by
    intro k
    have hf1 : ((k + 1).factorial : ℝ) = (k + 1 : ℝ) * (k.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ k
    have hf2 : ((k + 2).factorial : ℝ) = (k + 2 : ℝ) * ((k + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (k + 1)
    have hne0 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    have hne1 : ((k + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (k + 1)).ne'
    have hne2 : ((k + 2).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (k + 2)).ne'
    rw [show 2 * (k + 1) + 0 = 2 * k + 2 by omega, show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega,
      pow_succ, pow_succ (x / 2), Nat.add_zero, show (k + 1) + 1 = k + 2 by omega]
    field_simp [hne0, hne1, hne2]; rw [hf2, hf1]; ring
  have h1_shift : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ (k + 1) * (x / 2) ^ (2 * (k + 1) + 1) /
      ((k + 1).factorial * ((k + 1) + 1).factorial)) (Real.besselJ 1 x - x / 2) := by
    simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1 (f := fun j : ℕ ↦ (-1 : ℝ) ^ j *
      (x / 2) ^ (2 * j + 1) / (j.factorial * (j + 1).factorial))).mpr
      (Real.hasSum_besselJ_natCast 1 x)
  linarith [(htail.congr_fun hterm).unique h1_shift]

/-- Tight-binding memory kernel Brillouin-zone integral in terms of `J₀ + J₂` (`L2308`). -/
theorem tbMemoryKernel_eq_bessel (tb : TightBindingImpurity) (t τ ℏ : ℝ) :
    (∫ k in (-Real.pi / tb.a)..(Real.pi / tb.a),
      (Real.sin (k * tb.a) : ℂ) ^ 2 *
        Complex.exp (-Complex.I * tb.dispersion k * ((t - τ : ℝ) : ℂ) / (ℏ : ℂ))) =
      ((Real.pi / tb.a : ℝ) : ℂ) *
        ((Real.besselJ 0 (2 * tb.W * (t - τ) / ℏ) +
          Real.besselJ 2 (2 * tb.W * (t - τ) / ℏ) : ℝ) : ℂ) := by
  let x : ℝ := 2 * tb.W * (t - τ) / ℏ
  let f : ℕ → ℝ → ℂ := fun n θ ↦
    Complex.exp (Complex.I * (n : ℂ) * θ) * Complex.exp (Complex.I * (x : ℂ) * Real.cos θ)
  let g : ℝ → ℂ := fun θ ↦ (Real.sin θ : ℂ) ^ 2 * Complex.exp (Complex.I * (x : ℂ) * Real.cos θ)
  have hscale := intervalIntegral.integral_comp_mul_right g tb.ha.ne'
    (a := -Real.pi / tb.a) (b := Real.pi / tb.a)
  rw [div_mul_cancel₀ _ tb.ha.ne', div_mul_cancel₀ _ tb.ha.ne'] at hscale
  have hcongr : (∫ k in (-Real.pi / tb.a)..(Real.pi / tb.a),
      (Real.sin (k * tb.a) : ℂ) ^ 2 *
        Complex.exp (-Complex.I * tb.dispersion k * ((t - τ : ℝ) : ℂ) / (ℏ : ℂ))) =
      (tb.a : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, g θ := by
    rw [show (tb.a : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, g θ =
      tb.a⁻¹ • ∫ θ in (-Real.pi)..Real.pi, g θ by rw [Complex.real_smul, Complex.ofReal_inv],
      ← hscale]
    refine intervalIntegral.integral_congr fun k _ ↦ ?_
    dsimp only [g, x]; rw [TightBindingImpurity.dispersion_apply, ← Complex.ofReal_mul,
      ← Complex.ofReal_cos]; push_cast; congr 2; ring
  have hg_split : ∀ θ : ℝ, g θ = (1 / 2 : ℂ) * f 0 θ - (1 / 4 : ℂ) * f 2 θ -
      (1 / 4 : ℂ) * f 2 (-θ) := fun θ ↦ by
    have hsin : (Real.sin θ : ℂ) ^ 2 = (1 / 2 : ℂ) -
        (1 / 4 : ℂ) * (Complex.exp (Complex.I * (2 : ℂ) * θ) +
          Complex.exp (Complex.I * (2 : ℂ) * (-θ))) := by
      have hs := congrArg (Complex.ofReal : ℝ → ℂ) (Real.sin_sq_eq_half_sub θ)
      rw [Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos] at hs
      have h1 : Complex.exp (Complex.I * (2 : ℂ) * (θ : ℂ)) =
          Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
      have h2 : Complex.exp (Complex.I * (2 : ℂ) * (-(θ : ℂ))) =
          Complex.exp (-((2 * θ : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
      rw [hs, h1, h2]; ring
    dsimp only [g, f]; rw [hsin, Real.cos_neg]; push_cast; simp; ring
  have hi (n : ℕ) : IntervalIntegrable (f n) MeasureTheory.volume (-Real.pi) Real.pi :=
    (by dsimp only [f]; fun_prop : Continuous _).intervalIntegrable _ _
  have hi_neg : IntervalIntegrable (fun θ : ℝ ↦ f 2 (-θ))
      MeasureTheory.volume (-Real.pi) Real.pi :=
    (by dsimp only [f]; fun_prop : Continuous _).intervalIntegrable _ _
  have hneg : (∫ θ in (-Real.pi)..Real.pi, f 2 (-θ)) = ∫ θ in (-Real.pi)..Real.pi, f 2 θ := by
    rw [intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi) (f 2), neg_neg]
  rw [hcongr, intervalIntegral.integral_congr fun θ _ ↦ hg_split θ,
    intervalIntegral.integral_sub (((hi 0).const_mul _).sub ((hi 2).const_mul _))
      (hi_neg.const_mul _),
    intervalIntegral.integral_sub ((hi 0).const_mul _) ((hi 2).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hneg]
  have hj0 := Real.integral_jacobiAnger_neg_pi_to_pi 0 x
  have hj2 := Real.integral_jacobiAnger_neg_pi_to_pi 2 x
  dsimp only [f]
  simp only [Nat.cast_zero, Nat.cast_ofNat, pow_zero, mul_one, Complex.I_sq] at hj0 hj2 ⊢
  rw [hj0, hj2]; push_cast; ring

/-- `J₁` memory-kernel representation (`L3222`): for `t ≠ τ` and `ℏ ≠ 0`,
`∫_{-π/a}^{π/a} sin²(ka) exp(-i E(k)(t - τ)/ℏ) dk = (π ℏ / (W a (t - τ))) J₁(2 W (t - τ)/ℏ)`. -/
theorem tbMemoryKernel_eq_besselJ_one (tb : TightBindingImpurity) {t τ ℏ : ℝ}
    (ht : t ≠ τ) (hℏ : ℏ ≠ 0) :
    (∫ k in (-Real.pi / tb.a)..(Real.pi / tb.a),
      (Real.sin (k * tb.a) : ℂ) ^ 2 *
        Complex.exp (-Complex.I * tb.dispersion k * ((t - τ : ℝ) : ℂ) / (ℏ : ℂ))) =
      ((Real.pi * ℏ / (tb.W * tb.a * (t - τ)) *
        Real.besselJ 1 (2 * tb.W * (t - τ) / ℏ) : ℝ) : ℂ) := by
  rw [tbMemoryKernel_eq_bessel]
  have hx : 2 * tb.W * (t - τ) / ℏ ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero tb.hW.ne') (sub_ne_zero.mpr ht)) hℏ
  have hval : Real.besselJ 0 (2 * tb.W * (t - τ) / ℏ) +
      Real.besselJ 2 (2 * tb.W * (t - τ) / ℏ) =
      2 * Real.besselJ 1 (2 * tb.W * (t - τ) / ℏ) / (2 * tb.W * (t - τ) / ℏ) :=
    (eq_div_iff hx).mpr (by linarith [besselJ_zero_add_two (2 * tb.W * (t - τ) / ℏ)])
  rw [hval, ← Complex.ofReal_mul]; congr 1
  field_simp [tb.ha.ne', tb.hW.ne', sub_ne_zero.mpr ht, hℏ]

/-- Finite-cutoff massless Dirac memory kernel `∫_{-K}^K exp(-i c k (t - τ) / ℏ) dk`
(`L2314`). -/
def diracCutoffKernel (c t τ ℏ K : ℝ) : ℂ :=
  ∫ k in (-K)..K, Complex.exp (-Complex.I * (c : ℂ) * (k : ℂ) * ((t - τ : ℝ) : ℂ) / (ℏ : ℂ))

theorem diracCutoffKernel_def (c t τ ℏ K : ℝ) :
    diracCutoffKernel c t τ ℏ K =
      ∫ k in (-K)..K,
        Complex.exp (-Complex.I * (c : ℂ) * (k : ℂ) * ((t - τ : ℝ) : ℂ) / (ℏ : ℂ)) := by rfl

@[simp, grind =]
theorem diracCutoffKernel_apply (c t τ ℏ K : ℝ) :
    diracCutoffKernel c t τ ℏ K =
      ∫ k in (-K)..K,
        Complex.exp (-Complex.I * (c : ℂ) * (k : ℂ) * ((t - τ : ℝ) : ℂ) / (ℏ : ℂ)) := by rfl

/-- Exact closed form of the finite-cutoff Dirac kernel. -/
theorem diracCutoffKernel_eq (c t τ ℏ K : ℝ) :
    diracCutoffKernel c t τ ℏ K =
      if t = τ then ((2 * K : ℝ) : ℂ)
      else if c = 0 ∨ ℏ = 0 then ((2 * K : ℝ) : ℂ)
      else ((2 * (ℏ / c) * (Real.sin (c * K / ℏ * (τ - t)) / (τ - t)) : ℝ) : ℂ) := by
  rw [diracCutoffKernel_def]; split_ifs with h1 h2
  · subst h1; simp [sub_self, mul_zero, zero_div, Complex.exp_zero]; ring
  · rcases h2 with rfl | rfl <;> simp [Complex.exp_zero] <;> ring
  · push Not at h2
    let α : ℂ := ((c * (t - τ) / ℏ : ℝ) : ℂ)
    have hαc : α ≠ 0 := Complex.ofReal_ne_zero.mpr
      (div_ne_zero (mul_ne_zero h2.1 (sub_ne_zero.mpr h1)) h2.2)
    have hcongr : (∫ k in (-K)..K,
        Complex.exp (-Complex.I * (c : ℂ) * (k : ℂ) * ((t - τ : ℝ) : ℂ) / (ℏ : ℂ))) =
        ∫ k in (-K)..K, Complex.exp (-(Complex.I * α) * (k : ℂ)) :=
      intervalIntegral.integral_congr fun k _ ↦ by dsimp only [α]; push_cast; congr 1; ring
    rw [hcongr, integral_exp_mul_complex (by simp [Complex.I_ne_zero, hαc])]
    have hsin : Complex.exp (-(Complex.I * α) * (K : ℂ)) -
        Complex.exp (-(Complex.I * α) * ((-K : ℝ) : ℂ)) =
        2 * Complex.I * Complex.sin ((c * K / ℏ * (τ - t) : ℝ) : ℂ) := by
      have harg1 : -(Complex.I * α) * (K : ℂ) = ((c * K / ℏ * (τ - t) : ℝ) : ℂ) * Complex.I := by
        dsimp only [α]; push_cast; ring
      have harg2 : -(Complex.I * α) * ((-K : ℝ) : ℂ) =
          -((c * K / ℏ * (τ - t) : ℝ) : ℂ) * Complex.I := by dsimp only [α]; push_cast; ring
      rw [harg1, harg2, Complex.sin]; field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
    rw [hsin, ← Complex.ofReal_sin, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_div]
    have hα_eq : α = -(c : ℂ) * ((τ : ℂ) - (t : ℂ)) / (ℏ : ℂ) := by
      dsimp only [α]; push_cast; ring
    have htc : (τ : ℂ) - (t : ℂ) ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr (Ne.symm h1))
    have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast h2.1
    have hℏc : (ℏ : ℂ) ≠ 0 := by exact_mod_cast h2.2
    rw [hα_eq]; push_cast; field_simp [Complex.I_ne_zero, htc, hcc, hℏc]

/-- Repaired Dirac-delta test-function limit (`L2314`): for `c > 0`, `ℏ > 0`, `t ∈ (a, b)`, and
`φ` continuous on `[a, b]` and differentiable at `t`, the truncated Dirac kernel recovers
`(2π ℏ / c) φ(t)` (repaired with `2π`). -/
theorem tendsto_diracCutoffKernel_integral {c ℏ t a b : ℝ} (hc : 0 < c) (hℏ : 0 < ℏ)
    (ht : t ∈ Set.Ioo a b) {φ : ℝ → ℂ} (hφ_cont : ContinuousOn φ (Set.Icc a b))
    (hφ_diff : DifferentiableAt ℝ φ t) :
    Filter.Tendsto (fun K : ℝ ↦ ∫ τ in a..b, φ τ * diracCutoffKernel c t τ ℏ K)
      Filter.atTop (nhds (((2 * Real.pi * ℏ / c : ℝ) : ℂ) * φ t)) := by
  let g : ℝ → ℂ := fun τ ↦ if τ = t then deriv φ t else (φ τ - φ t) / ((τ - t : ℝ) : ℂ)
  have hg_cont_at : ContinuousAt g t := by
    have hlim' : Filter.Tendsto (fun τ ↦ (φ τ - φ t) / ((τ - t : ℝ) : ℂ)) (nhdsWithin t {t}ᶜ)
        (nhds (deriv φ t)) := by
      refine (hasDerivAt_iff_tendsto_slope.mp hφ_diff.hasDerivAt).congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun τ _ ↦ ?_)
      dsimp only; rw [slope, vsub_eq_sub, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
    rw [ContinuousAt, show g t = deriv φ t by simp [g], Metric.tendsto_nhds_nhds]
    intro ε hε; obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim' ε hε
    exact ⟨δ, hδ, fun {τ} hτ ↦ by
      by_cases hτt : τ = t
      · subst hτt; simpa [g] using hε
      · simpa [g, hτt] using hball hτt hτ⟩
  have hg_cont : ContinuousOn g (Set.Icc a b) := fun τ hτ ↦ by
    by_cases hτt : τ = t
    · subst hτt; exact hg_cont_at.continuousWithinAt
    · exact (((hφ_cont τ hτ).sub (continuousWithinAt_const (b := φ t))).div
        (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousWithinAt
        (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hτt))).congr_of_eventuallyEq
        (by
          filter_upwards [eventually_nhdsWithin_of_eventually_nhds (isOpen_ne.mem_nhds hτt)]
            with s hs
          simp [g, hs])
        (by simp [g, hτt])
  have hab : a < b := ht.1.trans ht.2
  let h : ℝ → ℂ := Set.indicator (Set.Ioc a b) g
  have hh_int : MeasureTheory.Integrable h :=
    (hg_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).integrable_indicator
      measurableSet_Ioc
  let M : ℝ → ℝ := fun K ↦ c * K / ℏ
  have hM_tend : Filter.Tendsto M Filter.atTop Filter.atTop := by
    rw [show M = fun K ↦ (c / ℏ) * K by funext K; simp [M]; ring]
    exact Filter.Tendsto.const_mul_atTop (div_pos hc hℏ) Filter.tendsto_id
  have hRL_exp (s : ℝ) (hs : s = 1 ∨ s = -1) : Filter.Tendsto (fun K : ℝ ↦
      ∫ τ : ℝ, Complex.exp ((s : ℂ) * Complex.I * (M K : ℂ) * (τ : ℂ)) * h τ)
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun K : ℝ ↦ ∫ τ : ℝ, Real.fourierChar
        (-(τ * (-s * M K / (2 * Real.pi)))) • h τ) Filter.atTop (nhds 0) := by
      rcases hs with rfl | rfl
      · exact (Real.tendsto_integral_exp_smul_cocompact h).comp
          ((Filter.tendsto_neg_atTop_atBot.comp (hM_tend.atTop_div_const
            Real.two_pi_pos)).mono_right atBot_le_cocompact |>.congr fun K ↦ by
            simp only [Function.comp_apply]; ring)
      · exact (Real.tendsto_integral_exp_smul_cocompact h).comp
          ((hM_tend.atTop_div_const Real.two_pi_pos).mono_right
            atTop_le_cocompact |>.congr fun K ↦ by ring)
    refine h0.congr fun K ↦ ?_
    congr 1; funext τ
    change (Real.fourierChar (-(τ * (-s * M K / (2 * Real.pi)))) : ℂ) * h τ = _
    rw [Real.fourierChar_apply]; congr 2; push_cast; field_simp [Real.pi_ne_zero]
  have hRL_sin : Filter.Tendsto
      (fun K : ℝ ↦ ∫ τ in a..b, (Real.sin (M K * (τ - t)) : ℂ) * g τ) Filter.atTop (nhds 0) := by
    have hmul (s : ℝ) (hs : s = 1 ∨ s = -1) : Filter.Tendsto (fun K : ℝ ↦
        Complex.exp (-(s : ℂ) * Complex.I * (M K : ℂ) * (t : ℂ)) *
        ∫ τ : ℝ, Complex.exp ((s : ℂ) * Complex.I * (M K : ℂ) * (τ : ℂ)) * h τ)
        Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : ∀ K, ‖Complex.exp (-(s : ℂ) * Complex.I * (M K : ℂ) * (t : ℂ)) *
          ∫ τ : ℝ, Complex.exp ((s : ℂ) * Complex.I * (M K : ℂ) * (τ : ℂ)) * h τ‖ =
          ‖∫ τ : ℝ, Complex.exp ((s : ℂ) * Complex.I * (M K : ℂ) * (τ : ℂ)) * h τ‖ := fun K ↦ by
        rw [norm_mul, show -(s : ℂ) * Complex.I * (M K : ℂ) * (t : ℂ) =
          ((-(s * M K * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]
      have h' := (hRL_exp s hs).norm
      rw [norm_zero] at h'
      exact h'.congr fun K ↦ (hnorm K).symm
    have hdiff := ((hmul 1 (Or.inl rfl)).sub (hmul (-1) (Or.inr rfl))).const_mul (2 * Complex.I)⁻¹
    rw [sub_zero, mul_zero] at hdiff
    refine hdiff.congr fun K ↦ ?_
    have hi (s : ℝ) : MeasureTheory.Integrable
        (fun τ : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I * (M K : ℂ) * (τ : ℂ)) * h τ) :=
      hh_int.bdd_mul (by fun_prop) (Filter.Eventually.of_forall fun τ ↦ by
        rw [show (s : ℂ) * Complex.I * (M K : ℂ) * (τ : ℂ) = ((s * M K * τ : ℝ) : ℂ) * Complex.I
          by push_cast; ring, Complex.norm_exp_ofReal_mul_I])
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_sub ((hi 1).const_mul _) ((hi (-1)).const_mul _),
      ← MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le hab.le,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    congr 1; funext τ
    by_cases hmem : τ ∈ Set.Ioc a b
    · simp only [h, Set.indicator_of_mem hmem]; rw [Complex.ofReal_sin, Complex.sin]
      have he1 : Complex.exp (((M K * (τ - t) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (-(Complex.I * (M K : ℂ) * (t : ℂ))) *
            Complex.exp (Complex.I * (M K : ℂ) * (τ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have he2 : Complex.exp (-(((M K * (τ - t) : ℝ) : ℂ) * Complex.I)) =
          Complex.exp (Complex.I * (M K : ℂ) * (t : ℂ)) *
            Complex.exp (-(Complex.I * (M K : ℂ) * (τ : ℂ))) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      simp only [Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_mul, neg_neg]
      rw [he1, he2]; field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
    · simp [h, Set.indicator_of_notMem hmem]
  have hSinc : Filter.Tendsto (fun K : ℝ ↦ ∫ τ in a..b, M K * Real.sinc (M K * (τ - t)))
      Filter.atTop (nhds Real.pi) := by
    have hadd := (TauCeti.Contour.tendsto_integral_sinc_atTop.comp
      (hM_tend.atTop_mul_const (sub_pos.mpr ht.1))).add
      (TauCeti.Contour.tendsto_integral_sinc_atTop.comp
        (hM_tend.atTop_mul_const (sub_pos.mpr ht.2)))
    rw [show Real.pi / 2 + Real.pi / 2 = Real.pi by ring] at hadd
    refine hadd.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with K hK
    have hMne : M K ≠ 0 := (div_pos (mul_pos hc hK) hℏ).ne'
    have hsub := intervalIntegral.integral_comp_sub_right
      (fun u : ℝ ↦ M K * Real.sinc (M K * u)) t (a := a) (b := b)
    have hmul := intervalIntegral.integral_comp_mul_left Real.sinc hMne (a := a - t) (b := b - t)
    simp_rw [intervalIntegral.integral_const_mul] at hsub
    rw [hmul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hMne, one_mul] at hsub
    dsimp only [Function.comp_apply]
    rw [intervalIntegral.integral_const_mul, hsub,
      ← intervalIntegral.integral_add_adjacent_intervals
        (Real.continuous_sinc.intervalIntegrable (M K * (a - t)) 0)
        (Real.continuous_sinc.intervalIntegrable 0 (M K * (b - t)))]
    have hcomp := intervalIntegral.integral_comp_neg Real.sinc (a := M K * (a - t)) (b := 0)
    rw [neg_zero] at hcomp
    have hleft : (∫ x in (M K * (a - t))..0, Real.sinc x) =
        ∫ x in (0 : ℝ)..(M K * (t - a)), Real.sinc x := by
      have harg : -(M K * (a - t)) = M K * (t - a) := by ring
      rw [← harg, ← hcomp]
      exact intervalIntegral.integral_congr fun u _ ↦ (Real.sinc_neg u).symm
    rw [hleft]
  have hcomb : Filter.Tendsto (fun K : ℝ ↦
      ((2 * ℏ / c : ℝ) : ℂ) * φ t *
          ((∫ τ in a..b, M K * Real.sinc (M K * (τ - t)) : ℝ) : ℂ) +
        ((2 * ℏ / c : ℝ) : ℂ) * ∫ τ in a..b, (Real.sin (M K * (τ - t)) : ℂ) * g τ)
      Filter.atTop (nhds (((2 * Real.pi * ℏ / c : ℝ) : ℂ) * φ t)) := by
    have hlim := ((Complex.continuous_ofReal.continuousAt.tendsto.comp hSinc).const_mul
      (((2 * ℏ / c : ℝ) : ℂ) * φ t)).add (hRL_sin.const_mul ((2 * ℏ / c : ℝ) : ℂ))
    rw [mul_zero, add_zero, mul_right_comm, ← Complex.ofReal_mul,
      show (2 * ℏ / c) * Real.pi = 2 * Real.pi * ℏ / c by ring] at hlim
    exact hlim
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with K hK
  have hMne : M K ≠ 0 := (div_pos (mul_pos hc hK) hℏ).ne'
  have hi_sinc : IntervalIntegrable (fun τ ↦ ((M K * Real.sinc (M K * (τ - t)) : ℝ) : ℂ))
      MeasureTheory.volume a b :=
    (Complex.continuous_ofReal.comp (continuous_const.mul
      (Real.continuous_sinc.comp (continuous_const.mul (continuous_id.sub continuous_const)))))
      |>.intervalIntegrable a b
  have hi_sin : IntervalIntegrable (fun τ ↦ (Real.sin (M K * (τ - t)) : ℂ) * g τ)
      MeasureTheory.volume a b :=
    (((Complex.continuous_ofReal.comp (Real.continuous_sin.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))).continuousOn).mul
      hg_cont).intervalIntegrable_of_Icc hab.le
  rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (hi_sinc.const_mul _) (hi_sin.const_mul _)]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [MeasureTheory.ae_iff.mpr (by simp : MeasureTheory.volume {τ : ℝ | ¬τ ≠ t} = 0)]
    with τ hτ _
  have hne' : t ≠ τ := hτ.symm
  rw [diracCutoffKernel_eq]; simp only [hne', ↓reduceIte, hc.ne', hℏ.ne', or_self]
  have hsinc : Real.sin (M K * (τ - t)) = M K * Real.sinc (M K * (τ - t)) * (τ - t) := by
    rw [Real.sinc_of_ne_zero (mul_ne_zero hMne (sub_ne_zero.mpr hτ))]
    field_simp [hMne, sub_ne_zero.mpr hτ]
  have htc : (τ : ℂ) - (t : ℂ) ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr hτ)
  rw [show c * K / ℏ * (τ - t) = M K * (τ - t) from rfl, hsinc,
    show g τ = (φ τ - φ t) / ((τ - t : ℝ) : ℂ) by simp [g, hτ]]
  push_cast; field_simp [hc.ne', hℏ.ne', htc]; ring

/-- Disproof of the missing `2π` factor in the massless Dirac delta identity (`L2314`):
for `c = ℏ = 1`, `t = 0`, and `φ ≡ 1` on `[-1, 1]`, the limit of the truncated Dirac kernel
integral equals `2π`, not `(ℏ / c) φ(0) = 1`. -/
theorem erratum_L2314_two_pi_disproof :
    ∃ (c ℏ t a b : ℝ) (φ : ℝ → ℂ), 0 < c ∧ 0 < ℏ ∧ t ∈ Set.Ioo a b ∧
      ContinuousOn φ (Set.Icc a b) ∧ DifferentiableAt ℝ φ t ∧
      ¬Filter.Tendsto (fun K : ℝ ↦ ∫ τ in a..b, φ τ * diracCutoffKernel c t τ ℏ K)
        Filter.atTop (nhds (((ℏ / c : ℝ) : ℂ) * φ t)) := by
  refine ⟨1, 1, 0, -1, 1, (fun _ ↦ 1), zero_lt_one, zero_lt_one, ⟨by norm_num, by norm_num⟩,
    continuousOn_const, differentiableAt_const 1, fun hlim ↦ ?_⟩
  have htrue := tendsto_diracCutoffKernel_integral (c := 1) (ℏ := 1) (t := 0) (a := -1) (b := 1)
    zero_lt_one zero_lt_one ⟨by norm_num, by norm_num⟩ continuousOn_const (differentiableAt_const 1)
  have heq := tendsto_nhds_unique htrue hlim
  have hre := congrArg Complex.re heq
  norm_num at hre
  linarith [Real.pi_gt_three]

/-! ### 2. Short-Time Decay, Zeno Time & Quantum Zeno (`eq1360`--`eq1410`, `appF`) -/

private lemma nat_factorial_add_three_ge (k : ℕ) : 6 * k.factorial ≤ (k + 3).factorial := by
  rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
  have hprod : 6 ≤ (k + 3) * (k + 2) * (k + 1) := by
    calc 6 = 3 * 2 * 1 := by norm_num
      _ ≤ (k + 3) * (k + 2) * (k + 1) := by gcongr <;> omega
  calc 6 * k.factorial ≤ ((k + 3) * (k + 2) * (k + 1)) * k.factorial :=
        Nat.mul_le_mul_right _ hprod
    _ = (k + 2 + 1) * ((k + 1 + 1) * ((k + 1) * k.factorial)) := by ring

private lemma norm_exp_taylor_rem_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] (A : 𝔸) :
    ‖NormedSpace.exp A - ∑ j ∈ Finset.range 3, (j.factorial : ℂ)⁻¹ • A ^ j‖ ≤
      ‖A‖ ^ 3 / 6 * Real.exp ‖A‖ := by
  have hs := (hasSum_nat_add_iff' 3).mpr (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A)
  rw [← hs.tsum_eq]
  have hsum : Summable (fun k : ℕ ↦ ‖A‖ ^ 3 / 6 * (‖A‖ ^ k / (k.factorial : ℝ))) :=
    (NormedSpace.expSeries_div_hasSum_exp ‖A‖).summable.mul_left _
  have hbd : ∀ k : ℕ, ‖((k + 3).factorial : ℂ)⁻¹ • A ^ (k + 3)‖ ≤
      ‖A‖ ^ 3 / 6 * (‖A‖ ^ k / (k.factorial : ℝ)) := fun k ↦ by
    have hf : (k.factorial : ℝ) * 6 ≤ ((k + 3).factorial : ℝ) := by
      have hnat : k.factorial * 6 ≤ (k + 3).factorial := by
        linarith [nat_factorial_add_three_ge k]
      exact_mod_cast hnat
    have hinv : ((k + 3).factorial : ℝ)⁻¹ ≤ (k.factorial : ℝ)⁻¹ / 6 := by
      rw [div_eq_mul_inv, ← mul_inv]; exact inv_anti₀ (by positivity) hf
    have hpow : ‖A ^ (k + 3)‖ ≤ ‖A‖ ^ 3 * ‖A‖ ^ k := by
      rcases k with _ | k
      · simpa using norm_pow_le' A (by norm_num)
      · rw [add_comm (k + 1) 3, pow_add]
        exact (norm_mul_le _ _).trans (mul_le_mul (norm_pow_le' A (by norm_num))
          (norm_pow_le' A (Nat.succ_pos k)) (norm_nonneg _) (by positivity))
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    calc ((k + 3).factorial : ℝ)⁻¹ * ‖A ^ (k + 3)‖
        ≤ ((k.factorial : ℝ)⁻¹ / 6) * (‖A‖ ^ 3 * ‖A‖ ^ k) := by gcongr
      _ = ‖A‖ ^ 3 / 6 * (‖A‖ ^ k / (k.factorial : ℝ)) := by ring
  have hts := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd hsum
  refine (norm_tsum_le_tsum_norm hts).trans
    ((Summable.tsum_le_tsum hbd hts hsum).trans_eq ?_)
  rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp ‖A‖).tsum_eq, ← Real.exp_eq_exp_ℝ]

/-- Short-time quadratic Taylor bound for the survival probability of any bounded self-adjoint
Hamiltonian `H` (`eq1360`). -/
theorem shortTime_survivalProb_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) {ψ₀ : E} (hψ : ‖ψ₀‖ = 1)
    {ℏ R : ℝ} (hℏ : ℏ ≠ 0) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| ≤ R →
      |‖⟪ψ₀, timeEvolCLM H t ℏ ψ₀⟫_ℂ‖ ^ 2 -
        (1 - (t / ℏ) ^ 2 * (‖H ψ₀‖ ^ 2 - (⟪ψ₀, H ψ₀⟫_ℂ).re ^ 2))| ≤ C * |t| ^ 3 := by
  have hadj : H.adjoint = H := ContinuousLinearMap.isSelfAdjoint_iff'.mp hH
  have hH_im : (⟪ψ₀, H ψ₀⟫_ℂ).im = 0 := by
    refine Complex.conj_eq_iff_im.mp ?_
    calc (starRingEnd ℂ) ⟪ψ₀, H ψ₀⟫_ℂ = ⟪H ψ₀, ψ₀⟫_ℂ := inner_conj_symm _ _
      _ = ⟪ψ₀, H.adjoint ψ₀⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right H ψ₀ ψ₀).symm
      _ = ⟪ψ₀, H ψ₀⟫_ℂ := by rw [hadj]
  have hH2 : ⟪ψ₀, (H ^ 2) ψ₀⟫_ℂ = ((‖H ψ₀‖ ^ 2 : ℝ) : ℂ) := by
    change ⟪ψ₀, H (H ψ₀)⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_left H (H ψ₀) ψ₀, hadj, inner_self_eq_norm_sq_to_K]
    exact (Complex.ofReal_pow ‖H ψ₀‖ 2).symm
  have hself : ⟪ψ₀, ψ₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ]; simp
  let K : ℝ := ‖H‖ / |ℏ|
  let C₁ : ℝ := K ^ 3 * Real.exp (K * R) / 6
  let Pbd : ℝ := 1 + (R / |ℏ|) * ‖H ψ₀‖ + (R / |ℏ|) ^ 2 * ‖H ψ₀‖ ^ 2 / 2
  let C : ℝ := C₁ * (2 * Pbd + C₁ * R ^ 3) + R * ‖H ψ₀‖ ^ 4 / (4 * ℏ ^ 4)
  refine ⟨C, by positivity, fun t ht ↦ ?_⟩
  let A : E →L[ℂ] E := (-(Complex.I * (t : ℂ) / (ℏ : ℂ))) • H
  let polyOp : E →L[ℂ] E := ∑ j ∈ Finset.range 3, (j.factorial : ℂ)⁻¹ • A ^ j
  let remOp : E →L[ℂ] E := NormedSpace.exp A - polyOp
  have hA_norm : ‖A‖ = K * |t| := by
    rw [norm_smul, norm_neg, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]; dsimp only [K]; ring
  have hrem_norm : ‖remOp‖ ≤ C₁ * |t| ^ 3 := by
    refine (norm_exp_taylor_rem_le A).trans ?_
    rw [hA_norm, mul_pow]
    calc K ^ 3 * |t| ^ 3 / 6 * Real.exp (K * |t|)
        = (K ^ 3 * Real.exp (K * |t|) / 6) * |t| ^ 3 := by ring
      _ ≤ C₁ * |t| ^ 3 := by dsimp only [C₁]; gcongr
  let a : ℂ := ⟪ψ₀, timeEvolCLM H t ℏ ψ₀⟫_ℂ
  let p : ℂ := ⟪ψ₀, polyOp ψ₀⟫_ℂ
  have hrem_bd : ‖a - p‖ ≤ C₁ * |t| ^ 3 := by
    rw [show a - p = ⟪ψ₀, remOp ψ₀⟫_ℂ by
      dsimp only [a, p, remOp]; rw [timeEvolCLM_def, sub_apply, inner_sub_right]]
    calc ‖⟪ψ₀, remOp ψ₀⟫_ℂ‖ ≤ ‖ψ₀‖ * ‖remOp ψ₀‖ := norm_inner_le_norm _ _
      _ ≤ ‖ψ₀‖ * (‖remOp‖ * ‖ψ₀‖) := by gcongr; exact remOp.le_opNorm _
      _ = ‖remOp‖ := by rw [hψ, one_mul, mul_one]
      _ ≤ C₁ * |t| ^ 3 := hrem_norm
  have hp_eq : p = ((1 - (t / ℏ) ^ 2 * ‖H ψ₀‖ ^ 2 / 2 : ℝ) : ℂ) +
      (((-(t / ℏ) * (⟪ψ₀, H ψ₀⟫_ℂ).re : ℝ) : ℂ) * Complex.I) := by
    dsimp only [p, polyOp]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, Nat.factorial_one, pow_one,
      Nat.factorial_two, Nat.cast_ofNat, add_apply, one_apply_eq_self, smul_apply,
      inner_add_right, inner_smul_right, hself]
    have hA1 : ⟪ψ₀, A ψ₀⟫_ℂ =
        -(Complex.I * ((t / ℏ : ℝ) : ℂ)) * ((⟪ψ₀, H ψ₀⟫_ℂ).re : ℂ) := by
      dsimp only [A]; rw [smul_apply, inner_smul_right]
      conv_lhs => rw [← Complex.re_add_im ⟪ψ₀, H ψ₀⟫_ℂ, hH_im]
      push_cast; ring
    have hA2 : ⟪ψ₀, (A ^ 2) ψ₀⟫_ℂ =
        -(((t / ℏ : ℝ) ^ 2 : ℝ) : ℂ) * ((‖H ψ₀‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [A]; rw [smul_pow, smul_apply, inner_smul_right, hH2]
      push_cast; rw [neg_sq, div_pow, mul_pow, Complex.I_sq]; ring
    rw [hA1, hA2]; push_cast; ring
  have hp_sq : ‖p‖ ^ 2 = 1 - (t / ℏ) ^ 2 * (‖H ψ₀‖ ^ 2 - (⟪ψ₀, H ψ₀⟫_ℂ).re ^ 2) +
      (t / ℏ) ^ 4 * ‖H ψ₀‖ ^ 4 / 4 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hp_eq]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
      mul_zero, sub_zero, Complex.I_im, add_zero, Complex.add_im, Complex.mul_im, mul_one]
    ring
  have hp_norm : ‖p‖ ≤ Pbd := by
    rw [hp_eq]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have h1 : |1 - (t / ℏ) ^ 2 * ‖H ψ₀‖ ^ 2 / 2| ≤ 1 + (R / |ℏ|) ^ 2 * ‖H ψ₀‖ ^ 2 / 2 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_one, abs_of_nonneg (by positivity : 0 ≤ (t / ℏ) ^ 2 * ‖H ψ₀‖ ^ 2 / 2),
        div_pow, div_pow, ← sq_abs t, ← sq_abs ℏ]
      gcongr
    have h2 : |-(t / ℏ) * (⟪ψ₀, H ψ₀⟫_ℂ).re| ≤ (R / |ℏ|) * ‖H ψ₀‖ := by
      rw [abs_mul, abs_neg, abs_div]
      refine mul_le_mul (div_le_div_of_nonneg_right ht (abs_nonneg _)) ?_ (abs_nonneg _)
        (by positivity)
      calc |(⟪ψ₀, H ψ₀⟫_ℂ).re| ≤ ‖⟪ψ₀, H ψ₀⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖ψ₀‖ * ‖H ψ₀‖ := norm_inner_le_norm _ _
        _ = ‖H ψ₀‖ := by rw [hψ, one_mul]
    dsimp only [Pbd]; linarith
  have h1 : |‖a‖ ^ 2 - ‖p‖ ^ 2| ≤ C₁ * (2 * Pbd + C₁ * R ^ 3) * |t| ^ 3 := by
    rw [show ‖a‖ ^ 2 - ‖p‖ ^ 2 = (‖a‖ - ‖p‖) * (‖a‖ + ‖p‖) by ring, abs_mul]
    have hdiff : |‖a‖ - ‖p‖| ≤ C₁ * |t| ^ 3 := (abs_norm_sub_norm_le a p).trans hrem_bd
    have hsum : |‖a‖ + ‖p‖| ≤ 2 * Pbd + C₁ * R ^ 3 := by
      rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      have ha_bd : ‖a‖ ≤ Pbd + C₁ * R ^ 3 := by
        calc ‖a‖ = ‖p + (a - p)‖ := by ring_nf
          _ ≤ ‖p‖ + ‖a - p‖ := norm_add_le _ _
          _ ≤ Pbd + C₁ * |t| ^ 3 := add_le_add hp_norm hrem_bd
          _ ≤ Pbd + C₁ * R ^ 3 := by gcongr
      linarith
    calc |‖a‖ - ‖p‖| * |‖a‖ + ‖p‖| ≤ (C₁ * |t| ^ 3) * (2 * Pbd + C₁ * R ^ 3) :=
          mul_le_mul hdiff hsum (abs_nonneg _) (by positivity)
      _ = C₁ * (2 * Pbd + C₁ * R ^ 3) * |t| ^ 3 := by ring
  have h2 : |(t / ℏ) ^ 4 * ‖H ψ₀‖ ^ 4 / 4| ≤ (R * ‖H ψ₀‖ ^ 4 / (4 * ℏ ^ 4)) * |t| ^ 3 := by
    rw [abs_of_nonneg (by positivity)]
    have hpow : t ^ 4 = |t| * |t| ^ 3 := by
      rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ← sq_abs t]; ring
    rw [div_pow, hpow]
    calc |t| * |t| ^ 3 / ℏ ^ 4 * ‖H ψ₀‖ ^ 4 / 4
        = (|t| * ‖H ψ₀‖ ^ 4 / (4 * ℏ ^ 4)) * |t| ^ 3 := by ring
      _ ≤ (R * ‖H ψ₀‖ ^ 4 / (4 * ℏ ^ 4)) * |t| ^ 3 := by gcongr
  calc |‖a‖ ^ 2 - (1 - (t / ℏ) ^ 2 * (‖H ψ₀‖ ^ 2 - (⟪ψ₀, H ψ₀⟫_ℂ).re ^ 2))|
      = |(‖a‖ ^ 2 - ‖p‖ ^ 2) + (t / ℏ) ^ 4 * ‖H ψ₀‖ ^ 4 / 4| := by rw [hp_sq]; ring_nf
    _ ≤ |‖a‖ ^ 2 - ‖p‖ ^ 2| + |(t / ℏ) ^ 4 * ‖H ψ₀‖ ^ 4 / 4| := abs_add_le _ _
    _ ≤ C * |t| ^ 3 := by dsimp only [C]; linarith

private lemma tbHamiltonian_tbInitEvenState_apply (tb : TightBindingImpurity) (n : ℤ) :
    (tbHamiltonian tb tbInitEvenState) n =
      if n = -1 ∨ n = 2 then ((-tb.W₁ / Real.sqrt 2 : ℝ) : ℂ)
      else if n = 0 ∨ n = 1 then (((tb.V₀ - tb.W₁) / Real.sqrt 2 : ℝ) : ℂ)
      else 0 := by
  rw [tbHamiltonian_apply]
  rcases eq_or_ne n (-1) with rfl | hm1
  · simp [tbDiffOp_neg_one, tbInitEvenState_apply]; ring
  rcases eq_or_ne n 2 with rfl | h2
  · simp [tbDiffOp_two, tbInitEvenState_apply]; ring
  rcases eq_or_ne n 0 with rfl | h0
  · simp [tbDiffOp_zero, tbInitEvenState_apply]; ring
  rcases eq_or_ne n 1 with rfl | h1
  · simp [tbDiffOp_one, tbInitEvenState_apply]; ring
  have hout : n ≤ -2 ∨ 3 ≤ n := by omega
  simp only [hm1, h2, h0, h1, or_self, ↓reduceIte]
  rcases hout with hle | hge
  · rw [tbDiffOp_of_le_neg_two tb _ hle]; simp only [tbInitEvenState_apply]
    split_ifs <;> first | omega | simp
  · rw [tbDiffOp_of_three_le tb _ hge]; simp only [tbInitEvenState_apply]
    split_ifs <;> first | omega | simp

/-- Energy expectation `⟨ψ₀ | H | ψ₀⟩ = V₀ - W₁` for the even initial state `eq1205`. -/
theorem inner_tbHamiltonian_tbInitEvenState (tb : TightBindingImpurity) :
    ⟪tbInitEvenState, tbHamiltonian tb tbInitEvenState⟫_ℂ = ((tb.V₀ - tb.W₁ : ℝ) : ℂ) := by
  rw [lp.inner_eq_tsum, tsum_eq_sum (s := ({0, 1} : Finset ℤ)) fun n hn ↦ by
    have h01 : ¬(n = 0 ∨ n = 1) := by simpa using hn
    simp [tbInitEvenState_apply, h01], Finset.sum_pair (by norm_num)]
  simp only [RCLike.inner_apply, tbInitEvenState_apply, tbHamiltonian_tbInitEvenState_apply,
    true_or, or_true, ↓reduceIte, show ¬((0 : ℤ) = -1 ∨ (0 : ℤ) = 2) by omega,
    show ¬((1 : ℤ) = -1 ∨ (1 : ℤ) = 2) by omega, Complex.conj_ofReal]
  push_cast
  field_simp [Real.sqrt_ne_zero'.mpr two_pos]
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring

/-- Squared norm `‖H ψ₀‖² = (V₀ - W₁)² + W₁²` for the even initial state `eq1205`. -/
theorem norm_sq_tbHamiltonian_tbInitEvenState (tb : TightBindingImpurity) :
    ‖tbHamiltonian tb tbInitEvenState‖ ^ 2 = (tb.V₀ - tb.W₁) ^ 2 + tb.W₁ ^ 2 := by
  have hn := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    (tbHamiltonian tb tbInitEvenState)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hn
  rw [hn, tsum_eq_sum (s := ({-1, 0, 1, 2} : Finset ℤ)) fun n hn' ↦ by
    have hout : ¬(n = -1 ∨ n = 2) ∧ ¬(n = 0 ∨ n = 1) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn'; omega
    simp [tbHamiltonian_tbInitEvenState_apply, hout.1, hout.2]]
  rw [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1, 2} : Finset ℤ)),
    Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1, 2} : Finset ℤ)), Finset.sum_pair (by decide)]
  have hAt (n : ℤ) (x : ℝ) (hx : (tbHamiltonian tb tbInitEvenState) n = (x : ℂ)) :
      ‖(tbHamiltonian tb tbInitEvenState) n‖ ^ 2 = x ^ 2 := by
    rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hAt (-1) (-tb.W₁ / Real.sqrt 2) (by simp [tbHamiltonian_tbInitEvenState_apply]),
    hAt 0 ((tb.V₀ - tb.W₁) / Real.sqrt 2) (by simp [tbHamiltonian_tbInitEvenState_apply]),
    hAt 1 ((tb.V₀ - tb.W₁) / Real.sqrt 2) (by simp [tbHamiltonian_tbInitEvenState_apply]),
    hAt 2 (-tb.W₁ / Real.sqrt 2) (by simp [tbHamiltonian_tbInitEvenState_apply])]
  simp only [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring

/-- Energy variance `⟨H²⟩ - ⟨H⟩² = W₁²` for the even initial state `eq1205`. -/
theorem variance_tbHamiltonian_tbInitEvenState (tb : TightBindingImpurity) :
    ‖tbHamiltonian tb tbInitEvenState‖ ^ 2 -
      (⟪tbInitEvenState, tbHamiltonian tb tbInitEvenState⟫_ℂ).re ^ 2 = tb.W₁ ^ 2 := by
  rw [norm_sq_tbHamiltonian_tbInitEvenState, inner_tbHamiltonian_tbInitEvenState,
    Complex.ofReal_re]
  ring

/-- Short-time quadratic decay `P_s(t) = 1 - (W₁ / ℏ)² t² + O(|t|³)` (`L2347` repaired with
dimensional `W₁ / ℏ`). -/
theorem survivalProb_even_shortTime_bound (tb : TightBindingImpurity) {ℏ R : ℝ} (hℏ : ℏ ≠ 0)
    (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| ≤ R →
      |survivalProb (tbHamiltonian tb) tbInitEvenState t ℏ - (1 - (tb.W₁ / ℏ) ^ 2 * t ^ 2)| ≤
        C * |t| ^ 3 := by
  obtain ⟨C, hC, hbd⟩ := shortTime_survivalProb_bound (tbHamiltonian tb)
    (isSelfAdjoint_tbHamiltonian tb) norm_tbInitEvenState hℏ hR
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  have h := hbd t ht
  rw [variance_tbHamiltonian_tbInitEvenState, ← survivalProb_def] at h
  rwa [show (t / ℏ) ^ 2 * tb.W₁ ^ 2 = (tb.W₁ / ℏ) ^ 2 * t ^ 2 by ring] at h

/-- Disproof of the literal `1 - w₁² t²` formula at `L2347`: for `W = 2, W₁ = 1, ℏ = 1`,
`w₁² = 1 / 4 ≠ 1 = (W₁ / ℏ)²`, so `1 - w₁² t²` fails to match `P_s(t)` to `O(|t|³)`. -/
theorem erratum_L2347_dimensionless_disproof :
    ∃ (tb : TightBindingImpurity) (ℏ : ℝ), ℏ ≠ 0 ∧ tb.w₁ ^ 2 ≠ (tb.W₁ / ℏ) ^ 2 ∧
      ¬∃ C : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ),
        |survivalProb (tbHamiltonian tb) tbInitEvenState t ℏ - (1 - tb.w₁ ^ 2 * t ^ 2)| ≤
          C * |t| ^ 3 := by
  let tb : TightBindingImpurity := ⟨2, 1, 0, 1, by norm_num, by norm_num, zero_lt_one⟩
  refine ⟨tb, 1, one_ne_zero, by simp [tb, TightBindingImpurity.w₁_def]; norm_num, ?_⟩
  rintro ⟨C, hC⟩
  obtain ⟨C₀, _, hbd⟩ := survivalProb_even_shortTime_bound tb one_ne_zero zero_le_one
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hC
  let t : ℝ := min (1 / 2) (min (δ / 2) (1 / (4 * (|C₀ + C| + 1))))
  have ht_pos : 0 < t := lt_min (by norm_num) (lt_min (half_pos hδ) (by positivity))
  have ht_le1 : |t| ≤ 1 := by rw [abs_of_pos ht_pos]; exact (min_le_left _ _).trans (by norm_num)
  have ht_ball : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hδ)
  have h1 := hbd t ht_le1
  have h2 := hball ht_ball
  have hdiff : |(1 - tb.w₁ ^ 2 * t ^ 2) - (1 - (tb.W₁ / 1) ^ 2 * t ^ 2)| ≤ (C₀ + C) * |t| ^ 3 :=
    calc |(1 - tb.w₁ ^ 2 * t ^ 2) - (1 - (tb.W₁ / 1) ^ 2 * t ^ 2)|
        = |(survivalProb (tbHamiltonian tb) tbInitEvenState t 1 - (1 - (tb.W₁ / 1) ^ 2 * t ^ 2)) -
            (survivalProb (tbHamiltonian tb) tbInitEvenState t 1 - (1 - tb.w₁ ^ 2 * t ^ 2))| := by
          ring_nf
      _ ≤ |survivalProb (tbHamiltonian tb) tbInitEvenState t 1 - (1 - (tb.W₁ / 1) ^ 2 * t ^ 2)| +
          |survivalProb (tbHamiltonian tb) tbInitEvenState t 1 - (1 - tb.w₁ ^ 2 * t ^ 2)| :=
          abs_sub _ _
      _ ≤ (C₀ + C) * |t| ^ 3 := by linarith
  have hlhs : |(1 - tb.w₁ ^ 2 * t ^ 2) - (1 - (tb.W₁ / 1) ^ 2 * t ^ 2)| = (3 / 4 : ℝ) * t ^ 2 := by
    simp only [tb, TightBindingImpurity.w₁_def]
    rw [show (1 - (1 / 2 : ℝ) ^ 2 * t ^ 2) - (1 - (1 / 1) ^ 2 * t ^ 2) = (3 / 4) * t ^ 2 by ring,
      abs_of_nonneg (by positivity)]
  rw [hlhs, abs_of_pos ht_pos] at hdiff
  have hle_t : t ≤ 1 / (4 * (|C₀ + C| + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hcc : C₀ + C ≤ |C₀ + C| + 1 := le_trans (le_abs_self _) (by linarith)
  have ht_mul : (C₀ + C) * t ≤ 1 / 4 := by
    calc (C₀ + C) * t ≤ (|C₀ + C| + 1) * (1 / (4 * (|C₀ + C| + 1))) := by
          rcases le_total 0 (C₀ + C) with h | h
          · exact mul_le_mul hcc hle_t ht_pos.le (by positivity)
          · exact (mul_nonpos_of_nonpos_of_nonneg h ht_pos.le).trans (by positivity)
      _ = 1 / 4 := by field_simp [(by positivity : 0 < |C₀ + C| + 1).ne']
  nlinarith [sq_pos_of_pos ht_pos]

private lemma abs_integral_bound_of_hasDerivAt {f f' g : ℝ → ℝ} (hf0 : f 0 = 0)
    (hd : ∀ u, HasDerivAt f (f' u) u) (hcf' : Continuous f') (hcg : Continuous g)
    (hbd : ∀ u, 0 ≤ u → |f' u| ≤ g u) {x : ℝ} (hx : 0 ≤ x) :
    |f x| ≤ ∫ u in (0 : ℝ)..x, g u := by
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
    (hcf'.intervalIntegrable 0 x)
  rw [hf0, sub_zero] at hint
  rw [← hint]
  refine (intervalIntegral.abs_integral_le_integral_abs hx).trans ?_
  exact intervalIntegral.integral_mono_on hx ((continuous_abs.comp hcf').intervalIntegrable 0 x)
    (hcg.intervalIntegrable 0 x) fun u hu ↦ hbd u hu.1

private lemma abs_besselJ_one_le_half_abs (u : ℝ) : |Real.besselJ 1 u| ≤ |u| / 2 := by
  suffices hpos : ∀ y : ℝ, 0 ≤ y → |Real.besselJ 1 y| ≤ y / 2 by
    rcases le_total 0 u with hu | hu
    · simpa [abs_of_nonneg hu] using hpos u hu
    · simpa [Real.odd_besselJ_one u, abs_of_nonpos hu] using hpos (-u) (neg_nonneg.mpr hu)
  intro y hy
  rcases hy.eq_or_lt with rfl | hy_pos
  · simp
  · have hb := abs_integral_bound_of_hasDerivAt (f := fun u : ℝ ↦ u * Real.besselJ 1 u)
      (g := fun u : ℝ ↦ u) (by simp) Real.hasDerivAt_mul_besselJ_one
      (continuous_id.mul (by simpa using Real.continuous_besselJ_natCast 0)) continuous_id
      (fun s hs ↦ by
        rw [abs_mul, abs_of_nonneg hs]
        exact mul_le_of_le_one_right hs (by simpa using Real.abs_besselJ_natCast_le_one 0 s))
      hy_pos.le
    rw [integral_id] at hb
    norm_num at hb
    rw [abs_of_pos hy_pos, show y ^ 2 / 2 = y * (y / 2) by ring] at hb
    exact le_of_mul_le_mul_left hb hy_pos

/-- Elementary sharp cubic bound `|J₁(x) - x / 2| ≤ |x|³ / 16` for all `x : ℝ`. -/
theorem abs_besselJ_one_sub_half_le (x : ℝ) : |Real.besselJ 1 x - x / 2| ≤ |x| ^ 3 / 16 := by
  suffices hpos : ∀ y : ℝ, 0 ≤ y → |Real.besselJ 1 y - y / 2| ≤ y ^ 3 / 16 by
    rcases le_total 0 x with hx | hx
    · simpa [abs_of_nonneg hx] using hpos x hx
    · have h := hpos (-x) (neg_nonneg.mpr hx)
      rw [Real.odd_besselJ_one x,
        show (-Real.besselJ 1 x - (-x) / 2) = -(Real.besselJ 1 x - x / 2) by ring, abs_neg] at h
      rwa [abs_of_nonpos hx]
  intro y hy
  have hJ0_bd : ∀ u : ℝ, 0 ≤ u → |Real.besselJ 0 u - 1| ≤ u ^ 2 / 4 := fun u hu ↦ by
    have hb := abs_integral_bound_of_hasDerivAt (f := fun s : ℝ ↦ Real.besselJ 0 s - 1)
      (g := fun s : ℝ ↦ s / 2) (by simp) (fun s ↦ (Real.hasDerivAt_besselJ_zero s).sub_const 1)
      (by simpa using (Real.continuous_besselJ_natCast 1).neg) (continuous_id.div_const 2)
      (fun s hs ↦ by
        rw [abs_neg]; simpa [abs_of_nonneg hs] using abs_besselJ_one_le_half_abs s) hu
    rw [intervalIntegral.integral_div, integral_id] at hb
    norm_num at hb
    rwa [div_div, show (2 : ℝ) * 2 = 4 by norm_num] at hb
  rcases hy.eq_or_lt with rfl | hy_pos
  · simp
  · have hderiv : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ u * Real.besselJ 1 u - u ^ 2 / 2)
        (s * (Real.besselJ 0 s - 1)) s := fun s ↦ by
      have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) s s := by
        simpa using (hasDerivAt_pow 2 s).div_const 2
      exact ((Real.hasDerivAt_mul_besselJ_one s).sub hsq).congr_deriv (by ring)
    have hb := abs_integral_bound_of_hasDerivAt (f := fun u : ℝ ↦ u * Real.besselJ 1 u - u ^ 2 / 2)
      (g := fun s : ℝ ↦ s ^ 3 / 4) (by simp) hderiv
      (continuous_id.mul
        ((show Continuous (Real.besselJ 0) by
          simpa using Real.continuous_besselJ_natCast 0).sub continuous_const))
      ((continuous_pow 3).div_const 4)
      (fun s hs ↦ by
        rw [abs_mul, abs_of_nonneg hs]
        calc s * |Real.besselJ 0 s - 1| ≤ s * (s ^ 2 / 4) :=
              mul_le_mul_of_nonneg_left (hJ0_bd s hs) hs
          _ = s ^ 3 / 4 := by ring) hy_pos.le
    rw [intervalIntegral.integral_div, integral_pow] at hb
    norm_num at hb
    rw [show y ^ 4 / 4 / 4 = y * (y ^ 3 / 16) by ring,
      show y * Real.besselJ 1 y - y ^ 2 / 2 = y * (Real.besselJ 1 y - y / 2) by ring,
      abs_mul, abs_of_pos hy_pos] at hb
    exact le_of_mul_le_mul_left hb hy_pos

/-- Short-time `eq1380` error bound for the resonant-mode integral (`eq1200`--`eq1380`). -/
theorem resonantMode_shortTime_eq1380_bound (tb : TightBindingImpurity) (K_n E_n : ℂ)
    (hEn : E_n ≠ 0) {t ℏ : ℝ} (hℏ : 0 < ℏ) :
    ‖(1 - Complex.I * Complex.exp (Complex.I * K_n * (tb.a : ℂ)) *
        ∫ t' in (0 : ℝ)..t, Complex.exp (Complex.I * E_n * (t' : ℂ) / (ℏ : ℂ)) *
          ((Real.besselJ 1 (2 * tb.W * t' / ℏ) / t' : ℝ) : ℂ)) -
      (1 - ((tb.W : ℂ) * Complex.exp (Complex.I * K_n * (tb.a : ℂ)) / E_n) *
        (Complex.exp (Complex.I * E_n * (t : ℂ) / (ℏ : ℂ)) - 1))‖ ≤
      ‖Complex.exp (Complex.I * K_n * (tb.a : ℂ))‖ * Real.exp (|E_n.im| * |t| / ℏ) *
        (tb.W ^ 3 / (6 * ℏ ^ 3)) * |t| ^ 3 := by
  let c : ℂ := Complex.I * E_n / (ℏ : ℂ)
  let F : ℝ → ℂ := fun t' ↦ Complex.exp (Complex.I * E_n * (t' : ℂ) / (ℏ : ℂ)) *
    ((Real.besselJ 1 (2 * tb.W * t' / ℏ) / t' : ℝ) : ℂ)
  let G : ℝ → ℂ :=
    fun t' ↦ Complex.exp (Complex.I * E_n * (t' : ℂ) / (ℏ : ℂ)) * ((tb.W / ℏ : ℝ) : ℂ)
  have hc : c ≠ 0 :=
    div_ne_zero (mul_ne_zero Complex.I_ne_zero hEn) (Complex.ofReal_ne_zero.mpr hℏ.ne')
  have hlin : (∫ t' in (0 : ℝ)..t, G t') =
      ((tb.W / ℏ : ℝ) : ℂ) *
        ((Complex.exp (Complex.I * E_n * (t : ℂ) / (ℏ : ℂ)) - 1) / c) := by
    have hcongr : (∫ t' in (0 : ℝ)..t, G t') =
        ((tb.W / ℏ : ℝ) : ℂ) * ∫ t' in (0 : ℝ)..t, Complex.exp (c * (t' : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ ↦ by dsimp only [G, c]; ring_nf
    rw [hcongr, integral_exp_mul_complex hc, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    dsimp only [c]; congr 2; ring
  have hexp_bd : ∀ t' ∈ Set.uIoc 0 t,
      ‖Complex.exp (Complex.I * E_n * (t' : ℂ) / (ℏ : ℂ))‖ ≤ Real.exp (|E_n.im| * |t| / ℏ) := by
    intro t' ht'
    have ht'_abs : |t'| ≤ |t| := by
      rcases le_total 0 t with ht0 | ht0
      · rw [Set.uIoc_of_le ht0] at ht'; rw [abs_of_pos ht'.1, abs_of_nonneg ht0]; exact ht'.2
      · rw [Set.uIoc_of_ge ht0] at ht'
        rw [abs_of_nonpos ht'.2, abs_of_nonpos ht0]; linarith [ht'.1]
    have hre : (Complex.I * E_n * (t' : ℂ) / (ℏ : ℂ)).re = -E_n.im * t' / ℏ := by
      simp [Complex.div_ofReal_re, Complex.mul_re, Complex.mul_im]
    rw [Complex.norm_exp, hre]
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hℏ.le)
    calc -E_n.im * t' ≤ |-E_n.im * t'| := le_abs_self _
      _ = |E_n.im| * |t'| := by rw [abs_mul, abs_neg]
      _ ≤ |E_n.im| * |t| := mul_le_mul_of_nonneg_left ht'_abs (abs_nonneg _)
  have hF_int : IntervalIntegrable F MeasureTheory.volume 0 t := by
    have hJ1c : Continuous (Real.besselJ 1) := by simpa using Real.continuous_besselJ_natCast 1
    have hmeas : Measurable F := (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).div_const (ℏ : ℂ))).measurable.mul
      (Complex.continuous_ofReal.measurable.comp
        ((hJ1c.measurable.comp ((measurable_const.mul measurable_id).div_const ℏ)).div
          measurable_id))
    refine (intervalIntegrable_const (c := Real.exp (|E_n.im| * |t| / ℏ) * (tb.W / ℏ))).mono_fun'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with t' ht'
    have hb_div : |Real.besselJ 1 (2 * tb.W * t' / ℏ) / t'| ≤ tb.W / ℏ := by
      rcases eq_or_ne t' 0 with rfl | ht'0
      · simp only [div_zero, abs_zero]; exact (div_pos tb.hW hℏ).le
      · rw [abs_div]
        have hb := abs_besselJ_one_le_half_abs (2 * tb.W * t' / ℏ)
        rw [show |2 * tb.W * t' / ℏ| = 2 * tb.W * |t'| / ℏ by
          rw [abs_div, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos tb.hW,
            abs_of_pos hℏ]] at hb
        calc |Real.besselJ 1 (2 * tb.W * t' / ℏ)| / |t'|
            ≤ (2 * tb.W * |t'| / ℏ / 2) / |t'| := div_le_div_of_nonneg_right hb (abs_nonneg _)
          _ = tb.W / ℏ := by field_simp [abs_ne_zero.mpr ht'0, hℏ.ne']
    rw [show ‖F t'‖ = ‖Complex.exp (Complex.I * E_n * (t' : ℂ) / (ℏ : ℂ))‖ *
      |Real.besselJ 1 (2 * tb.W * t' / ℏ) / t'| by
      dsimp only [F]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]]
    exact mul_le_mul (hexp_bd t' ht') hb_div (abs_nonneg _) (Real.exp_pos _).le
  have hG_int : IntervalIntegrable G MeasureTheory.volume 0 t :=
    (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).div_const _)
      |>.mul continuous_const).intervalIntegrable 0 t
  have hdiff_eq : (1 - Complex.I * Complex.exp (Complex.I * K_n * (tb.a : ℂ)) *
        ∫ t' in (0 : ℝ)..t, F t') -
      (1 - ((tb.W : ℂ) * Complex.exp (Complex.I * K_n * (tb.a : ℂ)) / E_n) *
        (Complex.exp (Complex.I * E_n * (t : ℂ) / (ℏ : ℂ)) - 1)) =
      -(Complex.I * Complex.exp (Complex.I * K_n * (tb.a : ℂ))) *
        ∫ t' in (0 : ℝ)..t, (F t' - G t') := by
    have hcoeff : Complex.I * Complex.exp (Complex.I * K_n * (tb.a : ℂ)) *
        (((tb.W / ℏ : ℝ) : ℂ) * ((Complex.exp (Complex.I * E_n * (t : ℂ) / (ℏ : ℂ)) - 1) / c)) =
        ((tb.W : ℂ) * Complex.exp (Complex.I * K_n * (tb.a : ℂ)) / E_n) *
          (Complex.exp (Complex.I * E_n * (t : ℂ) / (ℏ : ℂ)) - 1) := by
      dsimp only [c]; push_cast; field_simp [Complex.I_ne_zero, hEn, hℏ.ne']
    rw [intervalIntegral.integral_sub hF_int hG_int, hlin]; linear_combination -hcoeff
  rw [hdiff_eq, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul]
  have hnorm_ae : ∀ t' : ℝ, t' ≠ 0 → t' ∈ Set.uIoc 0 t →
      ‖F t' - G t'‖ ≤ Real.exp (|E_n.im| * |t| / ℏ) * (tb.W ^ 3 / (2 * ℏ ^ 3)) * t' ^ 2 := by
    intro t' ht'0 ht'
    have hfg : F t' - G t' = Complex.exp (Complex.I * E_n * (t' : ℂ) / (ℏ : ℂ)) *
        ((Real.besselJ 1 (2 * tb.W * t' / ℏ) / t' - tb.W / ℏ : ℝ) : ℂ) := by
      dsimp only [F, G]; push_cast; ring
    have hsub_bd : |Real.besselJ 1 (2 * tb.W * t' / ℏ) / t' - tb.W / ℏ| ≤
        (tb.W ^ 3 / (2 * ℏ ^ 3)) * t' ^ 2 := by
      have hb := abs_besselJ_one_sub_half_le (2 * tb.W * t' / ℏ)
      have heq : Real.besselJ 1 (2 * tb.W * t' / ℏ) / t' - tb.W / ℏ =
          (Real.besselJ 1 (2 * tb.W * t' / ℏ) - (2 * tb.W * t' / ℏ) / 2) / t' := by
        field_simp [ht'0, hℏ.ne']
      rw [heq, abs_div]
      refine (div_le_div_of_nonneg_right hb (abs_nonneg _)).trans_eq ?_
      rw [abs_div, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos tb.hW, abs_of_pos hℏ,
        ← sq_abs t']
      field_simp [abs_ne_zero.mpr ht'0, hℏ.ne']; ring
    rw [hfg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖Complex.exp (Complex.I * E_n * (t' : ℂ) / (ℏ : ℂ))‖ *
          |Real.besselJ 1 (2 * tb.W * t' / ℏ) / t' - tb.W / ℏ|
        ≤ Real.exp (|E_n.im| * |t| / ℏ) * ((tb.W ^ 3 / (2 * ℏ ^ 3)) * t' ^ 2) :=
          mul_le_mul (hexp_bd t' ht') hsub_bd (abs_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (|E_n.im| * |t| / ℏ) * (tb.W ^ 3 / (2 * ℏ ^ 3)) * t' ^ 2 := by ring
  have hzero_ae : ∀ᵐ t' : ℝ ∂MeasureTheory.volume, t' ≠ 0 :=
    MeasureTheory.ae_iff.mpr (by simp : MeasureTheory.volume {t' : ℝ | ¬t' ≠ 0} = 0)
  have hint_le : ‖∫ t' in (0 : ℝ)..t, (F t' - G t')‖ ≤
      Real.exp (|E_n.im| * |t| / ℏ) * (tb.W ^ 3 / (6 * ℏ ^ 3)) * |t| ^ 3 := by
    let B : ℝ := Real.exp (|E_n.im| * |t| / ℏ) * (tb.W ^ 3 / (2 * ℏ ^ 3))
    have hcont : Continuous (fun t' : ℝ ↦ B * t' ^ 2) := continuous_const.mul (continuous_pow 2)
    rcases le_total 0 t with ht0 | ht0
    · have hb := intervalIntegral.norm_integral_le_of_norm_le ht0
        (hzero_ae.mono fun t' ht'0 ht' ↦ hnorm_ae t' ht'0 (Set.uIoc_of_le ht0 ▸ ht'))
        (hcont.intervalIntegrable 0 t)
      rw [intervalIntegral.integral_const_mul, integral_pow] at hb
      norm_num at hb
      rw [abs_of_nonneg ht0]
      exact hb.trans_eq (by rw [abs_of_nonneg ht0]; ring)
    · rw [intervalIntegral.integral_symm t 0, norm_neg]
      have hb := intervalIntegral.norm_integral_le_of_norm_le ht0
        (hzero_ae.mono fun t' ht'0 ht' ↦ hnorm_ae t' ht'0 (Set.uIoc_of_ge ht0 ▸ ht'))
        (hcont.intervalIntegrable t 0)
      rw [intervalIntegral.integral_const_mul, integral_pow] at hb
      norm_num at hb
      rw [abs_of_nonpos ht0]
      exact hb.trans_eq (by rw [abs_of_nonpos ht0]; ring)
  calc ‖Complex.exp (Complex.I * K_n * (tb.a : ℂ))‖ * ‖∫ t' in (0 : ℝ)..t, (F t' - G t')‖
      ≤ ‖Complex.exp (Complex.I * K_n * (tb.a : ℂ))‖ *
          (Real.exp (|E_n.im| * |t| / ℏ) * (tb.W ^ 3 / (6 * ℏ ^ 3)) * |t| ^ 3) := by gcongr
    _ = ‖Complex.exp (Complex.I * K_n * (tb.a : ℂ))‖ * Real.exp (|E_n.im| * |t| / ℏ) *
          (tb.W ^ 3 / (6 * ℏ ^ 3)) * |t| ^ 3 := by ring

/-- Equivalence between the Zeno zero-crossing equation `L2383` (corrected with `E₁`) and the
exponential condition `exp(i E₁ t₀ / ℏ) = -exp(-2 i K₁ a)` (`L2389`). -/
theorem zenoTimeZeroCrossing_iff (tb : TightBindingImpurity) (K₁ t₀ : ℂ) (ℏ : ℝ) :
    let lam₁ := Complex.exp (Complex.I * K₁ * (tb.a : ℂ))
    let E₁ := tb.energyOfLambda lam₁
    E₁ ≠ 0 →
      (1 - ((tb.W : ℂ) * lam₁ / E₁) * (Complex.exp (Complex.I * E₁ * t₀ / (ℏ : ℂ)) - 1) = 0 ↔
        Complex.exp (Complex.I * E₁ * t₀ / (ℏ : ℂ)) =
          -Complex.exp (-2 * Complex.I * K₁ * (tb.a : ℂ))) := by
  intro lam₁ E₁ hE
  have hW : (tb.W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tb.hW.ne'
  have hlam : lam₁ ≠ 0 := Complex.exp_ne_zero _
  have hE_eq : E₁ = -(tb.W : ℂ) * (lam₁ + lam₁⁻¹) := tb.energyOfLambda_apply lam₁
  have h2K : Complex.exp (-2 * Complex.I * K₁ * (tb.a : ℂ)) = lam₁⁻¹ ^ 2 := by
    dsimp only [lam₁]; rw [← Complex.exp_neg, ← Complex.exp_nat_mul]; congr 1; ring
  rw [h2K, sub_eq_zero]
  constructor <;> intro h
  · have h' : E₁ = (tb.W : ℂ) * lam₁ * (Complex.exp (Complex.I * E₁ * t₀ / (ℏ : ℂ)) - 1) := by
      calc E₁ = E₁ * 1 := (mul_one _).symm
        _ = E₁ * (((tb.W : ℂ) * lam₁ / E₁) *
              (Complex.exp (Complex.I * E₁ * t₀ / (ℏ : ℂ)) - 1)) := by rw [← h]
        _ = _ := by field_simp [hE]
    have hE2 : (tb.W : ℂ) * lam₁ * (Complex.exp (Complex.I * E₁ * t₀ / (ℏ : ℂ)) + lam₁⁻¹ ^ 2) =
        0 := by
      calc (tb.W : ℂ) * lam₁ * (Complex.exp (Complex.I * E₁ * t₀ / (ℏ : ℂ)) + lam₁⁻¹ ^ 2)
          = (tb.W : ℂ) * lam₁ * (Complex.exp (Complex.I * E₁ * t₀ / (ℏ : ℂ)) - 1) +
              (tb.W : ℂ) * lam₁ * (1 + lam₁⁻¹ ^ 2) := by ring
        _ = E₁ + (tb.W : ℂ) * lam₁ * (1 + lam₁⁻¹ ^ 2) := by rw [← h']
        _ = 0 := by rw [hE_eq]; field_simp [hlam]; ring
    rcases mul_eq_zero.mp hE2 with h0 | h0
    · exfalso; exact mul_ne_zero hW hlam h0
    · exact eq_neg_of_add_eq_zero_left h0
  · have hl2 : 1 + lam₁ ^ 2 ≠ 0 := fun h0 ↦ hE (by
      rw [hE_eq, show lam₁ + lam₁⁻¹ = lam₁⁻¹ * (1 + lam₁ ^ 2) by field_simp [hlam]; ring,
        h0, mul_zero, mul_zero])
    rw [h, hE_eq]; field_simp [hW, hlam, hl2]
    have hl2' : lam₁ ^ 2 + 1 ≠ 0 := by rwa [add_comm]
    rw [show -((-1 - lam₁ ^ 2) / (lam₁ ^ 2 + 1)) = (lam₁ ^ 2 + 1) / (lam₁ ^ 2 + 1) by ring,
      div_self hl2']

/-- Closed-form solution `-t₀ = ℏ (2 K₁ a - π) / E₁` (`eq1410`) solves the Zeno zero-crossing
equation (`L2383` corrected). -/
theorem zenoNegTime_solves_zeroCrossing (tb : TightBindingImpurity) (K₁ : ℂ) {ℏ : ℝ}
    (hℏ : ℏ ≠ 0) :
    let lam₁ := Complex.exp (Complex.I * K₁ * (tb.a : ℂ))
    let E₁ := tb.energyOfLambda lam₁
    let t₀ := -((ℏ : ℂ) * (2 * K₁ * (tb.a : ℂ) - (Real.pi : ℂ)) / E₁)
    E₁ ≠ 0 →
      1 - ((tb.W : ℂ) * lam₁ / E₁) *
        (Complex.exp (Complex.I * E₁ * t₀ / (ℏ : ℂ)) - 1) = 0 := by
  intro lam₁ E₁ t₀ hE
  rw [zenoTimeZeroCrossing_iff tb K₁ t₀ ℏ hE]
  have hℏc : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  have harg : Complex.I * E₁ * t₀ / (ℏ : ℂ) =
      (Real.pi : ℂ) * Complex.I + (-2 * Complex.I * K₁ * (tb.a : ℂ)) := by
    dsimp only [t₀]; field_simp [hE, hℏc]; ring
  rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]; ring

private lemma tableOne_vals :
    tableOneLam₁ = ⟨1 / 3, Real.sqrt 11 / 3⟩ ∧
      tableOneEnergy₁ = ⟨-(7 / 12), -Real.sqrt 11 / 12⟩ ∧
      tableOneEnergy₃ = ⟨7 / 12, -Real.sqrt 11 / 12⟩ := by
  have hr1 := tableOneBenchmark_row1
  have hr3 := tableOneBenchmark_row3
  have hsq11_4 : Real.sqrt (4 * (3 / 4 : ℝ) - (0 + -1 * (1 / 2)) ^ 2) = Real.sqrt 11 / 2 := by
    rw [show (4 * (3 / 4 : ℝ) - (0 + -1 * (1 / 2)) ^ 2) = 11 / 4 by norm_num,
      Real.sqrt_div (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hsq11_4' : Real.sqrt (4 * (3 / 4 : ℝ) - (0 + 1 * (1 / 2)) ^ 2) = Real.sqrt 11 / 2 := by
    rw [show (4 * (3 / 4 : ℝ) - (0 + 1 * (1 / 2)) ^ 2) = 11 / 4 by norm_num,
      Real.sqrt_div (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hlam1 : tableOneLam₁ = ⟨1 / 3, Real.sqrt 11 / 3⟩ := by
    rw [hr1.1]; apply Complex.ext
    · rw [resonanceRoot_re, tableOneConfig_v₀, tableOneConfig_w₁, tableOneConfig_theta]; norm_num
    · rw [resonanceRoot_im, tableOneConfig_v₀, tableOneConfig_w₁, tableOneConfig_theta, hsq11_4]
      norm_num; ring
  have hlam3 : tableOneLam₃ = ⟨-(1 / 3), Real.sqrt 11 / 3⟩ := by
    rw [hr3.1]; apply Complex.ext
    · rw [resonanceRoot_re, tableOneConfig_v₀, tableOneConfig_w₁, tableOneConfig_theta]; norm_num
    · rw [resonanceRoot_im, tableOneConfig_v₀, tableOneConfig_w₁, tableOneConfig_theta, hsq11_4']
      norm_num; ring
  have hns1 : Complex.normSq tableOneLam₁ = 4 / 3 := by
    rw [← Complex.sq_norm]; exact hr1.2.2.2.2.1
  have hns3 : Complex.normSq tableOneLam₃ = 4 / 3 := by
    rw [← Complex.sq_norm]; exact hr3.2.2.2.2.1
  have hE1 : tableOneEnergy₁ = ⟨-(7 / 12), -Real.sqrt 11 / 12⟩ := by
    rw [← hr1.2.2.1, TightBindingImpurity.energyOfLambda_apply, tableOneConfig_W,
      Complex.inv_def, hns1, hlam1]
    apply Complex.ext <;> simp <;> ring
  have hE3 : tableOneEnergy₃ = ⟨7 / 12, -Real.sqrt 11 / 12⟩ := by
    rw [← hr3.2.2.1, TightBindingImpurity.energyOfLambda_apply, tableOneConfig_W,
      Complex.inv_def, hns3, hlam3]
    apply Complex.ext <;> simp <;> ring
  exact ⟨hlam1, hE1, hE3⟩

/-- Numerical verification of `L2398`: on `tableOneConfig` (`ℏ = W = a = 1`),
`-t₀ = (2 K₁ a - π) / E₁` matches `1.01079 + i 0.0142551` within rounding precision. -/
theorem tableOne_zenoNegTime_approx :
    let tb := tableOneConfig
    let K₁ := waveNumberOfLambda tb tableOneLam₁
    let neg_t₀ := (1 : ℂ) * (2 * K₁ * (tb.a : ℂ) - (Real.pi : ℂ)) / tableOneEnergy₁
    |neg_t₀.re - 1.01079| < 5e-6 ∧ |neg_t₀.im - 0.0142551| < 2e-6 := by
  dsimp only
  have hrow := tableOneBenchmark_row1
  rcases hrow with ⟨_, _, hE1_eq, _, _, hK_re, _, _, hK_im, _⟩
  have hE1_val := tableOne_vals.2.1
  have hs_lo : (207289 / 62500 : ℝ) < Real.sqrt 11 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs_hi : Real.sqrt 11 < (26533 / 8000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs_pos : 0 < Real.sqrt 11 := Real.sqrt_pos.mpr (by norm_num)
  have h11 : Real.sqrt 11 * Real.sqrt 11 = 11 := Real.mul_self_sqrt (by norm_num)
  have hx_lo : ((8000 / 26533 : ℚ) : ℝ) < (Real.sqrt 11)⁻¹ := by
    push_cast; rw [inv_eq_one_div, div_lt_div_iff₀ (by norm_num) hs_pos]; linarith
  have hx_hi : (Real.sqrt 11)⁻¹ < ((62500 / 207289 : ℚ) : ℝ) := by
    push_cast; rw [inv_eq_one_div, div_lt_div_iff₀ hs_pos (by norm_num)]; linarith
  have ha_lo_q : (2928427 / 10000000 : ℚ) < Real.arctanTaylorSumRat 6 (8000 / 26533) := by
    norm_num [Real.arctanTaylorSumRat_def, Finset.sum_range_succ]
  have ha_hi_q : Real.arctanTaylorSumRat 7 (62500 / 207289) < (2928429 / 10000000 : ℚ) := by
    norm_num [Real.arctanTaylorSumRat_def, Finset.sum_range_succ]
  have ha_lo_r : (2928427 / 10000000 : ℝ) <
      ((Real.arctanTaylorSumRat 6 (8000 / 26533) : ℚ) : ℝ) := by
    simpa using Rat.cast_lt (K := ℝ).mpr ha_lo_q
  have ha_hi_r : ((Real.arctanTaylorSumRat 7 (62500 / 207289) : ℚ) : ℝ) <
      (2928429 / 10000000 : ℝ) := by
    simpa using Rat.cast_lt (K := ℝ).mpr ha_hi_q
  have ha_lo : (2928427 / 10000000 : ℝ) < Real.arctan (Real.sqrt 11)⁻¹ :=
    ha_lo_r.trans ((show ((Real.arctanTaylorSumRat 6 (8000 / 26533) : ℚ) : ℝ) <
        Real.arctan ((8000 / 26533 : ℚ) : ℝ) by
      simpa using Real.ratCast_arctanTaylorSumRat_even_lt_arctan (x := 8000 / 26533) 3
        (by norm_num)).trans (Real.arctan_strictMono hx_lo))
  have ha_hi : Real.arctan (Real.sqrt 11)⁻¹ < (2928429 / 10000000 : ℝ) :=
    ((Real.arctan_strictMono hx_hi).trans
      (show Real.arctan ((62500 / 207289 : ℚ) : ℝ) <
          ((Real.arctanTaylorSumRat 7 (62500 / 207289) : ℚ) : ℝ) by
        simpa using Real.arctan_lt_ratCast_arctanTaylorSumRat_odd (x := 62500 / 207289) 3
          (by norm_num))).trans ha_hi_r
  let gLogQ : ℕ → ℚ := fun k ↦ 2 * (1 / (2 * (k : ℚ) + 1)) * (1 / 7 : ℚ) ^ (2 * k + 1)
  have hlog_sum : HasSum (fun k ↦ (gLogQ k : ℝ)) (Real.log (4 / 3)) := by
    have h := Real.hasSum_log_one_add_inv (a := 3) (by norm_num)
    rw [show (1 : ℝ) + (3 : ℝ)⁻¹ = 4 / 3 by norm_num,
      show (2 : ℝ) * 3 + 1 = 7 by norm_num] at h
    refine h.congr_fun fun k ↦ ?_
    dsimp only [gLogQ]; push_cast; rfl
  have hl_lo_q : (2876820 / 10000000 : ℚ) < ∑ k ∈ Finset.range 4, gLogQ k := by
    norm_num [gLogQ, Finset.sum_range_succ]
  have hl_hi_q : (∑ k ∈ Finset.range 4, gLogQ k) + (2 / 9 : ℚ) * (1 / 7) ^ 9 * (49 / 48) <
      (2876821 / 10000000 : ℚ) := by
    norm_num [gLogQ, Finset.sum_range_succ]
  have hl_lo_r : (2876820 / 10000000 : ℝ) < ∑ k ∈ Finset.range 4, (gLogQ k : ℝ) := by
    simpa using Rat.cast_lt (K := ℝ).mpr hl_lo_q
  have hl_lo : (2876820 / 10000000 : ℝ) < Real.log (4 / 3) :=
    hl_lo_r.trans_le (sum_le_hasSum (Finset.range 4)
      (fun k _ ↦ by dsimp only [gLogQ]; positivity) hlog_sum)
  have hl_hi : Real.log (4 / 3) < (2876821 / 10000000 : ℝ) := by
    have htail := (hasSum_nat_add_iff' 4).mpr hlog_sum
    have hgeom : HasSum (fun k : ℕ ↦ (2 / 9 : ℝ) * (1 / 7) ^ 9 * (1 / 49 : ℝ) ^ k)
        ((2 / 9 : ℝ) * (1 / 7) ^ 9 * (49 / 48)) := by
      convert (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 49 : ℝ) < 1)).mul_left
        ((2 / 9 : ℝ) * (1 / 7) ^ 9) using 1
      norm_num
    have hle := hasSum_le (fun k ↦ by
      dsimp only [gLogQ]; push_cast
      have hden : (9 : ℝ) ≤ 2 * ((k : ℝ) + 4) + 1 := by linarith
      have hdiv : (1 : ℝ) / (2 * ((k : ℝ) + 4) + 1) ≤ 1 / 9 :=
        one_div_le_one_div_of_le (by norm_num) hden
      have hpow : (1 / 7 : ℝ) ^ (2 * (k + 4) + 1) = (1 / 7 : ℝ) ^ 9 * (1 / 49 : ℝ) ^ k := by
        rw [show 2 * (k + 4) + 1 = 9 + 2 * k by omega, pow_add, pow_mul]; norm_num
      rw [hpow]
      calc 2 * (1 / (2 * ((k : ℝ) + 4) + 1)) * ((1 / 7 : ℝ) ^ 9 * (1 / 49 : ℝ) ^ k)
          ≤ 2 * (1 / 9) * ((1 / 7 : ℝ) ^ 9 * (1 / 49 : ℝ) ^ k) := by gcongr
        _ = (2 / 9 : ℝ) * (1 / 7) ^ 9 * (1 / 49 : ℝ) ^ k := by ring) htail hgeom
    have hl_hi_r : (∑ k ∈ Finset.range 4, (gLogQ k : ℝ)) +
        (2 / 9 : ℝ) * (1 / 7) ^ 9 * (49 / 48) < (2876821 / 10000000 : ℝ) := by
      simpa using Rat.cast_lt (K := ℝ).mpr hl_hi_q
    linarith
  have hK_re' : 2 * (waveNumberOfLambda tableOneConfig tableOneLam₁).re - Real.pi =
      -2 * Real.arctan (Real.sqrt 11)⁻¹ := by
    rw [hK_re, Real.arctan_inv_of_pos hs_pos]; ring
  have hK_im' : 2 * (waveNumberOfLambda tableOneConfig tableOneLam₁).im = -Real.log (4 / 3) := by
    rw [hK_im, show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv]; ring
  have hE1_inv : tableOneEnergy₁⁻¹ = ⟨-(7 / 5), Real.sqrt 11 / 5⟩ := by
    have hns : Complex.normSq tableOneEnergy₁ = 5 / 12 := by
      rw [hE1_val, Complex.normSq_apply]; dsimp; linarith [h11]
    rw [Complex.inv_def, hns, hE1_val]
    apply Complex.ext <;> simp <;> ring
  let z := (1 : ℂ) * (2 * waveNumberOfLambda tableOneConfig tableOneLam₁ * (tableOneConfig.a : ℂ) -
    (Real.pi : ℂ)) / tableOneEnergy₁
  have hz_re : z.re =
      (14 * Real.arctan (Real.sqrt 11)⁻¹ + Real.sqrt 11 * Real.log (4 / 3)) / 5 := by
    dsimp only [z]; rw [tableOneConfig_a, div_eq_mul_inv, hE1_inv]
    simp only [one_mul, Complex.ofReal_one, mul_one, Complex.mul_re, Complex.sub_re,
      Complex.ofReal_re, Complex.mul_im, Complex.sub_im, Complex.ofReal_im, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero, add_zero]
    rw [hK_re', hK_im']; ring
  have hz_im : z.im =
      (-2 * Real.sqrt 11 * Real.arctan (Real.sqrt 11)⁻¹ + 7 * Real.log (4 / 3)) / 5 := by
    dsimp only [z]; rw [tableOneConfig_a, div_eq_mul_inv, hE1_inv]
    simp only [one_mul, Complex.ofReal_one, mul_one, Complex.mul_re, Complex.sub_re,
      Complex.ofReal_re, Complex.mul_im, Complex.sub_im, Complex.ofReal_im, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero, add_zero]
    rw [hK_re', hK_im']; ring
  have hre_lo : (1.01079 : ℝ) - 5e-6 < z.re := by rw [hz_re]; nlinarith
  have hre_hi : z.re < (1.01079 : ℝ) + 5e-6 := by rw [hz_re]; nlinarith
  have him_lo : (0.0142551 : ℝ) - 2e-6 < z.im := by rw [hz_im]; nlinarith
  have him_hi : z.im < (0.0142551 : ℝ) + 2e-6 := by rw [hz_im]; nlinarith
  exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- Disproof of the `E_n` subscript typo at `L2383`: for `tableOneConfig` (`n = 3`) and the
`t₀` solving `eq1410` for `n = 1`, replacing `E₁` by `E₃` leaves `1 - E₁ / E₃ ≠ 0`. -/
theorem erratum_L2383_subscript_disproof :
    let tb := tableOneConfig
    let K₁ := waveNumberOfLambda tb tableOneLam₁
    let t₀ := -((1 : ℂ) * (2 * K₁ * (tb.a : ℂ) - (Real.pi : ℂ)) / tableOneEnergy₁)
    1 - ((tb.W : ℂ) * Complex.exp (Complex.I * K₁ * (tb.a : ℂ)) / tableOneEnergy₃) *
        (Complex.exp (Complex.I * tableOneEnergy₁ * t₀ / (1 : ℂ)) - 1) =
      1 - tableOneEnergy₁ / tableOneEnergy₃ ∧
    1 - ((tb.W : ℂ) * Complex.exp (Complex.I * K₁ * (tb.a : ℂ)) / tableOneEnergy₃) *
        (Complex.exp (Complex.I * tableOneEnergy₁ * t₀ / (1 : ℂ)) - 1) ≠ 0 := by
  dsimp only
  obtain ⟨hlam1, hE1_val, hE3_val⟩ := tableOne_vals
  have hE1 : tableOneEnergy₁ ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; rw [hE1_val] at hre; norm_num at hre
  have hE3 : tableOneEnergy₃ ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; rw [hE3_val] at hre; norm_num at hre
  have hlam1_ne : tableOneLam₁ ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; rw [hlam1] at hre; norm_num at hre
  have hexp_K : Complex.exp (Complex.I * waveNumberOfLambda tableOneConfig tableOneLam₁ *
      (tableOneConfig.a : ℂ)) = tableOneLam₁ := exp_waveNumberOfLambda tableOneConfig hlam1_ne
  have hsol := zenoNegTime_solves_zeroCrossing tableOneConfig
    (waveNumberOfLambda tableOneConfig tableOneLam₁) one_ne_zero
    (by rw [hexp_K, tableOneBenchmark_row1.2.2.1]; exact hE1)
  rw [hexp_K, tableOneBenchmark_row1.2.2.1] at hsol
  let F : ℂ := Complex.exp (Complex.I * tableOneEnergy₁ *
    (-((1 : ℂ) * (2 * waveNumberOfLambda tableOneConfig tableOneLam₁ *
      (tableOneConfig.a : ℂ) - (Real.pi : ℂ)) / tableOneEnergy₁)) / (1 : ℂ)) - 1
  have heq : (tableOneConfig.W : ℂ) * tableOneLam₁ * F = tableOneEnergy₁ := by
    have hsol1 : ((tableOneConfig.W : ℂ) * tableOneLam₁ / tableOneEnergy₁) * F = 1 := by
      simp only [Complex.ofReal_one] at hsol; exact (sub_eq_zero.mp hsol).symm
    calc (tableOneConfig.W : ℂ) * tableOneLam₁ * F
        = tableOneEnergy₁ * (((tableOneConfig.W : ℂ) * tableOneLam₁ / tableOneEnergy₁) * F) := by
          field_simp [hE1]
      _ = tableOneEnergy₁ * 1 := by rw [hsol1]
      _ = tableOneEnergy₁ := mul_one _
  have hval : 1 - ((tableOneConfig.W : ℂ) * Complex.exp (Complex.I *
        waveNumberOfLambda tableOneConfig tableOneLam₁ * (tableOneConfig.a : ℂ)) /
        tableOneEnergy₃) * F =
      1 - tableOneEnergy₁ / tableOneEnergy₃ := by
    rw [hexp_K, div_mul_eq_mul_div, heq]
  refine ⟨hval, ?_⟩
  rw [hval, sub_ne_zero]
  intro h13
  have hre := congrArg Complex.re ((div_eq_one_iff_eq hE3).mp h13.symm)
  rw [hE1_val, hE3_val] at hre; dsimp at hre; norm_num at hre

/-- Quantum Zeno projection limit (`eqF30`): `lim_{N → ∞} (1 - γ² T² / N²) ^ N = 1`. -/
theorem tendsto_zeno_proj_limit (γ T : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ (1 - γ ^ 2 * T ^ 2 / (N : ℝ) ^ 2) ^ N) Filter.atTop (nhds 1) := by
  have hlow : Filter.Tendsto (fun N : ℕ ↦ 1 - γ ^ 2 * T ^ 2 / (N : ℝ)) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_const_nhds (x := γ ^ 2 * T ^ 2)).div_atTop tendsto_natCast_atTop_atTop)
  have hbd (N : ℕ) (hN : Nat.ceil (γ ^ 2 * T ^ 2) + 1 ≤ N) :
      (1 : ℝ) ≤ (N : ℝ) ∧ γ ^ 2 * T ^ 2 / (N : ℝ) ^ 2 ≤ 1 := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hceil : γ ^ 2 * T ^ 2 ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (γ ^ 2 * T ^ 2) ≤ N))
    refine ⟨hN1, ?_⟩
    rw [div_le_one (sq_pos_of_pos (by linarith))]; nlinarith [sq_nonneg (N : ℝ)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨Nat.ceil (γ ^ 2 * T ^ 2) + 1, fun N hN ↦ ?_⟩
    obtain ⟨hN1, hle1⟩ := hbd N hN
    have hbern := one_add_mul_le_pow (a := -(γ ^ 2 * T ^ 2 / (N : ℝ) ^ 2)) (by linarith) N
    rw [← sub_eq_add_neg] at hbern
    refine le_trans ?_ hbern
    have heq : 1 + (N : ℝ) * -(γ ^ 2 * T ^ 2 / (N : ℝ) ^ 2) = 1 - γ ^ 2 * T ^ 2 / (N : ℝ) := by
      field_simp [(by linarith : (N : ℝ) ≠ 0)]; ring
    rw [heq]
  · refine Filter.eventually_atTop.mpr ⟨Nat.ceil (γ ^ 2 * T ^ 2) + 1, fun N hN ↦ ?_⟩
    obtain ⟨_, hle1⟩ := hbd N hN
    have hnn : 0 ≤ γ ^ 2 * T ^ 2 / (N : ℝ) ^ 2 := by positivity
    exact pow_le_one₀ (by linarith) (by linarith)

/-- Exponential-decay comparison limit (`L3287`):
`lim_{N → ∞} (1 - γ T / N) ^ N = exp(-γ T)`. -/
theorem tendsto_exp_decay_limit (γ T : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ (1 - γ * T / (N : ℝ)) ^ N) Filter.atTop
      (nhds (Real.exp (-γ * T))) := by
  simpa [sub_eq_add_neg, neg_div, mul_div_assoc] using Real.tendsto_one_add_div_pow_exp (-γ * T)

end

end Papers.arxiv_2602_14105

