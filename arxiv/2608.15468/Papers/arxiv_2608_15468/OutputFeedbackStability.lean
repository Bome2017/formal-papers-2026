module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Santos, Kurios Iuri Pinheiro de
   Melo Queiroz, Samaherni Morais Dias, Tiago Roux Oliveira, "Multi-Observer Output Feedback
   Stabilization of a Class of Uncertain Nonminimum-Phase Systems", arXiv:2608.15468 (v1),
   https://arxiv.org/abs/2608.15468v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15468.MultiObserver
public import Papers.arxiv_2608_15468.NormalForm
public import Papers.arxiv_2608_15468.OutputFeedbackExistence
public import Papers.arxiv_2608_15468.OutputFeedbackReaching
public import Papers.arxiv_2608_15468.StateFeedbackSMC

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Analysis.ODE.DifferentialInclusion
import PaperLib.Analysis.ODE.HurwitzISS
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Monotone

/-!
# Singular-Perturbation Output-Feedback Stabilization

Formalization of the Section 4.4 main multi-observer output-feedback singular-perturbation
stabilization theorem and its Section 2 plant-coordinate consequence of:

Roberto Santos, Kurios Iuri Pinheiro de Melo Queiroz, Samaherni Morais Dias, and
Tiago Roux Oliveira, *"Multi-Observer Output Feedback Stabilization of a Class of Uncertain
Nonminimum-Phase Systems"*, `arXiv:2608.15468v1` (2026), under standard Lean axioms.

## Main declarations

* `outputFeedback_stabilization_from_ball`: semiglobal singular-perturbation stabilization helper
  establishing that for any `(R₀, L₀)`, there exists `ε₀ > 0` uniform across all uncertainties
  `(ΔA₁, ΔB₁) ∈ Ω` and all initial states `‖η t₀‖, |y t₀|, ‖ηHat t₀‖ ≤ R₀` and
  `|auxFilterVar ε (yHat t₀) (y t₀)| ≤ L₀` such that for every `ε ∈ (0, ε₀)`, every closed-loop
  Filippov trajectory is uniformly bounded, reaches `slidingVar K (ηHat t) (y t) = 0` in finite
  time, and satisfies `(s, η, y, ηHat, δ - d) → 0`.

## Source correspondence

- Source file: `nonMinimum.tex` (`arXiv:2608.15468v1`).
- Section 4.4 (`Stability Analysis`, `nonMinimum.tex:420-551`), local-ball bootstrap used by
  `OutputFeedbackGlobal.lean`.

## Formalization Notes

See `README.md#formalization-notes` for the distinction between the ideal reduced-order
observer used in the Section 4.4 Lyapunov derivation (`IsOutputFeedbackFilippovSol`) and the
substituted reduced-order observer written in eq. `(33)` (`nonMinimum.tex:364-367`,
`IsSubstitutedOutputFeedbackFilippovSol`, refuted in closed loop by
`substitutedObserver_closedLoop_counterexample`), and the uniform Lipschitz regularity on `d`.
-/

public section

namespace Papers.arxiv_2608_15468

open Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

/-! ### Section 4.4: Singular-Perturbation Bootstrap and Global Asymptotic Stabilization -/

section ClosedLoopStability


private abbrev OFJoint (m : ℕ) :=
  (EuclideanSpace ℝ (Fin m) × ℝ) × (ℝ × EuclideanSpace ℝ (Fin m))

private noncomputable def ofScToEuclid : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun := scalarToEuclid
  map_add' := scalarToEuclid_add
  map_smul' := scalarToEuclid_smul
  cont := continuous_scalarToEuclid

private noncomputable def projEta (m : ℕ) : OFJoint m →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) ℝ).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m) × ℝ) (ℝ × EuclideanSpace ℝ (Fin m)))

private noncomputable def projY (m : ℕ) : OFJoint m →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) ℝ).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m) × ℝ) (ℝ × EuclideanSpace ℝ (Fin m)))

private noncomputable def projYHat (m : ℕ) : OFJoint m →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin m))).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m) × ℝ) (ℝ × EuclideanSpace ℝ (Fin m)))

private noncomputable def projZ (m : ℕ) : OFJoint m →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m))).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m) × ℝ) (ℝ × EuclideanSpace ℝ (Fin m)))

private lemma intervalIntegrable_clm_proj {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E →L[ℝ] F) {v : ℝ → E} {a b : ℝ} (hv : IntervalIntegrable v volume a b) :
    IntervalIntegrable (fun s ↦ P (v s)) volume a b :=
  ⟨P.integrable_comp hv.1, P.integrable_comp hv.2⟩

private lemma isAbsolutelyContinuousOn_clm_proj {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (P : E →L[ℝ] F) {γ : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hγ : ODE.IsAbsolutelyContinuousOn γ a b) :
    ODE.IsAbsolutelyContinuousOn (fun t ↦ P (γ t)) a b := by
  obtain ⟨v, hv, hrep⟩ := hγ
  refine ⟨fun s ↦ P (v s), intervalIntegrable_clm_proj P hv, fun t ht ↦ ?_⟩
  have hsub : Set.uIcc a t ⊆ Set.uIcc a b :=
    Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hab])
  dsimp only
  rw [P.intervalIntegral_comp_comm (hv.mono_set hsub), ← map_add, hrep t ht]

private lemma plant_velocity_uncertain_deriv_le {m : ℕ}
    {A₀ : Matrix (Fin m) (Fin m) ℝ} {B₀ : Matrix (Fin m) (Fin 1) ℝ}
    {Abar₁ ΔA₁ : Matrix (Fin 1) (Fin m) ℝ} {Bbar₁ ΔB₁ k_p c : ℝ}
    {K : Matrix (Fin 1) (Fin m) ℝ}
    {s_t ds dds u w ls δs K_e M_d M_d' M_Δ M_xy Z_b : ℝ}
    {ηs ηHats v1 : EuclideanSpace ℝ (Fin m)} {ys v2 : ℝ}
    (hk_p : k_p ≠ 0) (hc : 0 ≤ c)
    (hd_le : |ds| ≤ M_d) (hdd_le : |dds| ≤ M_d')
    (hΔA : ‖ΔA₁‖ ≤ M_Δ) (hΔB : |ΔB₁| ≤ M_Δ)
    (hM_xy : 0 ≤ M_xy)
    (he_s : ‖ηs - ηHats‖ ≤ K_e)
    (hxy_s : ‖(ηs, ys)‖ ≤ M_xy)
    (hz_s : |k_p * δs + ls| ≤ Z_b)
    (hδ_eq : k_p * δs = k_p * ds + ((matCLM ΔA₁ ηs) 0 + ΔB₁ * ys))
    (hw1 : |w| ≤ 1)
    (hu_eq : u = -ODE.scalarSgn k_p *
      canonicalOutputFeedbackModulation A₀ B₀ Abar₁ Bbar₁ K k_p c s_t ηHats ys ls * w)
    (hv1 : v1 = matCLM A₀ ηs + matCLM B₀ (scalarToEuclid ys))
    (hv2 : v2 = (matCLM (Abar₁ + ΔA₁) ηs) 0 + (Bbar₁ + ΔB₁) * ys + k_p * (u + ds)) :
    let Kg : ℝ := ‖A₀‖ + ‖B₀‖ + 2 * ‖Abar₁‖ + 2 * |Bbar₁| + ‖K * A₀‖ + ‖K * B₀‖ + 4 * M_Δ + 1
    let Bg_fixed : ℝ := (‖Abar₁‖ + ‖K * A₀‖) * K_e + 2 * |k_p| * M_d + |k_p| * c + 1
    |dds + ((matCLM ΔA₁ v1) 0 + ΔB₁ * v2) / k_p| ≤
      M_d' + M_Δ * (Kg * M_xy + Bg_fixed + Z_b) / |k_p| := by
  intro Kg Bg_fixed
  have hk_pos : 0 < |k_p| := abs_pos.mpr hk_p
  have hMΔ_nn : 0 ≤ M_Δ := (norm_nonneg ΔA₁).trans hΔA
  have hsgn1 : |ODE.scalarSgn k_p| ≤ 1 :=
    (ODE.mem_setValuedSgn_iff.mp (ODE.scalarSgn_mem_setValuedSgn k_p)).1
  have hηHat_norm : ‖ηHats‖ ≤ ‖ηs‖ + K_e := by
    have h1 : ‖ηHats‖ = ‖ηs - (ηs - ηHats)‖ := congrArg norm (sub_sub_cancel _ _).symm
    rw [h1]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl he_s)
  have hδ_le : |k_p * δs| ≤ |k_p| * M_d + M_Δ * ‖ηs‖ + M_Δ * |ys| := by
    rw [hδ_eq, add_assoc]
    refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_add_le _ _).trans (add_le_add ?_ ?_)))
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hd_le (abs_nonneg k_p)
    · exact (abs_rowMul_le ΔA₁ ηs).trans (mul_le_mul_of_nonneg_right hΔA (norm_nonneg ηs))
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_right hΔB (abs_nonneg ys)
  have hl_le : |ls| ≤ Z_b + |k_p| * M_d + M_Δ * ‖ηs‖ + M_Δ * |ys| := by
    have htri : |ls| ≤ |k_p * δs + ls| + |k_p * δs| := by
      calc |ls| = |(k_p * δs + ls) - k_p * δs| := by ring_nf
        _ ≤ |k_p * δs + ls| + |k_p * δs| := abs_sub _ _
    linarith
  have hkpu_le : |k_p * u| ≤ (‖Abar₁‖ + ‖K * A₀‖) * (‖ηs‖ + K_e) +
      (|Bbar₁| + ‖K * B₀‖) * |ys| + |ls| + |k_p| * c := by
    set ρ_val : ℝ := canonicalOutputFeedbackModulation A₀ B₀ Abar₁ Bbar₁ K k_p c s_t ηHats ys ls
    have hρ_nn : 0 ≤ ρ_val := by
      dsimp only [ρ_val]; rw [canonicalOutputFeedbackModulation_apply]; positivity
    have hkpu1 : |k_p * u| ≤ |k_p| * ρ_val := by
      rw [hu_eq]
      have heq : |k_p * (-ODE.scalarSgn k_p * ρ_val * w)| =
          |k_p| * ρ_val * (|ODE.scalarSgn k_p| * |w|) := by
        calc |k_p * (-ODE.scalarSgn k_p * ρ_val * w)|
            = |-(k_p * ODE.scalarSgn k_p * ρ_val * w)| := congrArg abs (by ring)
          _ = |k_p| * |ODE.scalarSgn k_p| * ρ_val * |w| := by
              rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg hρ_nn]
          _ = |k_p| * ρ_val * (|ODE.scalarSgn k_p| * |w|) := by ring
      rw [heq]
      have hprod1 : |ODE.scalarSgn k_p| * |w| ≤ 1 := by
        calc |ODE.scalarSgn k_p| * |w| ≤ 1 * 1 :=
              mul_le_mul hsgn1 hw1 (abs_nonneg w) zero_le_one
          _ = 1 := mul_one 1
      exact (mul_le_mul_of_nonneg_left hprod1 (mul_nonneg (abs_nonneg k_p) hρ_nn)).trans_eq
        (mul_one _)
    have hkp_mod : |k_p| * ρ_val =
        (‖Abar₁‖ + ‖K * A₀‖) * ‖ηHats‖ + (|Bbar₁| + ‖K * B₀‖) * |ys| + |ls| + |k_p| * c := by
      dsimp only [ρ_val]
      rw [canonicalOutputFeedbackModulation_apply, mul_add, mul_div_cancel₀ _ hk_pos.ne']
      ring
    have hη_mul := mul_le_mul_of_nonneg_left hηHat_norm (by positivity : 0 ≤ ‖Abar₁‖ + ‖K * A₀‖)
    linarith
  have hv1_norm : ‖v1‖ ≤ ‖A₀‖ * ‖ηs‖ + ‖B₀‖ * |ys| := by
    rw [hv1]
    exact (norm_add_le _ _).trans (add_le_add (norm_matCLM_le A₀ ηs)
      (norm_colMulScalar_le B₀ ys))
  have hv2_norm : |v2| ≤
      (‖Abar₁‖ + M_Δ) * ‖ηs‖ + (|Bbar₁| + M_Δ) * |ys| + |k_p * u| + |k_p| * M_d := by
    rw [hv2, matCLM_add, add_apply, PiLp.add_apply, add_mul, mul_add]
    have ha1 : |(matCLM Abar₁ ηs) 0| ≤ ‖Abar₁‖ * ‖ηs‖ := abs_rowMul_le Abar₁ ηs
    have ha2 : |(matCLM ΔA₁ ηs) 0| ≤ M_Δ * ‖ηs‖ :=
      (abs_rowMul_le ΔA₁ ηs).trans (mul_le_mul_of_nonneg_right hΔA (norm_nonneg _))
    have hb1 : |Bbar₁ * ys| = |Bbar₁| * |ys| := abs_mul _ _
    have hb2 : |ΔB₁ * ys| ≤ M_Δ * |ys| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hΔB (abs_nonneg _)
    have hd1 : |k_p * ds| ≤ |k_p| * M_d := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hd_le (abs_nonneg _)
    have htri : |(matCLM Abar₁ ηs) 0 + (matCLM ΔA₁ ηs) 0 + (Bbar₁ * ys + ΔB₁ * ys) +
        (k_p * u + k_p * ds)| ≤
        |(matCLM Abar₁ ηs) 0| + |(matCLM ΔA₁ ηs) 0| + |Bbar₁ * ys| + |ΔB₁ * ys| +
          |k_p * u| + |k_p * ds| := by
      have h_a := abs_add_le ((matCLM Abar₁ ηs) 0 + (matCLM ΔA₁ ηs) 0 + (Bbar₁ * ys + ΔB₁ * ys))
        (k_p * u + k_p * ds)
      have h_b := abs_add_le ((matCLM Abar₁ ηs) 0 + (matCLM ΔA₁ ηs) 0) (Bbar₁ * ys + ΔB₁ * ys)
      have h_c := abs_add_le (k_p * u) (k_p * ds)
      have h_1 := abs_add_le ((matCLM Abar₁ ηs) 0) ((matCLM ΔA₁ ηs) 0)
      have h_2 := abs_add_le (Bbar₁ * ys) (ΔB₁ * ys)
      linarith
    linarith
  have hnorm_p : max ‖ηs‖ |ys| = ‖(ηs, ys)‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
  have hη_le_mxy : ‖ηs‖ ≤ M_xy := (le_max_left ‖ηs‖ |ys|).trans (hnorm_p.trans_le hxy_s)
  have hy_le_mxy : |ys| ≤ M_xy := (le_max_right ‖ηs‖ |ys|).trans (hnorm_p.trans_le hxy_s)
  have hv_sum : ‖v1‖ + |v2| ≤ Kg * M_xy + Bg_fixed + Z_b := by
    have hv12_raw : ‖v1‖ + |v2| ≤
        (‖A₀‖ + 2 * ‖Abar₁‖ + ‖K * A₀‖ + 2 * M_Δ) * ‖ηs‖ +
        (‖B₀‖ + 2 * |Bbar₁| + ‖K * B₀‖ + 2 * M_Δ) * |ys| +
        ((‖Abar₁‖ + ‖K * A₀‖) * K_e + Z_b + 2 * |k_p| * M_d + |k_p| * c) := by
      have h_exp : (‖Abar₁‖ + ‖K * A₀‖) * (‖ηs‖ + K_e) =
          (‖Abar₁‖ + ‖K * A₀‖) * ‖ηs‖ + (‖Abar₁‖ + ‖K * A₀‖) * K_e := mul_add _ _ _
      linarith
    have h1 : (‖A₀‖ + 2 * ‖Abar₁‖ + ‖K * A₀‖ + 2 * M_Δ) * ‖ηs‖ ≤
        (‖A₀‖ + 2 * ‖Abar₁‖ + ‖K * A₀‖ + 2 * M_Δ) * M_xy :=
      mul_le_mul_of_nonneg_left hη_le_mxy (by positivity)
    have h2 : (‖B₀‖ + 2 * |Bbar₁| + ‖K * B₀‖ + 2 * M_Δ) * |ys| ≤
        (‖B₀‖ + 2 * |Bbar₁| + ‖K * B₀‖ + 2 * M_Δ) * M_xy :=
      mul_le_mul_of_nonneg_left hy_le_mxy (by positivity)
    have hcoef : ((‖A₀‖ + 2 * ‖Abar₁‖ + ‖K * A₀‖ + 2 * M_Δ) +
        (‖B₀‖ + 2 * |Bbar₁| + ‖K * B₀‖ + 2 * M_Δ)) * M_xy ≤ Kg * M_xy :=
      mul_le_mul_of_nonneg_right (by dsimp only [Kg]; linarith) hM_xy
    have hbg : (‖Abar₁‖ + ‖K * A₀‖) * K_e + 2 * |k_p| * M_d + |k_p| * c ≤ Bg_fixed := by
      dsimp only [Bg_fixed]; linarith
    linarith
  have hnum_le : |(matCLM ΔA₁ v1) 0 + ΔB₁ * v2| ≤ M_Δ * (Kg * M_xy + Bg_fixed + Z_b) := by
    have ha : |(matCLM ΔA₁ v1) 0| ≤ M_Δ * ‖v1‖ :=
      (abs_rowMul_le ΔA₁ v1).trans (mul_le_mul_of_nonneg_right hΔA (norm_nonneg _))
    have hb : |ΔB₁ * v2| ≤ M_Δ * |v2| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hΔB (abs_nonneg _)
    have htri := abs_add_le ((matCLM ΔA₁ v1) 0) (ΔB₁ * v2)
    have hmul := mul_le_mul_of_nonneg_left hv_sum hMΔ_nn
    linarith
  have hdiv_le : |((matCLM ΔA₁ v1) 0 + ΔB₁ * v2) / k_p| ≤
      M_Δ * (Kg * M_xy + Bg_fixed + Z_b) / |k_p| := by
    rw [abs_div]
    exact div_le_div_of_nonneg_right hnum_le hk_pos.le
  exact (abs_add_le _ _).trans (add_le_add hdd_le hdiv_le)

private lemma isAbsolutelyContinuousOn_lumped_scalar {k_p ΔB₁ a b : ℝ} (hab : a ≤ b)
    {d f y : ℝ → ℝ}
    (hd : ODE.IsAbsolutelyContinuousOn d a b)
    (hf : ODE.IsAbsolutelyContinuousOn f a b)
    (hy : ODE.IsAbsolutelyContinuousOn y a b) :
    ODE.IsAbsolutelyContinuousOn (fun s ↦ d s + (f s + ΔB₁ * y s) / k_p) a b := by
  obtain ⟨vd, hvd_int, hd_rep⟩ := hd
  obtain ⟨vf, hvf_int, hf_rep⟩ := hf
  obtain ⟨vy, hvy_int, hy_rep⟩ := hy
  let vg : ℝ → ℝ := fun s ↦ vd s + (vf s + ΔB₁ * vy s) * k_p⁻¹
  have hvg_int : IntervalIntegrable vg volume a b :=
    hvd_int.add ((hvf_int.add (hvy_int.const_mul ΔB₁)).mul_const k_p⁻¹)
  refine ⟨vg, hvg_int, fun s hs ↦ ?_⟩
  have hsub : uIcc a s ⊆ uIcc a b :=
    uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hab])
  have hvd_s := hvd_int.mono_set hsub
  have hvf_s := hvf_int.mono_set hsub
  have hvy_s := hvy_int.mono_set hsub
  dsimp only [vg]
  rw [intervalIntegral.integral_add hvd_s ((hvf_s.add (hvy_s.const_mul ΔB₁)).mul_const k_p⁻¹),
    intervalIntegral.integral_mul_const,
    intervalIntegral.integral_add hvf_s (hvy_s.const_mul ΔB₁),
    intervalIntegral.integral_const_mul, hd_rep s hs, hf_rep s hs, hy_rep s hs]
  ring

private lemma z_bound_on_subinterval_m_δd_nonneg
    {A₀_n B₀_n Abar₁_n Bbar₁ k_p c K_e M_d M_d' M_Δ M_xy Z_b KA₀_n KB₀_n : ℝ}
    (hc : 0 ≤ c) (hKe : 0 ≤ K_e) (hM_d : 0 ≤ M_d) (hM_d' : 0 ≤ M_d')
    (hM_Δ : 0 ≤ M_Δ) (hM_xy : 0 ≤ M_xy) (hZ_b : 0 ≤ Z_b)
    (hA₀ : 0 ≤ A₀_n) (hB₀ : 0 ≤ B₀_n) (hAbar₁ : 0 ≤ Abar₁_n)
    (hKA₀ : 0 ≤ KA₀_n) (hKB₀ : 0 ≤ KB₀_n) :
    0 ≤ M_d' + M_Δ * ((A₀_n + B₀_n + 2 * Abar₁_n + 2 * |Bbar₁| + KA₀_n + KB₀_n + 4 * M_Δ + 1) *
      M_xy + ((Abar₁_n + KA₀_n) * K_e + 2 * |k_p| * M_d + |k_p| * c + 1) + Z_b) / |k_p| := by
  positivity

private lemma z_bound_on_subinterval {m : ℕ}
    {A₀ : Matrix (Fin m) (Fin m) ℝ} {B₀ : Matrix (Fin m) (Fin 1) ℝ}
    {Abar₁ ΔA₁ : Matrix (Fin 1) (Fin m) ℝ} {Bbar₁ ΔB₁ k_p c : ℝ}
    {L : Matrix (Fin m) (Fin 1) ℝ} {K : Matrix (Fin 1) (Fin m) ℝ}
    {d : ℝ → ℝ} {ε t₀ t K_e α_e M_d M_d' M_Δ M_xy Z_b : ℝ}
    {yHat y : ℝ → ℝ} {η Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)}
    (hk_p : k_p ≠ 0) (hc : 0 ≤ c) (hε : 0 < ε) (hKe : 0 ≤ K_e) (hαe : 0 ≤ α_e)
    (hαε : α_e * ε < 1) (ht : t₀ ≤ t)
    (hM_d : 0 ≤ M_d) (hd_le : ∀ s ≥ t₀, |d s| ≤ M_d)
    (hM_d' : 0 ≤ M_d') (hd_ac : ∀ T > t₀, ODE.IsAbsolutelyContinuousOn d t₀ T)
    (hd_deriv : ∀ T > t₀, ∀ᵐ s ∂volume.restrict (Icc t₀ T), |deriv d s| ≤ M_d')
    (hΔA : ‖ΔA₁‖ ≤ M_Δ) (hΔB : |ΔB₁| ≤ M_Δ)
    (hM_xy : 0 ≤ M_xy) (hZ_b : 0 ≤ Z_b)
    (he_exp : ∀ s ≥ t₀, ‖η s - ηHat s‖ ≤ K_e * Real.exp (-α_e * (s - t₀)))
    (hxy_le : ∀ s ∈ Icc t₀ t, ‖(η s, y s)‖ ≤ M_xy)
    (hz_le : ∀ s ∈ Icc t₀ t,
      |k_p * lumpedUncertainty k_p ΔA₁ ΔB₁ d (η s) (y s) s + auxFilterVar ε (yHat s) (y s)| ≤ Z_b)
    (hsol : IsOutputFeedbackFilippovSol A₀ B₀ Abar₁ Bbar₁ k_p L K ΔA₁ ΔB₁
      (canonicalOutputFeedbackModulation A₀ B₀ Abar₁ Bbar₁ K k_p c) d ε t₀
      yHat y η Z ηHat) :
    let Kg : ℝ := ‖A₀‖ + ‖B₀‖ + 2 * ‖Abar₁‖ + 2 * |Bbar₁| + ‖K * A₀‖ + ‖K * B₀‖ + 4 * M_Δ + 1
    let Bg_fixed : ℝ := (‖Abar₁‖ + ‖K * A₀‖) * K_e + 2 * |k_p| * M_d + |k_p| * c + 1
    let M_δd : ℝ := M_d' + M_Δ * (Kg * M_xy + Bg_fixed + Z_b) / |k_p|
    let z₀ : ℝ := |k_p * lumpedUncertainty k_p ΔA₁ ΔB₁ d (η t₀) (y t₀) t₀ +
      auxFilterVar ε (yHat t₀) (y t₀)|
    |k_p * lumpedUncertainty k_p ΔA₁ ΔB₁ d (η t) (y t) t + auxFilterVar ε (yHat t) (y t)| ≤
      (z₀ + ‖Abar₁‖ * K_e / (1 - α_e * ε)) * Real.exp (-α_e * (t - t₀)) +
        ε * |k_p| * M_δd := by
  intro Kg Bg_fixed M_δd z₀
  have hMΔ_nn : 0 ≤ M_Δ := (norm_nonneg ΔA₁).trans hΔA
  have h1sub : 0 < 1 - α_e * ε := sub_pos.mpr hαε
  have hM_δd_nn : 0 ≤ M_δd :=
    z_bound_on_subinterval_m_δd_nonneg hc hKe hM_d hM_d' hMΔ_nn hM_xy hZ_b
      (norm_nonneg A₀) (norm_nonneg B₀) (norm_nonneg Abar₁)
      (norm_nonneg (K * A₀)) (norm_nonneg (K * B₀))
  rcases eq_or_lt_of_le ht with rfl | ht₀t
  · simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    have hnn1 : 0 ≤ ‖Abar₁‖ * K_e / (1 - α_e * ε) :=
      div_nonneg (mul_nonneg (norm_nonneg Abar₁) hKe) h1sub.le
    have hnn2 : 0 ≤ ε * |k_p| * M_δd :=
      mul_nonneg (mul_nonneg hε.le (abs_nonneg k_p)) hM_δd_nn
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right hnn1) hnn2
  obtain ⟨hηHat_eq, hinc⟩ := isOutputFeedbackFilippovSol_iff.mp hsol
  obtain ⟨v, hv_int, hrep, hae⟩ := hinc.2 t ht₀t
  let γ : ℝ → OFJoint m := fun s ↦ ((η s, y s), (yHat s, Z s))
  let δ_fn : ℝ → ℝ := fun s ↦ lumpedUncertainty k_p ΔA₁ ΔB₁ d (η s) (y s) s
  let l_fn : ℝ → ℝ := fun s ↦ auxFilterVar ε (yHat s) (y s)
  let P_u : ℝ → ℝ → Prop := fun s u ↦
    u ∈ stateFeedbackSetValuedControl k_p
      (canonicalOutputFeedbackModulation A₀ B₀ Abar₁ Bbar₁ K k_p c s
        (Z s + matCLM L (scalarToEuclid (y s))) (y s) (l_fn s))
      (slidingVar K (Z s + matCLM L (scalarToEuclid (y s))) (y s)) ∧
    v s = ((matCLM A₀ (η s) + matCLM B₀ (scalarToEuclid (y s)),
            (matCLM (Abar₁ + ΔA₁) (η s)) 0 + (Bbar₁ + ΔB₁) * y s + k_p * (u + d s)),
           ((matCLM Abar₁ (Z s + matCLM L (scalarToEuclid (y s)))) 0 + Bbar₁ * y s + k_p * u -
              (yHat s - y s) / ε,
            matCLM (A₀ - L * Abar₁) (Z s + matCLM L (scalarToEuclid (y s))) +
              matCLM (B₀ - Bbar₁ • L) (scalarToEuclid (y s)) -
              matCLM L (scalarToEuclid (k_p * (u + δ_fn s)))))
  let u_sel : ℝ → ℝ := fun s ↦ @Classical.epsilon ℝ ⟨0⟩ (fun u ↦ P_u s u)
  have hη_ac : ODE.IsAbsolutelyContinuousOn η t₀ t :=
    isAbsolutelyContinuousOn_clm_proj (projEta m) ht₀t.le ⟨v, hv_int, hrep⟩
  have hy_ac : ODE.IsAbsolutelyContinuousOn y t₀ t :=
    isAbsolutelyContinuousOn_clm_proj (projY m) ht₀t.le ⟨v, hv_int, hrep⟩
  have hyHat_ac : ODE.IsAbsolutelyContinuousOn yHat t₀ t :=
    isAbsolutelyContinuousOn_clm_proj (projYHat m) ht₀t.le ⟨v, hv_int, hrep⟩
  have hv_y := intervalIntegrable_clm_proj (projY m) hv_int
  have hv_yHat := intervalIntegrable_clm_proj (projYHat m) hv_int
  have hv_η := intervalIntegrable_clm_proj (projEta m) hv_int
  have hrep_y : ∀ s ∈ Icc t₀ t, projY m (γ s) = projY m (γ t₀) + ∫ r in t₀..s, projY m (v r) :=
    fun s hs ↦ by
      have hsub : uIcc t₀ s ⊆ uIcc t₀ t := uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hs.1 hs.2)
      have h1 := congrArg (projY m) (hrep s hs)
      change projY m (γ s) = projY m (γ t₀ + ∫ r in t₀..s, v r) at h1
      rw [h1, map_add, ← (projY m).intervalIntegral_comp_comm (hv_int.mono_set hsub)]
  have hrep_yHat : ∀ s ∈ Icc t₀ t,
      projYHat m (γ s) = projYHat m (γ t₀) + ∫ r in t₀..s, projYHat m (v r) := fun s hs ↦ by
    have hsub : uIcc t₀ s ⊆ uIcc t₀ t := uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hs.1 hs.2)
    have h1 := congrArg (projYHat m) (hrep s hs)
    change projYHat m (γ s) = projYHat m (γ t₀ + ∫ r in t₀..s, v r) at h1
    rw [h1, map_add, ← (projYHat m).intervalIntegral_comp_comm (hv_int.mono_set hsub)]
  have hrep_η : ∀ s ∈ Icc t₀ t,
      projEta m (γ s) = projEta m (γ t₀) + ∫ r in t₀..s, projEta m (v r) := fun s hs ↦ by
    have hsub : uIcc t₀ s ⊆ uIcc t₀ t := uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hs.1 hs.2)
    have h1 := congrArg (projEta m) (hrep s hs)
    change projEta m (γ s) = projEta m (γ t₀ + ∫ r in t₀..s, v r) at h1
    rw [h1, map_add, ← (projEta m).intervalIntegral_comp_comm (hv_int.mono_set hsub)]
  have hae_y := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt ht₀t.le hv_y hrep_y
  have hae_yHat := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt ht₀t.le hv_yHat hrep_yHat
  have hae_η := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt ht₀t.le hv_η hrep_η
  have hy_ae : ∀ᵐ s ∂(volume.restrict (Icc t₀ t)),
      HasDerivAt y ((matCLM Abar₁ (η s)) 0 + Bbar₁ * y s + k_p * (u_sel s + δ_fn s)) s := by
    filter_upwards [hae_y, hae] with s hdy hmem
    have hspec : P_u s (u_sel s) := @Classical.epsilon_spec ℝ (fun u ↦ P_u s u) hmem
    have hvy : projY m (v s) = (matCLM (Abar₁ + ΔA₁) (η s)) 0 + (Bbar₁ + ΔB₁) * y s +
        k_p * (u_sel s + d s) := congrArg (fun p : OFJoint m ↦ p.1.2) hspec.2
    have hy_nom := yDeriv_eq_nominal_add_lumpedUncertainty Abar₁ ΔA₁ Bbar₁ ΔB₁ k_p d
      (η s) (y s) (u_sel s) s hk_p
    dsimp only [projY, γ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd'] at hdy hvy
    rwa [hvy, hy_nom] at hdy
  have hyHat_ae : ∀ᵐ s ∂(volume.restrict (Icc t₀ t)),
      HasDerivAt yHat ((matCLM Abar₁ (ηHat s)) 0 + Bbar₁ * y s + k_p * u_sel s -
        (yHat s - y s) / ε) s := by
    filter_upwards [hae_yHat, hae, ae_restrict_mem measurableSet_Icc] with s hdyHat hmem hs
    have hspec : P_u s (u_sel s) := @Classical.epsilon_spec ℝ (fun u ↦ P_u s u) hmem
    have hvyHat : projYHat m (v s) =
        (matCLM Abar₁ (Z s + matCLM L (scalarToEuclid (y s)))) 0 + Bbar₁ * y s +
          k_p * u_sel s - (yHat s - y s) / ε :=
      congrArg (fun p : OFJoint m ↦ p.2.1) hspec.2
    dsimp only [projYHat, γ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd'] at hdyHat hvyHat
    rwa [hvyHat, ← hηHat_eq s hs.1] at hdyHat
  let L_ΔA : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0).comp (matCLM ΔA₁)
  have hf_ac : ODE.IsAbsolutelyContinuousOn (fun s ↦ (matCLM ΔA₁ (η s)) 0) t₀ t :=
    isAbsolutelyContinuousOn_clm_proj L_ΔA ht₀t.le hη_ac
  have hδ_ac : ODE.IsAbsolutelyContinuousOn δ_fn t₀ t := by
    obtain ⟨vg, hvg_int, hg_rep⟩ :=
      isAbsolutelyContinuousOn_lumped_scalar (k_p := k_p) (ΔB₁ := ΔB₁)
        ht₀t.le (hd_ac t ht₀t) hf_ac hy_ac
    refine ⟨vg, hvg_int, fun s hs ↦ ?_⟩
    dsimp only [δ_fn]
    rw [lumpedUncertainty_apply, lumpedUncertainty_apply]
    exact hg_rep s hs
  have hδ_bound : ∀ᵐ s ∂(volume.restrict (Icc t₀ t)), |deriv δ_fn s| ≤ M_δd := by
    obtain ⟨vd, hvd_int, hd_rep⟩ := hd_ac t ht₀t
    have hae_d := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt ht₀t.le hvd_int hd_rep
    filter_upwards [hae_d, hd_deriv t ht₀t, hae_η, hae_y, hae,
      ae_restrict_mem measurableSet_Icc] with s hdd hdd_le hdη hdy hmem hs
    dsimp only [projEta, projY, γ, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at hdη hdy
    have hd_s : HasDerivAt d (deriv d s) s := by rwa [← hdd.deriv] at hdd
    have hlin_d : HasDerivAt (fun r ↦ ((matCLM ΔA₁ (η r)) 0 + ΔB₁ * y r) / k_p)
        (((matCLM ΔA₁ (v s).1.1) 0 + ΔB₁ * (v s).1.2) / k_p) s := by
      have h1 : HasDerivAt (fun r ↦ (matCLM ΔA₁ (η r)) 0) ((matCLM ΔA₁ (v s).1.1) 0) s := by
        simpa [euclidScalar_def] using HasDerivAt.euclidScalar (HasDerivAt.matCLM ΔA₁ hdη)
      have h2 : HasDerivAt (fun r ↦ ΔB₁ * y r) (ΔB₁ * (v s).1.2) s := hdy.const_mul ΔB₁
      exact (h1.fun_add h2).div_const k_p
    have hδ_d : HasDerivAt δ_fn
        (deriv d s + ((matCLM ΔA₁ (v s).1.1) 0 + ΔB₁ * (v s).1.2) / k_p) s :=
      (hd_s.fun_add hlin_d).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r ↦ lumpedUncertainty_apply k_p ΔA₁ ΔB₁ d (η r) (y r) r)
    rw [hδ_d.deriv]
    rcases hmem with ⟨u, hu_mem, hveq⟩
    obtain ⟨w, hw, hu_eq⟩ := mem_stateFeedbackSetValuedControl_iff.mp hu_mem
    have hw1 : |w| ≤ 1 := (ODE.mem_setValuedSgn_iff.mp hw).1
    have hv1 : (v s).1.1 = matCLM A₀ (η s) + matCLM B₀ (scalarToEuclid (y s)) :=
      congrArg (fun p : OFJoint m ↦ p.1.1) hveq
    have hv2 : (v s).1.2 = (matCLM (Abar₁ + ΔA₁) (η s)) 0 + (Bbar₁ + ΔB₁) * y s +
        k_p * (u + d s) := congrArg (fun p : OFJoint m ↦ p.1.2) hveq
    have hηHat_s : Z s + matCLM L (scalarToEuclid (y s)) = ηHat s := (hηHat_eq s hs.1).symm
    rw [hηHat_s] at hu_eq
    have he_s : ‖η s - ηHat s‖ ≤ K_e := by
      have hexp1 : Real.exp (-α_e * (s - t₀)) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hαe) (sub_nonneg.mpr hs.1))
      calc ‖η s - ηHat s‖ ≤ K_e * Real.exp (-α_e * (s - t₀)) := he_exp s hs.1
        _ ≤ K_e * 1 := mul_le_mul_of_nonneg_left hexp1 hKe
        _ = K_e := mul_one K_e
    have hδ_eq : k_p * δ_fn s = k_p * d s + ((matCLM ΔA₁ (η s)) 0 + ΔB₁ * y s) := by
      dsimp only [δ_fn]; rw [lumpedUncertainty_apply, mul_add, mul_div_cancel₀ _ hk_p]
    exact plant_velocity_uncertain_deriv_le hk_p hc (hd_le s hs.1) hdd_le hΔA hΔB
      hM_xy he_s (hxy_le s hs) (hz_le s hs) hδ_eq hw1 hu_eq hv1 hv2
  have hη_cont : ContinuousOn η (Icc t₀ t) :=
    ((projEta m).continuous.comp_continuousOn hinc.1).mono Icc_subset_Ici_self
  have hy_cont : ContinuousOn y (Icc t₀ t) :=
    ((projY m).continuous.comp_continuousOn hinc.1).mono Icc_subset_Ici_self
  have hZ_cont : ContinuousOn Z (Icc t₀ t) :=
    ((projZ m).continuous.comp_continuousOn hinc.1).mono Icc_subset_Ici_self
  have hηHat_cont : ContinuousOn ηHat (Icc t₀ t) :=
    (hZ_cont.add ((matCLM L).continuous.comp_continuousOn
      (ofScToEuclid.continuous.comp_continuousOn hy_cont))).congr fun s hs ↦ hηHat_eq s hs.1
  exact (abs_kp_mul_delta_le_of_exp_decay hε hKe hαε hM_δd_nn ht₀t.le hy_ac hy_ae hyHat_ac hyHat_ae
    hη_cont hηHat_cont hδ_ac hδ_bound (fun τ hτ ↦ he_exp τ hτ.1)).1

private lemma forall_Ici_le_zero_of_bootstrap {t₀ : ℝ} {ψ : ℝ → ℝ}
    (hψ_cont : ContinuousOn ψ (Ici t₀)) (hψ₀ : ψ t₀ < 0)
    (hboot : ∀ T ≥ t₀, (∀ r ∈ Icc t₀ T, ψ r ≤ 0) → ψ T < 0) :
    ∀ t ≥ t₀, ψ t ≤ 0 := by
  intro t ht; by_contra hgt; push Not at hgt
  obtain ⟨u, hu_mem, hψu⟩ := intermediate_value_Icc ht
    (hψ_cont.mono Icc_subset_Ici_self) ⟨hψ₀.le, hgt.le⟩
  let S : Set ℝ := Icc t₀ t ∩ ψ ⁻¹' {0}
  have hS_closed : IsClosed S :=
    (hψ_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton
  have hS_bdd : BddBelow S := ⟨t₀, fun s hs ↦ hs.1.1⟩
  have hT_mem : sInf S ∈ S := hS_closed.csInf_mem ⟨u, hu_mem, hψu⟩ hS_bdd
  have hle_on_T : ∀ r ∈ Icc t₀ (sInf S), ψ r ≤ 0 := fun r hr ↦ by
    rcases hr.2.eq_or_lt with rfl | hrT
    · exact hT_mem.2.le
    · by_contra hpos; push Not at hpos
      obtain ⟨w, hw_mem, hψw⟩ := intermediate_value_Icc hr.1
        (hψ_cont.mono Icc_subset_Ici_self) ⟨hψ₀.le, hpos.le⟩
      exact notMem_of_lt_csInf (hw_mem.2.trans_lt hrT) hS_bdd
        ⟨⟨hw_mem.1, hw_mem.2.trans (hrT.le.trans hT_mem.1.2)⟩, hψw⟩
  exact (hboot (sInf S) hT_mem.1.1 hle_on_T).ne hT_mem.2

private lemma ac_and_ae_deriv_of_lipschitzOn {d : ℝ → ℝ} {t₀ L_d : ℝ} (hLd : 0 ≤ L_d)
    (hd_lip : ∀ s ≥ t₀, ∀ t ≥ t₀, |d s - d t| ≤ L_d * |s - t|) :
    ContinuousOn d (Ici t₀) ∧
      (∀ T > t₀, ODE.IsAbsolutelyContinuousOn d t₀ T) ∧
      (∀ T > t₀, ∀ᵐ s ∂volume.restrict (Icc t₀ T), |deriv d s| ≤ L_d) := by
  have hLip : LipschitzOnWith L_d.toNNReal d (Ici t₀) :=
    LipschitzOnWith.of_dist_le' fun s hs t ht ↦ by
      simpa only [Real.dist_eq] using hd_lip s hs t ht
  refine ⟨hLip.continuousOn, fun T hT ↦ ?_, fun T hT ↦ ?_⟩
  · have hLipIcc : LipschitzOnWith L_d.toNNReal d (Icc t₀ T) :=
      hLip.mono Icc_subset_Ici_self
    obtain ⟨v, hv_int, hd_rep, _⟩ :=
      ODE.lipschitzOnWith_isAbsolutelyContinuousOn (E := ℝ) hT.le hLipIcc
    exact ⟨v, hv_int, hd_rep⟩
  · have hae_interior : ∀ᵐ s ∂volume.restrict (Ioo t₀ T), |deriv d s| ≤ L_d := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hnhds : Ici t₀ ∈ nhds s := mem_nhds_iff.mpr
        ⟨Ioo t₀ T, Ioo_subset_Icc_self.trans Icc_subset_Ici_self, isOpen_Ioo, hs⟩
      have hnorm := norm_deriv_le_of_lipschitzOn hnhds hLip
      simpa [Real.norm_eq_abs, Real.coe_toNNReal L_d hLd] using hnorm
    rwa [← MeasureTheory.restrict_Ioo_eq_restrict_Icc]

private lemma exp_decay_le_of_ge_log {C α target t₀ s : ℝ}
    (hC : 0 < C) (hα : 0 < α) (htarget : 0 < target)
    (hs : t₀ + max 0 (Real.log (C / target) / α) ≤ s) :
    C * Real.exp (-α * (s - t₀)) ≤ target := by
  have hlog : Real.log (C / target) / α ≤ s - t₀ := (le_max_right 0 _).trans (by linarith)
  have hmul : Real.log (C / target) ≤ α * (s - t₀) := (div_le_iff₀' hα).mp hlog
  have hneg : -α * (s - t₀) ≤ Real.log (target / C) := by
    rw [Real.log_div htarget.ne' hC.ne']
    rw [Real.log_div hC.ne' htarget.ne'] at hmul
    linarith
  calc C * Real.exp (-α * (s - t₀))
      ≤ C * Real.exp (Real.log (target / C)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg) hC.le
    _ = C * (target / C) := by rw [Real.exp_log (div_pos htarget hC)]
    _ = target := mul_div_cancel₀ target hC.ne'

private lemma gronwall_plant_bound_max {m : ℕ}
    {A₀ : Matrix (Fin m) (Fin m) ℝ} {B₀ : Matrix (Fin m) (Fin 1) ℝ}
    {Abar₁ ΔA₁ : Matrix (Fin 1) (Fin m) ℝ} {Bbar₁ ΔB₁ k_p c : ℝ}
    {L : Matrix (Fin m) (Fin 1) ℝ} {K : Matrix (Fin 1) (Fin m) ℝ}
    {d : ℝ → ℝ} {ε t₀ T Δt R M_d M_Δ Z_b E_b : ℝ}
    {yHat y : ℝ → ℝ} {η Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)}
    (hk_p : k_p ≠ 0) (hc : 0 ≤ c) (hε : 0 < ε) (ht₀T : t₀ ≤ T) (hΔt : T - t₀ ≤ Δt)
    (hη₀ : ‖η t₀‖ ≤ R) (hy₀ : |y t₀| ≤ R)
    (hd_le : ∀ t ≥ t₀, |d t| ≤ M_d)
    (hΔA : ‖ΔA₁‖ ≤ M_Δ) (hΔB : |ΔB₁| ≤ M_Δ)
    (hZ_le : ∀ s ∈ Icc t₀ T,
      |k_p * lumpedUncertainty k_p ΔA₁ ΔB₁ d (η s) (y s) s + auxFilterVar ε (yHat s) (y s)| ≤ Z_b)
    (hE_le : ∀ s ∈ Icc t₀ T, ‖η s - ηHat s‖ ≤ E_b)
    (hsol : IsOutputFeedbackFilippovSol A₀ B₀ Abar₁ Bbar₁ k_p L K ΔA₁ ΔB₁
      (canonicalOutputFeedbackModulation A₀ B₀ Abar₁ Bbar₁ K k_p c) d ε t₀
      yHat y η Z ηHat) :
    let Kg : ℝ := ‖A₀‖ + ‖B₀‖ + 2 * ‖Abar₁‖ + 2 * |Bbar₁| + ‖K * A₀‖ + ‖K * B₀‖ + 4 * M_Δ + 1
    let Bg : ℝ := (‖Abar₁‖ + ‖K * A₀‖) * E_b + Z_b + 2 * |k_p| * M_d + |k_p| * c + 1
    ∀ s ∈ Icc t₀ T,
      ‖(η s, y s)‖ ≤ max R (Real.sqrt 2 *
        Real.sqrt ((R ^ 2 + R ^ 2 + 1) * Real.exp ((4 * Kg + 2 * Bg) * Δt))) := by
  intro Kg Bg s hs
  rcases eq_or_lt_of_le ht₀T with rfl | ht₀T_lt
  · obtain rfl : s = t₀ := le_antisymm hs.2 hs.1
    refine le_trans ?_ (le_max_left R _)
    rw [Prod.norm_def, Real.norm_eq_abs]
    exact max_le hη₀ hy₀
  · refine (outputFeedback_gronwall_plant_on_interval hk_p hc hε ht₀T_lt hd_le hΔA hΔB hZ_le hE_le
      hsol s hs).trans (le_trans ?_ (le_max_right R _))
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg 2)
    have hsq1 : ‖η t₀‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hη₀ 2
    have hsq2 : |y t₀| ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hy₀ 2
    have hMΔ_nn : 0 ≤ M_Δ := (norm_nonneg ΔA₁).trans hΔA
    have hEb_nn : 0 ≤ E_b := (norm_nonneg _).trans (hE_le t₀ ⟨le_rfl, ht₀T_lt.le⟩)
    have hZb_nn : 0 ≤ Z_b := (abs_nonneg _).trans (hZ_le t₀ ⟨le_rfl, ht₀T_lt.le⟩)
    have hMd_nn : 0 ≤ M_d := (abs_nonneg _).trans (hd_le t₀ le_rfl)
    have hrate_nn : 0 ≤ 4 * Kg + 2 * Bg := by
      clear hsol; dsimp only [Kg, Bg]; positivity
    exact mul_le_mul (add_le_add (add_le_add hsq1 hsq2) le_rfl)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hΔt hrate_nn))
      (Real.exp_pos _).le (by clear hsol; positivity)

/-- Semiglobal singular-perturbation stabilization helper parameterized directly by uniform
disturbance amplitude `M_d` and Lipschitz constant `L_d`: `ε₀ > 0` depends only on `(M_d, L_d, Ω,
R₀, L₀)` and applies uniformly from any start time `t_init`. -/
theorem outputFeedback_stabilization_from_ball_of_bounds {m : ℕ}
    {A₀ : Matrix (Fin m) (Fin m) ℝ} {B₀ : Matrix (Fin m) (Fin 1) ℝ}
    {Abar₁ : Matrix (Fin 1) (Fin m) ℝ} {Bbar₁ k_p c R₀ L₀ M_d L_d : ℝ}
    {L : Matrix (Fin m) (Fin 1) ℝ} {K : Matrix (Fin 1) (Fin m) ℝ}
    {Ω : Set (Matrix (Fin 1) (Fin m) ℝ × ℝ)}
    (hk_p : k_p ≠ 0) (hc : 0 < c)
    (hM_d : 0 ≤ M_d) (hL_d : 0 ≤ L_d)
    (hA3 : IsCompactUncertaintySet Ω)
    (hHK : Matrix.IsHurwitzStable (A₀ + B₀ * K))
    (hHL : Matrix.IsHurwitzStable (A₀ - L * Abar₁)) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ ΔA₁ ΔB₁, (ΔA₁, ΔB₁) ∈ Ω →
      ∀ (d : ℝ → ℝ) (t_init : ℝ),
        (∀ t ≥ t_init, |d t| ≤ M_d) →
        (∀ s ≥ t_init, ∀ t ≥ t_init, |d s - d t| ≤ L_d * |s - t|) →
      ∀ (yHat y : ℝ → ℝ) (η Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)),
        IsOutputFeedbackFilippovSol A₀ B₀ Abar₁ Bbar₁ k_p L K ΔA₁ ΔB₁
          (canonicalOutputFeedbackModulation A₀ B₀ Abar₁ Bbar₁ K k_p c) d ε t_init
          yHat y η Z ηHat →
        ‖η t_init‖ ≤ R₀ → |y t_init| ≤ R₀ → ‖ηHat t_init‖ ≤ R₀ →
        |auxFilterVar ε (yHat t_init) (y t_init)| ≤ L₀ →
        (∃ M_xy ≥ 0, ∀ t ≥ t_init, ‖η t‖ ≤ M_xy ∧ |y t| ≤ M_xy) ∧
        (∃ T_r ≥ t_init, ∀ t ≥ T_r, slidingVar K (ηHat t) (y t) = 0) ∧
        Tendsto (fun t ↦ slidingVar K (ηHat t) (y t)) atTop (𝓝 0) ∧
        Tendsto η atTop (𝓝 0) ∧
        Tendsto y atTop (𝓝 0) ∧
        Tendsto ηHat atTop (𝓝 0) ∧
        Tendsto (fun t ↦ lumpedUncertainty k_p ΔA₁ ΔB₁ d (η t) (y t) t - d t) atTop (𝓝 0) := by
  have hk_pos : 0 < |k_p| := abs_pos.mpr hk_p
  let R : ℝ := max R₀ 0
  let L_b : ℝ := max L₀ 0
  have hR_nn : 0 ≤ R := le_max_right R₀ 0
  have hR₀_le : R₀ ≤ R := le_max_left R₀ 0
  have hLb_nn : 0 ≤ L_b := le_max_right L₀ 0
  have hL₀_le : L₀ ≤ L_b := le_max_left L₀ 0
  let M_d' : ℝ := L_d
  have hM_d' : 0 ≤ M_d' := hL_d
  obtain ⟨M_Δ, hM_Δ, hΩ_le⟩ := exists_uncertainty_bound_of_isCompact hA3
  obtain ⟨K_L, α_e, hKL, hαe, hunif_L⟩ := exists_uniform_exp_decay_observer hHL
  have hCLM_K : (matCLM (A₀ + B₀ * K)).IsHurwitzStable := by
    rw [matCLM_def]
    exact (Matrix.isHurwitzStable_toEuclideanCLM_iff (A₀ + B₀ * K)).mpr hHK
  obtain ⟨K_K, α_K, hKK, hαK, hdecay_K⟩ := hCLM_K.exists_exp_decay
  let K_e : ℝ := K_L * (2 * R)
  have hKe_nn : 0 ≤ K_e := by dsimp only [K_e]; positivity
  let Z₀_max : ℝ := |k_p| * M_d + 2 * M_Δ * R + L_b
  let C_init : ℝ := Z₀_max + 2 * ‖Abar₁‖ * K_e
  have hCinit_nn : 0 ≤ C_init := by dsimp only [C_init, Z₀_max]; positivity
  let Z_b : ℝ := C_init + |k_p| * c / 4 + 1
  have hZb_nn : 0 ≤ Z_b := by dsimp only [Z_b]; positivity
  let μ : ℝ := |k_p| * c / 4
  have hμ_pos : 0 < μ := by dsimp only [μ]; positivity
  let C_decay : ℝ := (‖Abar₁‖ + ‖K * L * Abar₁‖) * K_e + C_init + 1
  have hCdecay_pos : 0 < C_decay := by dsimp only [C_decay]; positivity
  let Δt₁ : ℝ := max 0 (Real.log (C_decay / μ) / α_e)
  have hΔt₁_nn : 0 ≤ Δt₁ := le_max_left 0 _
  let Kg : ℝ := ‖A₀‖ + ‖B₀‖ + 2 * ‖Abar₁‖ + 2 * |Bbar₁| + ‖K * A₀‖ + ‖K * B₀‖ + 4 * M_Δ + 1
  let Bg : ℝ := (‖Abar₁‖ + ‖K * A₀‖) * K_e + Z_b + 2 * |k_p| * M_d + |k_p| * c + 1
  let M₁ : ℝ :=
    max R (Real.sqrt 2 * Real.sqrt ((R ^ 2 + R ^ 2 + 1) * Real.exp ((4 * Kg + 2 * Bg) * Δt₁)))
  let S₁ : ℝ := M₁ + ‖K‖ * (M₁ + K_e)
  have hS₁_nn : 0 ≤ S₁ := by
    have : 0 ≤ M₁ := hR_nn.trans (le_max_left R _)
    dsimp only [S₁]; positivity
  let Δt₂ : ℝ := S₁ / μ
  have hΔt₂_nn : 0 ≤ Δt₂ := div_nonneg hS₁_nn hμ_pos.le
  let M₂ : ℝ := max R (Real.sqrt 2 *
    Real.sqrt ((R ^ 2 + R ^ 2 + 1) * Real.exp ((4 * Kg + 2 * Bg) * (Δt₁ + Δt₂))))
  let M_post_η : ℝ := K_K * M₂ + (K_K / α_K) * (‖B₀ * K‖ * K_e)
  let M_post_y : ℝ := ‖K‖ * (M_post_η + K_e)
  let M_xy : ℝ := max M₂ (max M_post_η M_post_y)
  have hR_le_Mxy : R ≤ M_xy := (le_max_left R _).trans (le_max_left M₂ _)
  have hMxy_nn : 0 ≤ M_xy := hR_nn.trans hR_le_Mxy
  have hMxy1_nn : 0 ≤ M_xy + 1 := by linarith
  let Bg_fixed : ℝ := (‖Abar₁‖ + ‖K * A₀‖) * K_e + 2 * |k_p| * M_d + |k_p| * c + 1
  let M_δd_boot : ℝ := M_d' + M_Δ * (Kg * (M_xy + 1) + Bg_fixed + Z_b) / |k_p|
  have hMδ_nn : 0 ≤ M_δd_boot := by dsimp only [M_δd_boot, Kg, Bg_fixed]; positivity
  let ε₀ : ℝ := min (1 / (2 * α_e)) (μ / (|k_p| * M_δd_boot + 1))
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (by positivity)
  refine ⟨ε₀, hε₀_pos, fun ε ⟨hε_pos, hε_lt⟩ ΔA₁ ΔB₁ hΩ_mem d t₀ hd_le hd_lip_le
    yHat y η Z ηHat hsol hη₀ hy₀ hηHat₀ hl₀ ↦ ?_⟩
  let t₁ : ℝ := t₀ + Δt₁
  have ht₀_le_t₁ : t₀ ≤ t₁ := by dsimp only [t₁]; linarith
  let T_reach : ℝ := t₁ + Δt₂
  have ht₁_le_Tr : t₁ ≤ T_reach := by dsimp only [T_reach]; linarith
  have ht₀_le_Tr : t₀ ≤ T_reach := ht₀_le_t₁.trans ht₁_le_Tr
  obtain ⟨hd_cont, hd_ac, hd_ae_deriv⟩ := ac_and_ae_deriv_of_lipschitzOn hM_d' hd_lip_le
  obtain ⟨hΔA, hΔB⟩ := hΩ_le ΔA₁ ΔB₁ hΩ_mem
  have hη₀_R : ‖η t₀‖ ≤ R := hη₀.trans hR₀_le
  have hy₀_R : |y t₀| ≤ R := hy₀.trans hR₀_le
  have hηHat₀_R : ‖ηHat t₀‖ ≤ R := hηHat₀.trans hR₀_le
  have hl₀_L : |auxFilterVar ε (yHat t₀) (y t₀)| ≤ L_b := hl₀.trans hL₀_le
  have hαε_le : α_e * ε ≤ 1 / 2 := by
    have hlt : ε < 1 / (2 * α_e) := hε_lt.trans_le (min_le_left _ _)
    have h2 : 0 < 2 * α_e := mul_pos two_pos hαe
    have hmul := (lt_div_iff₀ h2).mp hlt
    clear hsol; linarith
  have hαε_lt1 : α_e * ε < 1 := by clear hsol; linarith
  have hε_prod_le : ε * |k_p| * M_δd_boot ≤ μ := by
    have hle : ε ≤ μ / (|k_p| * M_δd_boot + 1) := hε_lt.le.trans (min_le_right _ _)
    have hden : 0 < |k_p| * M_δd_boot + 1 :=
      add_pos_of_nonneg_of_pos (mul_nonneg hk_pos.le hMδ_nn) one_pos
    have hmul := (le_div_iff₀ hden).mp hle
    have hle2 : ε * |k_p| * M_δd_boot ≤ ε * (|k_p| * M_δd_boot + 1) := by
      clear hsol; nlinarith [hε_pos.le]
    exact hle2.trans hmul
  obtain ⟨herr_raw, herr_zero⟩ := hunif_L hk_p hsol
  have herr_exp_t₀ : ‖η t₀ - ηHat t₀‖ ≤ 2 * R :=
    (norm_sub_le _ _).trans (by clear hsol; linarith)
  have he_exp : ∀ s ≥ t₀, ‖η s - ηHat s‖ ≤ K_e * Real.exp (-α_e * (s - t₀)) := fun s hs ↦
    (herr_raw s hs).trans ((mul_le_mul_of_nonneg_left herr_exp_t₀
      (mul_nonneg hKL.le (Real.exp_pos _).le)).trans_eq (by dsimp only [K_e]; ring))
  have he_le : ∀ s ≥ t₀, ‖η s - ηHat s‖ ≤ K_e := fun s hs ↦ by
    have hexp1 : Real.exp (-α_e * (s - t₀)) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hαe.le) (sub_nonneg.mpr hs))
    exact (he_exp s hs).trans ((mul_le_mul_of_nonneg_left hexp1 hKe_nn).trans_eq (mul_one K_e))
  let z_fn : ℝ → ℝ := fun s ↦
    k_p * lumpedUncertainty k_p ΔA₁ ΔB₁ d (η s) (y s) s + auxFilterVar ε (yHat s) (y s)
  have hz₀_le : |z_fn t₀| ≤ Z₀_max := by
    have hδ0 : k_p * lumpedUncertainty k_p ΔA₁ ΔB₁ d (η t₀) (y t₀) t₀ =
        k_p * d t₀ + ((matCLM ΔA₁ (η t₀)) 0 + ΔB₁ * y t₀) := by
      rw [lumpedUncertainty_apply, mul_add, mul_div_cancel₀ _ hk_p]
    have h1 : |k_p * d t₀| ≤ |k_p| * M_d := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hd_le t₀ le_rfl) hk_pos.le
    have h2 : |(matCLM ΔA₁ (η t₀)) 0| ≤ M_Δ * R :=
      (abs_rowMul_le ΔA₁ (η t₀)).trans (mul_le_mul hΔA hη₀_R (norm_nonneg _) hM_Δ)
    have h3 : |ΔB₁ * y t₀| ≤ M_Δ * R := by
      rw [abs_mul]; exact mul_le_mul hΔB hy₀_R (abs_nonneg _) hM_Δ
    have htri0 := abs_add_le (k_p * lumpedUncertainty k_p ΔA₁ ΔB₁ d (η t₀) (y t₀) t₀)
      (auxFilterVar ε (yHat t₀) (y t₀))
    have htri1 := abs_add_le (k_p * d t₀) ((matCLM ΔA₁ (η t₀)) 0 + ΔB₁ * y t₀)
    have htri2 := abs_add_le ((matCLM ΔA₁ (η t₀)) 0) (ΔB₁ * y t₀)
    dsimp only [z_fn, Z₀_max]
    rw [hδ0] at htri0 ⊢
    clear hsol; linarith [hl₀_L]
  let ψ : ℝ → ℝ := fun s ↦ max (‖(η s, y s)‖ - (M_xy + 1)) (|z_fn s| - Z_b)
  have hψ_cont : ContinuousOn ψ (Ici t₀) := by
    obtain ⟨_, hinc⟩ := isOutputFeedbackFilippovSol_iff.mp hsol
    have hη_c : ContinuousOn η (Ici t₀) := (projEta m).continuous.comp_continuousOn hinc.1
    have hy_c : ContinuousOn y (Ici t₀) := (projY m).continuous.comp_continuousOn hinc.1
    have hyHat_c : ContinuousOn yHat (Ici t₀) := (projYHat m).continuous.comp_continuousOn hinc.1
    have hxy_c : ContinuousOn (fun s ↦ ‖(η s, y s)‖ - (M_xy + 1)) (Ici t₀) :=
      (hη_c.prodMk hy_c).norm.sub continuousOn_const
    have hrow_c : ContinuousOn (fun s ↦ (matCLM ΔA₁ (η s)) 0) (Ici t₀) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp_continuousOn
        ((matCLM ΔA₁).continuous.comp_continuousOn hη_c)
    have hδ_c : ContinuousOn (fun s ↦ lumpedUncertainty k_p ΔA₁ ΔB₁ d (η s) (y s) s) (Ici t₀) :=
      (hd_cont.add
        ((hrow_c.add (continuousOn_const.mul hy_c)).div_const k_p)).congr fun s _ ↦
        lumpedUncertainty_apply k_p ΔA₁ ΔB₁ d (η s) (y s) s
    have hl_c : ContinuousOn (fun s ↦ auxFilterVar ε (yHat s) (y s)) (Ici t₀) :=
      ((hyHat_c.sub hy_c).div_const ε).congr fun s _ ↦ auxFilterVar_apply ε (yHat s) (y s)
    exact hxy_c.sup (((continuousOn_const.mul hδ_c).add hl_c).abs.sub continuousOn_const)
  have hψ₀ : ψ t₀ < 0 := by
    have hxy0 : ‖(η t₀, y t₀)‖ ≤ R := by
      rw [Prod.norm_def, Real.norm_eq_abs]; exact max_le hη₀_R hy₀_R
    have h1 : ‖(η t₀, y t₀)‖ - (M_xy + 1) < 0 := by clear hsol; linarith [hxy0, hR_le_Mxy]
    have h2 : |z_fn t₀| - Z_b < 0 := by
      have hZ0_le_C : Z₀_max ≤ C_init :=
        le_add_of_nonneg_right (mul_nonneg (mul_nonneg two_pos.le (norm_nonneg Abar₁)) hKe_nn)
      clear hsol; dsimp only [Z_b, μ] at hμ_pos ⊢; linarith [hz₀_le, hZ0_le_C, hμ_pos]
    exact max_lt h1 h2
  have hstep : ∀ T ≥ t₀, (∀ r ∈ Icc t₀ T, ψ r ≤ 0) →
      ‖(η T, y T)‖ ≤ M_xy ∧ |z_fn T| ≤ Z_b - 1 ∧
      (T_reach < T → ∀ s ∈ Icc T_reach T, slidingVar K (ηHat s) (y s) = 0) := by
    intro T hT hψ_le
    have hxy_r : ∀ r ∈ Icc t₀ T, ‖(η r, y r)‖ ≤ M_xy + 1 := fun r hr ↦
      sub_nonpos.mp ((le_max_left _ _).trans (hψ_le r hr))
    have hz_r : ∀ r ∈ Icc t₀ T, |z_fn r| ≤ Z_b := fun r hr ↦
      sub_nonpos.mp ((le_max_right _ _).trans (hψ_le r hr))
    have hz_exp : ∀ s ∈ Icc t₀ T, |z_fn s| ≤ C_init * Real.exp (-α_e * (s - t₀)) + μ := by
      intro s hs
      have hraw := z_bound_on_subinterval hk_p hc.le hε_pos hKe_nn hαe.le hαε_lt1 hs.1
        hM_d hd_le hM_d' hd_ac hd_ae_deriv hΔA hΔB hMxy1_nn hZb_nn he_exp
        (fun r hr ↦ hxy_r r ⟨hr.1, hr.2.trans hs.2⟩)
        (fun r hr ↦ hz_r r ⟨hr.1, hr.2.trans hs.2⟩) hsol
      have hdiv_le : ‖Abar₁‖ * K_e / (1 - α_e * ε) ≤ 2 * ‖Abar₁‖ * K_e := by
        have hhalf : (1 / 2 : ℝ) ≤ 1 - α_e * ε := by clear hsol; linarith
        calc ‖Abar₁‖ * K_e / (1 - α_e * ε)
            ≤ ‖Abar₁‖ * K_e / (1 / 2) :=
              div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg Abar₁) hKe_nn)
                (by norm_num) hhalf
          _ = 2 * ‖Abar₁‖ * K_e := by ring
      have hcoef : |z_fn t₀| + ‖Abar₁‖ * K_e / (1 - α_e * ε) ≤ C_init := by
        dsimp only [C_init]; exact add_le_add hz₀_le hdiv_le
      exact hraw.trans (add_le_add
        (mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le) hε_prod_le)
    have hz_T : |z_fn T| ≤ Z_b - 1 := by
      have hexp1 : Real.exp (-α_e * (T - t₀)) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hαe.le) (sub_nonneg.mpr hT))
      have h1 := hz_exp T ⟨hT, le_rfl⟩
      have h2 : C_init * Real.exp (-α_e * (T - t₀)) ≤ C_init :=
        (mul_le_mul_of_nonneg_left hexp1 hCinit_nn).trans_eq (mul_one C_init)
      dsimp only [Z_b, μ] at h1 ⊢
      clear hsol; linarith
    have hreach_imp : T_reach < T → ∀ s ∈ Icc T_reach T, slidingVar K (ηHat s) (y s) = 0 := by
      intro hTr_lt
      have ht₁_lt_T : t₁ < T := ht₁_le_Tr.trans_lt hTr_lt
      have hxy_t₁ : ‖(η t₁, y t₁)‖ ≤ M₁ :=
        gronwall_plant_bound_max hk_p hc.le hε_pos ht₀_le_t₁
          (by clear hsol; dsimp only [t₁]; linarith) hη₀_R hy₀_R hd_le hΔA hΔB
          (fun r hr ↦ hz_r r ⟨hr.1, hr.2.trans ht₁_lt_T.le⟩)
          (fun r hr ↦ he_le r hr.1) hsol t₁ ⟨ht₀_le_t₁, le_rfl⟩
      have hs_t₁ : |slidingVar K (ηHat t₁) (y t₁)| ≤ S₁ := by
        have hnorm_p : max ‖η t₁‖ |y t₁| = ‖(η t₁, y t₁)‖ := by
          simp [Prod.norm_def, Real.norm_eq_abs]
        have hη_t₁ : ‖η t₁‖ ≤ M₁ := (le_max_left _ _).trans (hnorm_p.trans_le hxy_t₁)
        have hy_t₁ : |y t₁| ≤ M₁ := (le_max_right _ _).trans (hnorm_p.trans_le hxy_t₁)
        have hηHat_t₁ : ‖ηHat t₁‖ ≤ M₁ + K_e := by
          have hsub : ‖ηHat t₁‖ = ‖η t₁ - (η t₁ - ηHat t₁)‖ :=
            congrArg norm (sub_sub_cancel _ _).symm
          rw [hsub]
          exact (norm_sub_le _ _).trans (add_le_add hη_t₁ (he_le t₁ ht₀_le_t₁))
        rw [slidingVar_apply]
        refine (abs_sub _ _).trans ?_
        have hK_le : |(matCLM K (ηHat t₁)) 0| ≤ ‖K‖ * (M₁ + K_e) :=
          (abs_rowMul_le K (ηHat t₁)).trans
            (mul_le_mul_of_nonneg_left hηHat_t₁ (norm_nonneg K))
        exact add_le_add hy_t₁ hK_le
      have hdom : ∀ s ∈ Icc t₁ T,
          (‖Abar₁‖ + ‖K * L * Abar₁‖) * ‖η s - ηHat s‖ + |z_fn s| ≤ |k_p| * c - μ := by
        intro s hs
        have hdec : C_decay * Real.exp (-α_e * (s - t₀)) ≤ μ :=
          exp_decay_le_of_ge_log hCdecay_pos hαe hμ_pos hs.1
        have he_s := mul_le_mul_of_nonneg_left (he_exp s (ht₀_le_t₁.trans hs.1))
          (add_nonneg (norm_nonneg Abar₁) (norm_nonneg (K * L * Abar₁)))
        have hz_s := hz_exp s ⟨ht₀_le_t₁.trans hs.1, hs.2⟩
        have hsum_le : ((‖Abar₁‖ + ‖K * L * Abar₁‖) * K_e + C_init) *
            Real.exp (-α_e * (s - t₀)) ≤ C_decay * Real.exp (-α_e * (s - t₀)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          dsimp only [C_decay]; clear hsol; linarith
        have hlin_sum : (‖Abar₁‖ + ‖K * L * Abar₁‖) * (K_e * Real.exp (-α_e * (s - t₀))) +
            C_init * Real.exp (-α_e * (s - t₀)) =
            ((‖Abar₁‖ + ‖K * L * Abar₁‖) * K_e + C_init) * Real.exp (-α_e * (s - t₀)) := by ring
        have hμ_eq : μ + μ ≤ |k_p| * c - μ := by
          clear hsol; dsimp only [μ] at hμ_pos ⊢; linarith [hμ_pos]
        clear hsol; linarith
      have hreach := outputFeedback_reaching_on_subinterval hk_pos le_rfl hε_pos hμ_pos ht₀_le_t₁
        ht₁_lt_T (isOutputFeedbackModulation_canonicalOutputFeedbackModulation
          A₀ B₀ Abar₁ Bbar₁ K k_p c hk_p) hsol hdom
      intro s hs
      refine hreach s ⟨ht₁_le_Tr.trans hs.1, hs.2⟩ ?_
      have hdiv : |slidingVar K (ηHat t₁) (y t₁)| / μ ≤ Δt₂ :=
        div_le_div_of_nonneg_right hs_t₁ hμ_pos.le
      exact (add_le_add_right hdiv t₁).trans hs.1
    refine ⟨?_, hz_T, hreach_imp⟩
    rcases le_or_gt T T_reach with hT_le | hTr_lt
    · have hM₂ : ‖(η T, y T)‖ ≤ M₂ :=
        gronwall_plant_bound_max hk_p hc.le hε_pos hT
          (by clear hsol; dsimp only [T_reach, t₁] at hT_le; linarith) hη₀_R hy₀_R
          hd_le hΔA hΔB hz_r (fun r hr ↦ he_le r hr.1) hsol T ⟨hT, le_rfl⟩
      exact hM₂.trans (le_max_left M₂ _)
    · have hxy_Tr : ‖(η T_reach, y T_reach)‖ ≤ M₂ :=
        gronwall_plant_bound_max hk_p hc.le hε_pos ht₀_le_Tr
          (by clear hsol; dsimp only [T_reach, t₁]; linarith) hη₀_R hy₀_R hd_le hΔA hΔB
          (fun r hr ↦ hz_r r ⟨hr.1, hr.2.trans hTr_lt.le⟩)
          (fun r hr ↦ he_le r hr.1) hsol T_reach ⟨ht₀_le_Tr, le_rfl⟩
      have hη_Tr : ‖η T_reach‖ ≤ M₂ := by
        have hnorm_p : max ‖η T_reach‖ |y T_reach| = ‖(η T_reach, y T_reach)‖ := by
          simp [Prod.norm_def, Real.norm_eq_abs]
        exact (le_max_left _ _).trans (hnorm_p.trans_le hxy_Tr)
      obtain ⟨hη_T, hy_T⟩ :=
        outputFeedback_post_reaching_bound_on_subinterval hKK hαK hdecay_K ht₀_le_Tr
          hKe_nn (fun s hs ↦ he_le s (ht₀_le_Tr.trans hs)) (hreach_imp hTr_lt) hsol
          T ⟨hTr_lt.le, le_rfl⟩
      have hη_post : ‖η T‖ ≤ M_post_η :=
        hη_T.trans (add_le_add_left (mul_le_mul_of_nonneg_left hη_Tr hKK.le) _)
      have hy_post : |y T| ≤ M_post_y :=
        hy_T.trans (mul_le_mul_of_nonneg_left
          (add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left hη_Tr hKK.le) _) _)
          (norm_nonneg K))
      rw [Prod.norm_def, Real.norm_eq_abs]
      exact max_le (hη_post.trans ((le_max_left _ _).trans (le_max_right M₂ _)))
        (hy_post.trans ((le_max_right _ _).trans (le_max_right M₂ _)))
  have hall : ∀ t ≥ t₀, ψ t ≤ 0 := forall_Ici_le_zero_of_bootstrap hψ_cont hψ₀ fun T hT hle ↦ by
    obtain ⟨h1, h2, _⟩ := hstep T hT hle
    exact max_lt (by clear hsol; linarith) (by clear hsol; linarith)
  have hxy_all : ∀ t ≥ t₀, ‖η t‖ ≤ M_xy ∧ |y t| ≤ M_xy := fun t ht ↦ by
    have hp := (hstep t ht fun r hr ↦ hall r hr.1).1
    rw [Prod.norm_def, Real.norm_eq_abs] at hp
    exact ⟨(le_max_left _ _).trans hp, (le_max_right _ _).trans hp⟩
  have hreach_all : ∀ t ≥ T_reach, slidingVar K (ηHat t) (y t) = 0 := fun t ht ↦
    (hstep (t + 1) (by clear hsol; linarith) fun r hr ↦ hall r hr.1).2.2
      (by clear hsol; linarith) t ⟨ht, by clear hsol; linarith⟩
  have hs_zero : Tendsto (fun t ↦ slidingVar K (ηHat t) (y t)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop T_reach] with t ht
      exact (hreach_all t ht).symm)
  have hlin_eta := hsol.isLinearCaratheodorySolFrom_eta (le_rfl : t₀ ≤ t₀)
  have hg_zero : Tendsto (fun r ↦ matCLM B₀ (scalarToEuclid (slidingVar K (ηHat r) (y r))) -
      matCLM (B₀ * K) (η r - ηHat r)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r ↦ matCLM B₀ (scalarToEuclid (slidingVar K (ηHat r) (y r))))
        atTop (𝓝 0) := by
      have hc1 := ((matCLM B₀).comp ofScToEuclid).continuous.tendsto 0
      rw [map_zero] at hc1
      exact hc1.comp hs_zero
    have h2 : Tendsto (fun r ↦ matCLM (B₀ * K) (η r - ηHat r)) atTop (𝓝 0) := by
      have hc2 := (matCLM (B₀ * K)).continuous.tendsto 0
      rw [map_zero] at hc2
      exact hc2.comp herr_zero
    simpa only [sub_self] using h1.sub h2
  have hη_zero : Tendsto η atTop (𝓝 0) :=
    ODE.tendsto_zero_of_isLinearCaratheodorySolFrom_of_tendsto_zero hCLM_K hlin_eta hg_zero
  have hηHat_zero : Tendsto ηHat atTop (𝓝 0) := by
    have hsub := hη_zero.sub herr_zero
    rw [sub_self] at hsub
    exact hsub.congr fun t ↦ sub_sub_cancel (η t) (ηHat t)
  have hy_zero : Tendsto y atTop (𝓝 0) := by
    have hK_zero : Tendsto (fun t ↦ (matCLM K (ηHat t)) 0) atTop (𝓝 0) := by
      have hcK := ((PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0).comp (matCLM K)).continuous.tendsto 0
      rw [map_zero] at hcK
      exact hcK.comp hηHat_zero
    have hsum := hs_zero.add hK_zero
    rw [add_zero] at hsum
    exact hsum.congr fun t ↦ by rw [slidingVar_apply]; ring
  have hδ_zero :
      Tendsto (fun t ↦ lumpedUncertainty k_p ΔA₁ ΔB₁ d (η t) (y t) t - d t) atTop (𝓝 0) := by
    have hΔA_zero : Tendsto (fun t ↦ (matCLM ΔA₁ (η t)) 0) atTop (𝓝 0) := by
      have hcA := ((PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0).comp (matCLM ΔA₁)).continuous.tendsto 0
      rw [map_zero] at hcA
      exact hcA.comp hη_zero
    have hΔB_zero : Tendsto (fun t ↦ ΔB₁ * y t) atTop (𝓝 0) := by
      simpa only [mul_zero] using hy_zero.const_mul ΔB₁
    have hdiv := (hΔA_zero.add hΔB_zero).div_const k_p
    rw [add_zero, zero_div] at hdiv
    exact hdiv.congr fun t ↦ by rw [lumpedUncertainty_apply]; ring
  exact ⟨⟨M_xy, hMxy_nn, hxy_all⟩, ⟨T_reach, ht₀_le_Tr, hreach_all⟩,
    hs_zero, hη_zero, hy_zero, hηHat_zero, hδ_zero⟩

/-- Semiglobal singular-perturbation stabilization from any bounded initial plant/observer ball
`‖η t₀‖, |y t₀|, ‖ηHat t₀‖ ≤ R₀` and bounded initial auxiliary filter state
`|auxFilterVar ε (yHat t₀) (y t₀)| ≤ L₀` when `d` is uniformly bounded and uniformly Lipschitz on
`[t₀, ∞)`. -/
theorem outputFeedback_stabilization_from_ball {m : ℕ}
    {A₀ : Matrix (Fin m) (Fin m) ℝ} {B₀ : Matrix (Fin m) (Fin 1) ℝ}
    {Abar₁ : Matrix (Fin 1) (Fin m) ℝ} {Bbar₁ k_p c t₀ R₀ L₀ : ℝ}
    {L : Matrix (Fin m) (Fin 1) ℝ} {K : Matrix (Fin 1) (Fin m) ℝ}
    {d : ℝ → ℝ} {Ω : Set (Matrix (Fin 1) (Fin m) ℝ × ℝ)}
    (hk_p : k_p ≠ 0) (hc : 0 < c)
    (hA2 : IsUniformlyBoundedFrom t₀ d)
    (hd_lip : ∃ L_d ≥ 0, ∀ s ≥ t₀, ∀ t ≥ t₀, |d s - d t| ≤ L_d * |s - t|)
    (hA3 : IsCompactUncertaintySet Ω)
    (hHK : Matrix.IsHurwitzStable (A₀ + B₀ * K))
    (hHL : Matrix.IsHurwitzStable (A₀ - L * Abar₁)) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ ΔA₁ ΔB₁, (ΔA₁, ΔB₁) ∈ Ω →
      ∀ (yHat y : ℝ → ℝ) (η Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)),
        IsOutputFeedbackFilippovSol A₀ B₀ Abar₁ Bbar₁ k_p L K ΔA₁ ΔB₁
          (canonicalOutputFeedbackModulation A₀ B₀ Abar₁ Bbar₁ K k_p c) d ε t₀
          yHat y η Z ηHat →
        ‖η t₀‖ ≤ R₀ → |y t₀| ≤ R₀ → ‖ηHat t₀‖ ≤ R₀ →
        |auxFilterVar ε (yHat t₀) (y t₀)| ≤ L₀ →
        (∃ M_xy ≥ 0, ∀ t ≥ t₀, ‖η t‖ ≤ M_xy ∧ |y t| ≤ M_xy) ∧
        (∃ T_r ≥ t₀, ∀ t ≥ T_r, slidingVar K (ηHat t) (y t) = 0) ∧
        Tendsto (fun t ↦ slidingVar K (ηHat t) (y t)) atTop (𝓝 0) ∧
        Tendsto η atTop (𝓝 0) ∧
        Tendsto y atTop (𝓝 0) ∧
        Tendsto ηHat atTop (𝓝 0) ∧
        Tendsto (fun t ↦ lumpedUncertainty k_p ΔA₁ ΔB₁ d (η t) (y t) t - d t) atTop (𝓝 0) := by
  obtain ⟨M_d, hM_d, hd_le⟩ := (isUniformlyBoundedFrom_iff t₀ d).mp hA2
  obtain ⟨L_d, hL_d, hd_lip_le⟩ := hd_lip
  obtain ⟨ε₀, hε₀, hball⟩ := outputFeedback_stabilization_from_ball_of_bounds
    (A₀ := A₀) (B₀ := B₀) (Abar₁ := Abar₁) (Bbar₁ := Bbar₁) (k_p := k_p) (c := c)
    (R₀ := R₀) (L₀ := L₀) (M_d := M_d) (L_d := L_d) (L := L) (K := K) (Ω := Ω)
    hk_p hc hM_d hL_d hA3 hHK hHL
  exact ⟨ε₀, hε₀, fun ε hε ΔA₁ ΔB₁ hΩ yHat y η Z ηHat hsol hη₀ hy₀ hηHat₀ hl₀ ↦
    hball ε hε ΔA₁ ΔB₁ hΩ d t₀ hd_le hd_lip_le yHat y η Z ηHat hsol hη₀ hy₀ hηHat₀ hl₀⟩

end ClosedLoopStability

end Papers.arxiv_2608_15468
