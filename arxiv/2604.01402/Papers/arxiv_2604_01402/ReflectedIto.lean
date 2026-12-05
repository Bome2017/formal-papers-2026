module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bowen Xie, Yijin Gao, "Joint Pricing and
   Innovation Control in Regulated Recycling-Rate Diffusion", arXiv:2604.01402,
   https://arxiv.org/abs/2604.01402. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01402.StieltjesRegulator
public import TauCeti.Probability.BrownianMotion.Filtered

import PaperLib.Probability.StochasticCalculus.ItoFormula.Brownian
import PaperLib.Probability.StochasticCalculus.ItoFormula.Pathwise
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.BrownianMotion.Integral.Elementary

/-!
# Local-Time Integrability and Reflected Space-Time Itô Formula

This module establishes `L¹` integrability of the two-sided reflection local times `L_T, U_T`
and their discounted Lebesgue–Stieltjes integrals, together with the reflected space-time Itô
expectation formula on `[0, 1]`, for Bowen Xie and Yijin Gao, *Joint Pricing and Innovation
Control in Regulated Recycling-Rate Diffusion* (`arXiv:2604.01402v1`), under standard Lean
axioms.

## Main declarations

* `integrable_localTimeL`, `integrable_localTimeU`, `integrable_stieltjesProcessIntegral_exp`.
* `ito_reflected_expectation`, `ito_reflected_expectation_of_contDiff`.

## Source correspondence

* `main.tex` (`arXiv:2604.01402v1`), Section 3.2 (`rm: L and U`)
  and Section 4 (Itô expectation steps in Lemma 1 (`veriflemma`) and Theorem 3
  (`An optimal control`)).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2604_01402

section ReflectedIto

private lemma ito_reflected_ae_limit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW_filt : IsFilteredPreBrownianReal ℱ W P) (hW : IsBrownianReal W P)
    {r L U b : ℝ≥0 → Ω → ℝ} (hr_sa : StronglyAdapted ℱ r) (hr_mem : ∀ t ω, r t ω ∈ Icc 0 1)
    (hcont : ∀ ω, Continuous (fun t ↦ r t ω) ∧ Continuous (fun t ↦ L t ω) ∧
      Continuous (fun t ↦ U t ω))
    (hL_mono : ∀ ω, Monotone (fun t ↦ L t ω)) (hU_mono : ∀ ω, Monotone (fun t ↦ U t ω))
    (hL0 : ∀ ω, L 0 ω = 0) (hU0 : ∀ ω, U 0 ω = 0) {σ : ℝ}
    (hsde : ∀ ω (t : ℝ≥0),
      IntervalIntegrable (fun s : ℝ ↦ b s.toNNReal ω) volume 0 (t : ℝ) ∧
      r t ω = r 0 ω + (∫ s in (0 : ℝ)..(t : ℝ), b s.toNNReal ω) +
        σ * (W t ω - W 0 ω) + L t ω - U t ω)
    (hcompl : ∀ ω (T : ℝ≥0),
      (pathStieltjes (fun t ↦ L t ω)).measure {s ∈ Ioc 0 (T : ℝ) | 0 < r s.toNNReal ω} = 0 ∧
      (pathStieltjes (fun t ↦ U t ω)).measure {s ∈ Ioc 0 (T : ℝ) | r s.toNNReal ω < 1} = 0)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (α : ℝ) (T : ℝ≥0) :
    let D : Ω → ℝ := fun ω ↦
      Real.exp (-α * (T : ℝ)) * f (r T ω) - f (r 0 ω) -
        (∫ s in (0 : ℝ)..(T : ℝ), Real.exp (-α * s) *
          ((1 / 2) * σ ^ 2 * deriv (deriv f) (r s.toNNReal ω) +
            deriv f (r s.toNNReal ω) * b s.toNNReal ω - α * f (r s.toNNReal ω))) -
        deriv f 0 * stieltjesProcessIntegral (fun s _ ↦ Real.exp (-α * (s : ℝ))) L T ω +
        deriv f 1 * stieltjesProcessIntegral (fun s _ ↦ Real.exp (-α * (s : ℝ))) U T ω
    Integrable D P ∧ ∫ ω, D ω ∂P = 0 := by
  intro D
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨φ, hφ, hW_qv⟩ := hW.exists_strictMono_ae_hasPathwiseQuadVarAlong
    (dyadicGrid_mono T) (dyadicGrid_zero T) (dyadicGrid_last T) (dyadicGrid_mesh T)
    (dyadicGrid_tendsto T)
  have hf'_cont : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hf''_cont : Continuous (deriv (deriv f)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2.continuous_deriv (by decide)
  obtain ⟨M₀, hM₀⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hf'_cont.continuousOn (s := Icc (0 : ℝ) 1))
  let M : ℝ := |σ| * max 1 (Real.exp (-α * (T : ℝ))) * max M₀ 0
  have hM_nn : 0 ≤ M := by positivity
  let S (m : ℕ) (ω : Ω) : ℝ := ∑ i : Fin (2 ^ (φ m)),
    (σ * Real.exp (-α * (dyadicGrid T (φ m) i.castSucc : ℝ)) *
      deriv f (r (dyadicGrid T (φ m) i.castSucc) ω)) *
      (W (dyadicGrid T (φ m) i.succ) ω - W (dyadicGrid T (φ m) i.castSucc) ω)
  have hS_prop (m : ℕ) : MemLp (S m) 2 P ∧ ∫ ω, S m ω ∂P = 0 ∧
      ∫ ω, (S m ω) ^ 2 ∂P ≤ M ^ 2 * (T : ℝ) := by
    let τ (j : ℕ) : ℝ≥0 :=
      dyadicGrid T (φ m) ⟨min j (2 ^ (φ m)), Nat.lt_succ_of_le (min_le_right _ _)⟩
    let a (i : ℕ) (ω : Ω) : ℝ := σ * Real.exp (-α * (τ i : ℝ)) * deriv f (r (τ i) ω)
    have hτ_mono : MonotoneOn τ (Iic (2 ^ (φ m))) := fun i _ j _ hij ↦
      dyadicGrid_mono T (φ m) (Fin.mk_le_mk.mpr (min_le_min_right _ hij))
    have ha_sm (i : ℕ) (_ : i < 2 ^ (φ m)) : StronglyMeasurable[ℱ (τ i)] (a i) :=
      (hf'_cont.comp_stronglyMeasurable (hr_sa (τ i))).const_mul _
    have hτ_le (i : ℕ) : (τ i : ℝ) ≤ (T : ℝ) := dyadicGrid_le T (φ m) _
    have ha_bd (i : ℕ) (ω : Ω) : |a i ω| ≤ M := by
      have hexp : Real.exp (-α * (τ i : ℝ)) ≤ max 1 (Real.exp (-α * (T : ℝ))) := by
        rcases le_total α 0 with hα | hα
        · exact (Real.exp_le_exp.mpr (by nlinarith [hτ_le i])).trans (le_max_right _ _)
        · exact (Real.exp_le_one_iff.mpr (by nlinarith [(τ i).coe_nonneg])).trans
            (le_max_left _ _)
      have hdf : |deriv f (r (τ i) ω)| ≤ max M₀ 0 := by
        have h := hM₀ (r (τ i) ω) (hr_mem (τ i) ω)
        rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
      dsimp only [a, M]; rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hexp (abs_nonneg _)) hdf (abs_nonneg _)
        (by positivity)
    have ha_lp (i : ℕ) (hi : i < 2 ^ (φ m)) : MemLp (a i) 2 P :=
      MemLp.of_bound ((ha_sm i hi).mono (ℱ.le _)).aestronglyMeasurable M
        (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using ha_bd i ω)
    have hsum_eq : S m = fun ω ↦ ∑ i ∈ Finset.range (2 ^ (φ m)),
        a i ω * (W (τ (i + 1)) ω - W (τ i) ω) := by
      ext ω; dsimp only [S]; rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi0 : dyadicGrid T (φ m) i.castSucc = τ i := by
        dsimp only [τ]; congr 1; ext; simp only [Fin.val_castSucc, min_eq_left i.isLt.le]
      have hi1 : dyadicGrid T (φ m) i.succ = τ (i + 1) := by
        dsimp only [τ]; congr 1; ext
        simp only [Fin.val_succ, min_eq_left (Nat.succ_le_of_lt i.isLt)]
      dsimp only [a]; rw [← hi0, ← hi1]
    refine ⟨hsum_eq ▸ hW_filt.memLp_sum_mul_sub hτ_mono ha_sm ha_lp, ?_, ?_⟩
    · rw [hsum_eq, integral_finsetSum _ fun i hi ↦
        (hW_filt.memLp_mul_sub (hτ_mono (mem_Iic.mpr (Finset.mem_range.mp hi).le)
          (mem_Iic.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hi))) (Nat.le_succ i))
          (ha_sm i (Finset.mem_range.mp hi))
          (ha_lp i (Finset.mem_range.mp hi))).integrable one_le_two]
      exact Finset.sum_eq_zero fun i hi ↦ hW_filt.integral_mul_sub_eq_zero
        (hτ_mono (mem_Iic.mpr (Finset.mem_range.mp hi).le)
          (mem_Iic.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hi))) (Nat.le_succ i))
        (ha_sm i (Finset.mem_range.mp hi))
    · rw [hsum_eq, hW_filt.integral_sq_sum_mul_sub hτ_mono ha_sm ha_lp]
      calc
        ∑ i ∈ Finset.range (2 ^ (φ m)), (∫ ω, a i ω ^ 2 ∂P) * ((τ (i + 1) : ℝ) - τ i)
            ≤ ∑ i ∈ Finset.range (2 ^ (φ m)), M ^ 2 * ((τ (i + 1) : ℝ) - τ i) :=
              Finset.sum_le_sum fun i hi ↦ by
                have hstep : 0 ≤ (τ (i + 1) : ℝ) - τ i := sub_nonneg.mpr (NNReal.coe_le_coe.mpr
                  (hτ_mono (mem_Iic.mpr (Finset.mem_range.mp hi).le)
                    (mem_Iic.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hi))) (Nat.le_succ i)))
                refine mul_le_mul_of_nonneg_right ?_ hstep
                have hi_sq := integral_mono (ha_lp i (Finset.mem_range.mp hi)).integrable_sq
                  (integrable_const (M ^ 2)) fun ω ↦ by
                    rw [← sq_abs (a i ω)]; exact pow_le_pow_left₀ (abs_nonneg _) (ha_bd i ω) 2
                rwa [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one,
                  one_mul] at hi_sq
        _ = M ^ 2 * (T : ℝ) := by
              rw [← Finset.mul_sum, Finset.sum_range_sub (fun i ↦ (τ i : ℝ))]
              have hτ0 : τ 0 = 0 := by
                rw [show τ 0 = dyadicGrid T (φ m) 0 from
                  congrArg (dyadicGrid T (φ m)) (Fin.ext (Nat.zero_min _)), dyadicGrid_zero]
              have hτN : τ (2 ^ (φ m)) = T := by
                rw [show τ (2 ^ (φ m)) = dyadicGrid T (φ m) (Fin.last _) from
                  congrArg (dyadicGrid T (φ m)) (Fin.ext (min_self _)), dyadicGrid_last]
              rw [hτN, hτ0, NNReal.coe_zero, sub_zero]
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun m ↦ S m ω) atTop (𝓝 (D ω)) := by
    filter_upwards [hW_qv] with ω hω_qv
    let X (t : ℝ) := r t.toNNReal ω; let W_r (t : ℝ) := W t.toNNReal ω
    let L_r (t : ℝ) := L t.toNNReal ω; let U_r (t : ℝ) := U t.toNNReal ω
    let B_r (t : ℝ) := ∫ s in (0 : ℝ)..t, b s.toNNReal ω
    let A (t : ℝ) := (r 0 ω - σ * W 0 ω) + B_r t + L_r t - U_r t
    have hX_cont : Continuous X := (hcont ω).1.comp continuous_real_toNNReal
    have hL_cont : Continuous L_r := (hcont ω).2.1.comp continuous_real_toNNReal
    have hU_cont : Continuous U_r := (hcont ω).2.2.comp continuous_real_toNNReal
    have hB_cont : ContinuousOn B_r (Icc 0 (T : ℝ)) := by
      have hc := intervalIntegral.continuousOn_primitive_interval' (hsde ω T).1 left_mem_uIcc
      rwa [uIcc_of_le T.coe_nonneg] at hc
    have hA_cont : ContinuousOn A (Icc 0 (T : ℝ)) :=
      (((continuousOn_const.add hB_cont).add hL_cont.continuousOn).sub hU_cont.continuousOn)
    have hA_bv : BoundedVariationOn A (Icc 0 (T : ℝ)) :=
      boundedVariationOn_sde_drift T.coe_nonneg (hsde ω T).1
        (fun x _ y _ hxy ↦ hL_mono ω (Real.toNNReal_le_toNNReal hxy))
        (by simp [L_r, hL0 ω])
        (fun x _ y _ hxy ↦ hU_mono ω (Real.toNNReal_le_toNNReal hxy))
        (by simp [U_r, hU0 ω])
    have hsde_r (t : ℝ) (ht : 0 ≤ t) : X t = σ * W_r t + A t := by
      have h := (hsde ω t.toNNReal).2
      simp only [X, W_r, Real.coe_toNNReal t ht] at h ⊢
      dsimp only [A]; linarith
    let cσ : ℝ≥0 := Real.toNNReal (σ ^ 2)
    have hcσ : (cσ : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ)
    let Vσ : StieltjesFunction ℝ := cσ • StieltjesFunction.id
    have hσW_qv : HasPathwiseQuadVarAlong (fun t ↦ σ * W_r t) Vσ 0 (T : ℝ) atTop
        (fun m i ↦ (dyadicGrid T (φ m) i : ℝ)) := by
      rw [hasPathwiseQuadVarAlong_iff] at hω_qv ⊢
      obtain ⟨hW_cont, hId_cont, hgrid, hmesh', hqv⟩ := hω_qv
      have hVσ_cont : ContinuousOn Vσ (Icc 0 (T : ℝ)) := by
        change ContinuousOn (fun t ↦ (cσ : ℝ) * StieltjesFunction.id t) (Icc 0 (T : ℝ))
        exact continuousOn_const.mul hId_cont
      refine ⟨continuousOn_const.mul hW_cont, hVσ_cont, hgrid, hmesh', fun h hh ↦ ?_⟩
      have hlim_σ := hqv (fun s ↦ σ ^ 2 * h s) (continuousOn_const.mul hh)
      have hsum_eq (m : ℕ) : (∑ i : Fin (2 ^ (φ m)), h (dyadicGrid T (φ m) i.castSucc : ℝ) *
            ((σ * W_r (dyadicGrid T (φ m) i.succ : ℝ)) -
              (σ * W_r (dyadicGrid T (φ m) i.castSucc : ℝ))) ^ 2) =
          ∑ i : Fin (2 ^ (φ m)), (σ ^ 2 * h (dyadicGrid T (φ m) i.castSucc : ℝ)) *
            (W_r (dyadicGrid T (φ m) i.succ : ℝ) -
              W_r (dyadicGrid T (φ m) i.castSucc : ℝ)) ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      have hint_eq : ∫ s in Ioc 0 (T : ℝ), (σ ^ 2 * h s) ∂StieltjesFunction.id.measure =
          ∫ s in Ioc 0 (T : ℝ), h s ∂Vσ.measure := by
        dsimp only [Vσ]
        rw [StieltjesFunction.measure_smul, Measure.restrict_smul, integral_smul_nnreal_measure,
          NNReal.smul_def, smul_eq_mul, hcσ, integral_const_mul]
      simpa only [hsum_eq, hint_eq] using hlim_σ
    have hX_qv : HasPathwiseQuadVarAlong X Vσ 0 (T : ℝ) atTop
        (fun m i ↦ (dyadicGrid T (φ m) i : ℝ)) := by
      have hadd_qv := hσW_qv.add_of_boundedVariationOn T.coe_nonneg hA_cont hA_bv
      rw [hasPathwiseQuadVarAlong_iff] at hadd_qv ⊢
      obtain ⟨h1, h2, hgrid, hmesh', hqv⟩ := hadd_qv
      have heq_on : EqOn X ((fun t ↦ σ * W_r t) + A) (Icc 0 (T : ℝ)) :=
        fun t ht ↦ hsde_r t ht.1
      refine ⟨h1.congr heq_on, h2, hgrid, hmesh', fun h hh ↦ (hqv h hh).congr fun m ↦
        Finset.sum_congr rfl fun i _ ↦ ?_⟩
      rw [← heq_on ⟨(dyadicGrid T (φ m) i.succ).coe_nonneg, dyadicGrid_le T (φ m) i.succ⟩,
        ← heq_on ⟨(dyadicGrid T (φ m) i.castSucc).coe_nonneg, dyadicGrid_le T (φ m) i.castSucc⟩]
    let F (t x : ℝ) : ℝ := Real.exp (-α * t) * f x
    have hF_c2 : ContDiff ℝ 2 (Function.uncurry F) :=
      ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).mul (hf.comp contDiff_snd))
    have hito := hX_qv.tendsto_spacetime_ito T.coe_nonneg hF_c2
    have hF_dx (t x : ℝ) : deriv (F t) x = Real.exp (-α * t) * deriv f x :=
      deriv_const_mul _ (hf.differentiable (by norm_num) x)
    have hF_dt (t x : ℝ) : deriv (fun u ↦ F u x) t = -α * Real.exp (-α * t) * f x :=
      (((Real.hasDerivAt_exp _ |>.comp t ((hasDerivAt_id t).const_mul (-α))).mul_const
        (f x)).congr_deriv (by simp only [id_eq]; ring)).deriv
    have hF_dxx (t x : ℝ) : deriv (deriv (F t)) x = Real.exp (-α * t) * deriv (deriv f) x := by
      rw [show deriv (F t) = fun y ↦ Real.exp (-α * t) * deriv f y from funext (hF_dx t),
        deriv_const_mul _ (((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2.differentiable
          (by decide) x)]
    have hito_eq : F (T : ℝ) (X (T : ℝ)) - F 0 (X 0) -
          (∫ s in (0 : ℝ)..(T : ℝ), deriv (fun t ↦ F t (X s)) s) -
          (1 / 2) * ∫ s in Ioc 0 (T : ℝ), deriv (deriv (F s)) (X s) ∂Vσ.measure =
        Real.exp (-α * (T : ℝ)) * f (r T ω) - f (r 0 ω) -
          ∫ s in (0 : ℝ)..(T : ℝ), Real.exp (-α * s) *
            ((1 / 2) * σ ^ 2 * deriv (deriv f) (r s.toNNReal ω) - α * f (r s.toNNReal ω)) := by
      simp only [F, X, mul_zero, Real.exp_zero, one_mul, Real.toNNReal_coe, Real.toNNReal_zero,
        hF_dt, hF_dxx]
      dsimp only [Vσ]
      rw [StieltjesFunction.measure_smul, Measure.restrict_smul, integral_smul_nnreal_measure,
        NNReal.smul_def, smul_eq_mul, hcσ, ← Real.volume_eq_stieltjes_id,
        ← intervalIntegral.integral_of_le T.coe_nonneg]
      have h1_int : IntervalIntegrable (fun s : ℝ ↦ -α * Real.exp (-α * s) * f (r s.toNNReal ω))
          volume 0 (T : ℝ) :=
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
          (hf.continuous.comp hX_cont)).continuousOn.intervalIntegrable_of_Icc T.coe_nonneg
      have h2_int : IntervalIntegrable (fun s : ℝ ↦
          Real.exp (-α * s) * deriv (deriv f) (r s.toNNReal ω)) volume 0 (T : ℝ) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (hf''_cont.comp hX_cont)).continuousOn.intervalIntegrable_of_Icc T.coe_nonneg
      have hsub_eq : (∫ s in (0 : ℝ)..(T : ℝ), -α * Real.exp (-α * s) * f (r s.toNNReal ω)) +
            (1 / 2 : ℝ) * (σ ^ 2 * ∫ s in (0 : ℝ)..(T : ℝ),
              Real.exp (-α * s) * deriv (deriv f) (r s.toNNReal ω)) =
          ∫ s in (0 : ℝ)..(T : ℝ), Real.exp (-α * s) *
            ((1 / 2) * σ ^ 2 * deriv (deriv f) (r s.toNNReal ω) - α * f (r s.toNNReal ω)) := by
        rw [show (1 / 2 : ℝ) * (σ ^ 2 * ∫ s in (0 : ℝ)..(T : ℝ),
              Real.exp (-α * s) * deriv (deriv f) (r s.toNNReal ω)) =
            ∫ s in (0 : ℝ)..(T : ℝ), (1 / 2) * σ ^ 2 *
              (Real.exp (-α * s) * deriv (deriv f) (r s.toNNReal ω)) by
            rw [intervalIntegral.integral_const_mul]; ring,
          ← intervalIntegral.integral_add h1_int (h2_int.const_mul _)]
        exact intervalIntegral.integral_congr fun s _ ↦ by ring
      linarith [hsub_eq]
    have hL_compl : (pathStieltjes (fun t ↦ L t ω)).measure
        {s ∈ Ioc 0 (T : ℝ) | r s.toNNReal ω ≠ 0} = 0 := by
      refine measure_mono_null (fun s hs ↦ ?_) (hcompl ω T).1
      exact ⟨hs.1, lt_of_le_of_ne (hr_mem s.toNNReal ω).1 hs.2.symm⟩
    have hU_compl : (pathStieltjes (fun t ↦ U t ω)).measure
        {s ∈ Ioc 0 (T : ℝ) | r s.toNNReal ω ≠ 1} = 0 := by
      refine measure_mono_null (fun s hs ↦ ?_) (hcompl ω T).2
      exact ⟨hs.1, lt_of_le_of_ne (hr_mem s.toNNReal ω).2 hs.2⟩
    have hL_sum := tendsto_stieltjes_boundary hφ hf'_cont (hcont ω).1 (hL_mono ω)
      (hcont ω).2.1 (hL0 ω) hL_compl (α := α)
    have hU_sum := tendsto_stieltjes_boundary hφ hf'_cont (hcont ω).1 (hU_mono ω)
      (hcont ω).2.2 (hU0 ω) hU_compl (α := α)
    have hB_sum : Tendsto (fun m ↦ ∑ i : Fin (2 ^ (φ m)),
        (Real.exp (-α * (dyadicGrid T (φ m) i.castSucc : ℝ)) *
          deriv f (r (dyadicGrid T (φ m) i.castSucc) ω)) *
          (B_r (dyadicGrid T (φ m) i.succ : ℝ) - B_r (dyadicGrid T (φ m) i.castSucc : ℝ))) atTop
        (𝓝 (∫ s in (0 : ℝ)..(T : ℝ), Real.exp (-α * s) * deriv f (r s.toNNReal ω) *
          b s.toNNReal ω)) := by
      let g (s : ℝ) : ℝ := Real.exp (-α * s) * deriv f (r s.toNNReal ω)
      have hg_cont : Continuous g :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (hf'_cont.comp hX_cont)
      rw [Metric.tendsto_nhds]; intro ε hε
      let Babs : ℝ := ∫ s in (0 : ℝ)..(T : ℝ), |b s.toNNReal ω|
      have hBabs_nn : 0 ≤ Babs :=
        intervalIntegral.integral_nonneg T.coe_nonneg fun _ _ ↦ abs_nonneg _
      obtain ⟨η, hη, hosc⟩ := Metric.uniformContinuousOn_iff_le.mp
        (isCompact_Icc.uniformContinuousOn_of_continuous
          (hg_cont.continuousOn (s := Icc 0 (T : ℝ))))
        (ε / (2 * (Babs + 1))) (div_pos hε (by positivity))
      filter_upwards [((dyadicGrid_tendsto T).comp hφ.tendsto_atTop).eventually (Iio_mem_nhds hη)]
        with m hm
      have hsub_int (i : Fin (2 ^ (φ m))) : IntervalIntegrable (fun s : ℝ ↦ b s.toNNReal ω)
          volume (dyadicGrid T (φ m) i.castSucc : ℝ) (dyadicGrid T (φ m) i.succ : ℝ) :=
        (hsde ω T).1.mono_set (uIcc_subset_Icc
          (Set.mem_uIcc.mpr (Or.inl ⟨(dyadicGrid T (φ m) i.castSucc).coe_nonneg,
            dyadicGrid_le T (φ m) i.castSucc⟩))
          (Set.mem_uIcc.mpr (Or.inl ⟨(dyadicGrid T (φ m) i.succ).coe_nonneg,
            dyadicGrid_le T (φ m) i.succ⟩)))
      have hB_i (i : Fin (2 ^ (φ m))) :
          B_r (dyadicGrid T (φ m) i.succ : ℝ) - B_r (dyadicGrid T (φ m) i.castSucc : ℝ) =
            ∫ s in (dyadicGrid T (φ m) i.castSucc : ℝ)..(dyadicGrid T (φ m) i.succ : ℝ),
              b s.toNNReal ω :=
        intervalIntegral.integral_interval_sub_left
          ((hsde ω T).1.mono_set (uIcc_subset_Icc (Set.mem_uIcc.mpr (Or.inl ⟨le_rfl, T.coe_nonneg⟩))
            (Set.mem_uIcc.mpr (Or.inl ⟨(dyadicGrid T (φ m) i.succ).coe_nonneg,
              dyadicGrid_le T (φ m) i.succ⟩))))
          ((hsde ω T).1.mono_set (uIcc_subset_Icc (Set.mem_uIcc.mpr (Or.inl ⟨le_rfl, T.coe_nonneg⟩))
            (Set.mem_uIcc.mpr (Or.inl ⟨(dyadicGrid T (φ m) i.castSucc).coe_nonneg,
              dyadicGrid_le T (φ m) i.castSucc⟩))))
      have hgb_int (i : Fin (2 ^ (φ m))) : IntervalIntegrable (fun s : ℝ ↦ g s * b s.toNNReal ω)
          volume (dyadicGrid T (φ m) i.castSucc : ℝ) (dyadicGrid T (φ m) i.succ : ℝ) :=
        (hsub_int i).continuousOn_mul hg_cont.continuousOn
      have hsum_gb := sum_intervalIntegral_dyadicGrid
        ((hsde ω T).1.continuousOn_mul hg_cont.continuousOn) (φ m)
      have hsum_abs_b := sum_intervalIntegral_dyadicGrid (hsde ω T).1.abs (φ m)
      rw [Real.dist_eq, ← hsum_gb]
      have hdiff_eq : (∑ i : Fin (2 ^ (φ m)),
            g (dyadicGrid T (φ m) i.castSucc : ℝ) *
              (B_r (dyadicGrid T (φ m) i.succ : ℝ) -
                B_r (dyadicGrid T (φ m) i.castSucc : ℝ))) -
          (∑ i : Fin (2 ^ (φ m)), ∫ s in (dyadicGrid T (φ m) i.castSucc : ℝ)..
            (dyadicGrid T (φ m) i.succ : ℝ), g s * b s.toNNReal ω) =
          ∑ i : Fin (2 ^ (φ m)), ∫ s in (dyadicGrid T (φ m) i.castSucc : ℝ)..
            (dyadicGrid T (φ m) i.succ : ℝ),
              (g (dyadicGrid T (φ m) i.castSucc : ℝ) - g s) * b s.toNNReal ω := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hB_i i, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub ((hsub_int i).const_mul _) (hgb_int i)]
        congr 1; ext s; ring
      have hrew : (∑ i : Fin (2 ^ (φ m)),
            Real.exp (-α * (dyadicGrid T (φ m) i.castSucc : ℝ)) *
              deriv f (r (dyadicGrid T (φ m) i.castSucc) ω) *
              (B_r (dyadicGrid T (φ m) i.succ : ℝ) -
                B_r (dyadicGrid T (φ m) i.castSucc : ℝ))) =
          ∑ i : Fin (2 ^ (φ m)),
            g (dyadicGrid T (φ m) i.castSucc : ℝ) *
              (B_r (dyadicGrid T (φ m) i.succ : ℝ) -
                B_r (dyadicGrid T (φ m) i.castSucc : ℝ)) := by simp [g, Real.toNNReal_coe]
      rw [hrew, hdiff_eq]
      calc
        |∑ i : Fin (2 ^ (φ m)), ∫ s in (dyadicGrid T (φ m) i.castSucc : ℝ)..
            (dyadicGrid T (φ m) i.succ : ℝ),
              (g (dyadicGrid T (φ m) i.castSucc : ℝ) - g s) * b s.toNNReal ω|
          ≤ ∑ i : Fin (2 ^ (φ m)), |∫ s in (dyadicGrid T (φ m) i.castSucc : ℝ)..
              (dyadicGrid T (φ m) i.succ : ℝ),
                (g (dyadicGrid T (φ m) i.castSucc : ℝ) - g s) * b s.toNNReal ω| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin (2 ^ (φ m)), ∫ s in (dyadicGrid T (φ m) i.castSucc : ℝ)..
              (dyadicGrid T (φ m) i.succ : ℝ), (ε / (2 * (Babs + 1))) * |b s.toNNReal ω| := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hle_i :
                (dyadicGrid T (φ m) i.castSucc : ℝ) ≤ (dyadicGrid T (φ m) i.succ : ℝ) :=
              NNReal.coe_le_coe.mpr (dyadicGrid_mono T (φ m) (Fin.castSucc_le_succ i))
            have hnorm : |∫ s in (dyadicGrid T (φ m) i.castSucc : ℝ)..
                  (dyadicGrid T (φ m) i.succ : ℝ),
                  (g (dyadicGrid T (φ m) i.castSucc : ℝ) - g s) * b s.toNNReal ω| ≤
                ∫ s in (dyadicGrid T (φ m) i.castSucc : ℝ)..
                  (dyadicGrid T (φ m) i.succ : ℝ),
                  |(g (dyadicGrid T (φ m) i.castSucc : ℝ) - g s) * b s.toNNReal ω| := by
              simpa only [Real.norm_eq_abs] using
                intervalIntegral.norm_integral_le_integral_norm (μ := volume) hle_i
                  (f := fun s ↦ (g (dyadicGrid T (φ m) i.castSucc : ℝ) - g s) * b s.toNNReal ω)
            have hint_lhs : IntervalIntegrable (fun s : ℝ ↦
                |(g (dyadicGrid T (φ m) i.castSucc : ℝ) - g s) * b s.toNNReal ω|) volume
                (dyadicGrid T (φ m) i.castSucc : ℝ) (dyadicGrid T (φ m) i.succ : ℝ) :=
              ((hsub_int i).continuousOn_mul (continuousOn_const.sub hg_cont.continuousOn)).abs
            have hmono := intervalIntegral.integral_mono_on hle_i hint_lhs
              ((hsub_int i).abs.const_mul (ε / (2 * (Babs + 1)))) fun s hs ↦ by
                rw [abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                have hdist : dist (dyadicGrid T (φ m) i.castSucc : ℝ) s ≤ η := by
                  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.1)]
                  exact (sub_le_sub_right hs.2 _).trans ((dyadicGrid_mesh T (φ m) i).trans hm.le)
                simpa [Real.dist_eq] using hosc _
                  ⟨(dyadicGrid T (φ m) i.castSucc).coe_nonneg, dyadicGrid_le T (φ m) i.castSucc⟩
                  _ ⟨(dyadicGrid T (φ m) i.castSucc).coe_nonneg.trans hs.1,
                    hs.2.trans (dyadicGrid_le T (φ m) i.succ)⟩ hdist
            exact hnorm.trans hmono
        _ = (ε / (2 * (Babs + 1))) * Babs := by
            simp_rw [intervalIntegral.integral_const_mul, ← Finset.mul_sum, hsum_abs_b]; rfl
        _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    have hS_split (m : ℕ) : S m ω =
        (∑ i : Fin (2 ^ (φ m)),
          deriv (F (dyadicGrid T (φ m) i.castSucc : ℝ))
            (X (dyadicGrid T (φ m) i.castSucc : ℝ)) *
            (X (dyadicGrid T (φ m) i.succ : ℝ) - X (dyadicGrid T (φ m) i.castSucc : ℝ))) -
        (∑ i : Fin (2 ^ (φ m)),
          (Real.exp (-α * (dyadicGrid T (φ m) i.castSucc : ℝ)) *
            deriv f (r (dyadicGrid T (φ m) i.castSucc) ω)) *
            (B_r (dyadicGrid T (φ m) i.succ : ℝ) - B_r (dyadicGrid T (φ m) i.castSucc : ℝ))) -
        (∑ i : Fin (2 ^ (φ m)),
          (Real.exp (-α * (dyadicGrid T (φ m) i.castSucc : ℝ)) *
            deriv f (r (dyadicGrid T (φ m) i.castSucc) ω)) *
            (L (dyadicGrid T (φ m) i.succ) ω - L (dyadicGrid T (φ m) i.castSucc) ω)) +
        (∑ i : Fin (2 ^ (φ m)),
          (Real.exp (-α * (dyadicGrid T (φ m) i.castSucc : ℝ)) *
            deriv f (r (dyadicGrid T (φ m) i.castSucc) ω)) *
            (U (dyadicGrid T (φ m) i.succ) ω - U (dyadicGrid T (φ m) i.castSucc) ω)) := by
      dsimp only [S]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 := hsde_r (dyadicGrid T (φ m) i.succ : ℝ) (dyadicGrid T (φ m) i.succ).coe_nonneg
      have h0 := hsde_r (dyadicGrid T (φ m) i.castSucc : ℝ)
        (dyadicGrid T (φ m) i.castSucc).coe_nonneg
      have hdF : deriv (F (dyadicGrid T (φ m) i.castSucc : ℝ))
          (X (dyadicGrid T (φ m) i.castSucc : ℝ)) =
          Real.exp (-α * (dyadicGrid T (φ m) i.castSucc : ℝ)) *
            deriv f (r (dyadicGrid T (φ m) i.castSucc) ω) := by
        rw [hF_dx]; simp [X, Real.toNNReal_coe]
      rw [hdF, h1, h0]; simp only [W_r, L_r, U_r, Real.toNNReal_coe, A]; ring
    have hD_eq : D ω =
        (F (T : ℝ) (X (T : ℝ)) - F 0 (X 0) -
          (∫ s in (0 : ℝ)..(T : ℝ), deriv (fun t ↦ F t (X s)) s) -
          (1 / 2) * ∫ s in Ioc 0 (T : ℝ), deriv (deriv (F s)) (X s) ∂Vσ.measure) -
        (∫ s in (0 : ℝ)..(T : ℝ), Real.exp (-α * s) * deriv f (r s.toNNReal ω) * b s.toNNReal ω) -
        (deriv f 0 * stieltjesProcessIntegral (fun s _ ↦ Real.exp (-α * (s : ℝ))) L T ω) +
        (deriv f 1 * stieltjesProcessIntegral (fun s _ ↦ Real.exp (-α * (s : ℝ))) U T ω) := by
      rw [hito_eq]; dsimp only [D]
      have h1 : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-α * s) *
          ((1 / 2) * σ ^ 2 * deriv (deriv f) (r s.toNNReal ω) - α * f (r s.toNNReal ω)))
          volume 0 (T : ℝ) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (((hf''_cont.comp hX_cont).const_mul _).sub
            ((hf.continuous.comp hX_cont).const_mul _))).continuousOn.intervalIntegrable_of_Icc
          T.coe_nonneg
      have h2 : IntervalIntegrable (fun s : ℝ ↦
          Real.exp (-α * s) * deriv f (r s.toNNReal ω) * b s.toNNReal ω) volume 0 (T : ℝ) :=
        (hsde ω T).1.continuousOn_mul
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            (hf'_cont.comp hX_cont)).continuousOn
      have h_int_eq : ∫ s in (0 : ℝ)..(T : ℝ), Real.exp (-α * s) *
            ((1 / 2) * σ ^ 2 * deriv (deriv f) (r s.toNNReal ω) +
              deriv f (r s.toNNReal ω) * b s.toNNReal ω - α * f (r s.toNNReal ω)) =
          (∫ s in (0 : ℝ)..(T : ℝ), Real.exp (-α * s) *
            ((1 / 2) * σ ^ 2 * deriv (deriv f) (r s.toNNReal ω) - α * f (r s.toNNReal ω))) +
          ∫ s in (0 : ℝ)..(T : ℝ),
            Real.exp (-α * s) * deriv f (r s.toNNReal ω) * b s.toNNReal ω := by
        rw [← intervalIntegral.integral_add h1 h2]; congr 1; ext s; ring
      rw [h_int_eq]; ring
    rw [hD_eq]
    exact (((hito.sub hB_sum).sub hL_sum).add hU_sum).congr fun m ↦ (hS_split m).symm
  have hS_lp : ∀ m, MemLp (S m) 2 P := fun m ↦ (hS_prop m).1
  have hD_meas : AEStronglyMeasurable D P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun m ↦ (hS_lp m).aestronglyMeasurable) hlim
  obtain ⟨_, hD_int, hD_lim⟩ := ae_tendsto_L2_bdd_integral_eq (by positivity) hS_lp
    (fun m ↦ (hS_prop m).2.2) hD_meas hlim
  exact ⟨hD_int, tendsto_nhds_unique (hD_lim.congr fun m ↦ (hS_prop m).2.1) tendsto_const_nhds⟩

/-- Integrability of the lower reflection local time `L T` under an `L¹` drift bound. -/
theorem integrable_localTimeL {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW_filt : IsFilteredPreBrownianReal ℱ W P) (hW : IsBrownianReal W P)
    {r L U b : ℝ≥0 → Ω → ℝ} (hr_sa : StronglyAdapted ℱ r) (hL_sa : StronglyAdapted ℱ L)
    (hr_mem : ∀ t ω, r t ω ∈ Icc 0 1)
    (hcont : ∀ ω, Continuous (fun t ↦ r t ω) ∧ Continuous (fun t ↦ L t ω) ∧
      Continuous (fun t ↦ U t ω))
    (hL_mono : ∀ ω, Monotone (fun t ↦ L t ω)) (hU_mono : ∀ ω, Monotone (fun t ↦ U t ω))
    (hL0 : ∀ ω, L 0 ω = 0) (hU0 : ∀ ω, U 0 ω = 0) {σ : ℝ}
    (hsde : ∀ ω (t : ℝ≥0),
      IntervalIntegrable (fun s : ℝ ↦ b s.toNNReal ω) volume 0 (t : ℝ) ∧
      r t ω = r 0 ω + (∫ s in (0 : ℝ)..(t : ℝ), b s.toNNReal ω) +
        σ * (W t ω - W 0 ω) + L t ω - U t ω)
    (hcompl : ∀ ω (T : ℝ≥0),
      (pathStieltjes (fun t ↦ L t ω)).measure {s ∈ Ioc 0 (T : ℝ) | 0 < r s.toNNReal ω} = 0 ∧
      (pathStieltjes (fun t ↦ U t ω)).measure {s ∈ Ioc 0 (T : ℝ) | r s.toNNReal ω < 1} = 0)
    (T : ℝ≥0) {H₀ : Ω → ℝ} (hH_int : Integrable H₀ P)
    (hH_bd : ∀ᵐ ω ∂P, ∫ s in (0 : ℝ)..(T : ℝ), |b s.toNNReal ω| ≤ H₀ ω) :
    Integrable (fun ω ↦ L T ω) P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let f (x : ℝ) : ℝ := (1 / 2) * (1 - x) ^ 2
  have hf : ContDiff ℝ 2 f := contDiff_const.mul ((contDiff_const.sub contDiff_id).pow 2)
  have hf' (x : ℝ) : deriv f x = -(1 - x) := by
    have hs : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
    exact ((((hasDerivAt_pow 2 (1 - x)).comp x hs).const_mul (1 / 2)).congr_deriv (by ring)).deriv
  have hf'' (x : ℝ) : deriv (deriv f) x = 1 := by
    rw [show deriv f = fun y ↦ -(1 - y) from funext hf']
    exact ((hasDerivAt_id x).const_sub 1).neg.deriv.trans (by simp)
  have hres := ito_reflected_ae_limit hW_filt hW hr_sa hr_mem hcont hL_mono hU_mono hL0 hU0
    hsde hcompl hf 0 T
  dsimp only at hres
  have hL_stieltjes (ω : Ω) :
      stieltjesProcessIntegral (fun s _ ↦ Real.exp (-0 * (s : ℝ))) L T ω = L T ω := by
    have hL_nn : 0 ≤ L T ω := by rw [← hL0 ω]; exact hL_mono ω (bot_le : (0 : ℝ≥0) ≤ T)
    rw [stieltjesProcessIntegral_eq_setIntegral_pathStieltjes
      (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).continuousOn
      (hL0 ω) (hL_mono ω) (hcont ω).2.1]
    simp [Measure.real, pathStieltjes_measure_Ioc_zero (hL0 ω) (hL_mono ω) (hcont ω).2.1,
      ENNReal.toReal_ofReal hL_nn]
  have hres_eq : (fun ω ↦
      Real.exp (-0 * (T : ℝ)) * f (r T ω) - f (r 0 ω) -
        (∫ s in (0 : ℝ)..(T : ℝ), Real.exp (-0 * s) *
          ((1 / 2) * σ ^ 2 * deriv (deriv f) (r s.toNNReal ω) +
            deriv f (r s.toNNReal ω) * b s.toNNReal ω - 0 * f (r s.toNNReal ω))) -
        deriv f 0 * stieltjesProcessIntegral (fun s _ ↦ Real.exp (-0 * (s : ℝ))) L T ω +
        deriv f 1 * stieltjesProcessIntegral (fun s _ ↦ Real.exp (-0 * (s : ℝ))) U T ω) =
      fun ω ↦ L T ω + (f (r T ω) - f (r 0 ω) -
        ∫ s in (0 : ℝ)..(T : ℝ), ((1 / 2) * σ ^ 2 - (1 - r s.toNNReal ω) * b s.toNNReal ω)) := by
    ext ω; rw [hL_stieltjes ω, hf' 0, hf' 1]
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, sub_zero]
    rw [show ∫ s in (0 : ℝ)..(T : ℝ), ((1 / 2) * σ ^ 2 * deriv (deriv f) (r s.toNNReal ω) +
          deriv f (r s.toNNReal ω) * b s.toNNReal ω) =
        ∫ s in (0 : ℝ)..(T : ℝ), ((1 / 2) * σ ^ 2 - (1 - r s.toNNReal ω) * b s.toNNReal ω) by
      congr 1; ext s; rw [hf'' (r s.toNNReal ω), hf' (r s.toNNReal ω)]; ring]
    ring
  rw [hres_eq] at hres
  let D₀ (ω : Ω) : ℝ := L T ω + (f (r T ω) - f (r 0 ω) -
    ∫ s in (0 : ℝ)..(T : ℝ), ((1 / 2) * σ ^ 2 - (1 - r s.toNNReal ω) * b s.toNNReal ω))
  let Bnd (ω : Ω) : ℝ := |D₀ ω| + 1 + (1 / 2) * σ ^ 2 * (T : ℝ) + H₀ ω
  have hBnd_int : Integrable Bnd P :=
    ((hres.1.abs.add (integrable_const 1)).add (integrable_const _)).add hH_int
  refine hBnd_int.mono' ((hL_sa T).mono (ℱ.le T)).aestronglyMeasurable ?_
  filter_upwards [hH_bd] with ω hω
  have hL_nn : 0 ≤ L T ω := by rw [← hL0 ω]; exact hL_mono ω (bot_le : (0 : ℝ≥0) ≤ T)
  have hf_bd (t : ℝ≥0) : f (r t ω) ∈ Icc (0 : ℝ) (1 / 2) := by
    have h1 := hr_mem t ω; dsimp only [f]; exact ⟨by positivity, by nlinarith [h1.1, h1.2]⟩
  have hf_diff : |f (r T ω) - f (r 0 ω)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(hf_bd T).1, (hf_bd 0).2], by linarith [(hf_bd T).2, (hf_bd 0).1]⟩
  have hint_bd : |∫ s in (0 : ℝ)..(T : ℝ),
        ((1 / 2) * σ ^ 2 - (1 - r s.toNNReal ω) * b s.toNNReal ω)| ≤
      (1 / 2) * σ ^ 2 * (T : ℝ) + H₀ ω := by
    have h2 : IntervalIntegrable (fun s : ℝ ↦ (1 - r s.toNNReal ω) * b s.toNNReal ω)
        volume 0 (T : ℝ) :=
      (hsde ω T).1.continuousOn_mul (continuous_const.sub
        ((hcont ω).1.comp continuous_real_toNNReal)).continuousOn
    rw [intervalIntegral.integral_sub intervalIntegrable_const h2,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) T.coe_nonneg
      (f := fun s ↦ (1 - r s.toNNReal ω) * b s.toNNReal ω)
    rw [Real.norm_eq_abs] at hnorm
    have hmono := intervalIntegral.integral_mono_on T.coe_nonneg h2.norm (hsde ω T).1.abs
      fun s _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have h1r : |1 - r s.toNNReal ω| ≤ 1 :=
          abs_le.mpr ⟨by linarith [(hr_mem s.toNNReal ω).2], by linarith [(hr_mem s.toNNReal ω).1]⟩
        simpa using mul_le_mul_of_nonneg_right h1r (abs_nonneg (b s.toNNReal ω))
    have habs_c : |(T : ℝ) * ((1 / 2) * σ ^ 2)| = (1 / 2) * σ ^ 2 * (T : ℝ) := by
      rw [abs_of_nonneg (by positivity)]; ring
    exact (abs_sub _ _).trans (by linarith [habs_c, hnorm, hmono, hω])
  rw [Real.norm_eq_abs, abs_of_nonneg hL_nn]
  have hD_eq : L T ω = D₀ ω - (f (r T ω) - f (r 0 ω)) +
      ∫ s in (0 : ℝ)..(T : ℝ), ((1 / 2) * σ ^ 2 - (1 - r s.toNNReal ω) * b s.toNNReal ω) := by
    dsimp only [D₀]; ring
  rw [hD_eq]; dsimp only [Bnd]
  linarith [le_abs_self (D₀ ω), abs_le.mp hf_diff, abs_le.mp hint_bd]

/-- Integrability of the upper reflection local time `U T` under an `L¹` drift bound. -/
theorem integrable_localTimeU {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW_filt : IsFilteredPreBrownianReal ℱ W P) (hW : IsBrownianReal W P)
    {r L U b : ℝ≥0 → Ω → ℝ}
    (hr_sa : StronglyAdapted ℱ r) (hL_sa : StronglyAdapted ℱ L) (hU_sa : StronglyAdapted ℱ U)
    (hr_mem : ∀ t ω, r t ω ∈ Icc 0 1)
    (hcont : ∀ ω, Continuous (fun t ↦ r t ω) ∧ Continuous (fun t ↦ L t ω) ∧
      Continuous (fun t ↦ U t ω))
    (hL_mono : ∀ ω, Monotone (fun t ↦ L t ω)) (hU_mono : ∀ ω, Monotone (fun t ↦ U t ω))
    (hL0 : ∀ ω, L 0 ω = 0) (hU0 : ∀ ω, U 0 ω = 0) {σ : ℝ}
    (hsde : ∀ ω (t : ℝ≥0),
      IntervalIntegrable (fun s : ℝ ↦ b s.toNNReal ω) volume 0 (t : ℝ) ∧
      r t ω = r 0 ω + (∫ s in (0 : ℝ)..(t : ℝ), b s.toNNReal ω) +
        σ * (W t ω - W 0 ω) + L t ω - U t ω)
    (hcompl : ∀ ω (T : ℝ≥0),
      (pathStieltjes (fun t ↦ L t ω)).measure {s ∈ Ioc 0 (T : ℝ) | 0 < r s.toNNReal ω} = 0 ∧
      (pathStieltjes (fun t ↦ U t ω)).measure {s ∈ Ioc 0 (T : ℝ) | r s.toNNReal ω < 1} = 0)
    (T : ℝ≥0) {H₀ : Ω → ℝ} (hH_int : Integrable H₀ P)
    (hH_bd : ∀ᵐ ω ∂P, ∫ s in (0 : ℝ)..(T : ℝ), |b s.toNNReal ω| ≤ H₀ ω) :
    Integrable (fun ω ↦ U T ω) P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hL_int := integrable_localTimeL hW_filt hW hr_sa hL_sa hr_mem hcont hL_mono hU_mono
    hL0 hU0 hsde hcompl T hH_int hH_bd
  have hW_int : Integrable (fun ω ↦ |σ| * |W T ω - W 0 ω|) P :=
    ((hW_filt.hasLaw_sub_of_le (bot_le : (0 : ℝ≥0) ≤ T)).memLp
      (memLp_id_gaussianReal 2)).integrable one_le_two |>.norm.const_mul |σ|
  refine (((integrable_const (1 : ℝ)).add hH_int).add hW_int |>.add hL_int).mono'
    ((hU_sa T).mono (ℱ.le T)).aestronglyMeasurable ?_
  filter_upwards [hH_bd] with ω hω
  have hU_nn : 0 ≤ U T ω := by rw [← hU0 ω]; exact hU_mono ω (bot_le : (0 : ℝ≥0) ≤ T)
  have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) T.coe_nonneg
    (f := fun s ↦ b s.toNNReal ω)
  simp_rw [Real.norm_eq_abs] at hnorm
  have hσ_bd : σ * (W T ω - W 0 ω) ≤ |σ| * |W T ω - W 0 ω| := by
    rw [← abs_mul]; exact le_abs_self _
  have hr_diff : r 0 ω - r T ω ≤ 1 := by linarith [(hr_mem 0 ω).2, (hr_mem T ω).1]
  rw [Real.norm_eq_abs, abs_of_nonneg hU_nn]
  dsimp only [Pi.add_apply]
  linarith [(hsde ω T).2, le_abs_self (∫ s in (0 : ℝ)..(T : ℝ), b s.toNNReal ω),
    hnorm, hω, hσ_bd, hr_diff]

/-- Integrability of discounted Lebesgue–Stieltjes integrals `∫_{(0, T]} e^{-α s} dA_s` for
strongly adapted continuous monotone paths `A` with `A 0 = 0` and `Integrable (A T) P`. -/
theorem integrable_stieltjesProcessIntegral_exp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {A : ℝ≥0 → Ω → ℝ}
    (hA_sa : StronglyAdapted ℱ A) (hA_mono : ∀ ω, Monotone (fun t ↦ A t ω))
    (hA_cont : ∀ ω, Continuous (fun t ↦ A t ω)) (hA0 : ∀ ω, A 0 ω = 0)
    (T : ℝ≥0) (hA_int : Integrable (fun ω ↦ A T ω) P) (α : ℝ) :
    Integrable (fun ω ↦ stieltjesProcessIntegral (fun s _ ↦ Real.exp (-α * (s : ℝ))) A T ω) P := by
  let S (m : ℕ) (ω : Ω) : ℝ := ∑ i : Fin (2 ^ m),
    Real.exp (-α * (dyadicGrid T m i.castSucc : ℝ)) *
      (A (dyadicGrid T m i.succ) ω - A (dyadicGrid T m i.castSucc) ω)
  have hS_sm (m : ℕ) : StronglyMeasurable (S m) := by
    have hsum : S m = ∑ i : Fin (2 ^ m), fun ω ↦
        Real.exp (-α * (dyadicGrid T m i.castSucc : ℝ)) *
          (A (dyadicGrid T m i.succ) ω - A (dyadicGrid T m i.castSucc) ω) := by ext ω; simp [S]
    rw [hsum]
    exact Finset.stronglyMeasurable_sum _ fun (i : Fin (2 ^ m)) _ ↦
      (((hA_sa (dyadicGrid T m i.succ)).mono (ℱ.le _)).sub
        ((hA_sa (dyadicGrid T m i.castSucc)).mono (ℱ.le _))).const_mul _
  have hS_lim (ω : Ω) : Tendsto (fun m ↦ S m ω) atTop
      (𝓝 (stieltjesProcessIntegral (fun s _ ↦ Real.exp (-α * (s : ℝ))) A T ω)) := by
    have hA_bv : BoundedVariationOn (fun t ↦ A t ω) (Icc 0 T) :=
      ((hA_mono ω).monotoneOn _).boundedVariationOn (C := max |A 0 ω| |A T ω|) fun s hs ↦
        abs_le.mpr ⟨(neg_abs_le (A 0 ω)).trans (le_trans (by simp [hA0 ω]) (hA_mono ω hs.1))
          |>.trans' (by linarith [le_max_left |A 0 ω| |A T ω|]),
          (hA_mono ω hs.2).trans ((le_abs_self _).trans (le_max_right _ _))⟩
    exact (tendsto_leftItoSum_stieltjesProcessIntegral
      (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).continuousOn
      (hA_cont ω).continuousOn hA_bv (dyadicGrid_mono T) (dyadicGrid_zero T)
      (dyadicGrid_last T) (dyadicGrid_mesh T) (dyadicGrid_tendsto T)).congr fun m ↦ by
      simp only [leftItoSum_def, S]
  have hmeas : StronglyMeasurable
      (fun ω ↦ stieltjesProcessIntegral (fun s _ ↦ Real.exp (-α * (s : ℝ))) A T ω) :=
    stronglyMeasurable_of_tendsto atTop hS_sm (tendsto_pi_nhds.mpr hS_lim)
  let C : ℝ := max 1 (Real.exp (-α * (T : ℝ)))
  refine (hA_int.const_mul C).mono' hmeas.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  have hbd (m : ℕ) : |S m ω| ≤ C * A T ω := by
    have hsum_nn : 0 ≤ S m ω := Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.exp_pos _).le
      (sub_nonneg.mpr (hA_mono ω (dyadicGrid_mono T m (Fin.castSucc_le_succ i))))
    rw [abs_of_nonneg hsum_nn]
    calc
      S m ω ≤ ∑ i : Fin (2 ^ m), C *
          (A (dyadicGrid T m i.succ) ω - A (dyadicGrid T m i.castSucc) ω) := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_
            (sub_nonneg.mpr (hA_mono ω (dyadicGrid_mono T m (Fin.castSucc_le_succ i))))
          rcases le_total α 0 with hα | hα
          · exact (Real.exp_le_exp.mpr (by nlinarith [dyadicGrid_le T m i.castSucc])).trans
              (le_max_right _ _)
          · exact (Real.exp_le_one_iff.mpr
              (by nlinarith [(dyadicGrid T m i.castSucc).coe_nonneg])).trans (le_max_left _ _)
      _ = C * A T ω := by
          let g (j : ℕ) : ℝ :=
            if hj : j ≤ 2 ^ m then A (dyadicGrid T m ⟨j, Nat.lt_succ_of_le hj⟩) ω else 0
          have hsum_rng : ∑ i : Fin (2 ^ m),
                (A (dyadicGrid T m i.succ) ω - A (dyadicGrid T m i.castSucc) ω) =
              ∑ i ∈ Finset.range (2 ^ m), (g (i + 1) - g i) := by
            rw [← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp only [g]
            rw [dite_eq_left (Nat.succ_le_of_lt i.isLt), dite_eq_left i.isLt.le]; rfl
          rw [← Finset.mul_sum, hsum_rng, Finset.sum_range_sub g (2 ^ m)]
          have hg_last : g (2 ^ m) = A T ω := by
            dsimp only [g]; rw [dite_eq_left le_rfl]; exact congrArg (A · ω) (dyadicGrid_last T m)
          have hg_zero : g 0 = 0 := by
            dsimp only [g]; rw [dite_eq_left (Nat.zero_le _)]
            exact (congrArg (A · ω) (dyadicGrid_zero T m)).trans (hA0 ω)
          rw [hg_last, hg_zero, sub_zero]
  rw [Real.norm_eq_abs]; exact le_of_tendsto (hS_lim ω).abs (.of_forall hbd)

private lemma ito_reflected_expectation_aux {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW_filt : IsFilteredPreBrownianReal ℱ W P) (hW : IsBrownianReal W P)
    {r L U b : ℝ≥0 → Ω → ℝ}
    (hr_sa : StronglyAdapted ℱ r) (hL_sa : StronglyAdapted ℱ L) (hU_sa : StronglyAdapted ℱ U)
    (hr_mem : ∀ t ω, r t ω ∈ Icc 0 1)
    (hcont : ∀ ω, Continuous (fun t ↦ r t ω) ∧ Continuous (fun t ↦ L t ω) ∧
      Continuous (fun t ↦ U t ω))
    (hL_mono : ∀ ω, Monotone (fun t ↦ L t ω)) (hU_mono : ∀ ω, Monotone (fun t ↦ U t ω))
    (hL0 : ∀ ω, L 0 ω = 0) (hU0 : ∀ ω, U 0 ω = 0) {σ : ℝ}
    (hsde : ∀ ω (t : ℝ≥0),
      IntervalIntegrable (fun s : ℝ ↦ b s.toNNReal ω) volume 0 (t : ℝ) ∧
      r t ω = r 0 ω + (∫ s in (0 : ℝ)..(t : ℝ), b s.toNNReal ω) +
        σ * (W t ω - W 0 ω) + L t ω - U t ω)
    (hcompl : ∀ ω (T : ℝ≥0),
      (pathStieltjes (fun t ↦ L t ω)).measure {s ∈ Ioc 0 (T : ℝ) | 0 < r s.toNNReal ω} = 0 ∧
      (pathStieltjes (fun t ↦ U t ω)).measure {s ∈ Ioc 0 (T : ℝ) | r s.toNNReal ω < 1} = 0)
    (T : ℝ≥0) {H₀ : Ω → ℝ} (hH_int : Integrable H₀ P)
    (hH_bd : ∀ᵐ ω ∂P, ∫ s in (0 : ℝ)..(T : ℝ), |b s.toNNReal ω| ≤ H₀ ω)
    {Q : ℝ → ℝ} (hQ : ContDiffOn ℝ 2 Q (Icc 0 1)) (α : ℝ) :
    Integrable (fun ω ↦ (∫ s in (0 : ℝ)..(T : ℝ), Real.exp (-α * s) *
      ((1 / 2) * σ ^ 2 * derivWithin (derivWithin Q (Icc 0 1)) (Icc 0 1) (r s.toNNReal ω) +
        derivWithin Q (Icc 0 1) (r s.toNNReal ω) * b s.toNNReal ω -
        α * Q (r s.toNNReal ω)))) P ∧
    (∫ ω, Real.exp (-α * (T : ℝ)) * Q (r T ω) ∂P - ∫ ω, Q (r 0 ω) ∂P =
      (∫ ω, (∫ s in (0 : ℝ)..(T : ℝ), Real.exp (-α * s) *
        ((1 / 2) * σ ^ 2 * derivWithin (derivWithin Q (Icc 0 1)) (Icc 0 1) (r s.toNNReal ω) +
          derivWithin Q (Icc 0 1) (r s.toNNReal ω) * b s.toNNReal ω -
          α * Q (r s.toNNReal ω))) ∂P) +
      derivWithin Q (Icc 0 1) 0 *
        ∫ ω, stieltjesProcessIntegral (fun s _ ↦ Real.exp (-α * (s : ℝ))) L T ω ∂P -
      derivWithin Q (Icc 0 1) 1 *
        ∫ ω, stieltjesProcessIntegral (fun s _ ↦ Real.exp (-α * (s : ℝ))) U T ω ∂P) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨Qext, hQext, hQext_eq⟩ := exists_contDiff_two_extension_Icc hQ
  have hres := ito_reflected_ae_limit hW_filt hW hr_sa hr_mem hcont hL_mono hU_mono hL0 hU0
    hsde hcompl hQext α T
  dsimp only at hres
  have hL_int := integrable_localTimeL hW_filt hW hr_sa hL_sa hr_mem hcont hL_mono hU_mono
    hL0 hU0 hsde hcompl T hH_int hH_bd
  have hU_int := integrable_localTimeU hW_filt hW hr_sa hL_sa hU_sa hr_mem hcont hL_mono hU_mono
    hL0 hU0 hsde hcompl T hH_int hH_bd
  have hIL_int :=
    integrable_stieltjesProcessIntegral_exp hL_sa hL_mono (fun ω ↦ (hcont ω).2.1) hL0 T hL_int α
  have hIU_int :=
    integrable_stieltjesProcessIntegral_exp hU_sa hU_mono (fun ω ↦ (hcont ω).2.2) hU0 T hU_int α
  obtain ⟨M₀, hM₀⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hQext.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  have hT_base : Integrable (fun ω ↦ Qext (r T ω)) P := (integrable_const M₀).mono'
    ((hQext.continuous.comp_stronglyMeasurable (hr_sa T)).mono (ℱ.le T)).aestronglyMeasurable
    (.of_forall fun ω ↦ hM₀ _ (hr_mem T ω))
  have hT_int : Integrable (fun ω ↦ Real.exp (-α * (T : ℝ)) * Qext (r T ω)) P :=
    hT_base.const_mul _
  have h0_int : Integrable (fun ω ↦ Qext (r 0 ω)) P := (integrable_const M₀).mono'
    ((hQext.continuous.comp_stronglyMeasurable (hr_sa 0)).mono (ℱ.le 0)).aestronglyMeasurable
    (.of_forall fun ω ↦ hM₀ _ (hr_mem 0 ω))
  let E1 (ω : Ω) : ℝ := Real.exp (-α * (T : ℝ)) * Qext (r T ω)
  let E2 (ω : Ω) : ℝ := Qext (r 0 ω)
  let E3 (ω : Ω) : ℝ := ∫ s in (0 : ℝ)..(T : ℝ), Real.exp (-α * s) *
    ((1 / 2) * σ ^ 2 * deriv (deriv Qext) (r s.toNNReal ω) +
      deriv Qext (r s.toNNReal ω) * b s.toNNReal ω - α * Qext (r s.toNNReal ω))
  let E4 (ω : Ω) : ℝ :=
    deriv Qext 0 * stieltjesProcessIntegral (fun s _ ↦ Real.exp (-α * (s : ℝ))) L T ω
  let E5 (ω : Ω) : ℝ :=
    deriv Qext 1 * stieltjesProcessIntegral (fun s _ ↦ Real.exp (-α * (s : ℝ))) U T ω
  have hE1_int : Integrable E1 P := hT_int
  have hE2_int : Integrable E2 P := h0_int
  have hE4_int : Integrable E4 P := hIL_int.const_mul _
  have hE5_int : Integrable E5 P := hIU_int.const_mul _
  have hE3_int : Integrable E3 P := by
    rw [show E3 = fun ω ↦ E1 ω - E2 ω - E4 ω + E5 ω - (E1 ω - E2 ω - E3 ω - E4 ω + E5 ω) by
      ext ω; ring]
    exact (((hE1_int.sub hE2_int).sub hE4_int).add hE5_int).sub hres.1
  have h12 : Integrable (fun ω ↦ E1 ω - E2 ω) P := hE1_int.sub hE2_int
  have h123 : Integrable (fun ω ↦ E1 ω - E2 ω - E3 ω) P := h12.sub hE3_int
  have h1234 : Integrable (fun ω ↦ E1 ω - E2 ω - E3 ω - E4 ω) P := h123.sub hE4_int
  have hsum_int : ∫ ω, (E1 ω - E2 ω - E3 ω - E4 ω + E5 ω) ∂P =
      (∫ ω, E1 ω ∂P) - (∫ ω, E2 ω ∂P) - (∫ ω, E3 ω ∂P) -
        (∫ ω, E4 ω ∂P) + (∫ ω, E5 ω ∂P) := by
    rw [integral_add h1234 hE5_int, integral_sub h123 hE4_int,
      integral_sub h12 hE3_int, integral_sub hE1_int hE2_int]
  have hres2 : (∫ ω, E1 ω ∂P) - (∫ ω, E2 ω ∂P) = (∫ ω, E3 ω ∂P) + (∫ ω, E4 ω ∂P) -
      (∫ ω, E5 ω ∂P) := by linarith [hres.2, hsum_int]
  have h1_eq : (∫ ω, E1 ω ∂P) = ∫ ω, Real.exp (-α * (T : ℝ)) * Q (r T ω) ∂P :=
    integral_congr_ae (.of_forall fun ω ↦ by simp only [E1, (hQext_eq _ (hr_mem T ω)).1])
  have h2_eq : (∫ ω, E2 ω ∂P) = ∫ ω, Q (r 0 ω) ∂P :=
    integral_congr_ae (.of_forall fun ω ↦ (hQext_eq _ (hr_mem 0 ω)).1)
  have h3_pt : ∀ ω, E3 ω = ∫ s in (0 : ℝ)..(T : ℝ), Real.exp (-α * s) *
      ((1 / 2) * σ ^ 2 * derivWithin (derivWithin Q (Icc 0 1)) (Icc 0 1) (r s.toNNReal ω) +
        derivWithin Q (Icc 0 1) (r s.toNNReal ω) * b s.toNNReal ω -
        α * Q (r s.toNNReal ω)) := fun ω ↦ intervalIntegral.integral_congr fun s _ ↦ by
    obtain ⟨h0, h1, h2⟩ := hQext_eq (r s.toNNReal ω) (hr_mem s.toNNReal ω)
    simp only [h0, h1, h2]
  have h3_int : Integrable (fun ω ↦ ∫ s in (0 : ℝ)..(T : ℝ), Real.exp (-α * s) *
      ((1 / 2) * σ ^ 2 * derivWithin (derivWithin Q (Icc 0 1)) (Icc 0 1) (r s.toNNReal ω) +
        derivWithin Q (Icc 0 1) (r s.toNNReal ω) * b s.toNNReal ω -
        α * Q (r s.toNNReal ω))) P := by
    simpa only [← funext h3_pt] using hE3_int
  have h3_eq : (∫ ω, E3 ω ∂P) = ∫ ω, (∫ s in (0 : ℝ)..(T : ℝ), Real.exp (-α * s) *
      ((1 / 2) * σ ^ 2 * derivWithin (derivWithin Q (Icc 0 1)) (Icc 0 1) (r s.toNNReal ω) +
        derivWithin Q (Icc 0 1) (r s.toNNReal ω) * b s.toNNReal ω -
        α * Q (r s.toNNReal ω))) ∂P :=
    integral_congr_ae (.of_forall h3_pt)
  have h4_eq : (∫ ω, E4 ω ∂P) = derivWithin Q (Icc 0 1) 0 *
      ∫ ω, stieltjesProcessIntegral (fun s _ ↦ Real.exp (-α * (s : ℝ))) L T ω ∂P := by
    dsimp only [E4]; rw [integral_const_mul, (hQext_eq 0 ⟨le_rfl, zero_le_one⟩).2.1]
  have h5_eq : (∫ ω, E5 ω ∂P) = derivWithin Q (Icc 0 1) 1 *
      ∫ ω, stieltjesProcessIntegral (fun s _ ↦ Real.exp (-α * (s : ℝ))) U T ω ∂P := by
    dsimp only [E5]; rw [integral_const_mul, (hQext_eq 1 ⟨zero_le_one, le_rfl⟩).2.1]
  exact ⟨h3_int, by rw [← h1_eq, ← h2_eq, ← h3_eq, ← h4_eq, ← h5_eq, hres2]⟩

/-- Integrability of the discounted reflected Itô generator integral for `Q ∈ C²([0, 1])`. -/
theorem integrable_ito_reflected_generator {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW_filt : IsFilteredPreBrownianReal ℱ W P) (hW : IsBrownianReal W P)
    {r L U b : ℝ≥0 → Ω → ℝ}
    (hr_sa : StronglyAdapted ℱ r) (hL_sa : StronglyAdapted ℱ L) (hU_sa : StronglyAdapted ℱ U)
    (hr_mem : ∀ t ω, r t ω ∈ Icc 0 1)
    (hcont : ∀ ω, Continuous (fun t ↦ r t ω) ∧ Continuous (fun t ↦ L t ω) ∧
      Continuous (fun t ↦ U t ω))
    (hL_mono : ∀ ω, Monotone (fun t ↦ L t ω)) (hU_mono : ∀ ω, Monotone (fun t ↦ U t ω))
    (hL0 : ∀ ω, L 0 ω = 0) (hU0 : ∀ ω, U 0 ω = 0) {σ : ℝ}
    (hsde : ∀ ω (t : ℝ≥0),
      IntervalIntegrable (fun s : ℝ ↦ b s.toNNReal ω) volume 0 (t : ℝ) ∧
      r t ω = r 0 ω + (∫ s in (0 : ℝ)..(t : ℝ), b s.toNNReal ω) +
        σ * (W t ω - W 0 ω) + L t ω - U t ω)
    (hcompl : ∀ ω (T : ℝ≥0),
      (pathStieltjes (fun t ↦ L t ω)).measure {s ∈ Ioc 0 (T : ℝ) | 0 < r s.toNNReal ω} = 0 ∧
      (pathStieltjes (fun t ↦ U t ω)).measure {s ∈ Ioc 0 (T : ℝ) | r s.toNNReal ω < 1} = 0)
    (T : ℝ≥0) {H₀ : Ω → ℝ} (hH_int : Integrable H₀ P)
    (hH_bd : ∀ᵐ ω ∂P, ∫ s in (0 : ℝ)..(T : ℝ), |b s.toNNReal ω| ≤ H₀ ω)
    {Q : ℝ → ℝ} (hQ : ContDiffOn ℝ 2 Q (Icc 0 1)) (α : ℝ) :
    Integrable (fun ω ↦ (∫ s in (0 : ℝ)..(T : ℝ), Real.exp (-α * s) *
      ((1 / 2) * σ ^ 2 * derivWithin (derivWithin Q (Icc 0 1)) (Icc 0 1) (r s.toNNReal ω) +
        derivWithin Q (Icc 0 1) (r s.toNNReal ω) * b s.toNNReal ω -
        α * Q (r s.toNNReal ω)))) P :=
  (ito_reflected_expectation_aux hW_filt hW hr_sa hL_sa hU_sa hr_mem hcont hL_mono hU_mono
    hL0 hU0 hsde hcompl T hH_int hH_bd hQ α).1

/-- **Reflected space-time Itô expectation identity** for any `Q : ℝ → ℝ` with
`ContDiffOn ℝ 2 Q (Icc 0 1)` and any controlled reflected diffusion `r` solving
`r_t = r_0 + ∫₀ᵗ b_s ds + σ (W_t - W_0) + L_t - U_t` in `[0, 1]` with complementarity at `0` and
`1` and `∫₀ᵀ |b_s| ds ≤ H₀ ∈ L¹(P)`. -/
theorem ito_reflected_expectation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW_filt : IsFilteredPreBrownianReal ℱ W P) (hW : IsBrownianReal W P)
    {r L U b : ℝ≥0 → Ω → ℝ}
    (hr_sa : StronglyAdapted ℱ r) (hL_sa : StronglyAdapted ℱ L) (hU_sa : StronglyAdapted ℱ U)
    (hr_mem : ∀ t ω, r t ω ∈ Icc 0 1)
    (hcont : ∀ ω, Continuous (fun t ↦ r t ω) ∧ Continuous (fun t ↦ L t ω) ∧
      Continuous (fun t ↦ U t ω))
    (hL_mono : ∀ ω, Monotone (fun t ↦ L t ω)) (hU_mono : ∀ ω, Monotone (fun t ↦ U t ω))
    (hL0 : ∀ ω, L 0 ω = 0) (hU0 : ∀ ω, U 0 ω = 0) {σ : ℝ}
    (hsde : ∀ ω (t : ℝ≥0),
      IntervalIntegrable (fun s : ℝ ↦ b s.toNNReal ω) volume 0 (t : ℝ) ∧
      r t ω = r 0 ω + (∫ s in (0 : ℝ)..(t : ℝ), b s.toNNReal ω) +
        σ * (W t ω - W 0 ω) + L t ω - U t ω)
    (hcompl : ∀ ω (T : ℝ≥0),
      (pathStieltjes (fun t ↦ L t ω)).measure {s ∈ Ioc 0 (T : ℝ) | 0 < r s.toNNReal ω} = 0 ∧
      (pathStieltjes (fun t ↦ U t ω)).measure {s ∈ Ioc 0 (T : ℝ) | r s.toNNReal ω < 1} = 0)
    (T : ℝ≥0) {H₀ : Ω → ℝ} (hH_int : Integrable H₀ P)
    (hH_bd : ∀ᵐ ω ∂P, ∫ s in (0 : ℝ)..(T : ℝ), |b s.toNNReal ω| ≤ H₀ ω)
    {Q : ℝ → ℝ} (hQ : ContDiffOn ℝ 2 Q (Icc 0 1)) (α : ℝ) :
    ∫ ω, Real.exp (-α * (T : ℝ)) * Q (r T ω) ∂P - ∫ ω, Q (r 0 ω) ∂P =
      (∫ ω, (∫ s in (0 : ℝ)..(T : ℝ), Real.exp (-α * s) *
        ((1 / 2) * σ ^ 2 * derivWithin (derivWithin Q (Icc 0 1)) (Icc 0 1) (r s.toNNReal ω) +
          derivWithin Q (Icc 0 1) (r s.toNNReal ω) * b s.toNNReal ω -
          α * Q (r s.toNNReal ω))) ∂P) +
      derivWithin Q (Icc 0 1) 0 *
        ∫ ω, stieltjesProcessIntegral (fun s _ ↦ Real.exp (-α * (s : ℝ))) L T ω ∂P -
      derivWithin Q (Icc 0 1) 1 *
        ∫ ω, stieltjesProcessIntegral (fun s _ ↦ Real.exp (-α * (s : ℝ))) U T ω ∂P :=
  (ito_reflected_expectation_aux hW_filt hW hr_sa hL_sa hU_sa hr_mem hcont hL_mono hU_mono
    hL0 hU0 hsde hcompl T hH_int hH_bd hQ α).2

/-- Specialization of `ito_reflected_expectation` when `Q` is globally `ContDiff ℝ 2 Q`. -/
theorem ito_reflected_expectation_of_contDiff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW_filt : IsFilteredPreBrownianReal ℱ W P) (hW : IsBrownianReal W P)
    {r L U b : ℝ≥0 → Ω → ℝ}
    (hr_sa : StronglyAdapted ℱ r) (hL_sa : StronglyAdapted ℱ L) (hU_sa : StronglyAdapted ℱ U)
    (hr_mem : ∀ t ω, r t ω ∈ Icc 0 1)
    (hcont : ∀ ω, Continuous (fun t ↦ r t ω) ∧ Continuous (fun t ↦ L t ω) ∧
      Continuous (fun t ↦ U t ω))
    (hL_mono : ∀ ω, Monotone (fun t ↦ L t ω)) (hU_mono : ∀ ω, Monotone (fun t ↦ U t ω))
    (hL0 : ∀ ω, L 0 ω = 0) (hU0 : ∀ ω, U 0 ω = 0) {σ : ℝ}
    (hsde : ∀ ω (t : ℝ≥0),
      IntervalIntegrable (fun s : ℝ ↦ b s.toNNReal ω) volume 0 (t : ℝ) ∧
      r t ω = r 0 ω + (∫ s in (0 : ℝ)..(t : ℝ), b s.toNNReal ω) +
        σ * (W t ω - W 0 ω) + L t ω - U t ω)
    (hcompl : ∀ ω (T : ℝ≥0),
      (pathStieltjes (fun t ↦ L t ω)).measure {s ∈ Ioc 0 (T : ℝ) | 0 < r s.toNNReal ω} = 0 ∧
      (pathStieltjes (fun t ↦ U t ω)).measure {s ∈ Ioc 0 (T : ℝ) | r s.toNNReal ω < 1} = 0)
    (T : ℝ≥0) {H₀ : Ω → ℝ} (hH_int : Integrable H₀ P)
    (hH_bd : ∀ᵐ ω ∂P, ∫ s in (0 : ℝ)..(T : ℝ), |b s.toNNReal ω| ≤ H₀ ω)
    {Q : ℝ → ℝ} (hQ : ContDiff ℝ 2 Q) (α : ℝ) :
    ∫ ω, Real.exp (-α * (T : ℝ)) * Q (r T ω) ∂P - ∫ ω, Q (r 0 ω) ∂P =
      (∫ ω, (∫ s in (0 : ℝ)..(T : ℝ), Real.exp (-α * s) *
        ((1 / 2) * σ ^ 2 * deriv (deriv Q) (r s.toNNReal ω) +
          deriv Q (r s.toNNReal ω) * b s.toNNReal ω -
          α * Q (r s.toNNReal ω))) ∂P) +
      deriv Q 0 *
        ∫ ω, stieltjesProcessIntegral (fun s _ ↦ Real.exp (-α * (s : ℝ))) L T ω ∂P -
      deriv Q 1 *
        ∫ ω, stieltjesProcessIntegral (fun s _ ↦ Real.exp (-α * (s : ℝ))) U T ω ∂P := by
  have h := ito_reflected_expectation hW_filt hW hr_sa hL_sa hU_sa hr_mem hcont hL_mono hU_mono
    hL0 hU0 hsde hcompl T hH_int hH_bd hQ.contDiffOn α
  have hd1 (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : derivWithin Q (Icc 0 1) x = deriv Q x := by
    have h : iteratedDerivWithin 1 Q (Icc 0 1) x = iteratedDeriv 1 Q x :=
      iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one
        ((hQ.of_le (by norm_num)).contDiffAt) hx
    rwa [iteratedDerivWithin_one, iteratedDeriv_eq_iterate, Function.iterate_one] at h
  have hd2 (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      derivWithin (derivWithin Q (Icc 0 1)) (Icc 0 1) x = deriv (deriv Q) x := by
    have := iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one hQ.contDiffAt hx
    rwa [iteratedDerivWithin_eq_iterate, Function.iterate_succ', Function.iterate_one,
      Function.comp_apply, iteratedDeriv_eq_iterate, Function.iterate_succ', Function.iterate_one,
      Function.comp_apply] at this
  rw [hd1 0 ⟨le_rfl, zero_le_one⟩, hd1 1 ⟨zero_le_one, le_rfl⟩] at h
  refine h.trans (congrArg (fun x ↦ x + _ - _)
    (integral_congr_ae (.of_forall fun ω ↦ intervalIntegral.integral_congr fun s _ ↦ ?_)))
  rw [hd1 _ (hr_mem s.toNNReal ω), hd2 _ (hr_mem s.toNNReal ω)]

end ReflectedIto

end Papers.arxiv_2604_01402
