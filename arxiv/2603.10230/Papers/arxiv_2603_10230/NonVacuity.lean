module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Fang, Jihun Kim, Sen Na, James
   Demmel, Javad Lavaei, "A Trust-Region Interior-Point Stochastic Sequential Quadratic
   Programming Method", arXiv:2603.10230, https://arxiv.org/abs/2603.10230v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10230.CounterexampleModels
public import Papers.arxiv_2603_10230.StationarityLimit

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Order.LiminfLimsup
import Papers.arxiv_2603_10230.MeritParameter

/-!
# Joint Intended-Domain Non-Vacuity Witness for TR-IP-SSQP

Jointly inhabits all standing Section 4 hypotheses of the TR-IP-SSQP method of Fang, Kim, Na,
Demmel, and Lavaei (`arXiv:2603.10230v1`, Section 4) on a concrete `(d, m, n) = (2, 1, 1)`
constrained quadratic program:

- Objective `f(x) = (x₁ - 1)² / 2`, equality constraint `c(x) = x₀`, and inequality constraint
  `h(x) = -x₁` on the open convex domain `(-1, 2) × (-1, 3)` (`modelDomX`).
- Unique active-free KKT point `x_* = (0, 1)` (`λ_* = 0`, `τ_* = 0`) satisfying both
  `IsKKTTriple`, `Optimization.NonlinearProgram.IsKKTPoint`, `HasActiveLICQ`, and
  `Optimization.NonlinearProgram.HasLICQ`.
- Trajectory `run : TRIPSQPRun 2 1 1 Unit` over `P = Measure.dirac ()` jointly satisfying
  `IsProbabilityMeasure P`, `BarrierRegularity run`, `WhileLoopTerminates run`,
  `MeritStabilizes run KBar muHat`, `HasBoundedGradError run M`, `IsFirstOrderOracle run P`,
  `IsZerothOrderOracle run P`, `IsLyapunovWeight run.inp ν`, the `p_f` threshold,
  `p_g + p_f < 1 / 2`, uniform inverse-slack bound `‖S_k⁻¹‖ ≤ 8 / 3`, non-degenerate initial
  stationarity `Q_0 ≠ 0`, and `liminf_{k → ∞} ‖barrierKKTResidual ...‖ = 0`.

## Main declarations

- `Papers.arxiv_2603_10230.exists_nonvacuous_tripsqp_run`

## Source correspondence

Anchored to `arXiv:2603.10230v1` (`sec2.tex`, `sec3_alg_design.tex`, `sec4.tex`,
`sec4_global_convergence.tex`):

- `sec2.tex:4-30`,
  `sec3_alg_design.tex:121-133`,
  `sec4.tex:6-23`, and
  `sec4_global_convergence.tex:7-9`:
  `exists_nonvacuous_tripsqp_run`.

## Formalization notes

Complements `Papers/arxiv_2603_10230/Counterexamples.lean` by demonstrating that all Section 4
hypotheses—together with uniform inverse-slack boundedness `‖S_k⁻¹‖ ≤ κ_S`—are jointly
consistent and non-vacuous on a canonical constrained optimization problem with `Q_0 ≠ 0` and
convergent barrier KKT residual; see `Papers/arxiv_2603_10230/README.md`.
-/

public section

namespace Papers.arxiv_2603_10230

open Filter Matrix MeasureTheory Optimization Set
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator Topology

private noncomputable def modelF4 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (x 1 - 1) ^ 2

private lemma hasFDerivAt_modelF4 (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt modelF4 ((x 1 - 1) • (EuclideanSpace.proj (1 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hL : HasFDerivAt L L x := L.hasFDerivAt
  have h2 := ((hL.sub_const 1).pow 2).const_mul (1 / 2 : ℝ)
  have hder : (1 / 2 : ℝ) • (2 • (L x - 1) ^ (2 - 1)) • L = (x 1 - 1) • L := by
    ext v; simp [L]; ring
  rw [← hder]; exact h2

private lemma contDiff_modelF4 : ContDiff ℝ 1 modelF4 :=
  contDiff_const.mul (((EuclideanSpace.proj (1 : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.sub contDiff_const).pow 2)

private lemma gradient_modelF4 (x : EuclideanSpace ℝ (Fin 2)) :
    gradient modelF4 x = WithLp.toLp 2 ![0, x 1 - 1] := by
  apply ext_inner_right ℝ; intro v
  rw [gradient, InnerProductSpace.toDual_symm_apply, (hasFDerivAt_modelF4 x).fderiv]
  change (x 1 - 1) * v 1 = ⟪WithLp.toLp 2 ![0, x 1 - 1], v⟫_ℝ
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private noncomputable def inp4 : TRIPSQPInput :=
  mkModelInputWithShift 0 (1 / 8) (1 / 4) 1 ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ zero_lt_one

private lemma inp4_deltaMax : inp4.deltaMax = 1 / 4 := by
  dsimp only [inp4]; exact mkModelInputWithShift_deltaMax ..

private noncomputable def run4 : TRIPSQPRun 2 1 1 Unit :=
  mkAutoRun modelF4 modelC modelH inp4
    (WithLp.toLp 2 ![0, 1 / 2]) (WithLp.toLp 2 ![1 / 2]) (1 / 4) 1
    ⟨by norm_num, by rw [inp4_deltaMax]⟩ zero_lt_one
    ((isStrictlyPositiveSlack_iff _).mpr fun i ↦ by fin_cases i; norm_num)
    (fun _ _ xk ↦ gradient modelF4 xk)

private lemma run4_f : run4.f = modelF4 := mkAutoRun_f ..
private lemma run4_c : run4.c = modelC := mkAutoRun_c ..
private lemma run4_h : run4.h = modelH := mkAutoRun_h ..
private lemma run4_inp : run4.inp = inp4 := mkAutoRun_inp ..
private lemma run4_x0 : run4.x 0 () = WithLp.toLp 2 ![0, 1 / 2] := mkAutoRun_x_zero ..
private lemma run4_s0 : run4.s 0 () = WithLp.toLp 2 ![1 / 2] := mkAutoRun_s_zero ..
private lemma run4_barG (k : ℕ) (ω : Unit) :
    run4.barG k ω = gradient modelF4 (run4.x k ω) := mkAutoRun_barG ..
private lemma run4_barH (k : ℕ) (ω : Unit) : run4.barH k ω = 0 := mkAutoRun_barH ..
private lemma run4_barF (k : ℕ) (ω : Unit) : run4.barF k ω = modelF4 (run4.x k ω) :=
  mkAutoRun_barF ..
private lemma run4_barFs (k : ℕ) (ω : Unit) :
    run4.barFs k ω = modelF4 (run4.xTrial k ω) := by
  have h : run4.barFs k ω = run4.f (run4.xTrial k ω) := mkAutoRun_barFs ..; rwa [run4_f] at h

private lemma run4_step_interval {s τ θ : ℝ} (hs_lb : 3 / 8 ≤ s) (hs_ub : s ≤ 2)
    (hτ : -(1 / 4 : ℝ) ≤ τ ∧ τ ≤ 1 / 4) (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 4)
    (hquad : (1 / 2 : ℝ) * θ * τ ^ 2 + (s * (s - 1) + -θ + 0) * τ ≤ 0) :
    3 / 8 ≤ s * (1 + τ) ∧ s * (1 + τ) ≤ 2 := by
  have hsq : 0 ≤ (1 / 2 : ℝ) * θ * τ ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hθ_pos.le) (sq_nonneg _)
  by_cases h12 : s ≤ 1 / 2
  · have hcoef : s * (s - 1) - θ < 0 := by nlinarith
    have hτ_nn : 0 ≤ τ := by nlinarith
    exact ⟨by nlinarith, by nlinarith⟩
  · by_cases h54 : s ≤ 5 / 4
    · exact ⟨by nlinarith, by nlinarith⟩
    · have hcoef : 0 < s * (s - 1) - θ := by nlinarith
      have hτ_np : τ ≤ 0 := by nlinarith
      exact ⟨by nlinarith, by nlinarith⟩

private lemma run4_trial_step {k : ℕ}
    (hx0 : run4.x k () 0 = 0) (hx1 : run4.x k () 1 = run4.s k () 0)
    (hs_lb : 3 / 8 ≤ run4.s k () 0) (hs_ub : run4.s k () 0 ≤ 2) :
    run4.vartheta k () = 0 ∧ run4.xTrial k () 0 = 0 ∧
      run4.xTrial k () 1 = run4.sTrial k () 0 ∧
      3 / 8 ≤ run4.sTrial k () 0 ∧ run4.sTrial k () 0 ≤ 2 := by
  have hϑ0 : run4.vartheta k () = 0 := by
    rw [TRIPSQPRun.vartheta_def, constraintResidual_def, run4_c, run4_h]
    ext idx; cases idx with
    | inl i => obtain rfl : i = 0 := Subsingleton.elim i 0; simp [modelC_apply, hx0]
    | inr l => obtain rfl : l = 0 := Subsingleton.elim l 0; simp [modelH_apply]; linarith
  by_cases hacc : run4.acc1At k ()
  · have hw0 : run4.wStep k () = 0 := by
      rw [TRIPSQPRun.wStep_def, rescaledNormalStep_def, hϑ0,
        unscaledNormalDir_def, map_zero, neg_zero, smul_zero]
    have hd_eq : run4.dTilde k () = run4.tangentialStep k () := by
      rw [TRIPSQPRun.dTilde_def, hw0, zero_add]
    have hv := run4.tangentialStep_valid hacc
    rw [TRIPSQPRun.A_def, run4_c, run4_h, TRIPSQPRun.barW_def, run4_barH, hw0] at hv
    obtain ⟨ht0, ht1, ht_abs, hquad⟩ := tangentialStep_model_coords run4.inp.hkappaFcd.1.le
      (run4.delta_bounds k ()).1.le (by rw [vsnd_zero_eq, norm_zero]; exact run4.inp.hepsS.1.le)
      hv
    have hδ_le : run4.delta k () ≤ 1 / 4 := by
      have h := (run4.delta_bounds k ()).2; rw [run4_inp, inp4_deltaMax] at h; exact h
    have htau_bds : -(1 / 4 : ℝ) ≤ vsnd (run4.tangentialStep k ()) 0 ∧
        vsnd (run4.tangentialStep k ()) 0 ≤ 1 / 4 := abs_le.mp (ht_abs.trans hδ_le)
    have hθ_le : run4.inp.theta k ≤ 1 / 4 := by
      rw [run4_inp]; dsimp only [inp4]; rw [mkModelInputWithShift_theta, add_zero]
      simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
        (by omega : 1 ≤ k + 1)
    have hpsi1 : (estPsi (n := 1) (run4.barG k ()) (run4.inp.theta k)) (Sum.inl 1) =
        run4.s k () 0 - 1 := by
      rw [estPsi_def, vcat_inl, run4_barG, gradient_modelF4, hx1]; simp
    have hpsi2 : (estPsi (n := 1) (run4.barG k ()) (run4.inp.theta k)) (Sum.inr 0) =
        -run4.inp.theta k := by rw [estPsi_def, vcat_inr]; simp
    have hvs0 : vsnd (0 : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) 0 = 0 := by rw [vsnd_zero_eq]; rfl
    rw [hpsi1, hpsi2, hvs0, mul_zero] at hquad
    have hsTr_eq : run4.sTrial k () 0 =
        run4.s k () 0 * (1 + vsnd (run4.tangentialStep k ()) 0) := by
      simp only [TRIPSQPRun.sTrial_def, TRIPSQPRun.deltaS_def, hacc, ↓reduceIte, PiLp.add_apply,
        toEuclideanLin_slackDiag_apply, hd_eq, vsnd_apply]; ring
    have hxTr0 : run4.xTrial k () 0 = 0 := by
      simp only [TRIPSQPRun.xTrial_def, TRIPSQPRun.deltaX_def, hacc, ↓reduceIte, PiLp.add_apply,
        hd_eq, hx0, ht0, add_zero]
    have hxTr1 : run4.xTrial k () 1 = run4.sTrial k () 0 := by
      simp only [TRIPSQPRun.xTrial_def, TRIPSQPRun.sTrial_def, TRIPSQPRun.deltaX_def,
        TRIPSQPRun.deltaS_def, hacc, ↓reduceIte, PiLp.add_apply, toEuclideanLin_slackDiag_apply,
        hd_eq, hx1, ht1]
    have hsTr_bds := run4_step_interval hs_lb hs_ub htau_bds (run4.inp.htheta_pos k) hθ_le hquad
    rw [← hsTr_eq] at hsTr_bds; exact ⟨hϑ0, hxTr0, hxTr1, hsTr_bds.1, hsTr_bds.2⟩
  · refine ⟨hϑ0, ?_, ?_, ?_, ?_⟩ <;> simp [TRIPSQPRun.xTrial_def, TRIPSQPRun.sTrial_def,
      TRIPSQPRun.deltaX_def, TRIPSQPRun.deltaS_def, hacc, hx0, hx1, hs_lb, hs_ub]

private lemma run4_invariant (k : ℕ) :
    run4.x k () 0 = 0 ∧ run4.x k () 1 = run4.s k () 0 ∧
      3 / 8 ≤ run4.s k () 0 ∧ run4.s k () 0 ≤ 2 ∧
      run4.xTrial k () 0 = 0 ∧ run4.xTrial k () 1 = run4.sTrial k () 0 ∧
      3 / 8 ≤ run4.sTrial k () 0 ∧ run4.sTrial k () 0 ≤ 2 ∧ run4.vartheta k () = 0 := by
  have hmain : ∀ j : ℕ, run4.x j () 0 = 0 ∧ run4.x j () 1 = run4.s j () 0 ∧
      3 / 8 ≤ run4.s j () 0 ∧ run4.s j () 0 ≤ 2 := by
    intro j; induction j with
    | zero => rw [run4_x0, run4_s0]; simp; norm_num
    | succ j ih =>
        obtain ⟨hx0, hx1, hs_lb, hs_ub⟩ := ih
        obtain ⟨_, hxTr0, hxTr1, hsTr_lb, hsTr_ub⟩ := run4_trial_step hx0 hx1 hs_lb hs_ub
        by_cases hsucc : run4.IsSuccessfulIter j ()
        · obtain ⟨hx_n, hs_n, _, _⟩ := run4.step_of_successful hsucc
          rw [hx_n, hs_n]; exact ⟨hxTr0, hxTr1, hsTr_lb, hsTr_ub⟩
        · obtain ⟨hx_n, hs_n, _, _⟩ := run4.step_of_unsuccessful hsucc
          rw [hx_n, hs_n]; exact ⟨hx0, hx1, hs_lb, hs_ub⟩
  obtain ⟨hx0, hx1, hs_lb, hs_ub⟩ := hmain k
  obtain ⟨hϑ0, hxTr0, hxTr1, hsTr_lb, hsTr_ub⟩ := run4_trial_step hx0 hx1 hs_lb hs_ub
  exact ⟨hx0, hx1, hs_lb, hs_ub, hxTr0, hxTr1, hsTr_lb, hsTr_ub, hϑ0⟩

private noncomputable def regularity4 : BarrierRegularity run4 where
  domX := modelDomX; hdomX_open := isOpen_modelDomX; hdomX_convex := convex_modelDomX
  hx_mem k ω := by
    cases ω; obtain ⟨hx0, hx1, hs_lb, hs_ub, hxTr0, hxTr1, hsTr_lb, hsTr_ub, _⟩ := run4_invariant k
    rw [mem_modelDomX_iff, mem_modelDomX_iff]
    exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,
      ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
  hf_c1 := by rw [run4_f]; exact contDiff_modelF4
  hc_c1 := by rw [run4_c]; exact contDiff_modelC
  hh_c1 := by rw [run4_h]; exact contDiff_modelH
  fInf := 0
  hf_lower x _ := by rw [run4_f, modelF4]; positivity
  LGradF := 1; LG := 0; LJ := 0
  hLGradF_nonneg := zero_le_one; hLG_nonneg := le_rfl; hLJ_nonneg := le_rfl
  hlip_gradF y _ z _ := by
    rw [run4_f, gradient_modelF4, gradient_modelF4]
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, one_mul, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (y 0 - z 0)]
  hlip_G _ _ _ _ := by rw [run4_c, jacobianMatrix_modelC_sub, norm_zero, zero_mul]
  hlip_J _ _ _ _ := by rw [run4_h, jacobianMatrix_modelH_sub, norm_zero, zero_mul]
  kappaC := 1; kappaH := 2; kappaGradF := 2
  hkappaC_nonneg := zero_le_one; hkappaH_nonneg := (by norm_num)
  hkappaGradF_nonneg := (by norm_num)
  hc_bdd k ω := by
    cases ω; obtain ⟨hx0, _⟩ := run4_invariant k
    have hc0 : run4.c (run4.x k ()) = 0 := by
      rw [run4_c]; ext i; fin_cases i; simp [modelC_apply, hx0]
    rw [hc0, norm_zero]; exact zero_le_one
  hh_bdd k ω := by
    cases ω; obtain ⟨_, hx1, hs_lb, hs_ub, _⟩ := run4_invariant k
    have hsq : ‖run4.h (run4.x k ())‖ ^ 2 ≤ 2 ^ 2 := by
      rw [run4_h, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp only [modelH_apply, Real.norm_eq_abs, sq_abs, hx1]; nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  hgradF_bdd k ω := by
    cases ω; obtain ⟨_, hx1, hs_lb, hs_ub, _⟩ := run4_invariant k
    rw [run4_f, gradient_modelF4]
    have hsq : ‖(WithLp.toLp 2 ![0, run4.x k () 1 - 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤
        2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, norm_zero, zero_pow two_ne_zero, zero_add,
        Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  kappa1A := 1; kappa2A := 5; hkappa1A_pos := zero_lt_one; hkappa2A_pos := by norm_num
  hgram_A k ω := by
    cases ω; obtain ⟨_, _, hs_lb, hs_ub, _⟩ := run4_invariant k
    rw [TRIPSQPRun.A_def, run4_c, run4_h]; exact hasGramBounds_model _ _ (by nlinarith)
  kappaB := 1; hkappaB_ge_one := le_rfl
  hbarH_bdd k ω := by rw [run4_barH k ω, norm_zero]; exact zero_le_one

private lemma run4_frequently_norm_Q_lt (hStab : MeritStabilizes run4 (fun _ ↦ 0) run4.inp.mu0)
    {δQ : ℝ} (hδQ : 0 < δQ) (N : ℕ) : ∃ k : ℕ, N ≤ k ∧ ‖run4.Q k ()‖ < δQ := by
  by_contra hno; push Not at hno
  have hA : ∀ k : ℕ, () ∈ run4.eventA k := fun k ↦ by
    rw [TRIPSQPRun.eventA_def, Set.mem_ofPred_eq, run4_barG, run4_f, sub_self, norm_zero]
    exact mul_nonneg run4.inp.hkappaG.le (run4.delta_bounds k ()).1.le
  have hB : ∀ k : ℕ, () ∈ run4.eventB k := fun k ↦ by
    rw [TRIPSQPRun.eventB_def, Set.mem_ofPred_eq, TRIPSQPRun.errF_def, TRIPSQPRun.errFs_def,
      run4_barF, run4_barFs, run4_f, sub_self, abs_zero, sub_self, abs_zero, max_self]
    exact mul_nonneg run4.inp.hkappaF.1.le (sq_nonneg _)
  let c1 : ℝ := (3 * run4.inp.kappaFcd / 8) * min 1 (run4.inp.epsS / run4.inp.deltaMax) *
    run4.inp.eta ^ 3
  have hc1_pos : 0 < c1 := by
    have := run4.inp.hkappaFcd.1; have := run4.inp.hepsS.1
    have := run4.inp.hdeltaMax; have := run4.inp.heta.1; positivity
  let cQ : ℝ := min ((1 - run4.inp.eta) * run4.inp.kappaFcd * δQ /
      (4 * run4.inp.kappaF + 8 * upsilon1 regularity4 run4.inp.mu0 +
        run4.inp.kappaG * run4.inp.kappaFcd * (1 - run4.inp.eta)))
    (min (δQ / (run4.inp.kappaG + regularity4.kappaB + run4.inp.theta 0)) run4.inp.epsS)
  have hcQ_pos : 0 < cQ := by
    have := sub_pos.mpr run4.inp.heta.2; have := run4.inp.hkappaFcd.1; have := run4.inp.hkappaF.1
    have := upsilon1_pos regularity4 run4.inp.mu0; have := run4.inp.hkappaG
    have := regularity4.hkappaB_ge_one; have := run4.inp.htheta_pos 0
    have := run4.inp.hepsS.1; positivity
  have hsucc_of_le : ∀ k : ℕ, N ≤ k → run4.delta k () ≤ cQ → run4.IsSuccessfulIter k () := by
    intro k hk hδ
    refine isSuccessfulIter_of_delta_le regularity4 hStab (by simp) (hA k) (hB k) (hδ.trans ?_)
    have hQk := hno k hk
    have hη := (sub_pos.mpr run4.inp.heta.2).le; have hFcd := run4.inp.hkappaFcd.1.le
    have h1 : 0 ≤ 4 * run4.inp.kappaF + 8 * upsilon1 regularity4 run4.inp.mu0 +
        run4.inp.kappaG * run4.inp.kappaFcd * (1 - run4.inp.eta) := by
      have := run4.inp.hkappaF.1; have := upsilon1_pos regularity4 run4.inp.mu0
      have := run4.inp.hkappaG; positivity
    have h2 : 0 ≤ (1 - run4.inp.eta) * run4.inp.kappaFcd := mul_nonneg hη hFcd
    have h3 : 0 ≤ run4.inp.kappaG + regularity4.kappaB + run4.inp.theta 0 := by
      have := run4.inp.hkappaG; have := regularity4.hkappaB_ge_one
      have := run4.inp.htheta_pos 0; positivity
    exact min_le_min (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQk h2) h1)
      (min_le_min (div_le_div_of_nonneg_right hQk h3) le_rfl)
  let dLb : ℝ := min (run4.delta N ()) (cQ / 2)
  have hdLb_pos : 0 < dLb := lt_min (run4.delta_bounds N ()).1 (half_pos hcQ_pos)
  have hdLb_max : dLb ≤ run4.inp.deltaMax := (min_le_left _ _).trans (run4.delta_bounds N ()).2
  have hγ : run4.inp.gamma = 2 := by
    rw [run4_inp]; dsimp only [inp4]; exact mkModelInputWithShift_gamma ..
  have hδ_lb : ∀ m : ℕ, dLb ≤ run4.delta (N + m) () := fun m ↦ by
    induction m with
    | zero => exact min_le_left _ _
    | succ m ih =>
        rw [← add_assoc]
        by_cases hs : run4.IsSuccessfulIter (N + m) ()
        · rw [(run4.step_of_successful hs).2.2.1, hγ]; exact le_min (by linarith) hdLb_max
        · have hgt : cQ < run4.delta (N + m) () := by
            by_contra hle; exact hs (hsucc_of_le (N + m) (Nat.le_add_right N m) (not_lt.mp hle))
          rw [(run4.step_of_unsuccessful hs).2.2.1, hγ]
          exact (min_le_right _ _).trans (by linarith)
  let L : ℕ → ℝ := fun k ↦ rescaledMerit run4.f run4.c run4.h regularity4.upsilonS
    (run4.barMu 0 ()) (run4.inp.theta k) (run4.x k ()) (run4.s k ())
  have hL_anti : Antitone L := antitone_nat_of_succ_le fun k ↦ by
    by_cases hs : run4.IsSuccessfulIter k ()
    · have hdiff := rescaledMerit_theta_succ_diff_le_of_successful regularity4 hStab (by simp)
        (hB k) hs
      have hc1_nn : 0 ≤ c1 * (run4.delta k ()) ^ 2 := mul_nonneg hc1_pos.le (sq_nonneg _)
      dsimp only [L, c1] at hdiff hc1_nn ⊢; linarith only [hdiff, hc1_nn]
    · obtain ⟨hx_n, hs_n, _, _⟩ := run4.step_of_unsuccessful hs
      have hmono := rescaledMerit_theta_succ_le regularity4 (run4.barMu 0 ()) k ()
      dsimp only [L]; rw [hx_n, hs_n] at hmono ⊢; exact hmono
  obtain ⟨M0, hM0⟩ := pow_unbounded_of_one_lt (run4.inp.deltaMax / cQ) (by norm_num : (1 : ℝ) < 2)
  have hM0_lt : run4.inp.deltaMax / (2 : ℝ) ^ M0 < cQ := by
    rw [div_lt_iff₀ (by positivity)]
    calc run4.inp.deltaMax = (run4.inp.deltaMax / cQ) * cQ := by field_simp [hcQ_pos.ne']
      _ < (2 : ℝ) ^ M0 * cQ := mul_lt_mul_of_pos_right hM0 hcQ_pos
      _ = cQ * (2 : ℝ) ^ M0 := mul_comm _ _
  have hwin : ∀ k : ℕ, N ≤ k → L (k + M0 + 1) ≤ L k - c1 * dLb ^ 2 := fun k hk ↦ by
    have hex : ∃ i ≤ M0, run4.IsSuccessfulIter (k + i) () := by
      by_contra hnone; push Not at hnone
      have hdiv : ∀ i : ℕ, i ≤ M0 → run4.delta (k + i) () = run4.delta k () / (2 : ℝ) ^ i := by
        intro i hi; induction i with
        | zero => simp
        | succ i ih =>
            have hns := hnone i (Nat.le_of_succ_le hi)
            rw [← add_assoc, (run4.step_of_unsuccessful hns).2.2.1, hγ, ih (Nat.le_of_succ_le hi),
              div_div, pow_succ]
      have hle_cQ : run4.delta (k + M0) () ≤ cQ := by
        rw [hdiv M0 le_rfl]
        exact (div_le_div_of_nonneg_right (run4.delta_bounds k ()).2
          (by positivity)).trans hM0_lt.le
      exact hnone M0 le_rfl (hsucc_of_le (k + M0) (hk.trans (Nat.le_add_right k M0)) hle_cQ)
    obtain ⟨i, hi, hsi⟩ := hex
    have h1 : L (k + M0 + 1) ≤ L (k + i + 1) := hL_anti (by omega)
    have h2 : L (k + i + 1) - L (k + i) ≤ -c1 * (run4.delta (k + i) ()) ^ 2 := by
      dsimp only [L, c1]
      simpa only [neg_mul, mul_assoc] using rescaledMerit_theta_succ_diff_le_of_successful
        regularity4 hStab (by simp) (hB (k + i)) hsi
    have h3 : L (k + i) ≤ L k := hL_anti (Nat.le_add_right k i)
    have hδ_ge : dLb ≤ run4.delta (k + i) () := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (hk.trans (Nat.le_add_right k i))
      rw [hm]; exact hδ_lb m
    have hsq := (sq_le_sq₀ hdLb_pos.le (run4.delta_bounds _ _).1.le).mpr hδ_ge
    have hmul : c1 * dLb ^ 2 ≤ c1 * (run4.delta (k + i) ()) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq hc1_pos.le
    linarith only [h1, h2, h3, hmul]
  have hsteps : ∀ t : ℕ, L (N + t * (M0 + 1)) ≤ L N - (t : ℝ) * (c1 * dLb ^ 2) := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
        rw [Nat.succ_mul, ← add_assoc, ← add_assoc]
        have hw := hwin (N + t * (M0 + 1)) (Nat.le_add_right N _)
        push_cast; linarith only [ih, hw]
  have hdrop_pos : 0 < c1 * dLb ^ 2 := mul_pos hc1_pos (sq_pos_of_pos hdLb_pos)
  obtain ⟨t, ht⟩ := exists_nat_gt ((L N - regularity4.fInf) / (c1 * dLb ^ 2))
  have hlt : L (N + t * (M0 + 1)) < regularity4.fInf := by
    have hmul := (div_lt_iff₀ hdrop_pos).mp ht; linarith only [hmul, hsteps t]
  have hge := regularity4.fInf_le_rescaledMerit (run4.barMu_pos 0 ()).le
    (run4.inp.htheta_pos (N + t * (M0 + 1))).le (N + t * (M0 + 1)) ()
  change regularity4.fInf ≤ L (N + t * (M0 + 1)) at hge; linarith only [hlt, hge]

/-- Joint intended-domain non-vacuity witness: `f(x) = (x₁ - 1)² / 2`, `c(x) = x₀`,
`h(x) = -x₁` has unique active-free KKT point `x_* = (0, 1)` satisfying LICQ together with a
trajectory `run : TRIPSQPRun 2 1 1 Unit` jointly inhabiting all standing Section 4 hypotheses
(including `WhileLoopTerminates`), uniform `‖S_k⁻¹‖ ≤ 8 / 3`, non-degenerate `Q_0 ≠ 0`, and
`liminf ‖barrierKKTResidual ...‖ = 0`. -/
theorem exists_nonvacuous_tripsqp_run :
    ∃ (run : TRIPSQPRun 2 1 1 Unit) (P : Measure Unit)
      (KBar : Unit → ℕ) (muHat M ν κS : ℝ)
      (xStar : EuclideanSpace ℝ (Fin 2)) (lamStar : EuclideanSpace ℝ (Fin 1))
      (tauStar : EuclideanSpace ℝ (Fin 1)),
      IsProbabilityMeasure P ∧ Nonempty (BarrierRegularity run) ∧
        WhileLoopTerminates run ∧
        MeritStabilizes run KBar muHat ∧ HasBoundedGradError run M ∧
        IsFirstOrderOracle run P ∧ IsZerothOrderOracle run P ∧
        IsLyapunovWeight run.inp ν ∧
        run.inp.pf ≤ ((1 - ν) ^ 2 / (16 * ν ^ 2)) * (1 - 1 / run.inp.gamma) ^ 2 ∧
        run.inp.pg + run.inp.pf < 1 / 2 ∧
        (∀ (k : ℕ) (ω : Unit), ‖slackDiagInv (run.s k ω)‖ ≤ κS) ∧ run.Q 0 () ≠ 0 ∧
        IsKKTTriple run.f run.c run.h xStar lamStar tauStar ∧
        (toNonlinearProgram run.f run.c run.h).IsKKTPoint xStar lamStar.ofLp tauStar.ofLp ∧
        HasActiveLICQ run.c run.h xStar ∧
        (toNonlinearProgram run.f run.c run.h).HasLICQ xStar ∧
        Filter.liminf (fun k : ℕ ↦ ‖barrierKKTResidual run.f run.c run.h (run.inp.theta k)
          (run.x k ()) (run.s k ())
          (trueLambda run.f run.c run.h (run.inp.theta k) (run.x k ()) (run.s k ()))
          (trueTau (run.inp.theta k) (run.s k ()))‖) atTop = 0 := by
  let P : Measure Unit := Measure.dirac ()
  have hP : IsProbabilityMeasure P := Measure.dirac.isProbabilityMeasure
  have hmerit : MeritStabilizes run4 (fun _ ↦ 0) run4.inp.mu0 :=
    meritStabilizes_of_vartheta_zero run4 fun k ω ↦ by
      cases ω; exact (run4_invariant k).2.2.2.2.2.2.2.2
  have hbgrad : HasBoundedGradError run4 1 := by
    rw [hasBoundedGradError_def]; refine ⟨zero_lt_one, fun k ω ↦ ?_⟩
    rw [run4_barG, run4_f, sub_self, norm_zero]; exact zero_le_one
  have hterm : WhileLoopTerminates run4 :=
    whileLoopTerminates_of_hasBoundedGradError regularity4 hbgrad
  have hfo : IsFirstOrderOracle run4 P :=
    isFirstOrderOracle_of_exact run4 P fun k ω ↦ by rw [run4_barG, run4_f]
  have hzo : IsZerothOrderOracle run4 P := isZerothOrderOracle_of_exact run4 P
    (fun k ω ↦ (run4_barF k ω).trans (by rw [run4_f]))
    (fun k ω ↦ (run4_barFs k ω).trans (by rw [run4_f]))
  have hprops := @mkModelInputWithShift_lyapunov_and_prob 0 (1 / 8) (1 / 4) 1
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ zero_lt_one
  have h4 : run4.inp =
      mkModelInputWithShift 0 (1 / 8) (1 / 4) 1 ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩ zero_lt_one := run4_inp
  dsimp only at hprops; rw [← h4] at hprops
  obtain ⟨hlyap, hpf, hpgpf⟩ := hprops
  have hS_bdd : ∀ (k : ℕ) (ω : Unit), ‖slackDiagInv (run4.s k ω)‖ ≤ 8 / 3 := fun k ω ↦ by
    obtain rfl : ω = () := Subsingleton.elim _ _
    have hs_lb : 3 / 8 ≤ run4.s k () 0 := (run4_invariant k).2.2.1
    have hs_pos : 0 < run4.s k () 0 := lt_of_lt_of_le (by norm_num) hs_lb
    rw [norm_slackDiagInv_fin1_eq hs_pos]
    exact (inv_le_comm₀ hs_pos (by norm_num : (0 : ℝ) < 8 / 3)).mpr (by norm_num; exact hs_lb)
  have hQ0_ne : run4.Q 0 () ≠ 0 := by
    have hθ0 : run4.inp.theta 0 = 1 / 4 := by
      rw [run4_inp]; dsimp only [inp4]; rw [mkModelInputWithShift_theta]; norm_num
    have hker := kerProjector_model_apply (run4.x 0 ()) (run4.s 0 ())
      (truePsi run4.f (run4.inp.theta 0) (run4.x 0 ()))
    have hα : (run4.s 0 () 0 *
        (truePsi (n := 1) run4.f (run4.inp.theta 0) (run4.x 0 ())) (Sum.inl 1) +
        (truePsi (n := 1) run4.f (run4.inp.theta 0) (run4.x 0 ())) (Sum.inr 0)) /
        (1 + (run4.s 0 () 0) ^ 2) = -(2 / 5) := by
      rw [truePsi_def, vcat_inl, vcat_inr, run4_f, gradient_modelF4, run4_x0, run4_s0, hθ0]
      norm_num
    intro h0; have hfst := congrArg (fun v ↦ v (Sum.inl (Sum.inr 0))) h0
    rw [TRIPSQPRun.Q_def, trueStationarity_def, vcat_inl, nullProjector_def, run4_c, run4_h] at hfst
    change ((Optimization.kerProjector (augmentedJacobian modelC modelH
      (run4.x 0 ()) (run4.s 0 ()))).toEuclideanLin
        (truePsi run4.f (run4.inp.theta 0) (run4.x 0 ()))) (Sum.inr 0) = 0 at hfst
    rw [hker, hα, vcat_inr] at hfst; norm_num at hfst
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hkkt_triple : IsKKTTriple run4.f run4.c run4.h xStar 0 0 := by
    rw [isKKTTriple_def]; refine ⟨?_, ?_, ?_, fun _ ↦ le_rfl, fun _ ↦ zero_mul _⟩
    · rw [map_zero, map_zero, add_zero, add_zero, run4_f, gradient_modelF4]
      ext i; fin_cases i <;> simp [xStar]
    · rw [run4_c]; ext i; fin_cases i; simp [modelC_apply, xStar]
    · intro i; obtain rfl : i = 0 := Subsingleton.elim i 0; rw [run4_h, modelH_apply]; simp [xStar]
  have hkkt_point :
      (toNonlinearProgram run4.f run4.c run4.h).IsKKTPoint xStar (0 : EuclideanSpace ℝ (Fin 1)).ofLp
        (0 : EuclideanSpace ℝ (Fin 1)).ofLp :=
    (isKKTTriple_iff_isKKTPoint run4.f
      (by rw [run4_c]; exact contDiff_modelC.differentiable one_ne_zero xStar)
      (by rw [run4_h]; exact contDiff_modelH.differentiable one_ne_zero xStar) 0 0).mp hkkt_triple
  have hLICQ : HasActiveLICQ run4.c run4.h xStar := by
    classical rw [hasActiveLICQ_def, Fintype.linearIndependent_iff]; intro g hg q
    have hnone : IsEmpty {j : Fin 1 // run4.h xStar j = 0} := ⟨fun j ↦ by
      obtain ⟨j, hj⟩ := j; obtain rfl : j = 0 := Subsingleton.elim j 0
      rw [run4_h, modelH_apply] at hj; simp [xStar] at hj⟩
    have hsum_inr : ∀ f : {j : Fin 1 // run4.h xStar j = 0} → EuclideanSpace ℝ (Fin 2),
        ∑ j, f j = 0 := fun f ↦ Fintype.sum_eq_zero f fun j ↦ False.elim (hnone.false j)
    rw [Fintype.sum_sum_type, hsum_inr, add_zero, Fin.sum_univ_one] at hg
    cases q with
    | inl i =>
        obtain rfl : i = 0 := Subsingleton.elim i 0
        have hsum : g (Sum.inl 0) • gradient (fun y ↦ run4.c y 0) xStar = 0 := by simpa using hg
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hsum
        rw [PiLp.smul_apply, smul_eq_mul, run4_c, gradient_modelC_zero] at h0; simpa using h0
    | inr j => exact False.elim (hnone.false j)
  have hLICQ' : (toNonlinearProgram run4.f run4.c run4.h).HasLICQ xStar :=
    (hasActiveLICQ_iff_hasLICQ run4.f run4.c run4.h xStar).mp hLICQ
  let res : ℕ → ℝ := fun k ↦
    ‖barrierKKTResidual run4.f run4.c run4.h (run4.inp.theta k) (run4.x k ()) (run4.s k ())
      (trueLambda run4.f run4.c run4.h (run4.inp.theta k) (run4.x k ()) (run4.s k ()))
      (trueTau (run4.inp.theta k) (run4.s k ()))‖
  have hbdd := isBoundedUnder_norm_barrierKKTResidual_of_slackDiagInv_le regularity4 ()
    (fun k ↦ hS_bdd k ())
  change IsBoundedUnder (· ≤ ·) atTop res ∧ IsCoboundedUnder (· ≤ ·) atTop res ∧
    IsBoundedUnder (· ≥ ·) atTop res ∧ IsCoboundedUnder (· ≥ ·) atTop res at hbdd
  have hliminf_ge : 0 ≤ Filter.liminf res atTop :=
    Filter.le_liminf_of_le hbdd.2.2.2 (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
  have hliminf_le : Filter.liminf res atTop ≤ 0 := by
    by_contra hpos; push Not at hpos
    let C : ℝ := 1 + Real.sqrt regularity4.kappa2A * (8 / 3)
    have hC_pos : 0 < C := by positivity
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (Filter.eventually_lt_of_lt_liminf (half_lt_self hpos) hbdd.2.2.1)
    obtain ⟨k, hkN, hQk⟩ := run4_frequently_norm_Q_lt hmerit (div_pos (half_pos hpos) hC_pos) N
    have hres_le : res k ≤ C * ‖run4.Q k ()‖ :=
      norm_barrierKKTResidual_le_of_slackDiagInv_le regularity4 (hS_bdd k ())
    have hlt_eps : res k < Filter.liminf res atTop / 2 := hres_le.trans_lt
      (by have := mul_lt_mul_of_pos_left hQk hC_pos; rwa [mul_div_cancel₀ _ hC_pos.ne'] at this)
    linarith [hN k hkN]
  exact ⟨run4, P, fun _ ↦ 0, run4.inp.mu0, 1, modelNu, 8 / 3, xStar, 0, 0, hP, ⟨regularity4⟩,
    hterm, hmerit, hbgrad, hfo, hzo, hlyap, hpf, hpgpf, hS_bdd, hQ0_ne, hkkt_triple, hkkt_point,
    hLICQ, hLICQ', le_antisymm hliminf_le hliminf_ge⟩

end Papers.arxiv_2603_10230
