module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Shuo Wang, "Lecture Note for Bounded
   Controls in Continuous-Time and Control of Several Variables", arXiv:2604.05882,
   https://arxiv.org/abs/2604.05882. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_05882.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Multi-State Examples and State Elimination Reductions

Formalization of Sections 2.3 and 2.4 of Louis Shuo Wang's lecture note
*Lecture Note for Bounded Controls in Continuous-Time and Control of Several Variables*
(`arXiv:2604.05882`, `ch8.tex`).

## Main declarations

- **§2.3 Worked multi-state example**: `multiStateDyn`, `multiStateRunCost`, `multiStateOptControl`,
  `multiStateOptX1`, `multiStateOptX2`, `multiStateOptState`, `multiStateLam1`, `multiStateLam2`,
  `multiStateCostate`, `multiStateHamiltonian_eval`, `multiStateOpt_state_eqs`,
  `multiStateOpt_vector_deriv`, `multiStateOpt_isAdmissible`,
  `multiStateOpt_adjoint_and_stationarity`, `multiStateOpt_cost_eq_four`,
  `multiStateOpt_cost_identity`, and `multiStateOpt_isGlobalMin_and_unique`.
- **§2.4 State elimination and bioreactor reduction**: `structElimFullDyn`,
  `structElim_admissible_to_reduced`, `structElim_lift_to_full`, `structElim_optimality_iff`,
  `bioreactorDynX`, `bioreactorDyn`, `bioreactorExplicitZ`, `bioreactorCostObj`,
  `bioreactorReducedObj`, `bioreactorExplicitZ_pos`, `bioreactorExplicitZ_solves_ode`,
  `bioreactorExplicitZ_unique`, `bioreactorCostObj_eq`, `bioreactor_admissible_iff_reduced`, and
  `bioreactor_min_iff_reduced_max`.

## Source correspondence

- `ch8.tex:639-704`: §2.3 Worked multi-state example.
- `ch8.tex:705-751`: §2.4 State elimination and bioreactor example.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2604_05882

/-! ### Private calculus, projection, and integration-by-parts helpers -/

section Helpers

private lemma hasDerivAt_integral_sub {g : ℝ → ℝ} {a b x₀ : ℝ} (hab : a ≤ b)
    {x : ℝ → ℝ} (hsol : ∀ t ∈ Icc a b, x t = x₀ + ∫ s in a..t, g s)
    (hg : IntervalIntegrable g volume a b) :
    AbsolutelyContinuousOnInterval x a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (g t) t := by
  have h0 : x a = x₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hsol a (left_mem_Icc.mpr hab)
  rw [← h0] at hsol
  exact (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hg)).mpr hsol

private lemma integral_mul_deriv_add_deriv_mul_eq_sub {φ x u v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hφ_ac : AbsolutelyContinuousOnInterval φ a b)
    (hx_ac : AbsolutelyContinuousOnInterval x a b)
    (hφ_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt φ (v t) t)
    (hx_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (u t) t)
    (hprod_int : IntervalIntegrable (fun t ↦ φ t * u t + v t * x t) volume a b) :
    ∫ t in a..b, (φ t * u t + v t * x t) = φ b * x b - φ a * x a := by
  have hpac : AbsolutelyContinuousOnInterval (fun t ↦ φ t * x t) a b := hφ_ac.mul hx_ac
  have hp_deriv : ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (fun t ↦ φ t * x t) (φ t * u t + v t * x t) t := by
    filter_upwards [hφ_deriv, hx_deriv] with t hφ hx
    simpa only [add_comm, mul_comm (v t) (x t)] using (hφ.fun_mul hx).congr_deriv (by ring)
  have heq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hprod_int)).mp ⟨hpac, hp_deriv⟩
  have h1 := heq b (right_mem_Icc.mpr hab)
  linarith

private lemma sq_integral_eq_zero_iff_ae_eq {u ustar : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hint : IntervalIntegrable (fun t ↦ (u t - ustar t) ^ 2) volume a b) :
    ∫ t in a..b, (u t - ustar t) ^ 2 = 0 ↔ u =ᵐ[volume.restrict (Icc a b)] ustar := by
  rw [intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
    (.of_forall fun t ↦ sq_nonneg _) hint]
  have hIoc_Icc : volume.restrict (Ioc a b ∪ Ioc b a) = volume.restrict (Icc a b) := by
    have hunion : Ioc a b ∪ Ioc b a = Ioc a b := by
      ext t; simp only [mem_union, mem_Ioc]
      exact ⟨fun h ↦ h.elim id fun hba ↦ False.elim (by linarith), .inl⟩
    rw [hunion]
    exact Measure.restrict_congr_set Ioc_ae_eq_Icc
  rw [hIoc_Icc]
  refine ⟨fun h ↦ h.mono fun t ht ↦ ?_, fun h ↦ h.mono fun t ht ↦ ?_⟩
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp ht)
  · simp only [Pi.zero_apply, ht, sub_self, sq, mul_zero]

private lemma vector2_toLp_hasDerivAt {x₁ x₂ : ℝ → ℝ} {d₁ d₂ t : ℝ}
    (h₁ : HasDerivAt x₁ d₁ t) (h₂ : HasDerivAt x₂ d₂ t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 ![x₁ s, x₂ s]) (WithLp.toLp 2 ![d₁, d₂]) t := by
  have heq : (fun s ↦ WithLp.toLp 2 ![x₁ s, x₂ s]) =
      fun s ↦ x₁ s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        x₂ s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext s i; fin_cases i <;> simp [EuclideanSpace.single]
  have hval : WithLp.toLp 2 ![d₁, d₂] =
      d₁ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        d₂ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp [EuclideanSpace.single]
  rw [heq, hval]
  exact (h₁.smul_const _).add (h₂.smul_const _)

private lemma intervalIntegrable_euclidean_coord {n : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin n)}
    {a b : ℝ} (hg : IntervalIntegrable g volume a b) (i : Fin n) :
    IntervalIntegrable (fun t ↦ g t i) volume a b := by
  have hm : AEStronglyMeasurable (fun t ↦ g t i) (volume.restrict (uIoc a b)) :=
    ((continuous_apply i).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).continuous).comp_aestronglyMeasurable
      hg.aestronglyMeasurable_restrict_uIoc
  exact hg.norm.mono_fun' hm (.of_forall fun t ↦ by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (g t) i)

private lemma intervalIntegrable_prod_fst {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {g : ℝ → E₁ × E₂} {a b : ℝ} (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t ↦ (g t).1) volume a b :=
  hg.norm.mono_fun'
    ((ContinuousLinearMap.fst ℝ E₁ E₂).continuous.comp_aestronglyMeasurable
      hg.aestronglyMeasurable_restrict_uIoc)
    (.of_forall fun t ↦ norm_fst_le (g t))

private lemma intervalIntegrable_prod_snd {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {g : ℝ → E₁ × E₂} {a b : ℝ} (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t ↦ (g t).2) volume a b :=
  hg.norm.mono_fun'
    ((ContinuousLinearMap.snd ℝ E₁ E₂).continuous.comp_aestronglyMeasurable
      hg.aestronglyMeasurable_restrict_uIoc)
    (.of_forall fun t ↦ norm_snd_le (g t))

private lemma intervalIntegrable_prodMk {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] {g₁ : ℝ → E₁} {g₂ : ℝ → E₂} {a b : ℝ}
    (h₁ : IntervalIntegrable g₁ volume a b) (h₂ : IntervalIntegrable g₂ volume a b) :
    IntervalIntegrable (fun t ↦ (g₁ t, g₂ t)) volume a b :=
  (h₁.norm.add h₂.norm).mono_fun'
    (h₁.aestronglyMeasurable_restrict_uIoc.prodMk h₂.aestronglyMeasurable_restrict_uIoc)
    (.of_forall fun t ↦ by
      change ‖(g₁ t, g₂ t)‖ ≤ ‖g₁ t‖ + ‖g₂ t‖
      exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _))

private lemma integral_prod_fst {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [CompleteSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    {g : ℝ → E₁ × E₂} {a b : ℝ} (hg : IntervalIntegrable g volume a b) :
    (∫ s in a..b, g s).1 = ∫ s in a..b, (g s).1 :=
  (ContinuousLinearMap.intervalIntegral_comp_comm (ContinuousLinearMap.fst ℝ E₁ E₂) hg).symm

private lemma integral_prod_snd {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [CompleteSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    {g : ℝ → E₁ × E₂} {a b : ℝ} (hg : IntervalIntegrable g volume a b) :
    (∫ s in a..b, g s).2 = ∫ s in a..b, (g s).2 :=
  (ContinuousLinearMap.intervalIntegral_comp_comm (ContinuousLinearMap.snd ℝ E₁ E₂) hg).symm

end Helpers

/-! ### §2.3 Worked multi-state example (`ch8.tex:639-704`) -/

section WorkedMultiStateExample

/-- Dynamics `x₁' = x₂`, `x₂' = u` of the worked multi-state example (`ch8.tex:646-649`). -/
@[expose] def multiStateDyn (_ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 1, u]

/-- Running cost `f(t, x, u) = x₂ + u²` of the worked multi-state example (`ch8.tex:643`). -/
@[expose] def multiStateRunCost (_ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) : ℝ :=
  x 1 + u ^ 2

/-- Candidate optimal control `u*(t) = 3 - 3t` (`ch8.tex:696`). -/
@[expose] noncomputable def multiStateOptControl (t : ℝ) : ℝ :=
  3 - 3 * t

/-- Candidate optimal first state `x₁*(t) = (3/2)t² - (1/2)t³` (`ch8.tex:698`). -/
@[expose] noncomputable def multiStateOptX1 (t : ℝ) : ℝ :=
  (3 / 2 : ℝ) * t ^ 2 - (1 / 2 : ℝ) * t ^ 3

/-- Candidate optimal second state `x₂*(t) = 3t - (3/2)t²` (`ch8.tex:697`). -/
@[expose] noncomputable def multiStateOptX2 (t : ℝ) : ℝ :=
  3 * t - (3 / 2 : ℝ) * t ^ 2

/-- Candidate optimal state trajectory `(x₁*(t), x₂*(t))` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def multiStateOptState (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![multiStateOptX1 t, multiStateOptX2 t]

/-- Constant first adjoint variable `λ₁(t) = -7` (`ch8.tex:694`). -/
@[expose] def multiStateLam1 : ℝ :=
  -7

/-- Second adjoint variable `λ₂(t) = 6(t - 1)` (`ch8.tex:665, 694`). -/
@[expose] noncomputable def multiStateLam2 (t : ℝ) : ℝ :=
  6 * (t - 1)

/-- Candidate optimal costate vector `(λ₁, λ₂(t))` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def multiStateCostate (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![multiStateLam1, multiStateLam2 t]

/-- Coordinate form of the Hamiltonian `H = x₂ + u² + λ₁ x₂ + λ₂ u` (`ch8.tex:655`). -/
theorem multiStateHamiltonian_eval (t : ℝ) (x lam : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    Dynamics.pontryaginHamiltonian multiStateDyn multiStateRunCost t x lam u =
      x 1 + u ^ 2 + lam 0 * x 1 + lam 1 * u := by
  rw [pontryaginHamiltonian_euclidean]
  simp only [multiStateDyn, multiStateRunCost, WithLp.ofLp_toLp, dotProduct, Fin.sum_univ_two,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Verification of the state ODEs and boundary conditions `x₁(0) = 0`, `x₁(1) = 1`, `x₂(0) = 0`
for `(multiStateOptX1, multiStateOptX2, multiStateOptControl)`. -/
theorem multiStateOpt_state_eqs (t : ℝ) :
    HasDerivAt multiStateOptX1 (multiStateOptX2 t) t ∧
      HasDerivAt multiStateOptX2 (multiStateOptControl t) t ∧
      multiStateOptX1 0 = 0 ∧ multiStateOptX1 1 = 1 ∧ multiStateOptX2 0 = 0 := by
  refine ⟨?_, ?_, by norm_num [multiStateOptX1], by norm_num [multiStateOptX1],
    by norm_num [multiStateOptX2]⟩
  · have hd1 := ((hasDerivAt_pow 2 t).const_mul (3 / 2 : ℝ)).fun_sub
      ((hasDerivAt_pow 3 t).const_mul (1 / 2 : ℝ))
    refine hd1.congr_deriv ?_; simp only [multiStateOptX2]; ring
  · have hd2 := ((hasDerivAt_id t).const_mul 3).fun_sub
      ((hasDerivAt_pow 2 t).const_mul (3 / 2 : ℝ))
    refine hd2.congr_deriv ?_; simp only [multiStateOptControl]; ring

/-- Vector-valued state ODE for `multiStateOptState` (`ch8.tex:646-649`). -/
theorem multiStateOpt_vector_deriv (t : ℝ) :
    HasDerivAt multiStateOptState
      (multiStateDyn t (multiStateOptState t) (multiStateOptControl t)) t := by
  obtain ⟨h1, h2, -⟩ := multiStateOpt_state_eqs t
  have hd := vector2_toLp_hasDerivAt h1 h2
  have heq : WithLp.toLp 2 ![multiStateOptX2 t, multiStateOptControl t] =
      multiStateDyn t (multiStateOptState t) (multiStateOptControl t) := by
    ext i; fin_cases i <;> rfl
  rwa [heq] at hd

/-- The candidate `(multiStateOptState, multiStateOptControl)` is an `IsAdmissibleProcess` on
`[0, 1]` starting from `(0, 0)`. -/
theorem multiStateOpt_isAdmissible :
    IsAdmissibleProcess multiStateDyn multiStateRunCost univ 0 1
      (WithLp.toLp 2 ![0, 0]) multiStateOptState multiStateOptControl := by
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt multiStateOptState
        (multiStateDyn t (multiStateOptState t) (multiStateOptControl t)) t :=
    fun t _ ↦ multiStateOpt_vector_deriv t
  have hcont : ContinuousOn multiStateOptState (Icc 0 1) := fun t ht ↦
    (hderiv t ht).continuousAt.continuousWithinAt
  have hu_cont : Continuous multiStateOptControl := by unfold multiStateOptControl; fun_prop
  have hrhs_cont : Continuous fun t ↦
      multiStateDyn t (multiStateOptState t) (multiStateOptControl t) := by
    have hx2_cont : Continuous multiStateOptX2 := by unfold multiStateOptX2; fun_prop
    have heq : (fun t ↦ multiStateDyn t (multiStateOptState t) (multiStateOptControl t)) =
        fun t ↦ multiStateOptX2 t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          multiStateOptControl t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext t i; fin_cases i <;> simp [multiStateDyn, multiStateOptState, EuclideanSpace.single]
    rw [heq]
    exact (hx2_cont.smul continuous_const).add (hu_cont.smul continuous_const)
  have hrun_cont : Continuous fun t ↦
      multiStateRunCost t (multiStateOptState t) (multiStateOptControl t) := by
    have : (fun t ↦ multiStateRunCost t (multiStateOptState t) (multiStateOptControl t)) =
        fun t ↦ multiStateOptX2 t + (multiStateOptControl t) ^ 2 := by ext t; rfl
    rw [this]; unfold multiStateOptX2 multiStateOptControl; fun_prop
  refine ⟨?_, hcont, fun _ _ ↦ trivial, hu_cont.aestronglyMeasurable.restrict,
    hrhs_cont.intervalIntegrable 0 1, hrun_cont.intervalIntegrable 0 1, fun t ht ↦ ?_⟩
  · ext i; fin_cases i <;> simp [multiStateOptState, multiStateOptX1, multiStateOptX2]
  · have hsub := (uIcc_of_le ht.1).symm ▸ hcont.mono (Icc_subset_Icc_right ht.2)
    have hint_sub := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := ∅)
      hsub (fun s _ ↦ multiStateOpt_vector_deriv s) (hrhs_cont.intervalIntegrable 0 t)
    have h0 : multiStateOptState 0 = WithLp.toLp 2 ![0, 0] := by
      ext i; fin_cases i <;> simp [multiStateOptState, multiStateOptX1, multiStateOptX2]
    rw [hint_sub, h0, add_sub_cancel]

/-- Adjoint equations, transversality `λ₂(1) = 0`, and Hamiltonian stationarity / pointwise
minimization for the worked multi-state example (`ch8.tex:658-674`). -/
theorem multiStateOpt_adjoint_and_stationarity (t u : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ multiStateLam1) 0 t ∧
      HasDerivAt multiStateLam2 (-(1 + multiStateLam1)) t ∧
      multiStateLam2 1 = 0 ∧
      HasDerivAt (fun v ↦ Dynamics.pontryaginHamiltonian multiStateDyn multiStateRunCost
        t (multiStateOptState t) (multiStateCostate t) v)
        (2 * u + multiStateLam2 t) u ∧
      2 * multiStateOptControl t + multiStateLam2 t = 0 ∧
      IsMinOn (fun v ↦ Dynamics.pontryaginHamiltonian multiStateDyn multiStateRunCost
        t (multiStateOptState t) (multiStateCostate t) v) univ (multiStateOptControl t) := by
  refine ⟨hasDerivAt_const t multiStateLam1, ?_, by norm_num [multiStateLam2], ?_, ?_, ?_⟩
  · have hd : HasDerivAt (fun s : ℝ ↦ 6 * (s - 1)) 6 t := by
      simpa using (((hasDerivAt_id t).sub_const 1).const_mul 6)
    refine hd.congr_deriv ?_; norm_num [multiStateLam1]
  · have heval : (fun v ↦ Dynamics.pontryaginHamiltonian multiStateDyn multiStateRunCost
        t (multiStateOptState t) (multiStateCostate t) v) =
        fun v ↦ (multiStateOptX2 t + multiStateLam1 * multiStateOptX2 t) +
          (v ^ 2 + multiStateLam2 t * v) := by
      ext v; rw [multiStateHamiltonian_eval]
      have h0 : multiStateCostate t 0 = multiStateLam1 := rfl
      have h1 : multiStateCostate t 1 = multiStateLam2 t := rfl
      have hx : multiStateOptState t 1 = multiStateOptX2 t := rfl
      rw [h0, h1, hx]; ring
    rw [heval]
    have hd : HasDerivAt (fun v ↦ v ^ 2 + multiStateLam2 t * v)
        (2 * u + multiStateLam2 t) u := by
      simpa using (hasDerivAt_pow 2 u).fun_add ((hasDerivAt_id u).const_mul (multiStateLam2 t))
    exact hd.const_add _
  · simp [multiStateOptControl, multiStateLam2]; ring
  · intro v _
    simp only [multiStateHamiltonian_eval]
    have h1 : multiStateCostate t 1 = multiStateLam2 t := rfl
    rw [h1]
    set base := multiStateOptState t 1 + multiStateCostate t 0 * multiStateOptState t 1
    have hlam : multiStateLam2 t = -2 * multiStateOptControl t := by
      simp [multiStateOptControl, multiStateLam2]; ring
    have hquad : (multiStateOptControl t) ^ 2 + multiStateLam2 t * multiStateOptControl t ≤
        v ^ 2 + multiStateLam2 t * v := by
      rw [hlam]
      have hsq : 0 ≤ (v - multiStateOptControl t) ^ 2 := sq_nonneg _
      nlinarith
    calc
      multiStateOptState t 1 + multiStateOptControl t ^ 2 +
          multiStateCostate t 0 * multiStateOptState t 1 +
          multiStateLam2 t * multiStateOptControl t
        = base + (multiStateOptControl t ^ 2 + multiStateLam2 t * multiStateOptControl t) := by
            simp only [base]; ring
      _ ≤ base + (v ^ 2 + multiStateLam2 t * v) := by linarith [hquad]
      _ = multiStateOptState t 1 + v ^ 2 + multiStateCostate t 0 * multiStateOptState t 1 +
            multiStateLam2 t * v := by simp only [base]; ring

/-- Exact optimal cost `J(u*) = 4` for the worked multi-state example. -/
theorem multiStateOpt_cost_eq_four :
    Dynamics.bolzaCost multiStateRunCost (fun _ ↦ 0) 0 1
      multiStateOptState multiStateOptControl = 4 := by
  simp only [Dynamics.bolzaCost_apply, add_zero]
  have hf : Continuous fun t ↦ multiStateRunCost t (multiStateOptState t)
      (multiStateOptControl t) := by
    have : (fun t ↦ multiStateRunCost t (multiStateOptState t) (multiStateOptControl t)) =
        fun t ↦ (3 * t - (3 / 2 : ℝ) * t ^ 2) + (3 - 3 * t) ^ 2 := by ext t; rfl
    rw [this]; fun_prop
  have hF : ∀ t : ℝ, HasDerivAt (fun s ↦ 9 * s - (15 / 2 : ℝ) * s ^ 2 + (5 / 2 : ℝ) * s ^ 3)
      (multiStateRunCost t (multiStateOptState t) (multiStateOptControl t)) t := by
    intro t
    have hd := ((((hasDerivAt_id t).const_mul 9).fun_sub
      ((hasDerivAt_pow 2 t).const_mul (15 / 2 : ℝ))).fun_add
      ((hasDerivAt_pow 3 t).const_mul (5 / 2 : ℝ)))
    refine hd.congr_deriv ?_
    simp only [multiStateRunCost, multiStateOptState, multiStateOptX2, multiStateOptControl]
    change 9 * 1 - 15 / 2 * (2 * t ^ 1) + 5 / 2 * (3 * t ^ 2) =
      (3 * t - 3 / 2 * t ^ 2) + (3 - 3 * t) ^ 2
    ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := ∅)
    (fun t _ ↦ by fun_prop) (fun t _ ↦ hF t) (hf.intervalIntegrable 0 1)
  rw [hint]; norm_num

/-- Completion-of-squares and integration-by-parts identity for any admissible process `(x, u)`
satisfying `x₁(0) = 0`, `x₁(1) = 1`, `x₂(0) = 0`:
`J(u) = 4 + ∫₀¹ (u(t) - u*(t))² dt`. -/
theorem multiStateOpt_cost_identity {x : ℝ → EuclideanSpace ℝ (Fin 2)} {u : ℝ → ℝ}
    (hadm : IsAdmissibleProcess multiStateDyn multiStateRunCost univ 0 1
      (WithLp.toLp 2 ![0, 0]) x u)
    (hx1_end : x 1 0 = 1) :
    Dynamics.bolzaCost multiStateRunCost (fun _ ↦ 0) 0 1 x u =
      4 + ∫ t in (0 : ℝ)..1, (u t - multiStateOptControl t) ^ 2 := by
  rcases isAdmissibleProcess_iff.mp hadm with ⟨hx0, hx_cont, -, -, hg_int, hf_int, hsol⟩
  let x1 : ℝ → ℝ := fun t ↦ x t 0
  let x2 : ℝ → ℝ := fun t ↦ x t 1
  have hx1_eq : x1 1 = 0 + ∫ s in (0 : ℝ)..1, x2 s := by
    have h := congrArg (fun v ↦ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) v)
      (hsol 1 (right_mem_Icc.mpr zero_le_one))
    rw [map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm _ hg_int] at h
    simpa [x1, x2, multiStateDyn] using h
  have hx2_int_eq_one : ∫ s in (0 : ℝ)..1, x2 s = 1 := by
    have : x1 1 = 1 := hx1_end; linarith
  have hx2_cont : ContinuousOn x2 (Icc 0 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hx_cont
  have hx2_i : IntervalIntegrable x2 volume 0 1 := hx2_cont.intervalIntegrable_of_Icc zero_le_one
  have hu_int : IntervalIntegrable u volume 0 1 := by
    simpa [multiStateDyn] using intervalIntegrable_euclidean_coord hg_int 1
  have hu2_int : IntervalIntegrable (fun t ↦ (u t) ^ 2) volume 0 1 := by
    have heq : (fun t ↦ (u t) ^ 2) = fun t ↦ multiStateRunCost t (x t) (u t) - x2 t := by
      ext t; simp [multiStateRunCost, x2]
    rw [heq]; exact hf_int.sub hx2_i
  have hx2_sol : ∀ t ∈ Icc (0 : ℝ) 1, x2 t = 0 + ∫ s in (0 : ℝ)..t, u s := by
    intro t ht
    have h := congrArg (fun v ↦ EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) v) (hsol t ht)
    have hgt : IntervalIntegrable (fun s ↦ multiStateDyn s (x s) (u s)) volume 0 t :=
      hg_int.mono_set (by
        rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right ht.2)
    rw [map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm _ hgt] at h
    simpa [x2, multiStateDyn] using h
  obtain ⟨hx2_ac, hx2_deriv⟩ := hasDerivAt_integral_sub zero_le_one hx2_sol hu_int
  have hφ_cont : ContinuousOn (fun t : ℝ ↦ 1 - t) (uIcc 0 1) := by fun_prop
  have hφ_ac : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ 1 - t) 0 1 :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
      simp only [Real.dist_eq, NNReal.coe_one, one_mul, sub_sub_sub_cancel_left,
        abs_sub_comm, le_rfl]).lipschitzOnWith.absolutelyContinuousOnInterval
  have hφ_deriv : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
    .of_forall fun t ↦
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
  have hprod_int : IntervalIntegrable (fun t ↦ (1 - t) * u t + (-1) * x2 t) volume 0 1 :=
    (hu_int.continuousOn_mul hφ_cont).add (hx2_i.const_mul (-1))
  have hibp := integral_mul_deriv_add_deriv_mul_eq_sub zero_le_one hφ_ac hx2_ac
    hφ_deriv hx2_deriv hprod_int
  have hx20 : x2 0 = 0 := by
    have := congrArg (fun v ↦ EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) v) hx0
    simpa [x2] using this
  rw [hx20, mul_zero, sub_zero, sub_self, zero_mul] at hibp
  have hi_1mt_u : IntervalIntegrable (fun t ↦ (1 - t) * u t) volume 0 1 :=
    hu_int.continuousOn_mul hφ_cont
  have hi_neg_x2 : IntervalIntegrable (fun t ↦ (-1) * x2 t) volume 0 1 := hx2_i.const_mul (-1)
  rw [intervalIntegral.integral_add hi_1mt_u hi_neg_x2] at hibp
  have hint_1mt_u : ∫ t in (0 : ℝ)..1, (1 - t) * u t = 1 := by
    have hneg : ∫ t in (0 : ℝ)..1, (-1) * x2 t = -1 := by
      rw [intervalIntegral.integral_const_mul, hx2_int_eq_one]; ring
    linarith
  have hint_ustar_u : ∫ t in (0 : ℝ)..1, multiStateOptControl t * u t = 3 := by
    have heq : (fun t ↦ multiStateOptControl t * u t) = fun t ↦ 3 * ((1 - t) * u t) := by
      ext t; simp only [multiStateOptControl]; ring
    rw [heq, intervalIntegral.integral_const_mul, hint_1mt_u]; ring
  have hint_ustar2 : ∫ t in (0 : ℝ)..1, (multiStateOptControl t) ^ 2 = 3 := by
    have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ -3 * (1 - s) ^ 3)
        ((multiStateOptControl t) ^ 2) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
      have h2 := ((hasDerivAt_pow 3 (1 - t)).comp t h1).const_mul (-3 : ℝ)
      refine h2.congr_deriv ?_; simp only [multiStateOptControl]; ring
    have hc : Continuous fun t ↦ (multiStateOptControl t) ^ 2 := by
      unfold multiStateOptControl; fun_prop
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := ∅)
      (fun t _ ↦ by fun_prop) (fun t _ ↦ hd t) (hc.intervalIntegrable 0 1)
    rw [hi]; norm_num
  have hi_ustar_u : IntervalIntegrable (fun t ↦ multiStateOptControl t * u t) volume 0 1 :=
    hu_int.continuousOn_mul (by unfold multiStateOptControl; fun_prop)
  have hi_ustar2 : IntervalIntegrable (fun t ↦ (multiStateOptControl t) ^ 2) volume 0 1 := by
    unfold multiStateOptControl; exact (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hsq_exp : ∫ t in (0 : ℝ)..1, (u t - multiStateOptControl t) ^ 2 =
      (∫ t in (0 : ℝ)..1, (u t) ^ 2) - 3 := by
    have heq : (fun t ↦ (u t - multiStateOptControl t) ^ 2) =
        fun t ↦ (u t) ^ 2 - 2 * (multiStateOptControl t * u t) + (multiStateOptControl t) ^ 2 := by
      ext t; ring
    rw [heq, intervalIntegral.integral_add (hu2_int.sub (hi_ustar_u.const_mul 2)) hi_ustar2,
      intervalIntegral.integral_sub hu2_int (hi_ustar_u.const_mul 2),
      intervalIntegral.integral_const_mul, hint_ustar_u, hint_ustar2]
    ring
  simp only [Dynamics.bolzaCost_apply, add_zero]
  have hrun_eq : (fun t ↦ multiStateRunCost t (x t) (u t)) = fun t ↦ x2 t + (u t) ^ 2 := by
    ext t; rfl
  rw [hrun_eq, intervalIntegral.integral_add hx2_i hu2_int, hx2_int_eq_one]
  linarith

/-- Global optimality (`J(u) ≥ 4`) and `a.e.` uniqueness (`J(u) = 4 ↔ u =ᵐ u*`) for the worked
multi-state example (`ch8.tex:639-700`). -/
theorem multiStateOpt_isGlobalMin_and_unique {x : ℝ → EuclideanSpace ℝ (Fin 2)} {u : ℝ → ℝ}
    (hadm : IsAdmissibleProcess multiStateDyn multiStateRunCost univ 0 1
      (WithLp.toLp 2 ![0, 0]) x u)
    (hx1_end : x 1 0 = 1) :
    4 ≤ Dynamics.bolzaCost multiStateRunCost (fun _ ↦ 0) 0 1 x u ∧
      (Dynamics.bolzaCost multiStateRunCost (fun _ ↦ 0) 0 1 x u = 4 ↔
        u =ᵐ[volume.restrict (Icc 0 1)] multiStateOptControl) := by
  rw [multiStateOpt_cost_identity hadm hx1_end]
  rcases isAdmissibleProcess_iff.mp hadm with ⟨-, hx_cont, -, -, hg_int, hf_int, -⟩
  have hu_int : IntervalIntegrable u volume 0 1 := by
    simpa [multiStateDyn] using intervalIntegrable_euclidean_coord hg_int 1
  have hx2_i : IntervalIntegrable (fun t ↦ x t 1) volume 0 1 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn
      hx_cont).intervalIntegrable_of_Icc zero_le_one
  have hu2_int : IntervalIntegrable (fun t ↦ (u t) ^ 2) volume 0 1 := by
    have heq : (fun t ↦ (u t) ^ 2) = fun t ↦ multiStateRunCost t (x t) (u t) - x t 1 := by
      ext t; simp [multiStateRunCost]
    rw [heq]; exact hf_int.sub hx2_i
  have hc_ustar : ContinuousOn multiStateOptControl (uIcc 0 1) := by
    unfold multiStateOptControl; fun_prop
  have hdiff_sq_int :
      IntervalIntegrable (fun t ↦ (u t - multiStateOptControl t) ^ 2) volume 0 1 := by
    have heq : (fun t ↦ (u t - multiStateOptControl t) ^ 2) =
        fun t ↦ (u t) ^ 2 - 2 * (multiStateOptControl t * u t) + (multiStateOptControl t) ^ 2 := by
      ext t; ring
    rw [heq]
    exact (hu2_int.sub ((hu_int.continuousOn_mul hc_ustar).const_mul 2)).add
      (Continuous.intervalIntegrable (by unfold multiStateOptControl; fun_prop) 0 1)
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, (u t - multiStateOptControl t) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ sq_nonneg _
  refine ⟨by linarith, ?_⟩
  rw [add_eq_left]
  exact sq_integral_eq_zero_iff_ae_eq zero_le_one hdiff_sq_int

end WorkedMultiStateExample

/-! ### §2.4 State elimination and bioreactor reduction (`ch8.tex:705-751`) -/

section StateElimination

section Structural

variable {E₁ E₂ E₃ V : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [CompleteSpace E₃]
  [TopologicalSpace V]

/-- Augmented 3-state dynamics `(g₁(t, x₁, x₂, u), g₂(t, x₁, x₂, u), g₃(t, x₁, x₂, x₃, u))` where
`g₁, g₂` do not depend on `x₃` (`ch8.tex:716-720`). -/
@[expose] def structElimFullDyn
    (g₁₂ : ℝ → E₁ × E₂ → V → E₁ × E₂) (g₃ : ℝ → E₁ × E₂ → E₃ → V → E₃)
    (t : ℝ) (x : (E₁ × E₂) × E₃) (u : V) : (E₁ × E₂) × E₃ :=
  (g₁₂ t x.1 u, g₃ t x.1 x.2 u)

/-- Projecting a full 3-state admissible process onto `(x₁, x₂)` yields an admissible process for
the reduced 2-state dynamics with identical `bolzaCost` (`ch8.tex:711-721`). -/
theorem structElim_admissible_to_reduced
    {g₁₂ : ℝ → E₁ × E₂ → V → E₁ × E₂} {g₃ : ℝ → E₁ × E₂ → E₃ → V → E₃}
    {f : ℝ → E₁ × E₂ → V → ℝ} {φ : E₁ × E₂ → ℝ} {U : Set V}
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {x₀ : E₁ × E₂} {x₃₀ : E₃}
    {x : ℝ → (E₁ × E₂) × E₃} {u : ℝ → V}
    (hadm : IsAdmissibleProcess (structElimFullDyn g₁₂ g₃) (fun t z v ↦ f t z.1 v)
      U t₀ t₁ (x₀, x₃₀) x u) :
    IsAdmissibleProcess g₁₂ f U t₀ t₁ x₀ (fun t ↦ (x t).1) u ∧
      Dynamics.bolzaCost (fun t z v ↦ f t z.1 v) (fun z ↦ φ z.1) t₀ t₁ x u =
        Dynamics.bolzaCost f φ t₀ t₁ (fun t ↦ (x t).1) u := by
  rcases isAdmissibleProcess_iff.mp hadm with ⟨hx0, hx_cont, hu_mem, hu_meas, hg_int, hf_int, hsol⟩
  refine ⟨⟨congrArg Prod.fst hx0, hx_cont.fst, hu_mem, hu_meas, ?_, hf_int, fun t ht_mem ↦ ?_⟩, rfl⟩
  · simpa [structElimFullDyn] using intervalIntegrable_prod_fst hg_int
  · have hgt := hg_int.mono_set (by
      rw [uIcc_of_le ht_mem.1, uIcc_of_le ht]; exact Icc_subset_Icc_right ht_mem.2)
    have h := congrArg Prod.fst (hsol t ht_mem)
    rw [Prod.fst_add, integral_prod_fst hgt] at h
    exact h

/-- Lifting a reduced 2-state admissible process `(x₁₂, u)` by a forward Carathéodory solution
`x₃` of `x₃' = g₃(t, x₁₂, x₃, u)`, `x₃(t₀) = x₃₀` produces a full 3-state admissible process with
identical `bolzaCost`. -/
theorem structElim_lift_to_full
    {g₁₂ : ℝ → E₁ × E₂ → V → E₁ × E₂} {g₃ : ℝ → E₁ × E₂ → E₃ → V → E₃}
    {f : ℝ → E₁ × E₂ → V → ℝ} {φ : E₁ × E₂ → ℝ} {U : Set V}
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {x₀ : E₁ × E₂} {x₃₀ : E₃}
    {x₁₂ : ℝ → E₁ × E₂} {x₃ : ℝ → E₃} {u : ℝ → V}
    (hadm : IsAdmissibleProcess g₁₂ f U t₀ t₁ x₀ x₁₂ u)
    (hx₃_0 : x₃ t₀ = x₃₀)
    (hx₃_cont : ContinuousOn x₃ (Icc t₀ t₁))
    (hg₃_int : IntervalIntegrable (fun t ↦ g₃ t (x₁₂ t) (x₃ t) (u t)) volume t₀ t₁)
    (hx₃_sol : ∀ t ∈ Icc t₀ t₁, x₃ t = x₃₀ + ∫ s in t₀..t, g₃ s (x₁₂ s) (x₃ s) (u s)) :
    IsAdmissibleProcess (structElimFullDyn g₁₂ g₃) (fun t z v ↦ f t z.1 v)
      U t₀ t₁ (x₀, x₃₀) (fun t ↦ (x₁₂ t, x₃ t)) u ∧
      Dynamics.bolzaCost (fun t z v ↦ f t z.1 v) (fun z ↦ φ z.1) t₀ t₁
          (fun t ↦ (x₁₂ t, x₃ t)) u =
        Dynamics.bolzaCost f φ t₀ t₁ x₁₂ u := by
  rcases isAdmissibleProcess_iff.mp hadm with ⟨hx0, hx_cont, hu_mem, hu_meas, hg_int, hf_int, hsol⟩
  refine ⟨⟨Prod.ext hx0 hx₃_0, hx_cont.prodMk hx₃_cont, hu_mem, hu_meas,
    intervalIntegrable_prodMk hg_int hg₃_int, hf_int, fun t ht_mem ↦ ?_⟩, rfl⟩
  have hgt₁ := hg_int.mono_set (by
    rw [uIcc_of_le ht_mem.1, uIcc_of_le ht]; exact Icc_subset_Icc_right ht_mem.2)
  have hgt₂ := hg₃_int.mono_set (by
    rw [uIcc_of_le ht_mem.1, uIcc_of_le ht]; exact Icc_subset_Icc_right ht_mem.2)
  have htot := intervalIntegrable_prodMk hgt₁ hgt₂
  refine Prod.ext ?_ ?_
  · have hfst := integral_prod_fst htot
    change (x₁₂ t, x₃ t).1 = (x₀, x₃₀).1 + (∫ s in t₀..t, structElimFullDyn g₁₂ g₃ s
      (x₁₂ s, x₃ s) (u s)).1
    change (∫ s in t₀..t, structElimFullDyn g₁₂ g₃ s (x₁₂ s, x₃ s) (u s)).1 =
      ∫ s in t₀..t, g₁₂ s (x₁₂ s) (u s) at hfst
    rw [hfst]; exact hsol t ht_mem
  · have hsnd := integral_prod_snd htot
    change (x₁₂ t, x₃ t).2 = (x₀, x₃₀).2 + (∫ s in t₀..t, structElimFullDyn g₁₂ g₃ s
      (x₁₂ s, x₃ s) (u s)).2
    change (∫ s in t₀..t, structElimFullDyn g₁₂ g₃ s (x₁₂ s, x₃ s) (u s)).2 =
      ∫ s in t₀..t, g₃ s (x₁₂ s) (x₃ s) (u s) at hsnd
    rw [hsnd]; exact hx₃_sol t ht_mem

/-- Structural state elimination (`ch8.tex:709-721`): when every reduced admissible process admits
a forward `x₃`-trajectory solving `x₃' = g₃(t, x₁, x₂, x₃, u)`, global maximization of the full
3-state problem is equivalent to global maximization of the reduced 2-state problem. -/
theorem structElim_optimality_iff
    {g₁₂ : ℝ → E₁ × E₂ → V → E₁ × E₂} {g₃ : ℝ → E₁ × E₂ → E₃ → V → E₃}
    {f : ℝ → E₁ × E₂ → V → ℝ} {φ : E₁ × E₂ → ℝ} {U : Set V}
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {x₀ : E₁ × E₂} {x₃₀ : E₃}
    (hlift : ∀ x₁₂ u, IsAdmissibleProcess g₁₂ f U t₀ t₁ x₀ x₁₂ u →
      ∃ x₃ : ℝ → E₃, x₃ t₀ = x₃₀ ∧ ContinuousOn x₃ (Icc t₀ t₁) ∧
        IntervalIntegrable (fun t ↦ g₃ t (x₁₂ t) (x₃ t) (u t)) volume t₀ t₁ ∧
        ∀ t ∈ Icc t₀ t₁, x₃ t = x₃₀ + ∫ s in t₀..t, g₃ s (x₁₂ s) (x₃ s) (u s))
    {x₁₂_star : ℝ → E₁ × E₂} {x₃_star : ℝ → E₃} {u_star : ℝ → V} :
    (∀ x u, IsAdmissibleProcess (structElimFullDyn g₁₂ g₃) (fun t z v ↦ f t z.1 v)
        U t₀ t₁ (x₀, x₃₀) x u →
      Dynamics.bolzaCost (fun t z v ↦ f t z.1 v) (fun z ↦ φ z.1) t₀ t₁ x u ≤
        Dynamics.bolzaCost (fun t z v ↦ f t z.1 v) (fun z ↦ φ z.1) t₀ t₁
          (fun t ↦ (x₁₂_star t, x₃_star t)) u_star) ↔
    (∀ x₁₂ u, IsAdmissibleProcess g₁₂ f U t₀ t₁ x₀ x₁₂ u →
      Dynamics.bolzaCost f φ t₀ t₁ x₁₂ u ≤
        Dynamics.bolzaCost f φ t₀ t₁ x₁₂_star u_star) := by
  have hcost_star : Dynamics.bolzaCost (fun t z v ↦ f t z.1 v) (fun z ↦ φ z.1) t₀ t₁
      (fun t ↦ (x₁₂_star t, x₃_star t)) u_star = Dynamics.bolzaCost f φ t₀ t₁ x₁₂_star u_star :=
    rfl
  rw [hcost_star]
  constructor
  · intro hfull x₁₂ u hadm_red
    obtain ⟨x₃, hx₃_0, hx₃_cont, hg₃_int, hx₃_sol⟩ := hlift x₁₂ u hadm_red
    obtain ⟨hful, hcost⟩ := structElim_lift_to_full (φ := φ) ht hadm_red hx₃_0 hx₃_cont
      hg₃_int hx₃_sol
    have hle := hfull (fun t ↦ (x₁₂ t, x₃ t)) u hful
    simpa only [hcost, hcost_star] using hle
  · intro hred x u hadm_f
    obtain ⟨hadm_r, hcost⟩ := structElim_admissible_to_reduced (φ := φ) ht hadm_f
    rw [hcost]
    exact hred (fun t ↦ (x t).1) u hadm_r

end Structural

section Bioreactor

/-- Reduced scalar dynamics `x'(t) = (G * u(t) / (H + u(t))) * x(t) - D * x(t)²` of the
bioreactor example (`ch8.tex:730`). -/
@[expose] noncomputable def bioreactorDynX (G H D _ : ℝ) (x u : ℝ) : ℝ :=
  (G * u / (H + u)) * x - D * x ^ 2

/-- Full 2-state bioreactor dynamics `(x', z') = (bioreactorDynX, -K x z)` (`ch8.tex:730-731`). -/
@[expose] noncomputable def bioreactorDyn (G H D K t : ℝ) (xz : ℝ × ℝ) (u : ℝ) : ℝ × ℝ :=
  (bioreactorDynX G H D t xz.1 u, -K * xz.1 * xz.2)

/-- Explicit solution `z(t) = z₀ * exp(-K ∫₀ᵗ x(s) ds)` (`ch8.tex:739`). -/
@[expose] noncomputable def bioreactorExplicitZ (K z₀ : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  z₀ * Real.exp (-K * ∫ s in (0 : ℝ)..t, x s)

/-- Bioreactor minimization objective `ln z(T) + ∫₀ᵀ A u(t) dt` (`ch8.tex:735`). -/
@[expose] noncomputable def bioreactorCostObj (A T : ℝ) (z u : ℝ → ℝ) : ℝ :=
  Real.log (z T) + ∫ t in (0 : ℝ)..T, A * u t

/-- Equivalent reduced maximization objective `∫₀ᵀ (K x(t) - A u(t)) dt` (`ch8.tex:747`). -/
@[expose] noncomputable def bioreactorReducedObj (K A T : ℝ) (x u : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, (K * x t - A * u t)

/-- When `z₀ > 0`, `bioreactorExplicitZ K z₀ x t` is strictly positive everywhere. -/
theorem bioreactorExplicitZ_pos {K z₀ : ℝ} (hz₀ : 0 < z₀) (x : ℝ → ℝ) (t : ℝ) :
    0 < bioreactorExplicitZ K z₀ x t :=
  mul_pos hz₀ (Real.exp_pos _)

/-- `bioreactorExplicitZ K z₀ x` is continuous on `[0, T]` and solves the integral equation
`z(t) = z₀ + ∫₀ᵗ (-K x(s) z(s)) ds` for all `t ∈ [0, T]` when `x` is continuous on `[0, T]`. -/
theorem bioreactorExplicitZ_solves_ode {K z₀ T : ℝ} (hT : 0 ≤ T) {x : ℝ → ℝ}
    (hx : ContinuousOn x (Icc 0 T)) :
    bioreactorExplicitZ K z₀ x 0 = z₀ ∧
      ContinuousOn (bioreactorExplicitZ K z₀ x) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, bioreactorExplicitZ K z₀ x t =
        z₀ + ∫ s in (0 : ℝ)..t, (-K * x s * bioreactorExplicitZ K z₀ x s) := by
  have hx_i : IntervalIntegrable x volume 0 T := hx.intervalIntegrable_of_Icc hT
  let I : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, x s
  have hI_ac : AbsolutelyContinuousOnInterval I 0 T :=
    hx_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hI_cont : ContinuousOn I (Icc 0 T) := (uIcc_of_le hT) ▸ hI_ac.continuousOn
  have hz_cont : ContinuousOn (bioreactorExplicitZ K z₀ x) (Icc 0 T) :=
    continuousOn_const.mul (Real.continuous_exp.comp_continuousOn (hI_cont.const_mul (-K)))
  have hz_ac : AbsolutelyContinuousOnInterval (bioreactorExplicitZ K z₀ x) 0 T :=
    (hI_ac.const_mul (-K)).comp_of_contDiffAt (φ := fun y ↦ z₀ * Real.exp y)
      (fun _ _ ↦ (Real.contDiff_exp.const_smul z₀).contDiffAt)
  have hI_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt I (x t) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hx_i.ae_hasDerivAt_integral] with t ht ht_mem
    exact ht (uIcc_of_le hT ▸ ht_mem) 0 left_mem_uIcc
  have hz_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (bioreactorExplicitZ K z₀ x)
        (-K * x t * bioreactorExplicitZ K z₀ x t) t := by
    filter_upwards [hI_deriv] with t ht
    exact ((ht.const_mul (-K)).exp.const_mul z₀).congr_deriv
      (by simp only [bioreactorExplicitZ]; ring)
  have hsol_z : ∀ t ∈ Icc 0 T, bioreactorExplicitZ K z₀ x t =
      bioreactorExplicitZ K z₀ x 0 +
        ∫ s in (0 : ℝ)..t, (-K * x s * bioreactorExplicitZ K z₀ x s) := by
    refine (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT ?_).mp ⟨hz_ac, hz_deriv⟩
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp
      (((hx.const_mul (-K)).mul hz_cont).intervalIntegrable_of_Icc hT)
  have hz0 : bioreactorExplicitZ K z₀ x 0 = z₀ := by simp [bioreactorExplicitZ]
  refine ⟨hz0, hz_cont, fun t ht ↦ ?_⟩
  simpa only [hz0] using hsol_z t ht

/-- Uniqueness of the explicit solution `bioreactorExplicitZ` via forward `L¹`-Grönwall: any
continuous solution `z` of `z(t) = z₀ + ∫₀ᵗ (-K x(s) z(s)) ds` on `[0, T]` agrees with
`bioreactorExplicitZ K z₀ x` on `[0, T]`. -/
theorem bioreactorExplicitZ_unique {K z₀ T : ℝ} (hT : 0 ≤ T) {x z : ℝ → ℝ}
    (hx : ContinuousOn x (Icc 0 T)) (hz : ContinuousOn z (Icc 0 T))
    (hsol : ∀ t ∈ Icc 0 T, z t = z₀ + ∫ s in (0 : ℝ)..t, (-K * x s * z s)) :
    EqOn z (bioreactorExplicitZ K z₀ x) (Icc 0 T) := by
  obtain ⟨-, hzstar_cont, hzstar_sol⟩ := bioreactorExplicitZ_solves_ode (K := K) (z₀ := z₀) hT hx
  have hdiff_cont : ContinuousOn (fun t ↦ |z t - bioreactorExplicitZ K z₀ x t|) (Icc 0 T) :=
    (hz.sub hzstar_cont).abs
  have hk_cont : ContinuousOn (fun t ↦ |K * x t|) (Icc 0 T) :=
    (continuousOn_const.mul hx).abs
  have hk_int : IntegrableOn (fun t ↦ |K * x t|) (Icc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp (hk_cont.intervalIntegrable_of_Icc hT)
  have hle : ∀ t ∈ Icc 0 T, |z t - bioreactorExplicitZ K z₀ x t| ≤
      0 + ∫ s in (0 : ℝ)..t, |K * x s| * |z s - bioreactorExplicitZ K z₀ x s| := by
    intro t ht
    rw [zero_add, hsol t ht, hzstar_sol t ht, add_sub_add_left_eq_sub]
    have hsub_t : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hi1 : IntervalIntegrable (fun s ↦ -K * x s * z s) volume 0 t :=
      (((hx.mono hsub_t).const_mul (-K)).mul (hz.mono hsub_t)).intervalIntegrable_of_Icc ht.1
    have hi2 : IntervalIntegrable (fun s ↦ -K * x s * bioreactorExplicitZ K z₀ x s) volume 0 t :=
      (((hx.mono hsub_t).const_mul (-K)).mul (hzstar_cont.mono hsub_t)).intervalIntegrable_of_Icc
        ht.1
    have hbound : IntervalIntegrable (fun s ↦ |K * x s| * |z s - bioreactorExplicitZ K z₀ x s|)
        volume 0 t :=
      ((hk_cont.mono hsub_t).mul (hdiff_cont.mono hsub_t)).intervalIntegrable_of_Icc ht.1
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans ?_
    refine intervalIntegral.integral_mono_on ht.1 (hi1.sub hi2).abs hbound fun s _ ↦ ?_
    rw [show -K * x s * z s - -K * x s * bioreactorExplicitZ K z₀ x s =
        -(K * x s * (z s - bioreactorExplicitZ K z₀ x s)) by ring, abs_neg, abs_mul]
  have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hdiff_cont hk_int
    (.of_forall fun _ ↦ abs_nonneg _) hle
  intro t ht
  have h0 : |z t - bioreactorExplicitZ K z₀ x t| ≤ 0 := by
    simpa only [zero_mul] using hgron t ht
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

/-- Exact objective identity `ln z(T) + ∫₀ᵀ A u = ln z₀ - ∫₀ᵀ (K x - A u)` (`ch8.tex:743-745`). -/
theorem bioreactorCostObj_eq {K A z₀ T : ℝ} (hz₀ : 0 < z₀) (hT : 0 ≤ T) {x z u : ℝ → ℝ}
    (hx : ContinuousOn x (Icc 0 T)) (hz : ContinuousOn z (Icc 0 T))
    (hu : IntervalIntegrable u volume 0 T)
    (hsol : ∀ t ∈ Icc 0 T, z t = z₀ + ∫ s in (0 : ℝ)..t, (-K * x s * z s)) :
    bioreactorCostObj A T z u = Real.log z₀ - bioreactorReducedObj K A T x u := by
  have hzT := bioreactorExplicitZ_unique hT hx hz hsol (right_mem_Icc.mpr hT)
  simp only [bioreactorCostObj, bioreactorReducedObj, hzT, bioreactorExplicitZ]
  rw [Real.log_mul hz₀.ne' (Real.exp_ne_zero _), Real.log_exp]
  have hx_i : IntervalIntegrable x volume 0 T := hx.intervalIntegrable_of_Icc hT
  rw [intervalIntegral.integral_sub (hx_i.const_mul K) (hu.const_mul A),
    intervalIntegral.integral_const_mul K x, intervalIntegral.integral_const_mul A u]
  ring

/-- Equivalence between full `(x, z)` admissible processes and reduced scalar `x`-admissible
processes for the bioreactor model (`ch8.tex:727-750`). -/
theorem bioreactor_admissible_iff_reduced {G H D K T x₀ z₀ : ℝ} (hT : 0 ≤ T)
    {U : Set ℝ} {x z u : ℝ → ℝ} :
    IsAdmissibleProcess (bioreactorDyn G H D K) (fun _ _ _ ↦ (0 : ℝ)) U 0 T (x₀, z₀)
        (fun t ↦ (x t, z t)) u ↔
      IsAdmissibleProcess (bioreactorDynX G H D) (fun _ _ _ ↦ (0 : ℝ)) U 0 T x₀ x u ∧
        EqOn z (bioreactorExplicitZ K z₀ x) (Icc 0 T) := by
  constructor
  · intro hadm
    rcases isAdmissibleProcess_iff.mp hadm with ⟨h0, hcont, hu_mem, hu_meas, hg_int, -, hsol⟩
    have hx_cont : ContinuousOn x (Icc 0 T) := hcont.fst
    have hz_cont : ContinuousOn z (Icc 0 T) := hcont.snd
    have hgx_int : IntervalIntegrable (fun t ↦ bioreactorDynX G H D t (x t) (u t)) volume 0 T := by
      simpa [bioreactorDyn] using intervalIntegrable_prod_fst hg_int
    have hx_sol : ∀ t ∈ Icc 0 T,
        x t = x₀ + ∫ s in (0 : ℝ)..t, bioreactorDynX G H D s (x s) (u s) := by
      intro t ht
      have hgt := hg_int.mono_set (by
        rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
      have h := congrArg Prod.fst (hsol t ht)
      rw [Prod.fst_add, integral_prod_fst hgt] at h
      exact h
    have hz_sol : ∀ t ∈ Icc 0 T, z t = z₀ + ∫ s in (0 : ℝ)..t, (-K * x s * z s) := by
      intro t ht
      have hgt := hg_int.mono_set (by
        rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
      have h := congrArg Prod.snd (hsol t ht)
      rw [Prod.snd_add, integral_prod_snd hgt] at h
      exact h
    refine ⟨⟨congrArg Prod.fst h0, hx_cont, hu_mem, hu_meas, hgx_int,
      intervalIntegrable_const, hx_sol⟩, bioreactorExplicitZ_unique hT hx_cont hz_cont hz_sol⟩
  · rintro ⟨hadm_x, hz_eq⟩
    rcases isAdmissibleProcess_iff.mp hadm_x with
      ⟨hx0, hx_cont, hu_mem, hu_meas, hgx_int, -, hx_sol⟩
    obtain ⟨hzstar0, hzstar_cont, hzstar_sol⟩ :=
      bioreactorExplicitZ_solves_ode (K := K) (z₀ := z₀) hT hx_cont
    have hz0 : z 0 = z₀ := by rw [hz_eq (left_mem_Icc.mpr hT), hzstar0]
    have hz_cont : ContinuousOn z (Icc 0 T) := hzstar_cont.congr hz_eq
    have hgz_int : IntervalIntegrable (fun t ↦ -K * x t * z t) volume 0 T :=
      (((hx_cont.const_mul (-K)).mul hz_cont).intervalIntegrable_of_Icc hT)
    have hsol_pair : ∀ t ∈ Icc 0 T, (x t, z t) =
        (x₀, z₀) + ∫ s in (0 : ℝ)..t, bioreactorDyn G H D K s (x s, z s) (u s) := by
      intro t ht
      have hgt₁ := hgx_int.mono_set (by
        rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
      have hgt₂ := hgz_int.mono_set (by
        rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
      have htot := intervalIntegrable_prodMk hgt₁ hgt₂
      refine Prod.ext ?_ ?_
      · have hfst := integral_prod_fst htot
        change x t = x₀ + (∫ s in (0 : ℝ)..t, bioreactorDyn G H D K s (x s, z s) (u s)).1
        change (∫ s in (0 : ℝ)..t, bioreactorDyn G H D K s (x s, z s) (u s)).1 =
          ∫ s in (0 : ℝ)..t, bioreactorDynX G H D s (x s) (u s) at hfst
        rw [hfst]; exact hx_sol t ht
      · have hsnd := integral_prod_snd htot
        have hz_eq_t : z t = z₀ + ∫ s in (0 : ℝ)..t, (-K * x s * z s) := by
          rw [hz_eq ht, hzstar_sol t ht]
          congr 1
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards with s hs
          rw [uIoc_of_le ht.1] at hs
          rw [hz_eq ⟨hs.1.le, hs.2.trans ht.2⟩]
        change z t = z₀ + (∫ s in (0 : ℝ)..t, bioreactorDyn G H D K s (x s, z s) (u s)).2
        change (∫ s in (0 : ℝ)..t, bioreactorDyn G H D K s (x s, z s) (u s)).2 =
          ∫ s in (0 : ℝ)..t, (-K * x s * z s) at hsnd
        rw [hsnd]; exact hz_eq_t
    exact ⟨Prod.ext hx0 hz0, hx_cont.prodMk hz_cont, hu_mem, hu_meas,
      intervalIntegrable_prodMk hgx_int hgz_int, intervalIntegrable_const, hsol_pair⟩

/-- Equivalence of the full bioreactor minimization problem `min (ln z(T) + ∫₀ᵀ A u)` and the
reduced scalar maximization problem `max ∫₀ᵀ (K x - A u)` (`ch8.tex:727-750`). -/
theorem bioreactor_min_iff_reduced_max {G H D K A T x₀ z₀ : ℝ} (hT : 0 ≤ T) (hz₀ : 0 < z₀)
    {U : Set ℝ} {x_star z_star u_star : ℝ → ℝ}
    (hadm_star : IsAdmissibleProcess (bioreactorDynX G H D) (fun _ _ _ ↦ (0 : ℝ)) U 0 T x₀
      x_star u_star)
    (hu_star : IntervalIntegrable u_star volume 0 T)
    (hz_star : EqOn z_star (bioreactorExplicitZ K z₀ x_star) (Icc 0 T)) :
    (∀ xz u, IsAdmissibleProcess (bioreactorDyn G H D K) (fun _ _ _ ↦ (0 : ℝ)) U 0 T (x₀, z₀)
        xz u → IntervalIntegrable u volume 0 T →
      bioreactorCostObj A T z_star u_star ≤ bioreactorCostObj A T (fun t ↦ (xz t).2) u) ↔
    (∀ x u, IsAdmissibleProcess (bioreactorDynX G H D) (fun _ _ _ ↦ (0 : ℝ)) U 0 T x₀ x u →
        IntervalIntegrable u volume 0 T →
      bioreactorReducedObj K A T x u ≤ bioreactorReducedObj K A T x_star u_star) := by
  have hx_star_cont : ContinuousOn x_star (Icc 0 T) :=
    (isAdmissibleProcess_iff.mp hadm_star).2.1
  obtain ⟨-, hzstar_cont, hzstar_sol⟩ :=
    bioreactorExplicitZ_solves_ode (K := K) (z₀ := z₀) hT hx_star_cont
  have hz_star_cont : ContinuousOn z_star (Icc 0 T) := hzstar_cont.congr hz_star
  have hz_star_sol : ∀ t ∈ Icc 0 T,
      z_star t = z₀ + ∫ s in (0 : ℝ)..t, (-K * x_star s * z_star s) := by
    intro t ht
    rw [hz_star ht, hzstar_sol t ht]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with s hs
    rw [uIoc_of_le ht.1] at hs
    rw [hz_star ⟨hs.1.le, hs.2.trans ht.2⟩]
  have hobj_star : bioreactorCostObj A T z_star u_star =
      Real.log z₀ - bioreactorReducedObj K A T x_star u_star :=
    bioreactorCostObj_eq hz₀ hT hx_star_cont hz_star_cont hu_star hz_star_sol
  constructor
  · intro hmin x u hadm_x hu_int
    let z := bioreactorExplicitZ K z₀ x
    have hx_cont : ContinuousOn x (Icc 0 T) := (isAdmissibleProcess_iff.mp hadm_x).2.1
    obtain ⟨-, hz_cont, hz_sol⟩ := bioreactorExplicitZ_solves_ode (K := K) (z₀ := z₀) hT hx_cont
    have hadm_full := (bioreactor_admissible_iff_reduced (G := G) (H := H) (D := D) (K := K)
      (z₀ := z₀) hT).mpr ⟨hadm_x, fun _ _ ↦ rfl⟩
    have hle := hmin (fun t ↦ (x t, z t)) u hadm_full hu_int
    have hobj := bioreactorCostObj_eq (K := K) (A := A) hz₀ hT hx_cont hz_cont hu_int hz_sol
    linarith
  · intro hmax xz u hadm_full hu_int
    let x := fun t ↦ (xz t).1
    let z := fun t ↦ (xz t).2
    have hcont : ContinuousOn xz (Icc 0 T) := (isAdmissibleProcess_iff.mp hadm_full).2.1
    have hx_cont : ContinuousOn x (Icc 0 T) := hcont.fst
    have hz_cont : ContinuousOn z (Icc 0 T) := hcont.snd
    have hadm_red := (bioreactor_admissible_iff_reduced (G := G) (H := H) (D := D) (K := K)
      (z₀ := z₀) hT).mp hadm_full
    have hsol_z : ∀ t ∈ Icc 0 T, z t = z₀ + ∫ s in (0 : ℝ)..t, (-K * x s * z s) := by
      have hg_int := (isAdmissibleProcess_iff.mp hadm_full).2.2.2.2.1
      have hsol := (isAdmissibleProcess_iff.mp hadm_full).2.2.2.2.2.2
      intro t ht
      have hgt := hg_int.mono_set (by
        rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
      have h := congrArg Prod.snd (hsol t ht)
      rw [Prod.snd_add, integral_prod_snd hgt] at h
      exact h
    have hobj := bioreactorCostObj_eq (K := K) (A := A) hz₀ hT hx_cont hz_cont hu_int hsol_z
    have hle := hmax x u hadm_red.1 hu_int
    linarith

end Bioreactor

end StateElimination

end Papers.arxiv_2604_05882
