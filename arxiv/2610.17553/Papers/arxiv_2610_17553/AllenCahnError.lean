module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Cai, César Herrera, "Efficient
   Shallow Ritz Method: 1D Semi-Linear Diffusion-Reaction and Allen-Cahn Equations",
   arXiv:2610.17553, https://arxiv.org/abs/2610.17553. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_17553.AllenCahnStability

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Temporal and Full Error Analysis for Convex-Splitting Shallow Ritz (Section 4.2b)

Formalization of Section 4.2b (`arXiv:2610.17553v1`, lines 1123–1353) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* Maximum temporal step size `TimeGrid.maxDt` and temporal error constant
  `C_T = √(2T) e^{3T} (‖u_t‖_{L^∞(0,T;L²(I))} + (1/2) ‖u_{tt}‖_{L^∞(0,T;L²(I))})`
  (`cssTimeBoundConst`).
* Weak variational characterization of continuous CSS steps (`isCssWeakStep`), exact PDE trajectory
  steps with truncation remainder (`isExactSolutionWeakStep`), and Taylor integral remainder norm
  bound (`css_truncation_remainder_bound`).
* Lemma 4.3 (`css_temporal_error_estimate`):
  first-order temporal error estimate `‖u(·, T) - u^{(N)}‖_{L²} ≤ C_T Δt` for `Δt ≤ 1 / 4`.
* Lemma 4.4 (`cssr_one_step_error_estimate`, `cssr_final_step_error_estimate`): single-step and
  discrete
  Gronwall spatial error estimates comparing `u^{(m)}` and `u_n^{(m)}`.
* Theorem 4.5 (`cssr_full_error_estimate`): full
  a priori error bound `‖u(·, T) - u_n^{(N)}‖_{L²} ≤ C_T Δt + e^T ‖u₀ - u_n^{(0)}‖_{L²}`
  `+ ∑_{m=1}^N e^{T - t_m} √(Δt_m) ϱ_{n, m}`, plus a non-vacuity witness
  (`cssr_error_witness_exists`).

## Main declarations (`namespace Papers.arxiv_2610_17553`)

* `TimeGrid.maxDt`, `TimeGrid.dt_le_maxDt`, `TimeGrid.maxDt_pos`, `cssTimeBoundConst`
* `isCssWeakStep`, `isCssWeakStep_of_isCssStepMinimizer`, `isExactSolutionWeakStep`,
  `css_truncation_remainder_bound`
* `css_temporal_one_step`, `css_temporal_error_estimate` (Lemma 4.3)
* `cssrBestApproxError`, `cssr_aux_perturbation_bound`, `cssr_one_step_error_estimate`,
  `cssr_final_step_error_estimate` (Lemma 4.4)
* `cssr_full_error_estimate` (Theorem 4.5), `cssr_error_witness_exists`

## Source correspondence

`main.tex` (Section 4.2b, lines 1123–1353): Lemma 4.3, Lemma 4.4, Theorem 4.5.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_2610_17553

local instance instIsFiniteMeasureIooUnitACErr :
    IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  isFiniteMeasure_restrict.2 (by simp)
private abbrev μ₀ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

private lemma iInt_eq (g : ℝ → ℝ) : ∫ x in (0 : ℝ)..1, g x = ∫ x, g x ∂μ₀ := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
private lemma iInt_congr_ae {g h : ℝ → ℝ} (hgh : g =ᵐ[μ₀] h) :
    ∫ x in (0 : ℝ)..1, g x = ∫ x in (0 : ℝ)..1, h x := by
  rw [iInt_eq, iInt_eq]; exact integral_congr_ae hgh
private lemma iInt_nonneg {g : ℝ → ℝ} (hg : ∀ᵐ x ∂μ₀, 0 ≤ g x) :
    0 ≤ ∫ x in (0 : ℝ)..1, g x := by rw [iInt_eq]; exact integral_nonneg_of_ae hg
private lemma ii_Ioo {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioo (0 : ℝ) 1) volume) :
    IntervalIntegrable g volume 0 1 := by
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr ?_
  rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]; exact hg
private lemma ae_abs_value_le (v : H1Unit) : ∀ᵐ x ∂μ₀, |TauCeti.W1p.value v x| ≤ ‖h1Rep v‖ := by
  filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one v] with x hx
  rw [hx, ← h1Rep_def]; exact (h1Rep v).norm_coe_le_norm _
private lemma memLp_value_pow (v : H1Unit) (k : ℕ) :
    MemLp (fun x ↦ (TauCeti.W1p.value v x) ^ k) ⊤ μ₀ := by
  refine MemLp.of_bound ((Lp.memLp (TauCeti.W1p.value v)).aestronglyMeasurable.pow k)
    (‖h1Rep v‖ ^ k) ?_
  filter_upwards [ae_abs_value_le v] with x hv
  rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hv k
private lemma ii_memLp_top {g : ℝ → ℝ} (hg : MemLp g ⊤ μ₀) : IntervalIntegrable g volume 0 1 :=
  ii_Ioo (hg.integrable le_top)
private lemma ii_grad_mul (u v : H1Unit) :
    IntervalIntegrable
      (fun x ↦ TauCeti.W1p.gradient u x * TauCeti.W1p.gradient v x) volume 0 1 := by
  have hu := Lp.memLp (TauCeti.W1p.gradient u); have hv := Lp.memLp (TauCeti.W1p.gradient v)
  have h1 : MemLp (fun x ↦ TauCeti.W1p.gradient u x * TauCeti.W1p.gradient v x) 1 μ₀ := by
    simpa [ENNReal.inv_two_add_inv_two] using hu.fun_mul hv
  exact ii_Ioo (memLp_one_iff_integrable.mp h1)
private lemma ii_value_mul_l2 {g : ℝ → ℝ} (hg : MemLp g 2 μ₀) (v : H1Unit) :
    IntervalIntegrable (fun x ↦ g x * TauCeti.W1p.value v x) volume 0 1 := by
  have h1 : MemLp (fun x ↦ g x * TauCeti.W1p.value v x) 1 μ₀ := by
    simpa [ENNReal.inv_two_add_inv_two] using hg.fun_mul (Lp.memLp (TauCeti.W1p.value v))
  exact ii_Ioo (memLp_one_iff_integrable.mp h1)
private lemma ii_value_mul (u v : H1Unit) :
    IntervalIntegrable (fun x ↦ TauCeti.W1p.value u x * TauCeti.W1p.value v x) volume 0 1 :=
  ii_value_mul_l2 (Lp.memLp (TauCeti.W1p.value u)) v
private lemma value_sub_ae (u v : H1Unit) :
    (TauCeti.W1p.value (u - v) : ℝ → ℝ) =ᵐ[μ₀]
      fun x ↦ TauCeti.W1p.value u x - TauCeti.W1p.value v x := by
  filter_upwards [TauCeti.W1p.value_sub_ae u v] with x hx; rw [hx, Pi.sub_apply]
private lemma gradient_sub_ae (u v : H1Unit) :
    (TauCeti.W1p.gradient (u - v) : ℝ → ℝ) =ᵐ[μ₀]
      fun x ↦ TauCeti.W1p.gradient u x - TauCeti.W1p.gradient v x := by
  filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient v)] with x hx
  rw [TauCeti.W1p.gradient_sub, hx, Pi.sub_apply]

private lemma integral_value_mul_le_l2 {g : ℝ → ℝ} (hg : MemLp g 2 μ₀) (v : H1Unit) :
    ∫ x in (0 : ℝ)..1, g x * TauCeti.W1p.value v x ≤
      Real.sqrt (∫ x in (0 : ℝ)..1, (g x) ^ 2) * l2NormUnit v := by
  have hv2 : MemLp (TauCeti.W1p.value v) 2 μ₀ := Lp.memLp (TauCeti.W1p.value v)
  have hga : MemLp (fun x ↦ |g x|) 2 μ₀ := by
    simpa only [Real.norm_eq_abs] using hg.norm
  have hva : MemLp (fun x ↦ |TauCeti.W1p.value v x|) 2 μ₀ := by
    simpa only [Real.norm_eq_abs] using hv2.norm
  have hcs : ∫ x, |g x| * |TauCeti.W1p.value v x| ∂μ₀ ≤
      (∫ x, |g x| ^ (2 : ℝ) ∂μ₀) ^ ((1 : ℝ) / 2) *
        (∫ x, |TauCeti.W1p.value v x| ^ (2 : ℝ) ∂μ₀) ^ ((1 : ℝ) / 2) :=
    integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (by simpa using hga) (by simpa using hva)
  have hle_abs : ∫ x, g x * TauCeti.W1p.value v x ∂μ₀ ≤
      ∫ x, |g x| * |TauCeti.W1p.value v x| ∂μ₀ := by
    calc ∫ x, g x * TauCeti.W1p.value v x ∂μ₀
        ≤ |∫ x, g x * TauCeti.W1p.value v x ∂μ₀| := le_abs_self _
      _ ≤ ∫ x, |g x * TauCeti.W1p.value v x| ∂μ₀ := abs_integral_le_integral_abs
      _ = ∫ x, |g x| * |TauCeti.W1p.value v x| ∂μ₀ := by simp_rw [abs_mul]
  have hr2 : ∀ f : ℝ → ℝ, (∫ x, |f x| ^ (2 : ℝ) ∂μ₀) ^ ((1 : ℝ) / 2) =
      Real.sqrt (∫ x in (0 : ℝ)..1, (f x) ^ 2) := fun f ↦ by
    rw [Real.sqrt_eq_rpow, iInt_eq]; congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  rw [iInt_eq, l2NormUnit_def, l2NormSqUnit_def, ← hr2 g, ← hr2 (TauCeti.W1p.value v)]
  exact hle_abs.trans hcs

private lemma integral_value_inner_le_l2 (u v : H1Unit) :
    ∫ x in (0 : ℝ)..1, TauCeti.W1p.value u x * TauCeti.W1p.value v x ≤
      l2NormUnit u * l2NormUnit v := by
  simpa only [l2NormUnit_def, l2NormSqUnit_def] using
    integral_value_mul_le_l2 (Lp.memLp (TauCeti.W1p.value u)) v

private lemma l2NormUnit_add_le (u v : H1Unit) :
    l2NormUnit (u + v) ≤ l2NormUnit u + l2NormUnit v := by
  have hsq : l2NormSqUnit (u + v) ≤ (l2NormUnit u + l2NormUnit v) ^ 2 := by
    have hae : (fun x ↦ (TauCeti.W1p.value (u + v) x) ^ 2) =ᵐ[μ₀]
        fun x ↦ (TauCeti.W1p.value u x) ^ 2 +
          2 * (TauCeti.W1p.value u x * TauCeti.W1p.value v x) + (TauCeti.W1p.value v x) ^ 2 := by
      filter_upwards [TauCeti.W1p.value_add_ae u v] with x hx
      rw [hx, Pi.add_apply]; ring
    have i1 : IntervalIntegrable (fun x ↦ (TauCeti.W1p.value u x) ^ 2) volume 0 1 := by
      simpa only [sq] using ii_value_mul u u
    have i2 := (ii_value_mul u v).const_mul 2
    have i3 : IntervalIntegrable (fun x ↦ (TauCeti.W1p.value v x) ^ 2) volume 0 1 := by
      simpa only [sq] using ii_value_mul v v
    rw [l2NormSqUnit_def, iInt_congr_ae hae,
      intervalIntegral.integral_add (i1.add i2) i3,
      intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul]
    have h1 : ∫ x in (0 : ℝ)..1, (TauCeti.W1p.value u x) ^ 2 = (l2NormUnit u) ^ 2 := by
      rw [l2NormUnit_def, Real.sq_sqrt (l2NormSqUnit_nonneg u), l2NormSqUnit_def]
    have h3 : ∫ x in (0 : ℝ)..1, (TauCeti.W1p.value v x) ^ 2 = (l2NormUnit v) ^ 2 := by
      rw [l2NormUnit_def, Real.sq_sqrt (l2NormSqUnit_nonneg v), l2NormSqUnit_def]
    linarith [integral_value_inner_le_l2 u v]
  rw [l2NormUnit_def]
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (l2NormUnit_nonneg u) (l2NormUnit_nonneg v), hsq⟩

private lemma l2NormUnit_sub_triangle (u v w : H1Unit) :
    l2NormUnit (u - w) ≤ l2NormUnit (u - v) + l2NormUnit (v - w) := by
  have heq : u - w = (u - v) + (v - w) := by abel
  rw [heq]; exact l2NormUnit_add_le (u - v) (v - w)

/-! ### 1. Maximum Step Size, Temporal Error Constant, and Weak Formulations -/

/-- Maximum temporal step size `Δt = max_{0 ≤ m < N} Δt_m` on a non-empty temporal grid. -/
def TimeGrid.maxDt {N : ℕ} [NeZero N] {T : ℝ} (G : TimeGrid N T) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty G.dt
/-- Definitional unfolding of `TimeGrid.maxDt`. -/
theorem TimeGrid.maxDt_def {N : ℕ} [NeZero N] {T : ℝ} (G : TimeGrid N T) :
    G.maxDt = Finset.univ.sup' Finset.univ_nonempty G.dt := by rfl

/-- Each step size `Δt_m` is bounded above by `G.maxDt`. -/
theorem TimeGrid.dt_le_maxDt {N : ℕ} [NeZero N] {T : ℝ} (G : TimeGrid N T) (m : Fin N) :
    G.dt m ≤ G.maxDt :=
  Finset.le_sup' G.dt (Finset.mem_univ m)

/-- Strict positivity `0 < G.maxDt` of the maximum temporal step size. -/
theorem TimeGrid.maxDt_pos {N : ℕ} [NeZero N] {T : ℝ} (G : TimeGrid N T) : 0 < G.maxDt :=
  (G.dt_pos (0 : Fin N)).trans_le (G.dt_le_maxDt _)

/-- Temporal error constant `C_T = √(2T) e^{3T} (M_{u_t} + (1/2) M_{u_{tt}})` from Lemma 4.3. -/
def cssTimeBoundConst (T M_ut M_utt : ℝ) : ℝ :=
  Real.sqrt (2 * T) * Real.exp (3 * T) * (M_ut + (1 / 2 : ℝ) * M_utt)
/-- Definitional unfolding of `cssTimeBoundConst`. -/
theorem cssTimeBoundConst_def (T M_ut M_utt : ℝ) :
    cssTimeBoundConst T M_ut M_utt =
      Real.sqrt (2 * T) * Real.exp (3 * T) * (M_ut + (1 / 2 : ℝ) * M_utt) := by rfl

/-- Weak variational formulation of a continuous-in-space CSS step `\label{csPDE}` / `\label{umn}`:
for every test function `w ∈ H¹(0, 1)` with `w(0) = 0`,
`∫₀¹ (ε² (u^{(m)})' w' + ((u^{(m)})³ + (1 / Δt_m) u^{(m)}) w) dx
  = (1 + 1 / Δt_m) ∫₀¹ u^{(m-1)} w dx + β w(1)`. -/
def isCssWeakStep (ε : ℝ) (u_prev u_curr : H1Unit) (dt β : ℝ) : Prop :=
  ∀ w : H1Unit, h1Left w = 0 →
    ∫ x in (0 : ℝ)..1,
      (ε ^ 2 * TauCeti.W1p.gradient u_curr x * TauCeti.W1p.gradient w x +
        ((TauCeti.W1p.value u_curr x) ^ 3 + (1 / dt) * TauCeti.W1p.value u_curr x) *
          TauCeti.W1p.value w x) =
      (1 + 1 / dt) * (∫ x in (0 : ℝ)..1, TauCeti.W1p.value u_prev x * TauCeti.W1p.value w x) +
        β * h1Right w
/-- Definitional unfolding of `isCssWeakStep`. -/
theorem isCssWeakStep_def (ε : ℝ) (u_prev u_curr : H1Unit) (dt β : ℝ) :
    isCssWeakStep ε u_prev u_curr dt β =
      (∀ w : H1Unit, h1Left w = 0 →
        ∫ x in (0 : ℝ)..1,
          (ε ^ 2 * TauCeti.W1p.gradient u_curr x * TauCeti.W1p.gradient w x +
            ((TauCeti.W1p.value u_curr x) ^ 3 + (1 / dt) * TauCeti.W1p.value u_curr x) *
              TauCeti.W1p.value w x) =
          (1 + 1 / dt) * (∫ x in (0 : ℝ)..1, TauCeti.W1p.value u_prev x * TauCeti.W1p.value w x) +
            β * h1Right w) := by rfl

/-- Any continuous-in-space CSS minimizer (`isCssStepMinimizer`) satisfies the weak variational
step equation `isCssWeakStep`. -/
theorem isCssWeakStep_of_isCssStepMinimizer {ε dt α β : ℝ} {u_prev u_curr : H1Unit}
    (hmin : isCssStepMinimizer ε dt α β u_prev u_curr) :
    isCssWeakStep ε u_prev u_curr dt β := by
  intro w hw
  rw [isCssStepMinimizer_iff] at hmin
  have hv : h1Left (u_curr + w) = α := by
    rw [h1Left_add, hmin.1, hw, add_zero]
  have hel := weakEulerLagrange_of_isRitzMinimizer (memLp_const _) (memLp_const _) (memLp_const _)
    (((memLp_value_top u_prev).const_mul (1 + 1 / dt)).integrable le_top)
    ((isCssStepMinimizer_iff _ _ _ _ _ _).mpr hmin) hv
  rw [ritzLinearForm_def, ritzLinearForm_def] at hel
  have hf_int : ∀ z : H1Unit,
      IntervalIntegrable (fun x ↦ (1 + 1 / dt) * TauCeti.W1p.value u_prev x *
        TauCeti.W1p.value z x) volume 0 1 := fun z ↦ by
    simpa only [mul_assoc] using (ii_value_mul u_prev z).const_mul (1 + 1 / dt)
  have hlin : (∫ x in (0 : ℝ)..1, (1 + 1 / dt) * TauCeti.W1p.value u_prev x *
        TauCeti.W1p.value (u_curr + w) x) + β * h1Right (u_curr + w) -
      ((∫ x in (0 : ℝ)..1, (1 + 1 / dt) * TauCeti.W1p.value u_prev x *
        TauCeti.W1p.value u_curr x) + β * h1Right u_curr) =
      (1 + 1 / dt) * (∫ x in (0 : ℝ)..1, TauCeti.W1p.value u_prev x * TauCeti.W1p.value w x) +
        β * h1Right w := by
    have hw_mul : IntervalIntegrable (fun x ↦ (1 + 1 / dt) *
        (TauCeti.W1p.value u_prev x * TauCeti.W1p.value w x)) volume 0 1 :=
      (ii_value_mul u_prev w).const_mul (1 + 1 / dt)
    have hadd_i : ∫ x in (0 : ℝ)..1, (1 + 1 / dt) * TauCeti.W1p.value u_prev x *
        TauCeti.W1p.value (u_curr + w) x =
        (∫ x in (0 : ℝ)..1, (1 + 1 / dt) * TauCeti.W1p.value u_prev x *
          TauCeti.W1p.value u_curr x) +
        (1 + 1 / dt) * (∫ x in (0 : ℝ)..1, TauCeti.W1p.value u_prev x * TauCeti.W1p.value w x) := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hf_int u_curr) hw_mul]
      refine iInt_congr_ae ((TauCeti.W1p.value_add_ae u_curr w).mono fun x hx ↦ ?_)
      dsimp only at hx ⊢; rw [hx, Pi.add_apply]; ring
    have hbr : h1Right (u_curr + w) = h1Right u_curr + h1Right w := by
      simp [h1Right_def]
    rw [hadd_i, hbr]; ring
  have hrhs : ∫ x in (0 : ℝ)..1,
      (ε ^ 2 * TauCeti.W1p.gradient u_curr x *
          (TauCeti.W1p.gradient (u_curr + w) x - TauCeti.W1p.gradient u_curr x) +
        1 * (TauCeti.W1p.value u_curr x) ^ 3 *
          (TauCeti.W1p.value (u_curr + w) x - TauCeti.W1p.value u_curr x) +
        (1 / dt) * TauCeti.W1p.value u_curr x *
          (TauCeti.W1p.value (u_curr + w) x - TauCeti.W1p.value u_curr x)) =
      ∫ x in (0 : ℝ)..1,
        (ε ^ 2 * TauCeti.W1p.gradient u_curr x * TauCeti.W1p.gradient w x +
          ((TauCeti.W1p.value u_curr x) ^ 3 + (1 / dt) * TauCeti.W1p.value u_curr x) *
            TauCeti.W1p.value w x) := by
    have hg_add := gradient_sub_ae (u_curr + w) w
    rw [add_sub_cancel_right] at hg_add
    refine iInt_congr_ae ((TauCeti.W1p.value_add_ae u_curr w).mp <|
      hg_add.mono fun x hg hv' ↦ ?_)
    dsimp only at hg hv' ⊢; rw [hg, hv', Pi.add_apply]; linarith
  linarith

/-- Weak temporal truncation equation `\label{trunc}` satisfied by the exact PDE solution
`u : ℝ → H1Unit` at step `m` with truncation remainder `R ∈ L²(0, 1)`. -/
def isExactSolutionWeakStep (ε : ℝ) (u : ℝ → H1Unit) {N : ℕ} {T : ℝ} (G : TimeGrid N T)
    (m : Fin N) (β : ℝ) (R : ℝ → ℝ) : Prop :=
  MemLp R 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) ∧
    ∀ w : H1Unit, h1Left w = 0 →
      ∫ x in (0 : ℝ)..1,
        (ε ^ 2 * TauCeti.W1p.gradient (u (G.nodes m.succ)) x * TauCeti.W1p.gradient w x +
          ((TauCeti.W1p.value (u (G.nodes m.succ)) x) ^ 3 +
            (1 / G.dt m) * TauCeti.W1p.value (u (G.nodes m.succ)) x) *
            TauCeti.W1p.value w x) =
        (1 + 1 / G.dt m) *
          (∫ x in (0 : ℝ)..1,
            TauCeti.W1p.value (u (G.nodes m.castSucc)) x * TauCeti.W1p.value w x) +
          β * h1Right w + ∫ x in (0 : ℝ)..1, R x * TauCeti.W1p.value w x
/-- Definitional unfolding of `isExactSolutionWeakStep`. -/
theorem isExactSolutionWeakStep_def (ε : ℝ) (u : ℝ → H1Unit) {N : ℕ} {T : ℝ} (G : TimeGrid N T)
    (m : Fin N) (β : ℝ) (R : ℝ → ℝ) :
    isExactSolutionWeakStep ε u G m β R =
      (MemLp R 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) ∧
        ∀ w : H1Unit, h1Left w = 0 →
          ∫ x in (0 : ℝ)..1,
            (ε ^ 2 * TauCeti.W1p.gradient (u (G.nodes m.succ)) x * TauCeti.W1p.gradient w x +
              ((TauCeti.W1p.value (u (G.nodes m.succ)) x) ^ 3 +
                (1 / G.dt m) * TauCeti.W1p.value (u (G.nodes m.succ)) x) *
                TauCeti.W1p.value w x) =
            (1 + 1 / G.dt m) *
              (∫ x in (0 : ℝ)..1,
                TauCeti.W1p.value (u (G.nodes m.castSucc)) x * TauCeti.W1p.value w x) +
              β * h1Right w + ∫ x in (0 : ℝ)..1, R x * TauCeti.W1p.value w x) := by rfl

/-- Taylor integral remainder bound `\label{remainderbound}` in `L²(0, 1)` Bochner form:
if `R = -(1 / Δt_m) ∫_{t_{m-1}}^{t_m} (t - t_{m-1}) u_{tt}(·, t) dt`
`  + ∫_{t_{m-1}}^{t_m} u_t(·, t) dt`
with `‖u_t(·, t)‖_{L²} ≤ M_{u_t}` and `‖u_{tt}(·, t)‖_{L²} ≤ M_{u_{tt}}` on `[t_{m-1}, t_m]`, then
`‖R‖_{L²} ≤ Δt_m (M_{u_t} + (1 / 2) M_{u_{tt}})`. -/
theorem css_truncation_remainder_bound {N : ℕ} {T : ℝ} (G : TimeGrid N T) (m : Fin N)
    {M_ut M_utt : ℝ}
    (ut utt : ℝ → Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hutt_int : IntervalIntegrable (fun t ↦ (t - G.nodes m.castSucc) • utt t)
      volume (G.nodes m.castSucc) (G.nodes m.succ))
    (hut_bd : ∀ t ∈ Set.Icc (G.nodes m.castSucc) (G.nodes m.succ), ‖ut t‖ ≤ M_ut)
    (hutt_bd : ∀ t ∈ Set.Icc (G.nodes m.castSucc) (G.nodes m.succ), ‖utt t‖ ≤ M_utt) :
    ‖-(1 / G.dt m) • (∫ t in (G.nodes m.castSucc)..(G.nodes m.succ),
        (t - G.nodes m.castSucc) • utt t) +
      ∫ t in (G.nodes m.castSucc)..(G.nodes m.succ), ut t‖ ≤
      G.dt m * (M_ut + (1 / 2 : ℝ) * M_utt) := by
  let t₀ := G.nodes m.castSucc; let t₁ := G.nodes m.succ
  have hle : t₀ ≤ t₁ := (G.strictMono Fin.castSucc_lt_succ).le
  have hdt_pos : 0 < G.dt m := G.dt_pos m
  have h1 : ‖∫ t in t₀..t₁, ut t‖ ≤ M_ut * (t₁ - t₀) :=
    (intervalIntegral.norm_integral_le_of_norm_le_const (C := M_ut) fun t ht ↦ by
      rw [Set.uIoc_of_le hle] at ht; exact hut_bd t (Set.Ioc_subset_Icc_self ht)).trans_eq
      (by rw [abs_of_nonneg (sub_nonneg.mpr hle)])
  have h2 : ‖∫ t in t₀..t₁, (t - t₀) • utt t‖ ≤
      ∫ t in t₀..t₁, (t - t₀) * M_utt := by
    have hii_lin : IntervalIntegrable (fun t ↦ (t - t₀) * M_utt) volume t₀ t₁ :=
      ((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable t₀ t₁
    refine (intervalIntegral.norm_integral_le_integral_norm hle).trans
      (intervalIntegral.integral_mono_on hle (hutt_int.norm) hii_lin fun t ht ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact mul_le_mul_of_nonneg_left (hutt_bd t ht) (sub_nonneg.mpr ht.1)
  have hint_lin : ∫ t in t₀..t₁, (t - t₀) * M_utt = ((t₁ - t₀) ^ 2 / 2) * M_utt := by
    rw [intervalIntegral.integral_mul_const]
    congr 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ (t - t₀) ^ 2 / 2) (f' := fun t ↦ t - t₀) (a := t₀) (b := t₁)
      (fun t _ ↦ by
        simpa using (((hasDerivAt_id t).sub_const t₀).pow 2).div_const (2 : ℝ))
      ((continuous_id.sub continuous_const).intervalIntegrable t₀ t₁)
    rw [hftc]; ring
  have hnorm_smul : ‖-(1 / G.dt m) • (∫ t in t₀..t₁, (t - t₀) • utt t)‖ =
      (1 / G.dt m) * ‖∫ t in t₀..t₁, (t - t₀) • utt t‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.mpr hdt_pos)]
  calc ‖-(1 / G.dt m) • (∫ t in t₀..t₁, (t - t₀) • utt t) + ∫ t in t₀..t₁, ut t‖
      ≤ ‖-(1 / G.dt m) • (∫ t in t₀..t₁, (t - t₀) • utt t)‖ + ‖∫ t in t₀..t₁, ut t‖ :=
        norm_add_le _ _
    _ ≤ (1 / G.dt m) * (((t₁ - t₀) ^ 2 / 2) * M_utt) + M_ut * (t₁ - t₀) := by
        rw [hnorm_smul, ← hint_lin]
        exact add_le_add (mul_le_mul_of_nonneg_left h2 (one_div_nonneg.mpr hdt_pos.le)) h1
    _ = G.dt m * (M_ut + (1 / 2 : ℝ) * M_utt) := by
        have hdt_eq : t₁ - t₀ = G.dt m := rfl
        rw [hdt_eq]; field_simp [hdt_pos.ne']; ring

/-! ### 2. Lemma 4.3: First-Order Temporal Error Estimate of CSS -/

private lemma cubic_monotone_mul_sub_nonneg (a b : ℝ) : 0 ≤ (a ^ 3 - b ^ 3) * (a - b) := by
  have hid : (a ^ 3 - b ^ 3) * (a - b) =
      (a - b) ^ 2 * ((a + b / 2) ^ 2 + (3 / 4 : ℝ) * b ^ 2) := by ring
  rw [hid]; positivity

private lemma one_add_div_one_sub_two_le {dt : ℝ} (h0 : 0 ≤ dt) (h4 : dt ≤ 1 / 4) :
    (1 + dt) / (1 - 2 * dt) ≤ 1 + 6 * dt := by
  rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg dt]

private lemma div_one_sub_two_le_two {dt : ℝ} (h0 : 0 ≤ dt) (h4 : dt ≤ 1 / 4) :
    dt / (1 - 2 * dt) ≤ 2 * dt := by
  rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg dt]

private lemma prod_one_add_le_exp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, (1 + f i) ≤ Real.exp (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Real.exp_add]
      have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have h1 : 1 + f a ≤ Real.exp (f a) := by linarith [Real.add_one_le_exp (f a)]
      exact mul_le_mul h1 (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (Finset.prod_nonneg fun i hi ↦ by linarith [hf i (Finset.mem_insert_of_mem hi)])
        (Real.exp_pos _).le

private lemma ii_weak_lhs (ε dt : ℝ) (u w : H1Unit) :
    IntervalIntegrable (fun x ↦
      ε ^ 2 * TauCeti.W1p.gradient u x * TauCeti.W1p.gradient w x +
      ((TauCeti.W1p.value u x) ^ 3 + (1 / dt) * TauCeti.W1p.value u x) *
        TauCeti.W1p.value w x) volume 0 1 := by
  have h1 : IntervalIntegrable
      (fun x ↦ ε ^ 2 * TauCeti.W1p.gradient u x * TauCeti.W1p.gradient w x) volume 0 1 := by
    simpa only [mul_assoc] using (ii_grad_mul u w).const_mul (ε ^ 2)
  have h2a : IntervalIntegrable
      (fun x ↦ (TauCeti.W1p.value u x) ^ 3 * TauCeti.W1p.value w x) volume 0 1 :=
    ii_memLp_top ((memLp_value_pow u 3).mul (memLp_value_top w))
  have h2b : IntervalIntegrable
      (fun x ↦ (1 / dt) * TauCeti.W1p.value u x * TauCeti.W1p.value w x) volume 0 1 := by
    simpa only [mul_assoc] using (ii_value_mul u w).const_mul (1 / dt)
  refine h1.add ((h2a.add h2b).congr_ae ?_)
  rw [Set.uIoc_of_le zero_le_one, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  exact Filter.Eventually.of_forall fun x ↦ by dsimp only; ring

/-- Single-step quadratic temporal error recurrence in Lemma 4.3:
for `η^{(m)} = u(·, t_m) - u^{(m)}` with homogeneous left trace `η^{(m)}(0) = 0` and
`0 < Δt_m ≤ 1 / 4`,
`‖η^{(m)}‖_{L²}² ≤ (1 + 6 Δt_m) ‖η^{(m-1)}‖_{L²}² + 2 Δt_m ‖R^{(m)}‖_{L²}²`. -/
theorem css_temporal_one_step {N : ℕ} {ε : ℝ} {u : ℝ → H1Unit} {u_css : Fin (N + 1) → H1Unit}
    {T : ℝ} (G : TimeGrid N T) (m : Fin N) (β : ℝ) {R : ℝ → ℝ}
    (hexact : isExactSolutionWeakStep ε u G m β R)
    (hcss : isCssWeakStep ε (u_css m.castSucc) (u_css m.succ) (G.dt m) β)
    (hbdry : h1Left (u (G.nodes m.succ) - u_css m.succ) = 0)
    (hdt4 : G.dt m ≤ 1 / 4) :
    l2NormSqUnit (u (G.nodes m.succ) - u_css m.succ) ≤
      (1 + 6 * G.dt m) * l2NormSqUnit (u (G.nodes m.castSucc) - u_css m.castSucc) +
        2 * G.dt m * (∫ x in (0 : ℝ)..1, (R x) ^ 2) := by
  let η₁ := u (G.nodes m.succ) - u_css m.succ
  let η₀ := u (G.nodes m.castSucc) - u_css m.castSucc
  let dt := G.dt m
  have hdt_pos : 0 < dt := G.dt_pos m
  have he1 := hexact.2 η₁ hbdry
  have he2 := hcss η₁ hbdry
  have hsub_eq :
      ∫ x in (0 : ℝ)..1,
        (ε ^ 2 * (TauCeti.W1p.gradient η₁ x) ^ 2 +
          ((TauCeti.W1p.value (u (G.nodes m.succ)) x) ^ 3 -
            (TauCeti.W1p.value (u_css m.succ) x) ^ 3) * TauCeti.W1p.value η₁ x +
          (1 / dt) * (TauCeti.W1p.value η₁ x) ^ 2) =
      (1 + 1 / dt) * (∫ x in (0 : ℝ)..1, TauCeti.W1p.value η₀ x * TauCeti.W1p.value η₁ x) +
        ∫ x in (0 : ℝ)..1, R x * TauCeti.W1p.value η₁ x := by
    have hdiff := congrArg₂ (· - ·) he1 he2
    rw [← intervalIntegral.integral_sub (ii_weak_lhs ε dt (u (G.nodes m.succ)) η₁)
      (ii_weak_lhs ε dt (u_css m.succ) η₁)] at hdiff
    have hL_ae : ∫ x in (0 : ℝ)..1,
        ((ε ^ 2 * TauCeti.W1p.gradient (u (G.nodes m.succ)) x * TauCeti.W1p.gradient η₁ x +
          ((TauCeti.W1p.value (u (G.nodes m.succ)) x) ^ 3 +
            (1 / dt) * TauCeti.W1p.value (u (G.nodes m.succ)) x) * TauCeti.W1p.value η₁ x) -
         (ε ^ 2 * TauCeti.W1p.gradient (u_css m.succ) x * TauCeti.W1p.gradient η₁ x +
          ((TauCeti.W1p.value (u_css m.succ) x) ^ 3 +
            (1 / dt) * TauCeti.W1p.value (u_css m.succ) x) * TauCeti.W1p.value η₁ x)) =
        ∫ x in (0 : ℝ)..1,
          (ε ^ 2 * (TauCeti.W1p.gradient η₁ x) ^ 2 +
            ((TauCeti.W1p.value (u (G.nodes m.succ)) x) ^ 3 -
              (TauCeti.W1p.value (u_css m.succ) x) ^ 3) * TauCeti.W1p.value η₁ x +
            (1 / dt) * (TauCeti.W1p.value η₁ x) ^ 2) := by
      refine iInt_congr_ae ((gradient_sub_ae (u (G.nodes m.succ)) (u_css m.succ)).mp <|
        (value_sub_ae (u (G.nodes m.succ)) (u_css m.succ)).mono fun x hv hg ↦ ?_)
      dsimp only [η₁] at hv hg ⊢; rw [hv, hg]; ring
    have hR_ae : (1 + 1 / dt) *
        (∫ x in (0 : ℝ)..1, TauCeti.W1p.value (u (G.nodes m.castSucc)) x * TauCeti.W1p.value η₁ x) -
        (1 + 1 / dt) *
        (∫ x in (0 : ℝ)..1, TauCeti.W1p.value (u_css m.castSucc) x * TauCeti.W1p.value η₁ x) =
        (1 + 1 / dt) * (∫ x in (0 : ℝ)..1, TauCeti.W1p.value η₀ x * TauCeti.W1p.value η₁ x) := by
      rw [← mul_sub, ← intervalIntegral.integral_sub
        (ii_value_mul (u (G.nodes m.castSucc)) η₁) (ii_value_mul (u_css m.castSucc) η₁)]
      congr 1
      refine iInt_congr_ae
        ((value_sub_ae (u (G.nodes m.castSucc)) (u_css m.castSucc)).mono fun x hv ↦ ?_)
      dsimp only [η₀] at hv ⊢; rw [hv]; ring
    linarith [hL_ae, hR_ae]
  have hlower : (1 / dt) * l2NormSqUnit η₁ ≤
      ∫ x in (0 : ℝ)..1,
        (ε ^ 2 * (TauCeti.W1p.gradient η₁ x) ^ 2 +
          ((TauCeti.W1p.value (u (G.nodes m.succ)) x) ^ 3 -
            (TauCeti.W1p.value (u_css m.succ) x) ^ 3) * TauCeti.W1p.value η₁ x +
          (1 / dt) * (TauCeti.W1p.value η₁ x) ^ 2) := by
    have iL : IntervalIntegrable (fun x ↦ (1 / dt) * (TauCeti.W1p.value η₁ x) ^ 2) volume 0 1 := by
      simpa only [sq] using (ii_value_mul η₁ η₁).const_mul (1 / dt)
    have iR : IntervalIntegrable (fun x ↦
        ε ^ 2 * (TauCeti.W1p.gradient η₁ x) ^ 2 +
          ((TauCeti.W1p.value (u (G.nodes m.succ)) x) ^ 3 -
            (TauCeti.W1p.value (u_css m.succ) x) ^ 3) * TauCeti.W1p.value η₁ x +
          (1 / dt) * (TauCeti.W1p.value η₁ x) ^ 2) volume 0 1 := by
      have hg : IntervalIntegrable
          (fun x ↦ ε ^ 2 * (TauCeti.W1p.gradient η₁ x) ^ 2) volume 0 1 := by
        refine ((ii_grad_mul η₁ η₁).const_mul (ε ^ 2)).congr_ae
          (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only; ring
      have hc : IntervalIntegrable (fun x ↦
          ((TauCeti.W1p.value (u (G.nodes m.succ)) x) ^ 3 -
            (TauCeti.W1p.value (u_css m.succ) x) ^ 3) * TauCeti.W1p.value η₁ x) volume 0 1 :=
        ii_memLp_top (((memLp_value_pow (u (G.nodes m.succ)) 3).sub
          (memLp_value_pow (u_css m.succ) 3)).mul (memLp_value_top η₁))
      exact (hg.add hc).add iL
    rw [l2NormSqUnit_def, ← intervalIntegral.integral_const_mul (1 / dt)]
    refine sub_nonneg.mp ?_
    rw [← intervalIntegral.integral_sub iR iL]
    refine iInt_nonneg ((value_sub_ae (u (G.nodes m.succ)) (u_css m.succ)).mono fun x hv ↦ ?_)
    have h1 : 0 ≤ ε ^ 2 * (TauCeti.W1p.gradient η₁ x) ^ 2 := by positivity
    have h2 : 0 ≤ ((TauCeti.W1p.value (u (G.nodes m.succ)) x) ^ 3 -
        (TauCeti.W1p.value (u_css m.succ) x) ^ 3) * TauCeti.W1p.value η₁ x := by
      dsimp only [η₁] at hv ⊢; rw [hv]; exact cubic_monotone_mul_sub_nonneg _ _
    linarith
  have hupper1 : ∫ x in (0 : ℝ)..1, TauCeti.W1p.value η₀ x * TauCeti.W1p.value η₁ x ≤
      (1 / 2 : ℝ) * l2NormSqUnit η₀ + (1 / 2 : ℝ) * l2NormSqUnit η₁ := by
    have i0 : IntervalIntegrable (fun x ↦ (TauCeti.W1p.value η₀ x) ^ 2) volume 0 1 := by
      simpa only [sq] using ii_value_mul η₀ η₀
    have i1 : IntervalIntegrable (fun x ↦ (TauCeti.W1p.value η₁ x) ^ 2) volume 0 1 := by
      simpa only [sq] using ii_value_mul η₁ η₁
    rw [l2NormSqUnit_def, l2NormSqUnit_def, ← intervalIntegral.integral_const_mul (1 / 2 : ℝ),
      ← intervalIntegral.integral_const_mul (1 / 2 : ℝ),
      ← intervalIntegral.integral_add (i0.const_mul (1 / 2 : ℝ)) (i1.const_mul (1 / 2 : ℝ))]
    refine sub_nonneg.mp ?_
    rw [← intervalIntegral.integral_sub
      ((i0.const_mul (1 / 2 : ℝ)).add (i1.const_mul (1 / 2 : ℝ))) (ii_value_mul η₀ η₁)]
    refine iInt_nonneg (Filter.Eventually.of_forall fun x ↦ ?_)
    nlinarith [sq_nonneg (TauCeti.W1p.value η₀ x - TauCeti.W1p.value η₁ x)]
  have hupper2 : ∫ x in (0 : ℝ)..1, R x * TauCeti.W1p.value η₁ x ≤
      (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, (R x) ^ 2) + (1 / 2 : ℝ) * l2NormSqUnit η₁ := by
    have iR2 : IntervalIntegrable (fun x ↦ (R x) ^ 2) volume 0 1 := by
      simpa only [Real.norm_eq_abs, sq_abs] using ii_Ioo hexact.1.integrable_sq
    have i1 : IntervalIntegrable (fun x ↦ (TauCeti.W1p.value η₁ x) ^ 2) volume 0 1 := by
      simpa only [sq] using ii_value_mul η₁ η₁
    rw [l2NormSqUnit_def, ← intervalIntegral.integral_const_mul (1 / 2 : ℝ),
      ← intervalIntegral.integral_const_mul (1 / 2 : ℝ),
      ← intervalIntegral.integral_add (iR2.const_mul (1 / 2 : ℝ)) (i1.const_mul (1 / 2 : ℝ))]
    refine sub_nonneg.mp ?_
    rw [← intervalIntegral.integral_sub
      ((iR2.const_mul (1 / 2 : ℝ)).add (i1.const_mul (1 / 2 : ℝ)))
      (ii_value_mul_l2 hexact.1 η₁)]
    refine iInt_nonneg (Filter.Eventually.of_forall fun x ↦ ?_)
    nlinarith [sq_nonneg (R x - TauCeti.W1p.value η₁ x)]
  have h1_nn : 0 ≤ 1 + 1 / dt := by positivity
  have hcomb : (1 / dt) * l2NormSqUnit η₁ ≤
      (1 + 1 / dt) * ((1 / 2 : ℝ) * l2NormSqUnit η₀ + (1 / 2 : ℝ) * l2NormSqUnit η₁) +
        ((1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, (R x) ^ 2) + (1 / 2 : ℝ) * l2NormSqUnit η₁) := by
    linarith [mul_le_mul_of_nonneg_left hupper1 h1_nn]
  have hmul_dt : (1 - 2 * dt) * l2NormSqUnit η₁ ≤
      (1 + dt) * l2NormSqUnit η₀ + dt * (∫ x in (0 : ℝ)..1, (R x) ^ 2) := by
    have h2dt := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ 2 * dt by positivity)
    have hid1 : 2 * dt * ((1 / dt) * l2NormSqUnit η₁) = 2 * l2NormSqUnit η₁ := by
      field_simp [hdt_pos.ne']
    have hid2 : 2 * dt * ((1 + 1 / dt) *
        ((1 / 2 : ℝ) * l2NormSqUnit η₀ + (1 / 2 : ℝ) * l2NormSqUnit η₁) +
        ((1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, (R x) ^ 2) + (1 / 2 : ℝ) * l2NormSqUnit η₁)) =
        (1 + dt) * l2NormSqUnit η₀ + (1 + 2 * dt) * l2NormSqUnit η₁ +
          dt * (∫ x in (0 : ℝ)..1, (R x) ^ 2) := by
      field_simp [hdt_pos.ne']; ring
    linarith
  have h1m2_pos : 0 < 1 - 2 * dt := by linarith
  have hdiv : l2NormSqUnit η₁ ≤
      ((1 + dt) / (1 - 2 * dt)) * l2NormSqUnit η₀ +
        (dt / (1 - 2 * dt)) * (∫ x in (0 : ℝ)..1, (R x) ^ 2) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ h1m2_pos]; linarith
  have iR2_nn : 0 ≤ ∫ x in (0 : ℝ)..1, (R x) ^ 2 :=
    iInt_nonneg (Filter.Eventually.of_forall fun x ↦ sq_nonneg (R x))
  calc l2NormSqUnit η₁
      ≤ ((1 + dt) / (1 - 2 * dt)) * l2NormSqUnit η₀ +
          (dt / (1 - 2 * dt)) * (∫ x in (0 : ℝ)..1, (R x) ^ 2) := hdiv
    _ ≤ (1 + 6 * dt) * l2NormSqUnit η₀ + (2 * dt) * (∫ x in (0 : ℝ)..1, (R x) ^ 2) :=
        add_le_add
          (mul_le_mul_of_nonneg_right (one_add_div_one_sub_two_le hdt_pos.le hdt4)
            (l2NormSqUnit_nonneg η₀))
          (mul_le_mul_of_nonneg_right (div_one_sub_two_le_two hdt_pos.le hdt4) iR2_nn)
    _ = (1 + 6 * dt) * l2NormSqUnit η₀ + 2 * dt * (∫ x in (0 : ℝ)..1, (R x) ^ 2) := by ring

/-- **Lemma 4.3**:
Assuming `Δt ≤ 1 / 4`, `u^{(0)} = u(·, 0)`, and truncation remainders bounded by
`‖R^{(m)}‖_{L²} ≤ Δt_m (M_{u_t} + (1 / 2) M_{u_{tt}})`, the continuous-in-space convex-splitting
scheme satisfies the first-order temporal error estimate
`‖u(·, T) - u^{(N)}‖_{L²} ≤ C_T Δt`. -/
theorem css_temporal_error_estimate {N : ℕ} [NeZero N] {T ε M_ut M_utt : ℝ}
    (hT : 0 ≤ T) (hMut : 0 ≤ M_ut) (hMutt : 0 ≤ M_utt)
    (G : TimeGrid N T) (hmax : G.maxDt ≤ 1 / 4)
    (u : ℝ → H1Unit) (u_css : Fin (N + 1) → H1Unit) (β : Fin N → ℝ)
    (R : Fin N → ℝ → ℝ)
    (hinit : u_css 0 = u (G.nodes 0))
    (hexact : ∀ m : Fin N, isExactSolutionWeakStep ε u G m (β m) (R m))
    (hcss : ∀ m : Fin N, isCssWeakStep ε (u_css m.castSucc) (u_css m.succ) (G.dt m) (β m))
    (hbdry : ∀ m : Fin N, h1Left (u (G.nodes m.succ) - u_css m.succ) = 0)
    (hrem : ∀ m : Fin N, ∫ x in (0 : ℝ)..1, (R m x) ^ 2 ≤
      (G.dt m * (M_ut + (1 / 2 : ℝ) * M_utt)) ^ 2) :
    l2NormUnit (u (G.nodes (Fin.last N)) - u_css (Fin.last N)) ≤
      cssTimeBoundConst T M_ut M_utt * G.maxDt := by
  let M_r := M_ut + (1 / 2 : ℝ) * M_utt
  have hMr_nn : 0 ≤ M_r := by dsimp only [M_r]; positivity
  have hnode_nn : ∀ k : Fin (N + 1), 0 ≤ G.nodes k := fun k ↦
    G.node_zero ▸ G.strictMono.monotone (Fin.zero_le k)
  have hind : ∀ k : Fin (N + 1),
      l2NormSqUnit (u (G.nodes k) - u_css k) ≤
        2 * Real.exp (6 * G.nodes k) * (M_r * G.maxDt) ^ 2 *
          ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < (k : ℕ)), G.dt i := by
    refine Fin.induction ?_ ?_
    · have hemp : Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < ((0 : Fin (N + 1)) : ℕ)) = ∅ := by
        ext i; simp
      rw [hemp, Finset.sum_empty, mul_zero, hinit, l2NormSqUnit_def]
      have hz : ∫ x in (0 : ℝ)..1,
          (TauCeti.W1p.value (u (G.nodes 0) - u (G.nodes 0)) x) ^ 2 = 0 := by
        trans ∫ _ in (0 : ℝ)..1, (0 : ℝ)
        · exact iInt_congr_ae ((value_sub_ae (u (G.nodes 0)) (u (G.nodes 0))).mono fun x hx ↦ by
            dsimp only at hx ⊢; rw [hx]; ring)
        · exact intervalIntegral.integral_zero
      exact hz.le
    · intro j ih
      have hstep := css_temporal_one_step G j (β j) (hexact j) (hcss j) (hbdry j)
        ((G.dt_le_maxDt j).trans hmax)
      have hR_bd : ∫ x in (0 : ℝ)..1, (R j x) ^ 2 ≤ (M_r * G.maxDt) ^ 2 :=
        (hrem j).trans (pow_le_pow_left₀ (mul_nonneg (G.dt_pos j).le hMr_nn)
          (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (G.dt_le_maxDt j) hMr_nn) 2)
      have h1_le : 1 + 6 * G.dt j ≤ Real.exp (6 * G.dt j) := by
        linarith [Real.add_one_le_exp (6 * G.dt j)]
      have hins : Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < (j.succ : ℕ)) =
          insert j (Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < (j.castSucc : ℕ))) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
          Fin.val_castSucc, Finset.mem_insert, Nat.lt_succ_iff_lt_or_eq, Fin.ext_iff]; tauto
      have hnot : j ∉ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < (j.castSucc : ℕ)) := by simp
      have hMR2_nn : 0 ≤ (M_r * G.maxDt) ^ 2 := sq_nonneg _
      have hexp_mul : Real.exp (6 * G.dt j) * Real.exp (6 * G.nodes j.castSucc) =
          Real.exp (6 * G.nodes j.succ) := by
        rw [← Real.exp_add]; congr 1; rw [TimeGrid.dt_def]; ring
      have hE_ge1 : 1 ≤ Real.exp (6 * G.nodes j.succ) :=
        Real.one_le_exp (mul_nonneg (by norm_num) (hnode_nn j.succ))
      calc l2NormSqUnit (u (G.nodes j.succ) - u_css j.succ)
          ≤ (1 + 6 * G.dt j) * l2NormSqUnit (u (G.nodes j.castSucc) - u_css j.castSucc) +
              2 * G.dt j * (∫ x in (0 : ℝ)..1, (R j x) ^ 2) := hstep
        _ ≤ Real.exp (6 * G.dt j) * (2 * Real.exp (6 * G.nodes j.castSucc) * (M_r * G.maxDt) ^ 2 *
              ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < (j.castSucc : ℕ)), G.dt i) +
              2 * G.dt j * (M_r * G.maxDt) ^ 2 :=
            add_le_add
              (mul_le_mul h1_le ih (l2NormSqUnit_nonneg _) (Real.exp_pos _).le)
              (mul_le_mul_of_nonneg_left hR_bd (by linarith [G.dt_pos j]))
        _ ≤ 2 * Real.exp (6 * G.nodes j.succ) * (M_r * G.maxDt) ^ 2 *
              (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < (j.castSucc : ℕ)), G.dt i) +
              2 * Real.exp (6 * G.nodes j.succ) * (M_r * G.maxDt) ^ 2 * G.dt j := by
            have h1 : Real.exp (6 * G.dt j) * (2 * Real.exp (6 * G.nodes j.castSucc) *
                (M_r * G.maxDt) ^ 2 *
                ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < (j.castSucc : ℕ)), G.dt i) =
                2 * Real.exp (6 * G.nodes j.succ) * (M_r * G.maxDt) ^ 2 *
                ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < (j.castSucc : ℕ)), G.dt i := by
              rw [← hexp_mul]; ring
            have h2 : 2 * G.dt j * (M_r * G.maxDt) ^ 2 ≤
                2 * Real.exp (6 * G.nodes j.succ) * (M_r * G.maxDt) ^ 2 * G.dt j := by
              have hnonneg : 0 ≤ 2 * G.dt j * (M_r * G.maxDt) ^ 2 :=
                mul_nonneg (mul_nonneg zero_le_two (G.dt_pos j).le) (sq_nonneg _)
              have hle2 := mul_le_mul_of_nonneg_left hE_ge1 hnonneg
              linarith [show 2 * G.dt j * (M_r * G.maxDt) ^ 2 * Real.exp (6 * G.nodes j.succ) =
                2 * Real.exp (6 * G.nodes j.succ) * (M_r * G.maxDt) ^ 2 * G.dt j by ring]
            linarith
        _ = 2 * Real.exp (6 * G.nodes j.succ) * (M_r * G.maxDt) ^ 2 *
              ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < (j.succ : ℕ)), G.dt i := by
            rw [hins, Finset.sum_insert hnot]; ring
  have hlast := hind (Fin.last N)
  have hall : Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < ((Fin.last N : Fin (N + 1)) : ℕ)) =
      Finset.univ := by ext i; simp
  rw [hall, G.sum_dt_eq] at hlast
  have hlast' : l2NormSqUnit (u (G.nodes (Fin.last N)) - u_css (Fin.last N)) ≤
      2 * Real.exp (6 * T) * (M_r * G.maxDt) ^ 2 * T := by
    have heqT : 2 * Real.exp (6 * G.nodes (Fin.last N)) * (M_r * G.maxDt) ^ 2 * T =
        2 * Real.exp (6 * T) * (M_r * G.maxDt) ^ 2 * T := by rw [G.node_last]
    linarith
  rw [l2NormUnit_def, cssTimeBoundConst_def]
  have hrhs_eq : Real.sqrt (2 * T) * Real.exp (3 * T) * M_r * G.maxDt =
      Real.sqrt (2 * Real.exp (6 * T) * (M_r * G.maxDt) ^ 2 * T) := by
    have hE_sq : Real.exp (6 * T) = (Real.exp (3 * T)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hMR_prod_nn : 0 ≤ Real.exp (3 * T) * (M_r * G.maxDt) :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg hMr_nn G.maxDt_pos.le)
    rw [hE_sq, show 2 * (Real.exp (3 * T)) ^ 2 * (M_r * G.maxDt) ^ 2 * T =
        (2 * T) * (Real.exp (3 * T) * (M_r * G.maxDt)) ^ 2 by ring,
      Real.sqrt_mul (by linarith) ((Real.exp (3 * T) * (M_r * G.maxDt)) ^ 2),
      Real.sqrt_sq hMR_prod_nn]
    ring
  rw [hrhs_eq]
  exact Real.sqrt_le_sqrt hlast'

/-! ### 3. Lemma 4.4 and Theorem 4.5: Spatial and Full Error Bounds for CSSR -/

/-- Best shallow Ritz approximation error `\label{onesteperror}`
`ϱ_{n, m} = inf_{v ∈ M_n^α(I)} E(ū^{(m)} - v; ε², 1, 1 / Δt_m)` at step `m`. -/
def cssrBestApproxError (ε dt : ℝ) (uBar : H1Unit) (n : ℕ) (α : ℝ) : ℝ :=
  sInf {e : ℝ | ∃ v ∈ shallowReLUDirichletSet n α,
    e = ceaError (fun _ ↦ ε ^ 2) (fun _ ↦ 1) (fun _ ↦ 1 / dt) uBar (uBar - v)}
/-- Definitional unfolding of `cssrBestApproxError`. -/
theorem cssrBestApproxError_def (ε dt : ℝ) (uBar : H1Unit) (n : ℕ) (α : ℝ) :
    cssrBestApproxError ε dt uBar n α =
      sInf {e : ℝ | ∃ v ∈ shallowReLUDirichletSet n α,
        e = ceaError (fun _ ↦ ε ^ 2) (fun _ ↦ 1) (fun _ ↦ 1 / dt) uBar (uBar - v)} := by rfl

/-- Nonnegativity of `cssrBestApproxError` since `shallowReLUDirichletSet n α` is nonempty and
every `ceaError` value is nonnegative. -/
theorem cssrBestApproxError_nonneg (ε dt : ℝ) (uBar : H1Unit) (n : ℕ) (α : ℝ) :
    0 ≤ cssrBestApproxError ε dt uBar n α := by
  rw [cssrBestApproxError_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨v, _, rfl⟩
  exact ceaError_nonneg _ _ _ _ _

/-- Auxiliary perturbation bound in Lemma 4.4: for `u^{(m)}` and
`ū^{(m)}` solving the continuous CSS problem with right-hand sides `u^{(m-1)}` and `u_n^{(m-1)}`,
`‖u^{(m)} - ū^{(m)}‖_{L²} ≤ (1 + Δt_m) ‖u^{(m-1)} - u_n^{(m-1)}‖_{L²}`. -/
theorem cssr_aux_perturbation_bound {ε dt β : ℝ} (hdt : 0 < dt)
    {u_prev u_n_prev u_curr uBar : H1Unit}
    (hcss : isCssWeakStep ε u_prev u_curr dt β)
    (hbar : isCssWeakStep ε u_n_prev uBar dt β)
    (hbdry : h1Left (u_curr - uBar) = 0) :
    l2NormUnit (u_curr - uBar) ≤ (1 + dt) * l2NormUnit (u_prev - u_n_prev) := by
  let ξ := u_curr - uBar
  let e₀ := u_prev - u_n_prev
  have he1 := hcss ξ hbdry
  have he2 := hbar ξ hbdry
  have hdiff := congrArg₂ (· - ·) he1 he2
  rw [← intervalIntegral.integral_sub
    (ii_weak_lhs ε dt u_curr ξ) (ii_weak_lhs ε dt uBar ξ)] at hdiff
  have hL_ae : ∫ x in (0 : ℝ)..1,
      ((ε ^ 2 * TauCeti.W1p.gradient u_curr x * TauCeti.W1p.gradient ξ x +
        ((TauCeti.W1p.value u_curr x) ^ 3 + (1 / dt) * TauCeti.W1p.value u_curr x) *
          TauCeti.W1p.value ξ x) -
       (ε ^ 2 * TauCeti.W1p.gradient uBar x * TauCeti.W1p.gradient ξ x +
        ((TauCeti.W1p.value uBar x) ^ 3 + (1 / dt) * TauCeti.W1p.value uBar x) *
          TauCeti.W1p.value ξ x)) =
      ∫ x in (0 : ℝ)..1,
        (ε ^ 2 * (TauCeti.W1p.gradient ξ x) ^ 2 +
          ((TauCeti.W1p.value u_curr x) ^ 3 - (TauCeti.W1p.value uBar x) ^ 3) *
            TauCeti.W1p.value ξ x +
          (1 / dt) * (TauCeti.W1p.value ξ x) ^ 2) := by
    refine iInt_congr_ae ((gradient_sub_ae u_curr uBar).mp <|
      (value_sub_ae u_curr uBar).mono fun x hv hg ↦ ?_)
    dsimp only [ξ] at hv hg ⊢; rw [hv, hg]; ring
  have hR_ae : (1 + 1 / dt) *
      (∫ x in (0 : ℝ)..1, TauCeti.W1p.value u_prev x * TauCeti.W1p.value ξ x) -
      (1 + 1 / dt) *
      (∫ x in (0 : ℝ)..1, TauCeti.W1p.value u_n_prev x * TauCeti.W1p.value ξ x) =
      (1 + 1 / dt) * (∫ x in (0 : ℝ)..1, TauCeti.W1p.value e₀ x * TauCeti.W1p.value ξ x) := by
    rw [← mul_sub, ← intervalIntegral.integral_sub
      (ii_value_mul u_prev ξ) (ii_value_mul u_n_prev ξ)]
    congr 1
    refine iInt_congr_ae ((value_sub_ae u_prev u_n_prev).mono fun x hv ↦ ?_)
    dsimp only [e₀] at hv ⊢; rw [hv]; ring
  have hlower : (1 / dt) * l2NormSqUnit ξ ≤
      ∫ x in (0 : ℝ)..1,
        (ε ^ 2 * (TauCeti.W1p.gradient ξ x) ^ 2 +
          ((TauCeti.W1p.value u_curr x) ^ 3 - (TauCeti.W1p.value uBar x) ^ 3) *
            TauCeti.W1p.value ξ x +
          (1 / dt) * (TauCeti.W1p.value ξ x) ^ 2) := by
    have iL : IntervalIntegrable (fun x ↦ (1 / dt) * (TauCeti.W1p.value ξ x) ^ 2) volume 0 1 := by
      simpa only [sq] using (ii_value_mul ξ ξ).const_mul (1 / dt)
    have iR : IntervalIntegrable (fun x ↦
        ε ^ 2 * (TauCeti.W1p.gradient ξ x) ^ 2 +
          ((TauCeti.W1p.value u_curr x) ^ 3 - (TauCeti.W1p.value uBar x) ^ 3) *
            TauCeti.W1p.value ξ x +
          (1 / dt) * (TauCeti.W1p.value ξ x) ^ 2) volume 0 1 := by
      have hg : IntervalIntegrable
          (fun x ↦ ε ^ 2 * (TauCeti.W1p.gradient ξ x) ^ 2) volume 0 1 := by
        refine ((ii_grad_mul ξ ξ).const_mul (ε ^ 2)).congr_ae
          (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only; ring
      have hc : IntervalIntegrable (fun x ↦
          ((TauCeti.W1p.value u_curr x) ^ 3 - (TauCeti.W1p.value uBar x) ^ 3) *
            TauCeti.W1p.value ξ x) volume 0 1 :=
        ii_memLp_top (((memLp_value_pow u_curr 3).sub (memLp_value_pow uBar 3)).mul
          (memLp_value_top ξ))
      exact (hg.add hc).add iL
    rw [l2NormSqUnit_def, ← intervalIntegral.integral_const_mul (1 / dt)]
    refine sub_nonneg.mp ?_
    rw [← intervalIntegral.integral_sub iR iL]
    refine iInt_nonneg ((value_sub_ae u_curr uBar).mono fun x hv ↦ ?_)
    have h1 : 0 ≤ ε ^ 2 * (TauCeti.W1p.gradient ξ x) ^ 2 := by positivity
    have h2 : 0 ≤ ((TauCeti.W1p.value u_curr x) ^ 3 - (TauCeti.W1p.value uBar x) ^ 3) *
        TauCeti.W1p.value ξ x := by
      dsimp only [ξ] at hv ⊢; rw [hv]; exact cubic_monotone_mul_sub_nonneg _ _
    linarith
  have hcs := integral_value_inner_le_l2 e₀ ξ
  have h1_nn : 0 ≤ 1 + 1 / dt := by positivity
  have hsq_bd : (1 / dt) * (l2NormUnit ξ) ^ 2 ≤
      (1 + 1 / dt) * (l2NormUnit e₀ * l2NormUnit ξ) := by
    have hsq_eq : (l2NormUnit ξ) ^ 2 = l2NormSqUnit ξ :=
      Real.sq_sqrt (l2NormSqUnit_nonneg ξ)
    rw [hsq_eq]
    nlinarith [mul_le_mul_of_nonneg_left hcs h1_nn]
  have hmul_dt : (l2NormUnit ξ) ^ 2 ≤ ((1 + dt) * l2NormUnit e₀) * l2NormUnit ξ := by
    have hdt_mul := mul_le_mul_of_nonneg_left hsq_bd hdt.le
    have hid1 : dt * ((1 / dt) * (l2NormUnit ξ) ^ 2) = (l2NormUnit ξ) ^ 2 := by
      field_simp [hdt.ne']
    have hid2 : dt * ((1 + 1 / dt) * (l2NormUnit e₀ * l2NormUnit ξ)) =
        ((1 + dt) * l2NormUnit e₀) * l2NormUnit ξ := by
      field_simp [hdt.ne']; ring
    linarith
  by_cases hξ0 : l2NormUnit ξ = 0
  · rw [hξ0]; exact mul_nonneg (by positivity) (l2NormUnit_nonneg e₀)
  · have hξ_pos : 0 < l2NormUnit ξ := lt_of_le_of_ne (l2NormUnit_nonneg ξ) (Ne.symm hξ0)
    have hsq2 : (l2NormUnit ξ) ^ 2 = l2NormUnit ξ * l2NormUnit ξ := sq _
    exact le_of_mul_le_mul_right (by linarith) hξ_pos

/-- **Lemma 4.4, part 1**:
At each step `m`, the discrete CSSR approximation `u_n^{(m)}` satisfies
`‖u^{(m)} - u_n^{(m)}‖_{L²} ≤ (1 + Δt_m) ‖u^{(m-1)} - u_n^{(m-1)}‖_{L²} + √(Δt_m) ϱ_{n, m}`. -/
theorem cssr_one_step_error_estimate {n : ℕ} {ε dt α β : ℝ} (hdt : 0 < dt)
    {u_prev u_n_prev u_curr uBar u_n_curr : H1Unit}
    (hcss : isCssWeakStep ε u_prev u_curr dt β)
    (hbar_min : isCssStepMinimizer ε dt α β u_n_prev uBar)
    (hcssr_min : isCssrStepMinimizer n ε dt α β u_n_prev u_n_curr)
    (hcurr_bc : h1Left u_curr = α) :
    l2NormUnit (u_curr - u_n_curr) ≤
      (1 + dt) * l2NormUnit (u_prev - u_n_prev) +
        Real.sqrt dt * cssrBestApproxError ε dt uBar n α := by
  have hbar_weak := isCssWeakStep_of_isCssStepMinimizer hbar_min
  rw [isCssStepMinimizer_iff] at hbar_min
  have hbdry : h1Left (u_curr - uBar) = 0 := by
    rw [h1Left_sub, hcurr_bc, hbar_min.1, sub_self]
  have hpert := cssr_aux_perturbation_bound hdt hcss hbar_weak hbdry
  have hspatial_inf : l2NormUnit (uBar - u_n_curr) ≤
      Real.sqrt dt * cssrBestApproxError ε dt uBar n α := by
    have hle_energy : l2NormUnit (uBar - u_n_curr) ≤
        Real.sqrt dt * weightedH1Norm (fun _ ↦ ε ^ 2) (fun _ ↦ 1 / dt) (uBar - u_n_curr) := by
      have hsq : l2NormSqUnit (uBar - u_n_curr) ≤
          dt * weightedH1NormSq (fun _ ↦ ε ^ 2) (fun _ ↦ 1 / dt) (uBar - u_n_curr) := by
        rw [l2NormSqUnit_def, weightedH1NormSq_def, ← intervalIntegral.integral_const_mul dt]
        have iL : IntervalIntegrable (fun x ↦ (TauCeti.W1p.value (uBar - u_n_curr) x) ^ 2)
            volume 0 1 := by
          simpa only [sq] using ii_value_mul (uBar - u_n_curr) (uBar - u_n_curr)
        have iR : IntervalIntegrable (fun x ↦ dt *
            (ε ^ 2 * (TauCeti.W1p.gradient (uBar - u_n_curr) x) ^ 2 +
              (1 / dt) * (TauCeti.W1p.value (uBar - u_n_curr) x) ^ 2)) volume 0 1 := by
          have hg : IntervalIntegrable
              (fun x ↦ ε ^ 2 * (TauCeti.W1p.gradient (uBar - u_n_curr) x) ^ 2) volume 0 1 := by
            refine ((ii_grad_mul (uBar - u_n_curr) (uBar - u_n_curr)).const_mul (ε ^ 2)).congr_ae
              (Filter.Eventually.of_forall fun x ↦ ?_)
            dsimp only; ring
          have hv : IntervalIntegrable
              (fun x ↦ (1 / dt) * (TauCeti.W1p.value (uBar - u_n_curr) x) ^ 2) volume 0 1 :=
            iL.const_mul (1 / dt)
          exact (hg.add hv).const_mul dt
        refine sub_nonneg.mp ?_
        rw [← intervalIntegral.integral_sub iR iL]
        refine iInt_nonneg (Filter.Eventually.of_forall fun x ↦ ?_)
        have h1 : 0 ≤ dt * (ε ^ 2 * (TauCeti.W1p.gradient (uBar - u_n_curr) x) ^ 2) := by
          positivity
        have h2 : dt * ((1 / dt) * (TauCeti.W1p.value (uBar - u_n_curr) x) ^ 2) =
            (TauCeti.W1p.value (uBar - u_n_curr) x) ^ 2 := by field_simp [hdt.ne']
        linarith
      rw [l2NormUnit_def, weightedH1Norm_def, ← Real.sqrt_mul hdt.le]
      exact Real.sqrt_le_sqrt hsq
    have hcea : weightedH1Norm (fun _ ↦ ε ^ 2) (fun _ ↦ 1 / dt) (uBar - u_n_curr) ≤
        cssrBestApproxError ε dt uBar n α :=
      shallowRitz_error_estimate (memLp_const _) (memLp_const _) (memLp_const _)
        (((memLp_value_top u_n_prev).const_mul (1 + 1 / dt)).integrable le_top)
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg ε)
        (Filter.Eventually.of_forall fun _ ↦ zero_le_one)
        (Filter.Eventually.of_forall fun _ ↦ one_div_nonneg.mpr hdt.le)
        ((isCssStepMinimizer_iff _ _ _ _ _ _).mpr hbar_min) hcssr_min
    exact hle_energy.trans (mul_le_mul_of_nonneg_left hcea (Real.sqrt_nonneg dt))
  calc l2NormUnit (u_curr - u_n_curr)
      ≤ l2NormUnit (u_curr - uBar) + l2NormUnit (uBar - u_n_curr) :=
        l2NormUnit_sub_triangle u_curr uBar u_n_curr
    _ ≤ (1 + dt) * l2NormUnit (u_prev - u_n_prev) +
          Real.sqrt dt * cssrBestApproxError ε dt uBar n α :=
        add_le_add hpert hspatial_inf

/-- **Lemma 4.4, part 2**:
Applying the single-step bound successively over `m = 1, ..., N` gives
`‖u^{(N)} - u_n^{(N)}‖_{L²} ≤ e^T ‖u₀ - u_n^{(0)}‖_{L²}`
`  + ∑_{m=1}^N e^{T - t_m} √(Δt_m) ϱ_{n, m}`. -/
theorem cssr_final_step_error_estimate {N n : ℕ} {T ε : ℝ}
    (G : TimeGrid N T)
    (u_css : Fin (N + 1) → H1Unit) (u_n : Fin (N + 1) → H1Unit)
    (uBar : Fin N → H1Unit) (α β : Fin N → ℝ)
    (hcss : ∀ m : Fin N, isCssWeakStep ε (u_css m.castSucc) (u_css m.succ) (G.dt m) (β m))
    (hbar_min : ∀ m : Fin N, isCssStepMinimizer ε (G.dt m) (α m) (β m) (u_n m.castSucc) (uBar m))
    (hcssr_min : ∀ m : Fin N,
      isCssrStepMinimizer n ε (G.dt m) (α m) (β m) (u_n m.castSucc) (u_n m.succ))
    (hcurr_bc : ∀ m : Fin N, h1Left (u_css m.succ) = α m) :
    l2NormUnit (u_css (Fin.last N) - u_n (Fin.last N)) ≤
      Real.exp T * l2NormUnit (u_css 0 - u_n 0) +
        ∑ m : Fin N, Real.exp (T - G.nodes m.succ) * Real.sqrt (G.dt m) *
          cssrBestApproxError ε (G.dt m) (uBar m) n (α m) := by
  have hind : ∀ k : Fin (N + 1),
      l2NormUnit (u_css k - u_n k) ≤
        Real.exp (G.nodes k) * l2NormUnit (u_css 0 - u_n 0) +
          ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ (m : ℕ) < (k : ℕ)),
            Real.exp (G.nodes k - G.nodes m.succ) * Real.sqrt (G.dt m) *
              cssrBestApproxError ε (G.dt m) (uBar m) n (α m) := by
    refine Fin.induction ?_ ?_
    · have hemp : Finset.univ.filter (fun m : Fin N ↦ (m : ℕ) < ((0 : Fin (N + 1)) : ℕ)) = ∅ := by
        ext m; simp
      rw [hemp, Finset.sum_empty, G.node_zero, Real.exp_zero, one_mul, add_zero]
    · intro j ih
      have hstep := cssr_one_step_error_estimate (G.dt_pos j) (hcss j) (hbar_min j)
        (hcssr_min j) (hcurr_bc j)
      have hdt_nn : 0 ≤ G.dt j := (G.dt_pos j).le
      have h1_le : 1 + G.dt j ≤ Real.exp (G.dt j) := by linarith [Real.add_one_le_exp (G.dt j)]
      have hins : Finset.univ.filter (fun m : Fin N ↦ (m : ℕ) < (j.succ : ℕ)) =
          insert j (Finset.univ.filter (fun m : Fin N ↦ (m : ℕ) < (j.castSucc : ℕ))) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
          Fin.val_castSucc, Finset.mem_insert, Nat.lt_succ_iff_lt_or_eq, Fin.ext_iff]; tauto
      have hnot : j ∉ Finset.univ.filter (fun m : Fin N ↦ (m : ℕ) < (j.castSucc : ℕ)) := by simp
      have hmul_ih : (1 + G.dt j) * l2NormUnit (u_css j.castSucc - u_n j.castSucc) ≤
          Real.exp (G.nodes j.succ) * l2NormUnit (u_css 0 - u_n 0) +
            ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ (m : ℕ) < (j.castSucc : ℕ)),
              Real.exp (G.nodes j.succ - G.nodes m.succ) * Real.sqrt (G.dt m) *
                cssrBestApproxError ε (G.dt m) (uBar m) n (α m) := by
        have h1 : (1 + G.dt j) * l2NormUnit (u_css j.castSucc - u_n j.castSucc) ≤
            Real.exp (G.dt j) *
              (Real.exp (G.nodes j.castSucc) * l2NormUnit (u_css 0 - u_n 0) +
                ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ (m : ℕ) < (j.castSucc : ℕ)),
                  Real.exp (G.nodes j.castSucc - G.nodes m.succ) * Real.sqrt (G.dt m) *
                    cssrBestApproxError ε (G.dt m) (uBar m) n (α m)) :=
          mul_le_mul h1_le ih (l2NormUnit_nonneg _) (Real.exp_pos _).le
        rw [mul_add, ← mul_assoc, ← Real.exp_add, Finset.mul_sum] at h1
        have hnode : G.dt j + G.nodes j.castSucc = G.nodes j.succ := by
          rw [TimeGrid.dt_def]; ring
        rw [hnode] at h1
        refine h1.trans_eq (congrArg _ (Finset.sum_congr rfl fun m _ ↦ ?_))
        rw [← mul_assoc, ← mul_assoc, ← Real.exp_add]
        have hnode2 : G.dt j + (G.nodes j.castSucc - G.nodes m.succ) =
            G.nodes j.succ - G.nodes m.succ := by rw [TimeGrid.dt_def]; ring
        rw [hnode2]
      calc l2NormUnit (u_css j.succ - u_n j.succ)
          ≤ (1 + G.dt j) * l2NormUnit (u_css j.castSucc - u_n j.castSucc) +
              Real.sqrt (G.dt j) * cssrBestApproxError ε (G.dt j) (uBar j) n (α j) := hstep
        _ ≤ Real.exp (G.nodes j.succ) * l2NormUnit (u_css 0 - u_n 0) +
              ((∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ (m : ℕ) < (j.castSucc : ℕ)),
                Real.exp (G.nodes j.succ - G.nodes m.succ) * Real.sqrt (G.dt m) *
                  cssrBestApproxError ε (G.dt m) (uBar m) n (α m)) +
                Real.exp (G.nodes j.succ - G.nodes j.succ) * Real.sqrt (G.dt j) *
                  cssrBestApproxError ε (G.dt j) (uBar j) n (α j)) := by
            rw [sub_self, Real.exp_zero, one_mul]; linarith
        _ = Real.exp (G.nodes j.succ) * l2NormUnit (u_css 0 - u_n 0) +
              ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ (m : ℕ) < (j.succ : ℕ)),
                Real.exp (G.nodes j.succ - G.nodes m.succ) * Real.sqrt (G.dt m) *
                  cssrBestApproxError ε (G.dt m) (uBar m) n (α m) := by
            rw [hins, Finset.sum_insert hnot]; ring
  have hlast := hind (Fin.last N)
  have hall : Finset.univ.filter (fun m : Fin N ↦ (m : ℕ) < ((Fin.last N : Fin (N + 1)) : ℕ)) =
      Finset.univ := by ext m; simp
  rwa [hall, G.node_last] at hlast

/-- **Theorem 4.5**:
Full a priori error estimate of the convex-splitting shallow Ritz method at final time `T`:
`‖u(·, T) - u_n^{(N)}‖_{L²} ≤ C_T Δt + e^T ‖u₀ - u_n^{(0)}‖_{L²}
  + ∑_{m=1}^N e^{T - t_m} √(Δt_m) ϱ_{n, m}`. -/
theorem cssr_full_error_estimate {N n : ℕ} [NeZero N] {T ε M_ut M_utt : ℝ}
    (hT : 0 ≤ T) (hMut : 0 ≤ M_ut) (hMutt : 0 ≤ M_utt)
    (G : TimeGrid N T) (hmax : G.maxDt ≤ 1 / 4)
    (u : ℝ → H1Unit) (u_css : Fin (N + 1) → H1Unit) (u_n : Fin (N + 1) → H1Unit)
    (uBar : Fin N → H1Unit) (α β : Fin N → ℝ) (R : Fin N → ℝ → ℝ)
    (hinit : u_css 0 = u (G.nodes 0))
    (hexact : ∀ m : Fin N, isExactSolutionWeakStep ε u G m (β m) (R m))
    (hcss : ∀ m : Fin N, isCssWeakStep ε (u_css m.castSucc) (u_css m.succ) (G.dt m) (β m))
    (hbdry : ∀ m : Fin N, h1Left (u (G.nodes m.succ) - u_css m.succ) = 0)
    (hrem : ∀ m : Fin N, ∫ x in (0 : ℝ)..1, (R m x) ^ 2 ≤
      (G.dt m * (M_ut + (1 / 2 : ℝ) * M_utt)) ^ 2)
    (hbar_min : ∀ m : Fin N, isCssStepMinimizer ε (G.dt m) (α m) (β m) (u_n m.castSucc) (uBar m))
    (hcssr_min : ∀ m : Fin N,
      isCssrStepMinimizer n ε (G.dt m) (α m) (β m) (u_n m.castSucc) (u_n m.succ))
    (hcurr_bc : ∀ m : Fin N, h1Left (u_css m.succ) = α m) :
    l2NormUnit (u (G.nodes (Fin.last N)) - u_n (Fin.last N)) ≤
      cssTimeBoundConst T M_ut M_utt * G.maxDt +
        Real.exp T * l2NormUnit (u (G.nodes 0) - u_n 0) +
        ∑ m : Fin N, Real.exp (T - G.nodes m.succ) * Real.sqrt (G.dt m) *
          cssrBestApproxError ε (G.dt m) (uBar m) n (α m) := by
  have h1 := css_temporal_error_estimate hT hMut hMutt G hmax u u_css β R hinit hexact hcss
    hbdry hrem
  have h2 := cssr_final_step_error_estimate G u_css u_n uBar α β hcss hbar_min hcssr_min
    hcurr_bc
  rw [hinit] at h2
  calc l2NormUnit (u (G.nodes (Fin.last N)) - u_n (Fin.last N))
      ≤ l2NormUnit (u (G.nodes (Fin.last N)) - u_css (Fin.last N)) +
          l2NormUnit (u_css (Fin.last N) - u_n (Fin.last N)) :=
        l2NormUnit_sub_triangle _ _ _
    _ ≤ cssTimeBoundConst T M_ut M_utt * G.maxDt +
          (Real.exp T * l2NormUnit (u (G.nodes 0) - u_n 0) +
            ∑ m : Fin N, Real.exp (T - G.nodes m.succ) * Real.sqrt (G.dt m) *
              cssrBestApproxError ε (G.dt m) (uBar m) n (α m)) := add_le_add h1 h2
    _ = cssTimeBoundConst T M_ut M_utt * G.maxDt +
          Real.exp T * l2NormUnit (u (G.nodes 0) - u_n 0) +
          ∑ m : Fin N, Real.exp (T - G.nodes m.succ) * Real.sqrt (G.dt m) *
            cssrBestApproxError ε (G.dt m) (uBar m) n (α m) := by ring

/-! ### 4. Joint Non-Vacuity Witness for Theorem 4.5 -/

/-- Joint intended-domain non-vacuity witness for Theorem 4.5 (`cssr_full_error_estimate`) on
the uniform temporal grid `N = 1`, `T = 1 / 4` (`Δt = 1 / 4`) and the stable equilibrium
`u(·, t) ≡ u^{(m)} ≡ u_n^{(m)} ≡ 1 ∈ M_n^1(I)` with `ε = 1`, `β = 0`, `R ≡ 0`. -/
theorem cssr_error_witness_exists (n : ℕ) :
    ∃ (G : TimeGrid 1 (1 / 4 : ℝ)) (u : ℝ → H1Unit) (u_css u_n : Fin 2 → H1Unit)
      (uBar : Fin 1 → H1Unit) (α β : Fin 1 → ℝ) (R : Fin 1 → ℝ → ℝ),
      G.maxDt ≤ 1 / 4 ∧
      u_css 0 = u (G.nodes 0) ∧
      (∀ m : Fin 1, isExactSolutionWeakStep 1 u G m (β m) (R m)) ∧
      (∀ m : Fin 1, isCssWeakStep 1 (u_css m.castSucc) (u_css m.succ) (G.dt m) (β m)) ∧
      (∀ m : Fin 1, h1Left (u (G.nodes m.succ) - u_css m.succ) = 0) ∧
      (∀ m : Fin 1, ∫ x in (0 : ℝ)..1, (R m x) ^ 2 ≤
        (G.dt m * (0 + (1 / 2 : ℝ) * 0)) ^ 2) ∧
      (∀ m : Fin 1, isCssStepMinimizer 1 (G.dt m) (α m) (β m) (u_n m.castSucc) (uBar m)) ∧
      (∀ m : Fin 1,
        isCssrStepMinimizer n 1 (G.dt m) (α m) (β m) (u_n m.castSucc) (u_n m.succ)) ∧
      (∀ m : Fin 1, h1Left (u_css m.succ) = α m) := by
  let G : TimeGrid 1 (1 / 4 : ℝ) := uniformTimeGrid Nat.one_pos (by norm_num)
  let b : Fin n → ℝ := fun i ↦ FreeKnotSpline.uniformKnots 0 1 n i.castSucc.succ
  let u1 : H1Unit := shallowReLUH1 (mkKnotVec b) (mkCoeffVec 1 0)
  have hsub : Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1 := by
    have hb_eq : mkKnotVec b = FreeKnotSpline.uniformKnots 0 1 n := by
      ext k
      obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ k
      · exact (mkKnotVec_zero b).trans (FreeKnotSpline.uniformKnots_zero 0 1 n).symm
      · obtain ⟨i, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last j
        · exact mkKnotVec_interior b i
        · rw [Fin.succ_last]
          exact (mkKnotVec_last b).trans (FreeKnotSpline.uniformKnots_last 0 1 n).symm
    exact hb_eq ▸ FreeKnotSpline.isStrictIntervalSubdivision_uniformKnots zero_lt_one n
  have hu1_mem : u1 ∈ shallowReLUDirichletSet n 1 :=
    mem_shallowReLUDirichletSet_iff.mpr ⟨b, 0, hsub, rfl⟩
  have hu1_bc : h1Left u1 = 1 := shallowReLUDirichletSet_subset_dirichlet n 1 hu1_mem
  have hexp : ∀ x, FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec 1 0) x = 1 :=
    fun x ↦ by
      rw [FreeKnotSpline.reluExpansion_eq_add_sum, mkCoeffVec_zero]
      simp [mkCoeffVec_succ]
  have hu1_val : (TauCeti.W1p.value u1 : ℝ → ℝ) =ᵐ[μ₀] fun _ ↦ 1 := by
    filter_upwards [value_ae_eq_shallowReLUH1 (mkKnotVec b) (mkCoeffVec 1 0)] with x hx
    rw [hx, hexp]
  have hu1_grad : (TauCeti.W1p.gradient u1 : ℝ → ℝ) =ᵐ[μ₀] fun _ ↦ 0 := by
    filter_upwards [gradient_ae_eq_deriv_shallowReLUH1 (mkKnotVec b) (mkCoeffVec 1 0)] with x hx
    have heq : FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec 1 0) = fun _ ↦ (1 : ℝ) :=
      funext hexp
    rw [hx, heq, deriv_const']
  have hmax : G.maxDt ≤ 1 / 4 := by
    rw [TimeGrid.maxDt_def, Finset.sup'_le_iff]
    intro m _; fin_cases m
    rw [TimeGrid.dt_def]
    have h0 : G.nodes (0 : Fin 1).castSucc = 0 := G.node_zero
    have h1 : G.nodes (0 : Fin 1).succ = 1 / 4 := G.node_last
    change G.nodes (0 : Fin 1).succ - G.nodes (0 : Fin 1).castSucc ≤ 1 / 4
    linarith
  have hmin1 : ∀ m : Fin 1, isCssStepMinimizer 1 (G.dt m) 1 0 u1 u1 := fun m ↦ by
    have hdt_pos := G.dt_pos m
    rw [isCssStepMinimizer_iff]
    refine ⟨hu1_bc, fun v _ ↦ ?_⟩
    have hE0 : glEnergy 1 u1 = 0 := by
      rw [glEnergy_def]
      have hg0 : ∫ x in (0 : ℝ)..1, (1 : ℝ) ^ 2 * (TauCeti.W1p.gradient u1 x) ^ 2 = 0 := by
        trans ∫ _ in (0 : ℝ)..1, (0 : ℝ)
        · exact iInt_congr_ae <| hu1_grad.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]; ring
        · exact intervalIntegral.integral_zero
      have hf0 : ∫ x in (0 : ℝ)..1, doubleWell (TauCeti.W1p.value u1 x) = 0 := by
        trans ∫ _ in (0 : ℝ)..1, (0 : ℝ)
        · exact iInt_congr_ae <| hu1_val.mono fun x hx ↦ by
            dsimp only at hx ⊢; rw [hx, doubleWell_def]; norm_num
        · exact intervalIntegral.integral_zero
      rw [hg0, hf0]; ring
    have hdiff := cssStepFunctional_sub_eq 1 (G.dt m) u1 v 0
    have hEv : 0 ≤ glEnergy 1 v := glEnergy_nonneg 1 v
    have hsq : 0 ≤ l2NormSqUnit (v - u1) := l2NormSqUnit_nonneg _
    have h1dt : 0 ≤ (1 / 2 : ℝ) * (1 + 1 / G.dt m) := by positivity
    nlinarith
  refine ⟨G, fun _ ↦ u1, fun _ ↦ u1, fun _ ↦ u1, fun _ ↦ u1, fun _ ↦ 1, fun _ ↦ 0,
    fun _ _ ↦ 0, hmax, rfl,
    fun m ↦ ⟨memLp_const 0, fun w hw ↦ by
      have hweak := isCssWeakStep_of_isCssStepMinimizer (hmin1 m) w hw
      simpa using hweak⟩,
    fun m ↦ isCssWeakStep_of_isCssStepMinimizer (hmin1 m),
    fun _ ↦ by simp, fun _ ↦ by simp, hmin1,
    fun m ↦ by
      rw [isCssrStepMinimizer_iff]
      exact ⟨hu1_mem, fun v hv ↦
        ((isCssStepMinimizer_iff _ _ _ _ _ _).mp (hmin1 m)).2 v
          (shallowReLUDirichletSet_subset_dirichlet n 1 hv)⟩,
    fun m ↦ ((isCssStepMinimizer_iff _ _ _ _ _ _).mp (hmin1 m)).1⟩

end Papers.arxiv_2610_17553
