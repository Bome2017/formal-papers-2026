module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Scagliotti, Thomas M. Surowiec,
   "Risk-Averse Ensemble Control for Control-Affine Systems", arXiv:2605.02791,
   https://arxiv.org/abs/2605.02791v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02791.QuantumAVaR

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Counterexamples on Genuine Canonical Carriers

This module constructs compiling Lean 4 counterexamples on genuine canonical carriers (satisfying
all standing assumptions of `arXiv:2605.02791`) demonstrating the three quantitative and structural
discrepancies documented in `README.md#formalization-notes`:

1. **`ass:fields` (`main.tex:218`) and `lem:bound_traj` (`eq:bound_X`, `main.tex:327`)**:
   * Under the literal printed bound $\sup_i |F_i(1, \theta)| \le C$ (instead of $|F_i(0, \theta)|
     \le C$), the Grönwall growth estimate (`eq:bound_X`) fails
     (`erratum_ass_fields_one_breaks_bound`);
   * Even under the repaired origin bound $|F_i(0, \theta)| \le C$, interpreting $\|u\|_{L^1}$ in
     `eq:bound_X` as the Bochner Euclidean $L^1$ norm $\int_0^T \|u(t)\|_2\,dt$ instead of the
     coordinate $L^1$ norm $\sum_{i=1}^k \int_0^T |u_i(t)|\,dt$ (or including $\sqrt{k}$) fails for
     $k = 2$ (`erratum_bound_traj_bochner_l1_fails`).
2. **`lem:lipsch_traj` (`main.tex:1521-1530`), `lem:traj_diff` (`main.tex:862-881`), and
   `prop:diff_Frechet` (`eq:diff_Frechet`, `main.tex:954-958`)**:
   * Omitting $\|v\|_{L^1}$ from the exponential Grönwall factors falsifies the printed estimates
     even for $n = k = 1$, $u = 0$, $\|v\|_{L^2} = 1 \le 1$, and linear vector field $F_0(x) = 1
     + 3x$ (`erratum_lipsch_traj_and_diff_frechet_unrepaired_fail`).
3. **Missing convexity hypothesis on $\mathcal{U}$ in `eq:primal-opt-nosup` (`main.tex:1170-1173`)
   and Theorem 6.2 (`thm:dfoop`, `main.tex:1179-1197`)**:
   * Under weak closedness of $\mathcal{U}$ alone (`main.tex:254`), Theorem 6.2's normal-cone
     inclusion (`eq:dual_gen_eq`) fails on the weakly closed two-point set $\mathcal{U} = \{0, 3\}$
     (`erratum_dfoop_fails_without_convexity`);
   * Similarly, the multiplier-inside-supremum optimality inequality (`eq:primal-opt-nosup`) fails
     on the weakly closed nonconvex cross-cone
     $\mathcal{U} = \{(u_0, 0) : u_0 \ge 0\} \cup \{(0, u_1) : u_1 \ge 0\} \subset
     L^2([0, 1], \mathbb{R}^2)$ under $\mathrm{AVaR}_{1/2}$
     (`erratum_primal_nosup_fails_without_convexity`).

All results are proved under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_02791

open Filter Function MeasureTheory Metric Set ProbabilityTheory Topology
open scoped ENNReal NNReal InnerProductSpace ContDiff

section Helpers

/-- Constant control trajectory $t \mapsto c$ in $L^q([0, T], \mathbb{R}^k)$. -/
def constCtrl {k : ℕ} (T q : ℝ) (c : ControlVec k) :
    ControlLp T k q :=
  have _ : IsFiniteMeasure (timeMeasure T) := ⟨by simp⟩
  Lp.const (ENNReal.ofReal q) (timeMeasure T) c

theorem constCtrl_def {k : ℕ} (T q : ℝ) (c : ControlVec k) :
    constCtrl T q c =
      (have _ : IsFiniteMeasure (timeMeasure T) := ⟨by simp⟩
       Lp.const (ENNReal.ofReal q) (timeMeasure T) c) := by rfl

private lemma coeFn_constCtrl {k : ℕ} (T q : ℝ)
    (c : ControlVec k) :
    (constCtrl T q c : ℝ → ControlVec k) =ᵐ[timeMeasure T] Function.const ℝ c := by
  have _ : IsFiniteMeasure (timeMeasure T) := ⟨by simp⟩
  exact Lp.coeFn_const (ENNReal.ofReal q) (timeMeasure T) c

private lemma norm_constCtrl_le_of_le {k : ℕ} {T q : ℝ} (hT : 0 ≤ T) (hq : 1 < q)
    (c : ControlVec k) {R : ℝ} (_hR : 0 ≤ R)
    (hc : T ^ (1 / q) * ‖c‖ ≤ R) :
    ‖constCtrl T q c‖ ≤ R := by
  have _ : IsFiniteMeasure (timeMeasure T) := ⟨by simp⟩
  have hq0 : 0 < q := by linarith
  have h1 : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  have hm : (timeMeasure T).real Set.univ = T := by
    rw [Measure.real_def, Measure.restrict_apply .univ, univ_inter, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal hT]
  have hle : ‖constCtrl T q c‖ ≤ ‖c‖ * (timeMeasure T).real Set.univ ^ (1 / q) := by
    simpa only [constCtrl_def, h1] using
      (Lp.norm_const_le (p := ENNReal.ofReal q) (μ := timeMeasure T) (c := c))
  rw [hm, mul_comm] at hle
  exact hle.trans hc

private lemma controlCoordL1_constCtrl {k : ℕ} {T q : ℝ} (hT : 0 ≤ T)
    (c : ControlVec k) :
    controlCoordL1 T (constCtrl T q c) = T * ∑ i : Fin k, |c i| := by
  have hae : (fun t ↦ ∑ i : Fin k, |(constCtrl T q c : ℝ → ControlVec k) t i|) =ᵐ[timeMeasure T]
      fun _ ↦ ∑ i : Fin k, |c i| := by
    filter_upwards [coeFn_constCtrl T q c] with t ht
    rw [ht, Function.const_apply]
  rw [controlCoordL1_apply, integral_congr_ae hae, integral_const, smul_eq_mul, Measure.real_def,
    Measure.restrict_apply .univ, univ_inter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hT]

private lemma controlBochnerL1_constCtrl {k : ℕ} {T q : ℝ} (hT : 0 ≤ T)
    (c : ControlVec k) :
    controlBochnerL1 T (constCtrl T q c) = T * ‖c‖ := by
  have hae : (fun t ↦ ‖(constCtrl T q c : ℝ → ControlVec k) t‖) =ᵐ[timeMeasure T] fun _ ↦ ‖c‖ := by
    filter_upwards [coeFn_constCtrl T q c] with t ht
    rw [ht, Function.const_apply]
  rw [controlBochnerL1_apply, integral_congr_ae hae, integral_const, smul_eq_mul, Measure.real_def,
    Measure.restrict_apply .univ, univ_inter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hT]

private lemma ae_restrict_Ioc_of_ae_timeMeasure {T t : ℝ} (ht : t ∈ Icc 0 T) {P : ℝ → Prop}
    (h : ∀ᵐ s ∂timeMeasure T, P s) :
    ∀ᵐ s ∂volume, s ∈ uIoc 0 t → P s := by
  rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le ht.1]
  exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
    h

private lemma scalar_pointwiseTraj_eq {Θ : Type*} {k : ℕ} {T L C q : ℝ} (hT : 0 ≤ T)
    (hq : 1 < q) {F : Fin k → StateVec 1 → Θ → StateVec 1} (x₀ : Θ → StateVec 1) {θ : Θ}
    (hθ : GoodFieldParam F L C θ) (hx₀ : x₀ θ = 0) (u : ControlLp T k q) (uVal : ControlVec k)
    (hu : (u : ℝ → ControlVec k) =ᵐ[timeMeasure T] Function.const ℝ uVal)
    {φ φ' : ℝ → ℝ} (hφ0 : φ 0 = 0) (hφ_deriv : ∀ s, HasDerivAt φ (φ' s) s)
    (hφ'_cont : Continuous φ')
    (hrhs : ∀ s ∈ Icc 0 T,
      (∑ i : Fin k, uVal i • F i (WithLp.toLp 2 ![φ s]) θ) 0 = φ' s) :
    ∀ t ∈ Icc 0 T, pointwiseTraj T F x₀ u θ t = WithLp.toLp 2 ![φ t] := by
  let e1 : StateVec 1 := WithLp.toLp 2 ![1]
  have hvec (r : ℝ) : r • e1 = WithLp.toLp 2 ![r] := by
    ext j; fin_cases j; simp [e1]
  let y : ℝ → StateVec 1 := fun s ↦ φ s • e1
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun s ↦ (hφ_deriv s).continuousAt
  have hy_cont : ContinuousOn y (Icc 0 T) :=
    (hφ_cont.smul continuous_const).continuousOn
  have hsol : ∀ t ∈ Icc 0 T,
      y t = x₀ θ + ∫ s in (0 : ℝ)..t, pointwiseRHS F u θ s (y s) := by
    intro t ht
    have hint_y : y t = ∫ s in (0 : ℝ)..t, (φ' s • e1) := by
      have hderiv : ∀ s ∈ uIcc 0 t, HasDerivAt y (φ' s • e1) s := fun s _ ↦
        (hφ_deriv s).smul_const e1
      have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((hφ'_cont.smul continuous_const).intervalIntegrable 0 t)
      simp only [y, hφ0, zero_smul, sub_zero] at hint_eq
      exact hint_eq.symm
    have hcongr : ∫ s in (0 : ℝ)..t, (φ' s • e1) =
        ∫ s in (0 : ℝ)..t, pointwiseRHS F u θ s (y s) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_restrict_Ioc_of_ae_timeMeasure ht hu] with s hs_eq hs_mem
      have hs_eq' := hs_eq hs_mem
      rw [uIoc_of_le ht.1] at hs_mem
      have hsIcc : s ∈ Icc 0 T := ⟨hs_mem.1.le, hs_mem.2.trans ht.2⟩
      rw [pointwiseRHS_apply]
      ext j; fin_cases j; dsimp
      have h1 : (∑ i : Fin k, (u : ℝ → ControlVec k) s i • F i (y s) θ) 0 =
          (∑ i : Fin k, uVal i • F i (WithLp.toLp 2 ![φ s]) θ) 0 := by
        dsimp only [y]
        rw [hs_eq', Function.const_apply, hvec]
      rw [h1, hrhs s hsIcc]
      simp [e1]
    rw [hint_y, ← hcongr, hx₀, zero_add]
  intro t ht
  have heq := eqOn_pointwiseTraj_of_eq_add_intervalIntegral hT hθ hq u hy_cont hsol ht
  simpa [y, hvec] using heq.symm

private lemma scalar_pointwiseLinTraj_zero_eq {Θ : Type*} {k : ℕ} {T L C L' q : ℝ}
    (hT : 0 ≤ T) (hL : 0 ≤ L) (hq : 1 < q) {F : Fin k → StateVec 1 → Θ → StateVec 1}
    (x₀ : Θ → StateVec 1) {θ : Θ} (hθ : GoodFieldParam F L C θ)
    (hs : GoodSmoothParam F L' θ) (hx₀ : x₀ θ = 0)
    (v : ControlLp T k q) (vVal : ControlVec k)
    (hv : (v : ℝ → ControlVec k) =ᵐ[timeMeasure T] Function.const ℝ vVal)
    {c : ℝ} (hc : (∑ i : Fin k, vVal i • F i 0 θ) 0 = c) :
    ∀ t ∈ Icc 0 T,
      pointwiseLinTraj T F x₀ (0 : ControlLp T k q) v θ t = WithLp.toLp 2 ![c * t] := by
  let e1 : StateVec 1 := WithLp.toLp 2 ![1]
  have hvec (r : ℝ) : r • e1 = WithLp.toLp 2 ![r] := by
    ext j; fin_cases j; simp [e1]
  have hx0_traj (s : ℝ) (hs_mem : s ∈ Icc 0 T) :
      pointwiseTraj T F x₀ (0 : ControlLp T k q) θ s = 0 := by
    have h0 := scalar_pointwiseTraj_eq hT hq x₀ hθ hx₀ (0 : ControlLp T k q) 0
      (Lp.coeFn_zero (ControlVec k) (ENNReal.ofReal q) (timeMeasure T)) (φ := fun _ ↦ 0)
      (φ' := fun _ ↦ 0) rfl (fun _ ↦ hasDerivAt_const _ 0) continuous_const
      (fun _ _ ↦ by simp) s hs_mem
    simpa [show (WithLp.toLp 2 ![0] : StateVec 1) = 0 by ext j; fin_cases j; simp] using h0
  let y : ℝ → StateVec 1 := fun s ↦ (c * s) • e1
  have hy_cont : ContinuousOn y (Icc 0 T) :=
    (Continuous.smul (continuous_const.mul continuous_id) continuous_const).continuousOn
  have hsol : ∀ t ∈ Icc 0 T,
      y t = ∫ s in (0 : ℝ)..t, pointwiseLinRHS T F x₀ (0 : ControlLp T k q) v θ s (y s) := by
    intro t ht
    have hint_y : y t = ∫ s in (0 : ℝ)..t, (c • e1) := by
      have hderiv : ∀ s ∈ uIcc 0 t, HasDerivAt y (c • e1) s := fun s _ ↦ by
        simpa [mul_one] using ((hasDerivAt_id s).const_mul c).smul_const e1
      have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (continuousOn_const.intervalIntegrable)
      simp only [y, mul_zero, zero_smul, sub_zero] at hint_eq
      exact hint_eq.symm
    have hcongr : ∫ s in (0 : ℝ)..t, (c • e1) =
        ∫ s in (0 : ℝ)..t, pointwiseLinRHS T F x₀ (0 : ControlLp T k q) v θ s (y s) := by
      refine intervalIntegral.integral_congr_ae ?_
      have h0_ae : ∀ᵐ s ∂volume, s ∈ uIoc 0 t →
          ((0 : ControlLp T k q) : ℝ → ControlVec k) s = 0 :=
        ae_restrict_Ioc_of_ae_timeMeasure ht
          (Lp.coeFn_zero (ControlVec k) (ENNReal.ofReal q) (timeMeasure T))
      have hv_ae : ∀ᵐ s ∂volume, s ∈ uIoc 0 t →
          (v : ℝ → ControlVec k) s = Function.const ℝ vVal s :=
        ae_restrict_Ioc_of_ae_timeMeasure ht hv
      filter_upwards [h0_ae, hv_ae] with s h0s hvs hs_mem
      have h0s' := h0s hs_mem
      have hvs' := hvs hs_mem
      rw [uIoc_of_le ht.1] at hs_mem
      have hsIcc : s ∈ Icc 0 T := ⟨hs_mem.1.le, hs_mem.2.trans ht.2⟩
      rw [pointwiseLinRHS_apply, linMatrix_apply, linForcing_apply, h0s', hvs', hx0_traj s hsIcc]
      simp only [PiLp.zero_apply, zero_smul, Finset.sum_const_zero,
        zero_apply, zero_add, Function.const_apply]
      ext j; fin_cases j; simpa [e1] using hc.symm
    rw [hint_y, ← hcongr]
  intro t ht
  have heq := eqOn_pointwiseLinTraj_of_eq_add_intervalIntegral hT hL hθ hs hq
    (0 : ControlLp T k q) v hy_cont hsol ht
  simpa [y, hvec] using heq.symm

end Helpers

/-! ### Erratum 1: `ass:fields` (`main.tex:218`) and `lem:bound_traj` (`eq:bound_X`, `main.tex:327`)
-/

section AssFieldsAndBoundTraj

/-- **Erratum 1(a)** (`ass:fields`, `main.tex:218`; `lem:bound_traj`, `eq:bound_X`, `main.tex:327`):
under the literal printed bound $\sup_i |F_i(1, \theta)| \le C$ (instead of boundedness at the
origin $|F_i(0, \theta)| \le C$), the Grönwall trajectory growth bound (`eq:bound_X`) fails.
Witness: $n = k = 1$, $T = 1/10$, $L = 2$, $C = 1$, $F_0(x) = 3 - 2x$, $x_0 = 0$, $u \equiv 1$,
giving $x_u(t) = \frac{3}{2}(1 - e^{-2t})$ and $\|x_u(1/10)\| \ge 1/4 > 1/8 \ge C \|u\|_{L^1}
e^{L \|u\|_{L^1}}$. -/
theorem erratum_ass_fields_one_breaks_bound :
    let T : ℝ := 1 / 10
    let q : ℝ := 2
    let L : ℝ := 2
    let C : ℝ := 1
    let F : Fin 1 → StateVec 1 → Unit → StateVec 1 :=
      fun _ x _ ↦ WithLp.toLp 2 ![3 - 2 * x 0]
    let x₀ : Unit → StateVec 1 := fun _ ↦ 0
    let _ := fact_one_le_ofReal_of_one_lt (by norm_num : (1 : ℝ) < q)
    let u : ControlLp T 1 q := constCtrl T q (WithLp.toLp 2 ![1])
    (∀ i (x₁ x₂ : StateVec 1) (θ : Unit), ‖F i x₁ θ - F i x₂ θ‖ ≤ L * ‖x₁ - x₂‖) ∧
    (∀ i (θ : Unit), ‖F i (WithLp.toLp 2 ![1]) θ‖ ≤ C) ∧
    ((‖x₀ ()‖ + C * controlCoordL1 T u) * Real.exp (L * controlCoordL1 T u) <
      ‖pointwiseTraj T F x₀ u () T‖) := by
  intro T q L C F x₀ _ u
  have hT : 0 ≤ T := by norm_num
  have hq : 1 < q := by norm_num
  have hLip : ∀ i (x₁ x₂ : StateVec 1) (θ : Unit), ‖F i x₁ θ - F i x₂ θ‖ ≤ L * ‖x₁ - x₂‖ := by
    intro i x₁ x₂ _
    have hnorm (z : StateVec 1) : ‖z‖ = |z 0| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    rw [hnorm, hnorm]
    simp only [F, PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero]
    rw [show (3 - 2 * x₁ 0) - (3 - 2 * x₂ 0) = -2 * (x₁ 0 - x₂ 0) by ring, abs_mul,
      abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hAtOne : ∀ i (θ : Unit), ‖F i (WithLp.toLp 2 ![1]) θ‖ ≤ C := by
    intro i _
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp only [Fin.isValue, F, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs]
    norm_num [C]
  have hθ : GoodFieldParam F 2 3 () := by
    rw [goodFieldParam_iff]
    refine ⟨fun i x₁ x₂ ↦ hLip i x₁ x₂ (), fun i ↦ ?_⟩
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [F]
  have hu_coord : controlCoordL1 T u = 1 / 10 := by
    rw [controlCoordL1_constCtrl hT]
    simp [T]
  let φ : ℝ → ℝ := fun s ↦ (3 / 2 : ℝ) * (1 - Real.exp (-2 * s))
  let φ' : ℝ → ℝ := fun s ↦ 3 * Real.exp (-2 * s)
  have hderiv : ∀ s, HasDerivAt φ (φ' s) s := fun s ↦ by
    have h1 := ((hasDerivAt_id s).const_mul (-2 : ℝ)).exp
    have h2 : HasDerivAt (fun y : ℝ ↦ (3 / 2 : ℝ) * (1 - Real.exp (-2 * y)))
        ((3 / 2 : ℝ) * (-(Real.exp (-2 * s) * (-2)))) s := by
      simpa only [id_eq, mul_one] using (h1.const_sub (1 : ℝ)).const_mul (3 / 2 : ℝ)
    exact h2.congr_deriv (by dsimp only [φ']; ring)
  have hrhs : ∀ s ∈ Icc 0 T,
      (∑ i : Fin 1, (WithLp.toLp 2 ![1] : ControlVec 1) i • F i (WithLp.toLp 2 ![φ s]) ())
        0 = φ' s := by
    intro s _
    simp only [Fin.sum_univ_one, Fin.isValue, F, PiLp.smul_apply, smul_eq_mul, one_mul,
      Matrix.cons_val_zero, φ, φ']
    ring
  have htraj := scalar_pointwiseTraj_eq hT hq x₀ hθ rfl u (WithLp.toLp 2 ![1])
    (coeFn_constCtrl T q (WithLp.toLp 2 ![1])) (by simp [φ]) hderiv (by fun_prop) hrhs
    T ⟨hT, le_rfl⟩
  have hexp_pos : (6 / 5 : ℝ) ≤ Real.exp (1 / 5) := by
    linarith [Real.add_one_le_exp (1 / 5 : ℝ)]
  have hexp_neg : (4 / 5 : ℝ) ≤ Real.exp (-(1 / 5 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 5 : ℝ))]
  have hexp_le : Real.exp (1 / 5) ≤ 5 / 4 := by
    have h1 : (Real.exp (1 / 5))⁻¹ = Real.exp (-(1 / 5 : ℝ)) := (Real.exp_neg _).symm
    have h2 : (4 / 5 : ℝ) ≤ (Real.exp (1 / 5))⁻¹ := h1 ▸ hexp_neg
    have hmul := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (1 / 5 : ℝ)).le
    rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at hmul
    linarith
  have hexp_neg_le : Real.exp (-2 * T) ≤ 5 / 6 := by
    rw [show (-2 * T : ℝ) = -(1 / 5) by norm_num [T], Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have hnorm_traj : ‖pointwiseTraj T F x₀ u () T‖ = |φ T| := by
    rw [htraj, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have hphi_ge : 1 / 4 ≤ |φ T| := by
    have h1 : 1 / 4 ≤ φ T := by dsimp only [φ]; linarith
    exact h1.trans (le_abs_self _)
  have hbound_le : (‖x₀ ()‖ + C * controlCoordL1 T u) * Real.exp (L * controlCoordL1 T u) ≤
      1 / 8 := by
    rw [hu_coord]
    simp only [x₀, norm_zero, zero_add, C, one_mul]
    rw [show L * (1 / 10 : ℝ) = 1 / 5 by norm_num [L]]
    linarith
  refine ⟨hLip, hAtOne, by linarith⟩

/-- **Erratum 1(b)** (`lem:bound_traj`, `eq:bound_X`, `main.tex:327`): for $k = 2$, interpreting
$\|u\|_{L^1}$ in `eq:bound_X` as the Bochner Euclidean $L^1$ norm `controlBochnerL1` $\int_0^T
\|u(t)\|_2\,dt$ instead of the coordinate $L^1$ norm `controlCoordL1` (or without the $\sqrt{k}$
factor in `norm_pointwiseTraj_le_sqrt`) fails, even under the repaired `FieldAssumptionsWith` bound
$|F_i(0, \theta)| \le C$. Witness: $n = 1$, $k = 2$, $T = 1$, $L = 1/20$, $C = 1$, $F_0 = F_1
\equiv 1$, $x_0 = 0$, $u \equiv (1, 1)$, yielding $\|x_u(1)\| = 2 > 5/3 \ge \sqrt{2}\,
e^{\sqrt{2}/20}$. -/
theorem erratum_bound_traj_bochner_l1_fails :
    let T : ℝ := 1
    let q : ℝ := 2
    let L : ℝ := 1 / 20
    let C : ℝ := 1
    let F : Fin 2 → StateVec 1 → Unit → StateVec 1 := fun _ _ _ ↦ WithLp.toLp 2 ![1]
    let x₀ : Unit → StateVec 1 := fun _ ↦ 0
    let μ : Measure Unit := Measure.dirac ()
    let _ := fact_one_le_ofReal_of_one_lt (by norm_num : (1 : ℝ) < q)
    let u : ControlLp T 2 q := constCtrl T q (WithLp.toLp 2 ![1, 1])
    FieldAssumptionsWith F μ L C ∧
    (‖x₀ ()‖ + C * controlBochnerL1 T u) * Real.exp (L * controlBochnerL1 T u) <
      ‖pointwiseTraj T F x₀ u () T‖ := by
  intro T q L C F x₀ μ _ u
  have hT : 0 ≤ T := by norm_num
  have hq : 1 < q := by norm_num
  have hθ : GoodFieldParam F L C () := by
    rw [goodFieldParam_iff]
    refine ⟨fun i x₁ x₂ ↦ by simp only [F, sub_self, norm_zero]; positivity, fun i ↦ ?_⟩
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [F, C]
  have hF : FieldAssumptionsWith F μ L C := by
    rw [fieldAssumptionsWith_iff]
    refine ⟨by norm_num [L], by norm_num [C], fun _ ↦ measurable_const,
      Eventually.of_forall fun _ i x₁ x₂ ↦ (goodFieldParam_iff.mp hθ).1 i x₁ x₂,
      Eventually.of_forall fun _ i ↦ (goodFieldParam_iff.mp hθ).2 i⟩
  have hboch : controlBochnerL1 T u = Real.sqrt 2 := by
    rw [controlBochnerL1_constCtrl hT, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num [T]
  have hrhs : ∀ s ∈ Icc 0 T,
      (∑ i : Fin 2, (WithLp.toLp 2 ![1, 1] : ControlVec 2) i •
        F i (WithLp.toLp 2 ![2 * s]) ()) 0 = 2 := by
    intro s _
    rw [Fin.sum_univ_two]
    simp [F]
    norm_num
  have htraj := scalar_pointwiseTraj_eq hT hq x₀ hθ rfl u (WithLp.toLp 2 ![1, 1])
    (coeFn_constCtrl T q (WithLp.toLp 2 ![1, 1])) (φ := fun s ↦ 2 * s) (φ' := fun _ ↦ 2)
    (by norm_num) (fun s ↦ by simpa using (hasDerivAt_id s).const_mul 2) continuous_const hrhs T
    ⟨hT, le_rfl⟩
  have hnorm_traj : ‖pointwiseTraj T F x₀ u () T‖ = 2 := by
    rw [htraj, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [T]
  have hsqrt_lt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hexp_neg : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
  have hexp_le : Real.exp (L * Real.sqrt 2) ≤ 10 / 9 := by
    have h1 : L * Real.sqrt 2 ≤ 1 / 10 := by dsimp only [L]; linarith
    have h2 : Real.exp (1 / 10) ≤ 10 / 9 := by
      have hn : (Real.exp (1 / 10))⁻¹ = Real.exp (-(1 / 10 : ℝ)) := (Real.exp_neg _).symm
      have hinv : (9 / 10 : ℝ) ≤ (Real.exp (1 / 10))⁻¹ := hn ▸ hexp_neg
      have hmul := mul_le_mul_of_nonneg_left hinv (Real.exp_pos (1 / 10 : ℝ)).le
      rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at hmul
      linarith
    exact (Real.exp_le_exp.mpr h1).trans h2
  refine ⟨hF, ?_⟩
  rw [hboch, hnorm_traj]
  simp only [x₀, norm_zero, zero_add, C, one_mul]
  have hmul : Real.sqrt 2 * Real.exp (L * Real.sqrt 2) ≤ (3 / 2 : ℝ) * (10 / 9) :=
    mul_le_mul hsqrt_lt.le hexp_le (Real.exp_nonneg _) (by positivity)
  linarith

end AssFieldsAndBoundTraj

/-! ### Erratum 2: `lem:lipsch_traj` (`main.tex:1521-1530`), `lem:traj_diff` (`main.tex:862-881`),
and `prop:diff_Frechet` (`eq:diff_Frechet`, `main.tex:954-958`) -/

section LipschAndDiffTraj

/-- Verification of standing hypotheses for the Erratum 2 counterexample system
$F_0(x) = 1 + 3x$, $x_0 = 0$. -/
theorem erratum2_assumptions :
    let F : Fin 1 → StateVec 1 → Unit → StateVec 1 :=
      fun _ x _ ↦ WithLp.toLp 2 ![1 + 3 * x 0]
    let x₀ : Unit → StateVec 1 := fun _ ↦ 0
    let μ : Measure Unit := Measure.dirac ()
    FieldAssumptionsWith F μ 3 1 ∧
    SmoothFieldAssumptionsWith F μ 1 ∧
    InitialDataAssumption x₀ μ 4 := by
  intro F x₀ μ
  have hθ : GoodFieldParam F 3 1 () := by
    rw [goodFieldParam_iff]
    refine ⟨fun _ x₁ x₂ ↦ ?_, fun _ ↦ ?_⟩
    · have hnorm (z : StateVec 1) : ‖z‖ = |z 0| := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
        simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
      rw [hnorm, hnorm]
      simp only [F, PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero]
      rw [show (1 + 3 * x₁ 0) - (1 + 3 * x₂ 0) = 3 * (x₁ 0 - x₂ 0) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    · rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp [F]
  let D : StateVec 1 →L[ℝ] StateVec 1 := (3 : ℝ) • ContinuousLinearMap.id ℝ (StateVec 1)
  have hF_eq (z : StateVec 1) : F 0 z () = WithLp.toLp 2 ![1] + D z := by
    ext j; fin_cases j; simp [F, D]
  have hF_with : FieldAssumptionsWith F μ 3 1 := by
    rw [fieldAssumptionsWith_iff]
    refine ⟨by norm_num, by norm_num, fun i ↦ ?_,
      Eventually.of_forall fun _ i x₁ x₂ ↦ (goodFieldParam_iff.mp hθ).1 i x₁ x₂,
      Eventually.of_forall fun _ i ↦ (goodFieldParam_iff.mp hθ).2 i⟩
    fin_cases i
    have hfn : Function.uncurry (F 0) =
        fun p : StateVec 1 × Unit ↦ WithLp.toLp 2 ![1] + D p.1 :=
      funext fun p ↦ hF_eq p.1
    rw [hfn]
    exact (continuous_const.add (D.continuous.comp continuous_fst)).measurable
  have hf_has (x : StateVec 1) :
      HasFDerivAt (fun z : StateVec 1 ↦ WithLp.toLp 2 ![1 + 3 * z 0]) D x := by
    have hlin : (fun z : StateVec 1 ↦ WithLp.toLp 2 ![1 + 3 * z 0]) =
        fun z ↦ WithLp.toLp 2 ![1] + D z := funext hF_eq
    rw [hlin]
    exact D.hasFDerivAt.const_add (WithLp.toLp 2 ![1] : StateVec 1)
  have hFs_with : SmoothFieldAssumptionsWith F μ 1 := by
    rw [smoothFieldAssumptionsWith_iff]
    have hcd : ContDiff ℝ 1 (fun z : StateVec 1 ↦ WithLp.toLp 2 ![1] + D z) :=
      contDiff_const.add D.contDiff
    refine ⟨by norm_num, fun i θ ↦ ?_, fun _ ↦ ?_,
      Eventually.of_forall fun _ _ x₁ x₂ ↦ ?_⟩
    · fin_cases i; cases θ
      rw [show (fun x ↦ F 0 x ()) = fun z ↦ WithLp.toLp 2 ![1] + D z from funext hF_eq]
      exact hcd
    · have heq : (fun p : StateVec 1 × Unit ↦
          fderiv ℝ (fun x ↦ F 0 x p.2) p.1) = fun _ ↦ D := by
        ext ⟨x, _⟩ y j; rw [(hf_has x).fderiv]
      rw [heq]; exact measurable_const
    · rw [(hf_has x₁).fderiv, (hf_has x₂).fderiv, sub_self, norm_zero]
      exact mul_nonneg zero_le_one (norm_nonneg _)
  have hx₀_ass : InitialDataAssumption x₀ μ 4 := by
    rw [initialDataAssumption_iff]
    exact ⟨by norm_num, memLp_const 0⟩
  exact ⟨hF_with, hFs_with, hx₀_ass⟩

/-- **Erratum 2** (`lem:lipsch_traj`, `main.tex:1521-1530`; `lem:traj_diff`, `main.tex:862-881`;
`prop:diff_Frechet`, `eq:diff_Frechet`, `main.tex:954-958`): omitting $\|v\|_{L^1}$ from the
exponential Grönwall factors in `lem:lipsch_traj`, `lem:traj_diff`, and `eq:diff_Frechet` falsifies
all three printed inequalities simultaneously. Witness: $n = k = 1$, $T = 1$, $q = 2$, $p_0 = 4$,
$p_1 = 2$, $L = 3$, $C = 1$, $L' = 1$, $F_0(x) = 1 + 3x$, $x_0 = 0$, $u = 0$, $v \equiv 1$
($\|v\|_{L^2} = 1 \le 1$), where $x_0 \equiv 0$, $x_{0+v}(t) = \frac{1}{3}(e^{3t} - 1)$,
$y_{0,v}(t) = t$, so $\|x_{0+v}(1) - x_0(1)\| \ge 5.125 > 1$ and $\|x_{0+v}(1) - x_0(1) -
y_{0,v}(1)\| \ge 4.125 > 3 = \kappa_0 \|v\|_{L^1}^2$. -/
theorem erratum_lipsch_traj_and_diff_frechet_unrepaired_fail :
    let T : ℝ := 1
    let q : ℝ := 2
    let p₀ : ℝ := 4
    let p₁ : ℝ := 2
    let L : ℝ := 3
    let C : ℝ := 1
    let L' : ℝ := 1
    let F : Fin 1 → StateVec 1 → Unit → StateVec 1 :=
      fun _ x _ ↦ WithLp.toLp 2 ![1 + 3 * x 0]
    let x₀ : Unit → StateVec 1 := fun _ ↦ 0
    let μ : Measure Unit := Measure.dirac ()
    let _ := fact_one_le_ofReal_of_one_lt (by norm_num : (1 : ℝ) < q)
    let _ := fact_one_le_ofReal_of_one_lt (by norm_num : (1 : ℝ) < p₀)
    let _ := fact_one_le_ofReal_of_one_lt (by norm_num : (1 : ℝ) < p₁)
    let u : ControlLp T 1 q := 0
    let v : ControlLp T 1 q := constCtrl T q (WithLp.toLp 2 ![1])
    let U := controlCoordL1 T u
    let V := controlCoordL1 T v
    let t₁ : Icc (0 : ℝ) T := ⟨1, by norm_num [T]⟩
    have hF : FieldAssumptions F μ := erratum2_assumptions.1.fieldAssumptions
    have hFs : SmoothFieldAssumptions F μ := erratum2_assumptions.2.1.smoothFieldAssumptions
    have hx₀ : InitialDataAssumption x₀ μ p₀ := erratum2_assumptions.2.2
    ‖v‖ ≤ 1 ∧
    ((C + L * (‖x₀ ()‖ + C * U)) * Real.exp (2 * L * U) * V <
      ‖pointwiseTraj T F x₀ ((u + v : ControlLp T 1 q) : ℝ → ControlVec 1) () 1 -
        pointwiseTraj T F x₀ u () 1‖) ∧
    (trajDiffRemainder L C L' ‖x₀ ()‖ U 0 * V ^ 2 <
      ‖pointwiseTraj T F x₀ ((u + v : ControlLp T 1 q) : ℝ → ControlVec 1) () 1 -
        pointwiseTraj T F x₀ u () 1 - pointwiseLinTraj T F x₀ u v () 1‖) ∧
    (trajDiffRemainder L C L' ‖x₀ ()‖ U 0 * V ^ 2 <
      ‖ensembleTrajLp1 (p₀ := p₀) (p₁ := p₁) T μ (by norm_num) (by norm_num) F x₀
          ((u + v : ControlLp T 1 q) : ℝ → ControlVec 1) t₁ -
        ensembleTrajLp1 (p₀ := p₀) (p₁ := p₁) T μ (by norm_num) (by norm_num) F x₀ u t₁ -
        ensembleLinTrajCLM T q μ p₀ p₁ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          F hF hFs hx₀ u v t₁‖) := by
  intro T q p₀ p₁ L C L' F x₀ μ _ _ _ u v U V t₁ hF hFs hx₀
  have hT : 0 ≤ T := by norm_num
  have hq : 1 < q := by norm_num
  have hF_with := erratum2_assumptions.1
  have hFs_with := erratum2_assumptions.2.1
  have hθ := hF_with.ae_goodFieldParam
  rw [ae_dirac_iff .of_discrete] at hθ
  have hv_norm : ‖v‖ ≤ 1 := norm_constCtrl_le_of_le hT hq _ zero_le_one
    (by rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [T])
  have hU : U = 0 := by
    have hae : (fun t ↦ |(u : ℝ → ControlVec 1) t 0|) =ᵐ[timeMeasure T] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Lp.coeFn_zero (ControlVec 1) (ENNReal.ofReal q) (timeMeasure T)] with t ht
      dsimp only [u]
      rw [ht]
      simp
    dsimp only [U]
    rw [controlCoordL1_apply]
    simp only [Fin.sum_univ_one, Fin.isValue]
    rw [integral_congr_ae hae, integral_zero]
  have hV : V = 1 := by
    dsimp only [V, v]
    rw [controlCoordL1_constCtrl hT]
    simp [T]
  have hu_traj : pointwiseTraj T F x₀ u () 1 = 0 := by
    have h0 := scalar_pointwiseTraj_eq hT hq x₀ hθ rfl u 0 (Lp.coeFn_zero _ _ _)
      (φ := fun _ ↦ 0) (φ' := fun _ ↦ 0) rfl (fun _ ↦ hasDerivAt_const _ 0) continuous_const
      (fun _ _ ↦ by simp) 1 ⟨hT, le_rfl⟩
    simpa [show (WithLp.toLp 2 ![0] : StateVec 1) = 0 by ext j; fin_cases j; simp] using h0
  have huv_ae : ((u + v : ControlLp T 1 q) : ℝ → ControlVec 1) =ᵐ[timeMeasure T]
      Function.const ℝ (WithLp.toLp 2 ![1]) := by
    filter_upwards [Lp.coeFn_add u v, Lp.coeFn_zero (ControlVec 1) (ENNReal.ofReal q)
      (timeMeasure T), coeFn_constCtrl T q (WithLp.toLp 2 ![1])] with s h1 h2 h3
    rw [h1, Pi.add_apply, show u = 0 from rfl, h2, Pi.zero_apply, zero_add, h3]
  let φ : ℝ → ℝ := fun s ↦ (Real.exp (3 * s) - 1) / 3
  let φ' : ℝ → ℝ := fun s ↦ Real.exp (3 * s)
  have hφ_deriv : ∀ s, HasDerivAt φ (φ' s) s := fun s ↦ by
    have h1 := ((hasDerivAt_id s).const_mul (3 : ℝ)).exp
    have h2 := (h1.sub_const (1 : ℝ)).div_const (3 : ℝ)
    exact h2.congr_deriv (by dsimp only [φ']; simp only [id_eq]; ring)
  have hrhs_uv : ∀ s ∈ Icc 0 T,
      (∑ i : Fin 1, (WithLp.toLp 2 ![1] : ControlVec 1) i • F i (WithLp.toLp 2 ![φ s]) ())
        0 = φ' s := by
    intro s _
    simp only [Fin.sum_univ_one, Fin.isValue, F, PiLp.smul_apply, smul_eq_mul, one_mul,
      Matrix.cons_val_zero, φ, φ']
    ring
  have huv_traj :
      pointwiseTraj T F x₀ ((u + v : ControlLp T 1 q) : ℝ → ControlVec 1) () 1 =
        WithLp.toLp 2 ![φ 1] :=
    scalar_pointwiseTraj_eq hT hq x₀ hθ rfl (u + v) (WithLp.toLp 2 ![1]) huv_ae (by simp [φ])
      hφ_deriv (by fun_prop) hrhs_uv 1 ⟨hT, le_rfl⟩
  have hθ_sm := hFs_with.ae_goodSmoothParam
  rw [ae_dirac_iff .of_discrete] at hθ_sm
  have hy_traj : pointwiseLinTraj T F x₀ u v () 1 = WithLp.toLp 2 ![1] := by
    have hy := scalar_pointwiseLinTraj_zero_eq hT (by norm_num) hq x₀ hθ hθ_sm rfl v
      (WithLp.toLp 2 ![1]) (coeFn_constCtrl T q (WithLp.toLp 2 ![1])) (c := 1) (by simp) 1
      ⟨hT, le_rfl⟩
    simpa only [show (0 : ControlLp T 1 q) = u from rfl, one_mul] using hy
  have hexp3 : (16.375 : ℝ) ≤ Real.exp 3 := by
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs
    linarith
  have hφ1_ge : (5.125 : ℝ) ≤ φ 1 := by
    dsimp only [φ]; linarith
  have hnorm_uv : ‖pointwiseTraj T F x₀ ((u + v : ControlLp T 1 q) : ℝ → ControlVec 1) () 1 -
      pointwiseTraj T F x₀ u () 1‖ = φ 1 := by
    rw [huv_traj, hu_traj, sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [Real.norm_eq_abs, Real.sqrt_sq (by linarith : 0 ≤ φ 1)]
  have hnorm_diff : ‖pointwiseTraj T F x₀ ((u + v : ControlLp T 1 q) : ℝ → ControlVec 1) () 1 -
      pointwiseTraj T F x₀ u () 1 - pointwiseLinTraj T F x₀ u v () 1‖ =
      φ 1 - 1 := by
    rw [huv_traj, hu_traj, hy_traj, sub_zero]
    have hvec : (WithLp.toLp 2 ![φ 1] : StateVec 1) - WithLp.toLp 2 ![1] =
        WithLp.toLp 2 ![φ 1 - 1] := by
      ext j; fin_cases j; simp
    rw [hvec, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [Real.norm_eq_abs, Real.sqrt_sq (by linarith : 0 ≤ φ 1 - 1)]
  have hrem_eq : trajDiffRemainder L C L' ‖x₀ ()‖ U 0 * V ^ 2 = 3 := by
    rw [trajDiffRemainder_apply, hU, hV]
    simp [x₀, L, C, L']
  have h_lip_fail : (C + L * (‖x₀ ()‖ + C * U)) * Real.exp (2 * L * U) * V <
      ‖pointwiseTraj T F x₀ ((u + v : ControlLp T 1 q) : ℝ → ControlVec 1) () 1 -
        pointwiseTraj T F x₀ u () 1‖ := by
    rw [hU, hV, hnorm_uv]
    simp only [x₀, norm_zero, mul_zero, add_zero, Real.exp_zero, mul_one, C]
    linarith
  have h_diff_fail : trajDiffRemainder L C L' ‖x₀ ()‖ U 0 * V ^ 2 <
      ‖pointwiseTraj T F x₀ ((u + v : ControlLp T 1 q) : ℝ → ControlVec 1) () 1 -
        pointwiseTraj T F x₀ u () 1 - pointwiseLinTraj T F x₀ u v () 1‖ := by
    rw [hrem_eq, hnorm_diff]; linarith
  have h_frechet_fail : trajDiffRemainder L C L' ‖x₀ ()‖ U 0 * V ^ 2 <
      ‖ensembleTrajLp1 (p₀ := p₀) (p₁ := p₁) T μ (by norm_num) (by norm_num) F x₀
          ((u + v : ControlLp T 1 q) : ℝ → ControlVec 1) t₁ -
        ensembleTrajLp1 (p₀ := p₀) (p₁ := p₁) T μ (by norm_num) (by norm_num) F x₀ u t₁ -
        ensembleLinTrajCLM T q μ p₀ p₁ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          F hF hFs hx₀ u v t₁‖ := by
    set res : Lp (StateVec 1) (ENNReal.ofReal p₁) μ :=
      ensembleTrajLp1 (p₀ := p₀) (p₁ := p₁) T μ (by norm_num) (by norm_num) F x₀
          ((u + v : ControlLp T 1 q) : ℝ → ControlVec 1) t₁ -
        ensembleTrajLp1 (p₀ := p₀) (p₁ := p₁) T μ (by norm_num) (by norm_num) F x₀ u t₁ -
        ensembleLinTrajCLM T q μ p₀ p₁ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          F hF hFs hx₀ u v t₁
    let cvec : StateVec 1 := WithLp.toLp 2 ![φ 1 - 1]
    have hae_res : (res : Unit → StateVec 1) =ᵐ[μ] Function.const Unit cvec := by
      have hae1 := coeFn_ensembleTrajLp1_ae (p₀ := p₀) (p₁ := p₁)
        (by norm_num : (0 : ℝ) < T) hq (by norm_num) (by norm_num) hF hx₀ (u + v) t₁
      have hae2 := coeFn_ensembleTrajLp1_ae (p₀ := p₀) (p₁ := p₁)
        (by norm_num : (0 : ℝ) < T) hq (by norm_num) (by norm_num) hF hx₀ u t₁
      have hae3 := coeFn_ensembleLinTrajCLM_ae (T := T) (q := q) (μ := μ) (p₀ := p₀) (p₁ := p₁)
        (by norm_num) hq (by norm_num) (by norm_num) hF hFs hx₀ u v t₁
      have hres_sub := Lp.coeFn_sub
        (ensembleTrajLp1 (p₀ := p₀) (p₁ := p₁) T μ (by norm_num) (by norm_num) F x₀
            ((u + v : ControlLp T 1 q) : ℝ → ControlVec 1) t₁ -
          ensembleTrajLp1 (p₀ := p₀) (p₁ := p₁) T μ (by norm_num) (by norm_num) F x₀ u t₁)
        (ensembleLinTrajCLM T q μ p₀ p₁ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          F hF hFs hx₀ u v t₁)
      have hres_sub1 := Lp.coeFn_sub
        (ensembleTrajLp1 (p₀ := p₀) (p₁ := p₁) T μ (by norm_num) (by norm_num) F x₀
          ((u + v : ControlLp T 1 q) : ℝ → ControlVec 1) t₁)
        (ensembleTrajLp1 (p₀ := p₀) (p₁ := p₁) T μ (by norm_num) (by norm_num) F x₀ u t₁)
      filter_upwards [hres_sub, hres_sub1, hae1, hae2, hae3] with θ hs hs1 h1 h2 h3
      cases θ
      rw [hs, Pi.sub_apply, hs1, Pi.sub_apply, h1, h2, h3]
      change pointwiseTraj T F x₀ ((u + v : ControlLp T 1 q) : ℝ → ControlVec 1) () 1 -
        pointwiseTraj T F x₀ u () 1 - pointwiseLinTraj T F x₀ u v () 1 = cvec
      rw [huv_traj, hu_traj, hy_traj, sub_zero]
      ext j; fin_cases j; simp [cvec]
    have hconst_eq : res = Lp.const (ENNReal.ofReal p₁) μ cvec := by
      refine Lp.ext_iff.mpr ?_
      exact hae_res.trans (Lp.coeFn_const (ENNReal.ofReal p₁) μ cvec).symm
    have hnorm_res : ‖res‖ = φ 1 - 1 := by
      rw [hconst_eq, Lp.norm_const' (ENNReal.ofReal p₁) μ cvec
          (ENNReal.ofReal_pos.mpr (by norm_num [p₁])).ne' ENNReal.ofReal_ne_top,
        Measure.real_def, show μ Set.univ = 1 by simp [μ], ENNReal.toReal_one, Real.one_rpow,
        mul_one, EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp [cvec, Real.norm_eq_abs, Real.sqrt_sq (by linarith : 0 ≤ φ 1 - 1)]
    rw [hrem_eq, hnorm_res]; linarith
  exact ⟨hv_norm, h_lip_fail, h_diff_fail, h_frechet_fail⟩

end LipschAndDiffTraj

/-! ### Erratum 3: Missing Convexity of $\mathcal{U}$ in `eq:primal-opt-nosup` and `thm:dfoop` -/

section NonconvexControlErrata

/-- Standard quadratic control cost $f(t, v) = \frac{1}{2}\|v\|^2$. -/
def halfSqControlCost {k : ℕ} (_ : ℝ) (v : ControlVec k) : ℝ :=
  (1 / 2 : ℝ) * ‖v‖ ^ 2

@[simp, grind =]
theorem halfSqControlCost_apply {k : ℕ} (t : ℝ) (v : ControlVec k) :
    halfSqControlCost t v = (1 / 2 : ℝ) * ‖v‖ ^ 2 := by rfl

/-- Verification of `ControlCostAssumptions` (`ass:running_cost`) for `halfSqControlCost` when
$q = 2$. -/
theorem controlCostAssumptions_halfSqControlCost {k : ℕ} (T : ℝ) :
    ControlCostAssumptions T 2 (halfSqControlCost (k := k)) := by
  have _ : IsFiniteMeasure (timeMeasure T) := ⟨by simp⟩
  have hconv : ConvexOn ℝ univ (fun v : ControlVec k ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2) := by
    refine ⟨convex_univ, fun v _ w _ a b ha hb hab ↦ ?_⟩
    rw [smul_eq_mul, smul_eq_mul]
    have hnorm := norm_add_sq_real (a • v) (b • w)
    have hid : a * ‖v‖ ^ 2 + b * ‖w‖ ^ 2 - ‖a • v + b • w‖ ^ 2 = a * b * ‖v - w‖ ^ 2 := by
      rw [hnorm, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
        sq_abs, sq_abs, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
        norm_sub_sq_real]
      have h1 : a = a * (a + b) := by rw [hab, mul_one]
      have h2 : b = b * (a + b) := by rw [hab, mul_one]
      nlinarith
    have hnn : 0 ≤ a * b * ‖v - w‖ ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    linarith
  rw [controlCostAssumptions_iff]
  refine ⟨by norm_num, fun _ ↦ aestronglyMeasurable_const,
    Eventually.of_forall fun _ ↦ ⟨continuous_const.mul (continuous_norm.pow 2), hconv⟩,
    ⟨0, 1 / 2, by norm_num, Eventually.of_forall fun _ ↦ le_rfl, integrable_zero _ _ _,
      Eventually.of_forall fun _ v ↦ by simp [halfSqControlCost]⟩,
    ⟨0, 0, Eventually.of_forall fun _ ↦ le_rfl, integrable_zero _ _ _,
      Eventually.of_forall fun _ ↦ by simp [halfSqControlCost]⟩,
    ⟨1 / 2, 0, by norm_num, Eventually.of_forall fun _ ↦ le_rfl, integrable_zero _ _ _,
      Eventually.of_forall fun _ v ↦ by simp [halfSqControlCost]⟩⟩

/-- Verification of `AdmissibleIntegrandAssumptions` (`ass:risk_ingred`) for the shifted scalar
quadratic integrand $a(t, x, \theta) = (x_0 - c)^2$. -/
theorem admissibleIntegrandAssumptions_shiftedSq {Θ : Type*} [MeasurableSpace Θ]
    (T : ℝ) {p₀ p₁ : ℝ} (c : ℝ) (hp₀ : 4 < p₀) (hp₁ : 2 < p₁) (hp₁₂ : p₁ ≤ p₀ / 2)
    (μ : Measure Θ) [IsProbabilityMeasure μ] :
    AdmissibleIntegrandAssumptions T μ p₀ p₁ (fun _ (x : StateVec 1) (_ : Θ) ↦ (x 0 - c) ^ 2) := by
  let p0 : StateVec 1 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hp0_norm : ∀ x : StateVec 1, ‖p0 x‖ ≤ ‖x‖ := fun x ↦ by
    simpa [p0] using PiLp.norm_apply_le x (0 : Fin 1)
  have hp0_op : ‖p0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦
    (hp0_norm x).trans_eq (one_mul _).symm
  have hf_has (x : StateVec 1) :
      HasFDerivAt (fun z : StateVec 1 ↦ (z 0 - c) ^ 2) ((2 * (x 0 - c)) • p0) x := by
    have h1 : HasFDerivAt (fun z : StateVec 1 ↦ (z 0 - c) ^ 2)
        ((2 • (p0 x - c) ^ (2 - 1)) • p0) x :=
      ((p0.hasFDerivAt (x := x)).sub_const c).pow 2
    exact HasFDerivAt.congr_fderiv h1 (by ext v; simp [p0])
  have hf_eq (x : StateVec 1) :
      fderiv ℝ (fun z : StateVec 1 ↦ (z 0 - c) ^ 2) x = (2 * (x 0 - c)) • p0 :=
    (hf_has x).fderiv
  have hcont_x : Continuous (fun x : StateVec 1 ↦ (x 0 - c) ^ 2) :=
    (p0.continuous.sub continuous_const).pow 2
  have hcont_der : Continuous (fun x : StateVec 1 ↦ (2 * (x 0 - c)) • p0) :=
    ((continuous_const.mul (p0.continuous.sub continuous_const)).smul continuous_const)
  rw [admissibleIntegrandAssumptions_iff]
  refine ⟨hp₀, hp₁, hp₁₂, ⟨0, Eventually.of_forall fun _ _ _ x ↦ sq_nonneg _⟩,
    Eventually.of_forall fun _ ↦ hcont_x.comp continuous_snd, fun _ _ _ ↦ measurable_const,
    Eventually.of_forall fun _ ↦ ⟨fun _ _ x ↦ (hf_has x).differentiableAt, ?_⟩,
    fun _ _ _ ↦ measurable_const,
    ⟨1, fun _ ↦ 2 * |c| + 1, zero_lt_one, Eventually.of_forall fun _ ↦ by positivity,
      memLp_const _, Eventually.of_forall fun _ _ _ x y ↦ ?_⟩,
    integrable_const _,
    ⟨1, fun _ ↦ 1, zero_lt_one, Eventually.of_forall fun _ ↦ zero_le_one, memLp_const 1,
      Eventually.of_forall fun _ _ _ x y ↦ ?_⟩,
    memLp_const _⟩
  · have heq : (fun p : Icc (0 : ℝ) T × StateVec 1 ↦
        fderiv ℝ (fun y : StateVec 1 ↦ (y 0 - c) ^ 2) p.2) =
        fun p : Icc (0 : ℝ) T × StateVec 1 ↦ (2 * (p.2 0 - c)) • p0 := by
      ext ⟨_, x⟩ v; rw [hf_eq x]
    rw [heq]; exact hcont_der.comp continuous_snd
  · have hdiff : |(x 0 - c) ^ 2 - (y 0 - c) ^ 2| = |x 0 - y 0| * |x 0 + y 0 - 2 * c| := by
      rw [← abs_mul]; congr 1; ring
    have hxy : |x 0 - y 0| ≤ ‖x - y‖ := by
      simpa [p0, Real.norm_eq_abs] using hp0_norm (x - y)
    have hsum : |x 0 + y 0 - 2 * c| ≤ ‖x‖ + ‖y‖ + 2 * |c| := by
      have hx0 : |x 0| ≤ ‖x‖ := by simpa [p0, Real.norm_eq_abs] using hp0_norm x
      have hy0 : |y 0| ≤ ‖y‖ := by simpa [p0, Real.norm_eq_abs] using hp0_norm y
      calc |x 0 + y 0 - 2 * c|
        _ ≤ |x 0 + y 0| + |2 * c| := abs_sub _ _
        _ ≤ (|x 0| + |y 0|) + 2 * |c| := by
            gcongr
            · exact abs_add_le _ _
            · rw [abs_mul, abs_of_pos zero_lt_two]
        _ ≤ ‖x‖ + ‖y‖ + 2 * |c| := by linarith
    have hrpow (z : StateVec 1) : ‖z‖ ≤ 1 * ‖z‖ ^ (p₁ - 1) + 1 := by
      rw [one_mul]
      by_cases hz : ‖z‖ ≤ 1
      · linarith [Real.rpow_nonneg (norm_nonneg z) (p₁ - 1)]
      · push Not at hz
        have hr := Real.rpow_le_rpow_of_exponent_le hz.le (by linarith : (1 : ℝ) ≤ p₁ - 1)
        rw [Real.rpow_one] at hr; linarith
    calc |(x 0 - c) ^ 2 - (y 0 - c) ^ 2|
      _ = |x 0 - y 0| * |x 0 + y 0 - 2 * c| := hdiff
      _ ≤ ‖x - y‖ * (‖x‖ + ‖y‖ + 2 * |c|) := mul_le_mul hxy hsum (abs_nonneg _) (norm_nonneg _)
      _ ≤ ‖x - y‖ * ((1 * ‖x‖ ^ (p₁ - 1) + (2 * |c| + 1)) +
            (1 * ‖y‖ ^ (p₁ - 1) + (2 * |c| + 1))) :=
          mul_le_mul_of_nonneg_left (by linarith [hrpow x, hrpow y, abs_nonneg c]) (norm_nonneg _)
      _ = ((1 * ‖x‖ ^ (p₁ - 1) + (2 * |c| + 1)) +
            (1 * ‖y‖ ^ (p₁ - 1) + (2 * |c| + 1))) * ‖x - y‖ := by ring
  · rw [hf_eq x, hf_eq y]
    have hsub : (2 * (x 0 - c)) • p0 - (2 * (y 0 - c)) • p0 = (2 * (x 0 - y 0)) • p0 := by
      rw [← sub_smul]; congr 1; ring
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
    have hxy : |x 0 - y 0| ≤ ‖x - y‖ := by
      simpa [p0, Real.norm_eq_abs] using hp0_norm (x - y)
    have hnnx : 0 ≤ ‖x‖ ^ (p₁ - 2) := Real.rpow_nonneg (norm_nonneg _) _
    have hnny : 0 ≤ ‖y‖ ^ (p₁ - 2) := Real.rpow_nonneg (norm_nonneg _) _
    calc 2 * |x 0 - y 0| * ‖p0‖
      _ ≤ 2 * ‖x - y‖ * 1 := by gcongr
      _ ≤ ((1 * ‖x‖ ^ (p₁ - 2) + 1) + (1 * ‖y‖ ^ (p₁ - 2) + 1)) * ‖x - y‖ := by
          nlinarith [norm_nonneg (x - y)]

/-- Constant vector field $F_0 \equiv 1$ for Erratum 3(a) satisfies `FieldAssumptions` and
`SmoothFieldAssumptions`. -/
theorem erratum3a_field_assumptions :
    FieldAssumptions (fun (_ : Fin 1) (_ : StateVec 1) (_ : Unit) ↦ WithLp.toLp 2 ![1])
      (Measure.dirac ()) ∧
    SmoothFieldAssumptions (fun (_ : Fin 1) (_ : StateVec 1) (_ : Unit) ↦ WithLp.toLp 2 ![1])
      (Measure.dirac ()) := by
  refine ⟨fieldAssumptions_iff.mpr ⟨1, 1, ?_⟩, smoothFieldAssumptions_iff.mpr ⟨1, ?_⟩⟩
  · rw [fieldAssumptionsWith_iff]
    refine ⟨zero_lt_one, zero_lt_one, fun _ ↦ measurable_const,
      Eventually.of_forall fun _ _ _ _ ↦ by simp,
      Eventually.of_forall fun _ _ ↦ by rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp⟩
  · rw [smoothFieldAssumptionsWith_iff]
    refine ⟨zero_lt_one, fun _ _ ↦ contDiff_const, fun _ ↦ ?_,
      Eventually.of_forall fun _ _ _ _ ↦ by simp⟩
    have heq : (fun p : StateVec 1 × Unit ↦
        fderiv ℝ (fun _ : StateVec 1 ↦ (WithLp.toLp 2 ![1] : StateVec 1)) p.1) = fun _ ↦ 0 := by
      ext ⟨_, _⟩ v j; simp
    rw [heq]; exact measurable_const

/-- **Erratum 3(a)** (`thm:dfoop`, `eq:dual_gen_eq`, `main.tex:1179-1197`): the dual normal-cone
optimality inclusion omits the convexity hypothesis on $\mathcal{U}$ (`main.tex:254` only assumes
$\mathcal{U}$ weakly closed). On the weakly closed nonconvex two-point set $\mathcal{U} = \{0, 3\}
\subset L^2([0, 1], \mathbb{R})$ with $F_0 \equiv 1$, $x_0 = 0$, $a(t, x) = (x - 3)^2$, $f(t, v) =
\frac{1}{2}|v|^2$, $\alpha = 1$, $\nu = \delta_1$, and $\mathcal{R} = \mathbb{E}_\mu$,
$u^\star \equiv 3$ is the global minimizer satisfying every standing assumption, yet no multipliers
$(\vartheta^\star, \eta^\star)$ satisfy $0 \in \lambda^\star + \alpha \eta^\star +
N_{\mathcal{U}}(u^\star)$. -/
theorem erratum_dfoop_fails_without_convexity :
    let T : ℝ := 1
    let q : ℝ := 2
    let p₀ : ℝ := 5
    let p₁ : ℝ := 5 / 2
    let α : ℝ := 1
    let μ : Measure Unit := Measure.dirac ()
    let ν : Measure ℝ := Measure.dirac T
    let F : Fin 1 → StateVec 1 → Unit → StateVec 1 := fun _ _ _ ↦ WithLp.toLp 2 ![1]
    let x₀ : Unit → StateVec 1 := fun _ ↦ 0
    let a : ℝ → StateVec 1 → Unit → ℝ := fun _ x _ ↦ (x 0 - 3) ^ 2
    let R := expectationRiskMeasure μ
    let f := halfSqControlCost (k := 1)
    let _ := fact_one_le_ofReal_of_one_lt (by norm_num : (1 : ℝ) < q)
    let _ := fact_one_le_ofReal_of_one_lt (by norm_num : (1 : ℝ) < p₀)
    let _ := fact_one_le_ofReal_of_one_lt (by norm_num : (1 : ℝ) < p₁)
    let _ := fact_one_le_ofReal_conjugateExp (by norm_num : (1 : ℝ) < q)
    let uStar : ControlLp T 1 q := constCtrl T q (WithLp.toLp 2 ![3])
    let U : Set (ControlLp T 1 q) := {0, uStar}
    have ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a :=
      admissibleIntegrandAssumptions_shiftedSq T 3 (by norm_num) (by norm_num) (by norm_num) μ
    FieldAssumptions F μ ∧
    SmoothFieldAssumptions F μ ∧
    InitialDataAssumption x₀ μ p₀ ∧
    U.Nonempty ∧
    IsWeaklyClosed U ∧
    uStar ∈ U ∧
    (∀ u ∈ U,
      ensembleObjective T q μ R (trackingTerm T μ ν p₀ p₁ ha.p₁_le_p₀ F x₀ a) f α uStar ≤
        ensembleObjective T q μ R (trackingTerm T μ ν p₀ p₁ ha.p₁_le_p₀ F x₀ a) f α u) ∧
    (¬ ∃ (ϑStar : Lp ℝ ⊤ μ) (ηStar : ControlDualLp T 1 q),
      ϑStar ∈ riskSubdifferential μ R (trackingTerm T μ ν p₀ p₁ ha.p₁_le_p₀ F x₀ a uStar) ∧
      ηStar ∈ runningCostSubdifferential T (by norm_num : (1 : ℝ) < q) f uStar ∧
      (-(dualLambda T q μ ν F x₀ a uStar ϑStar + α • ηStar) ∈
        controlNormalCone T 1 q U uStar)) := by
  intro T q p₀ p₁ α μ ν F x₀ a R f _ _ _ _ uStar U ha
  have hF := erratum3a_field_assumptions.1
  have hFs := erratum3a_field_assumptions.2
  have hx₀ : InitialDataAssumption x₀ μ p₀ := (initialDataAssumption_iff).mpr
    ⟨by norm_num, memLp_const 0⟩
  have hT : 0 < T := by norm_num
  have hq : 1 < q := by norm_num
  have _ : IsFiniteMeasure (timeMeasure T) := ⟨by simp⟩
  have hUne : U.Nonempty := ⟨uStar, Or.inr rfl⟩
  have huStar_mem : uStar ∈ U := Or.inr rfl
  have hwclosed : IsWeaklyClosed U := by
    rw [isWeaklyClosed_iff]
    have hU_img : toWeakSpace ℝ (ControlLp T 1 q) '' U =
        {toWeakSpace ℝ (ControlLp T 1 q) 0} ∪ {toWeakSpace ℝ (ControlLp T 1 q) uStar} := by
      ext z; simp [U, or_comm]
    rw [hU_img]
    exact isClosed_singleton.union isClosed_singleton
  have hθ : GoodFieldParam F 1 1 () := by
    rw [goodFieldParam_iff]
    refine ⟨fun _ _ _ ↦ by simp [F], fun _ ↦ ?_⟩
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [F]
  have htraj0 : pointwiseTraj T F x₀ ((0 : ControlLp T 1 q) : ℝ → ControlVec 1) () T = 0 := by
    have h0 := scalar_pointwiseTraj_eq hT.le hq x₀ hθ rfl (0 : ControlLp T 1 q) 0
      (Lp.coeFn_zero _ _ _) (φ := fun _ ↦ 0) (φ' := fun _ ↦ 0) rfl
      (fun _ ↦ hasDerivAt_const _ 0) continuous_const (fun _ _ ↦ by simp) T ⟨hT.le, le_rfl⟩
    simpa [show (WithLp.toLp 2 ![0] : StateVec 1) = 0 by ext j; fin_cases j; simp] using h0
  have htraj_star : pointwiseTraj T F x₀ uStar () T = WithLp.toLp 2 ![3] := by
    have hrhs : ∀ s ∈ Icc 0 T,
        (∑ i : Fin 1, (WithLp.toLp 2 ![3] : ControlVec 1) i •
          F i (WithLp.toLp 2 ![3 * s]) ()) 0 = 3 := by
      intro s _; simp [F]
    have hs := scalar_pointwiseTraj_eq hT.le hq x₀ hθ rfl uStar (WithLp.toLp 2 ![3])
      (coeFn_constCtrl T q (WithLp.toLp 2 ![3])) (φ := fun s ↦ 3 * s) (φ' := fun _ ↦ 3)
      (by norm_num) (fun s ↦ by simpa using (hasDerivAt_id s).const_mul 3) continuous_const hrhs
      T ⟨hT.le, le_rfl⟩
    simpa [T] using hs
  have hJ_val (w : ControlLp T 1 q) (z : StateVec 1) (hz : pointwiseTraj T F x₀ w () T = z) :
      expectationRiskMeasure μ (trackingTerm T μ ν p₀ p₁ ha.p₁_le_p₀ F x₀ a w) =
        (((z 0 - 3) ^ 2 : ℝ) : EReal) := by
    have hae := (ae_dirac_iff .of_discrete).mp
      (coeFn_trackingTerm_ae (ν := ν) hT hq ha.p₁_le_p₀ hF hx₀ ha w)
    have hint : ∫ θ, (trackingTerm T μ ν p₀ p₁ ha.p₁_le_p₀ F x₀ a w : Unit → ℝ) θ ∂μ =
        (z 0 - 3) ^ 2 := by
      rw [integral_dirac, hae]
      dsimp only [ν]
      rw [setIntegral_dirac _ T (Icc 0 T),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hT.le, le_rfl⟩), hz]
    rw [expectationRiskMeasure_apply, hint]
  have hρ0 : runningCost T q f 0 = 0 := by
    have hae : (fun t ↦ f t (((0 : ControlLp T 1 q) : ℝ → ControlVec 1) t)) =ᵐ[timeMeasure T]
        fun _ ↦ 0 := by
      filter_upwards [Lp.coeFn_zero (ControlVec 1) (ENNReal.ofReal q) (timeMeasure T)] with t ht
      dsimp only [f]
      rw [ht]
      simp
    rw [runningCost_apply, integral_congr_ae hae, integral_zero]
  have hρ_star : runningCost T q f uStar = 9 / 2 := by
    have hae : (fun t ↦ f t (uStar t)) =ᵐ[timeMeasure T] fun _ ↦ (9 / 2 : ℝ) := by
      filter_upwards [coeFn_constCtrl T q (WithLp.toLp 2 ![3])] with t ht
      dsimp only [f]
      rw [ht, Function.const_apply, halfSqControlCost_apply, EuclideanSpace.norm_eq,
        Fin.sum_univ_one]
      norm_num
    rw [runningCost_apply, integral_congr_ae hae, integral_const, smul_eq_mul, Measure.real_def,
      Measure.restrict_apply .univ, univ_inter, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal hT.le]
    norm_num [T]
  have hmin : ∀ u ∈ U,
      ensembleObjective T q μ R (trackingTerm T μ ν p₀ p₁ ha.p₁_le_p₀ F x₀ a) f α uStar ≤
        ensembleObjective T q μ R (trackingTerm T μ ν p₀ p₁ ha.p₁_le_p₀ F x₀ a) f α u := by
    intro u hu
    rcases hu with rfl | rfl
    · dsimp only [R]
      rw [ensembleObjective_apply, ensembleObjective_apply,
        hJ_val uStar _ htraj_star, hJ_val 0 _ htraj0, hρ_star, hρ0]
      norm_num [α]
    · exact le_rfl
  refine ⟨hF, hFs, hx₀, hUne, hwclosed, huStar_mem, hmin, ?_⟩
  rintro ⟨ϑStar, ηStar, _, hη, hnorm⟩
  have h_sub_ineq := (mem_runningCostSubdifferential_iff hq).mp hη 0
  rw [hρ_star, hρ0] at h_sub_ineq
  have h_nc_ineq := (mem_controlNormalCone_iff.mp hnorm) 0 (Or.inl rfl)
  have hDJ_zero : ∫ θ, ϑStar θ *
      trackingTermFDerivCLM T q μ ν p₀ p₁ hT.le hq ha.one_le_p₁ ha.p₁_le_p₀
        F hF hFs hx₀ a uStar uStar θ ∂μ = 0 := by
    have hae := (ae_dirac_iff .of_discrete).mp
      (coeFn_trackingTermFDerivCLM_ae_stateGrad (ν := ν) hT hq hF hFs hx₀ ha uStar uStar)
    have hgrad0 : fderiv ℝ (fun z : StateVec 1 ↦ (z 0 - 3) ^ 2) (WithLp.toLp 2 ![3]) = 0 := by
      let p0 : StateVec 1 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
      have h1 : HasFDerivAt (fun z : StateVec 1 ↦ (z 0 - 3) ^ 2)
          ((2 • (p0 (WithLp.toLp 2 ![3]) - 3) ^ (2 - 1)) • p0) (WithLp.toLp 2 ![3]) :=
        ((p0.hasFDerivAt (x := WithLp.toLp 2 ![3])).sub_const 3).pow 2
      have h0 : HasFDerivAt (fun z : StateVec 1 ↦ (z 0 - 3) ^ 2) 0 (WithLp.toLp 2 ![3]) :=
        HasFDerivAt.congr_fderiv h1 (by ext v; simp [p0])
      exact h0.fderiv
    have hdj : (trackingTermFDerivCLM T q μ ν p₀ p₁ hT.le hq ha.one_le_p₁ ha.p₁_le_p₀
        F hF hFs hx₀ a uStar uStar : Unit → ℝ) () = 0 := by
      rw [hae]
      dsimp only [ν]
      rw [setIntegral_dirac _ T (Icc 0 T),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hT.le, le_rfl⟩),
        htraj_star, inner_stateGrad_left, hgrad0]
      simp
    rw [integral_dirac, hdj, mul_zero]
  have hlam_pair := (dualLambda_memLp_and_pairing (ν := ν) hT hq hF hFs hx₀ ha uStar
    ϑStar).2 uStar
  rw [hDJ_zero] at hlam_pair
  have h_sub_pair :
      ∫ t, ⟪((0 - uStar : ControlLp T 1 q) t), ηStar t⟫_ℝ ∂timeMeasure T =
        -∫ t, ⟪uStar t, ηStar t⟫_ℝ ∂timeMeasure T := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (0 : ControlLp T 1 q) uStar,
      Lp.coeFn_zero (ControlVec 1) (ENNReal.ofReal q) (timeMeasure T)] with t h1 h2
    rw [h1, Pi.sub_apply, h2, Pi.zero_apply, zero_sub, inner_neg_left]
  have h_nc_pair :
      ∫ t, ⟪(-(dualLambda T q μ ν F x₀ a uStar ϑStar + α • ηStar) : ControlDualLp T 1 q) t,
          (0 - uStar : ControlLp T 1 q) t⟫_ℝ ∂timeMeasure T =
        ∫ t, ⟪uStar t, ηStar t⟫_ℝ ∂timeMeasure T := by
    have hae : (fun t ↦
        ⟪(-(dualLambda T q μ ν F x₀ a uStar ϑStar + α • ηStar) : ControlDualLp T 1 q) t,
          (0 - uStar : ControlLp T 1 q) t⟫_ℝ) =ᵐ[timeMeasure T]
        fun t ↦ ⟪uStar t, dualLambda T q μ ν F x₀ a uStar ϑStar t⟫_ℝ + ⟪uStar t, ηStar t⟫_ℝ := by
      filter_upwards [Lp.coeFn_neg (dualLambda T q μ ν F x₀ a uStar ϑStar + α • ηStar),
        Lp.coeFn_add (dualLambda T q μ ν F x₀ a uStar ϑStar) (α • ηStar),
        Lp.coeFn_smul α ηStar, Lp.coeFn_sub (0 : ControlLp T 1 q) uStar,
        Lp.coeFn_zero (ControlVec 1) (ENNReal.ofReal q) (timeMeasure T)] with t h1 h2 h3 h4 h5
      rw [h1, Pi.neg_apply, h2, Pi.add_apply, h3, Pi.smul_apply, h4, Pi.sub_apply, h5,
        Pi.zero_apply, zero_sub, inner_neg_left, inner_neg_right, neg_neg, inner_add_left,
        real_inner_smul_left,
        real_inner_comm (dualLambda T q μ ν F x₀ a uStar ϑStar t) (uStar t),
        real_inner_comm (ηStar t) (uStar t)]
      simp [α]
    have _ := holderConjugate_ofReal_conjugateExp hq
    have hint1 : Integrable (fun t ↦ ⟪uStar t, dualLambda T q μ ν F x₀ a uStar ϑStar t⟫_ℝ)
        (timeMeasure T) :=
      ((Lp.memLp uStar).norm.integrable_mul
        (Lp.memLp (dualLambda T q μ ν F x₀ a uStar ϑStar)).norm).mono'
        (continuous_inner.comp_aestronglyMeasurable
          ((Lp.aestronglyMeasurable uStar).prodMk (Lp.aestronglyMeasurable _)))
        (Eventually.of_forall fun t ↦ norm_inner_le_norm _ _)
    have hint2 : Integrable (fun t ↦ ⟪uStar t, ηStar t⟫_ℝ) (timeMeasure T) :=
      ((Lp.memLp uStar).norm.integrable_mul (Lp.memLp ηStar).norm).mono'
        (continuous_inner.comp_aestronglyMeasurable
          ((Lp.aestronglyMeasurable uStar).prodMk (Lp.aestronglyMeasurable ηStar)))
        (Eventually.of_forall fun t ↦ norm_inner_le_norm _ _)
    rw [integral_congr_ae hae, integral_add hint1 hint2, hlam_pair, zero_add]
  rw [h_sub_pair] at h_sub_ineq
  rw [h_nc_pair] at h_nc_ineq
  linarith

/-- Linear constant vector fields on $\Theta = \{0, 1\}$ for Erratum 3(b) satisfy `FieldAssumptions`
and `SmoothFieldAssumptions`. -/
theorem erratum3b_field_assumptions :
    let F : Fin 2 → StateVec 1 → Fin 2 → StateVec 1 :=
      fun i _ θ ↦ WithLp.toLp 2 ![if i = θ then (1 : ℝ) else -2]
    let μ : Measure (Fin 2) := uniformOn (Set.univ : Set (Fin 2))
    FieldAssumptions F μ ∧ SmoothFieldAssumptions F μ := by
  intro F μ
  refine ⟨fieldAssumptions_iff.mpr ⟨1, 2, ?_⟩, smoothFieldAssumptions_iff.mpr ⟨1, ?_⟩⟩
  · rw [fieldAssumptionsWith_iff]
    refine ⟨zero_lt_one, zero_lt_two, fun i ↦ ?_,
      Eventually.of_forall fun _ _ _ _ ↦ by simp [F],
      Eventually.of_forall fun θ i ↦ ?_⟩
    · have hfn : Function.uncurry (F i) =
          (fun θ : Fin 2 ↦ (WithLp.toLp 2 ![if i = θ then (1 : ℝ) else -2] : StateVec 1)) ∘
            Prod.snd := rfl
      rw [hfn]
      exact (measurable_of_countable _).comp measurable_snd
    · rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      fin_cases i <;> fin_cases θ <;> simp [F]
  · rw [smoothFieldAssumptionsWith_iff]
    refine ⟨zero_lt_one, fun _ _ ↦ contDiff_const, fun i ↦ ?_,
      Eventually.of_forall fun _ _ _ _ ↦ by simp [F]⟩
    have heq : (fun p : StateVec 1 × Fin 2 ↦ fderiv ℝ (fun _ : StateVec 1 ↦ F i 0 p.2) p.1) =
        fun _ ↦ 0 := by
      ext ⟨_, θ⟩ v j; simp [F]
    rw [heq]; exact measurable_const

/-- **Erratum 3(b)** (`eq:primal-opt-nosup`, `main.tex:1170-1173`): the single-multiplier primal
optimality inequality $\mathbb{E}_\mu[\vartheta^\star D_u \mathcal{J}_{u^\star}[\delta u]] +
\alpha \rho'(u^\star; \delta u) \ge 0$ (`∀ δu ∈ T_U(u⋆)`) fails without convexity of
$\mathcal{U}$ even when $\mathcal{U}$ is weakly closed. On the weakly closed nonconvex cross-cone
$\mathcal{U} = \{u \in L^2([0, 1], \mathbb{R}^2) : (u_1 = 0 \land u_0 \ge 0) \lor (u_0 = 0 \land
u_1 \ge 0)\}$ with $\Theta = \mathrm{Fin}\,2$, $\mu = \mathrm{uniformOn}$, $\nu = \delta_1$,
$F_0(0) = 1, F_1(0) = -2$, $F_0(1) = -2, F_1(1) = 1$, $x_0 = 0$, $a(t, x) = (x + 2)^2$, $f(t, v)
= \frac{1}{2}\|v\|^2$, $\alpha = 1$, and $\mathcal{R} = \mathrm{AVaR}_{1/2}$, $u^\star = 0$ is a
global minimizer satisfying all standing assumptions, yet no $\vartheta^\star \in \partial
\mathcal{R}(\mathcal{J}_0)$ satisfies `eq:primal-opt-nosup` along both tangent rays $e_0, e_1 \in
T_{\mathcal{U}}(0)$. -/
theorem erratum_primal_nosup_fails_without_convexity :
    let T : ℝ := 1
    let q : ℝ := 2
    let p₀ : ℝ := 5
    let p₁ : ℝ := 5 / 2
    let α : ℝ := 1
    let μ : Measure (Fin 2) := uniformOn (Set.univ : Set (Fin 2))
    let ν : Measure ℝ := Measure.dirac T
    let F : Fin 2 → StateVec 1 → Fin 2 → StateVec 1 :=
      fun i _ θ ↦ WithLp.toLp 2 ![if i = θ then (1 : ℝ) else -2]
    let x₀ : Fin 2 → StateVec 1 := fun _ ↦ 0
    let a : ℝ → StateVec 1 → Fin 2 → ℝ := fun _ x _ ↦ (x 0 - (-2)) ^ 2
    let R := avarRiskMeasure μ (1 / 2)
    let f := halfSqControlCost (k := 2)
    let _ : IsProbabilityMeasure μ := ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ
    let _ := fact_one_le_ofReal_of_one_lt (by norm_num : (1 : ℝ) < q)
    let _ := fact_one_le_ofReal_of_one_lt (by norm_num : (1 : ℝ) < p₀)
    let _ := fact_one_le_ofReal_of_one_lt (by norm_num : (1 : ℝ) < p₁)
    let U : Set (ControlLp T 2 q) :=
      {u | ((∀ᵐ t ∂timeMeasure T, u t 1 = 0) ∧ (∀ᵐ t ∂timeMeasure T, 0 ≤ u t 0)) ∨
           ((∀ᵐ t ∂timeMeasure T, u t 0 = 0) ∧ (∀ᵐ t ∂timeMeasure T, 0 ≤ u t 1))}
    let uStar : ControlLp T 2 q := 0
    have hF := erratum3b_field_assumptions.1
    have hFs := erratum3b_field_assumptions.2
    have hx₀ : InitialDataAssumption x₀ μ p₀ := (initialDataAssumption_iff).mpr
      ⟨by norm_num, memLp_const 0⟩
    have ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a :=
      admissibleIntegrandAssumptions_shiftedSq T (-2) (by norm_num) (by norm_num) (by norm_num) μ
    U.Nonempty ∧
    IsWeaklyClosed U ∧
    uStar ∈ U ∧
    (∀ u ∈ U,
      ensembleObjective T q μ R (trackingTerm T μ ν p₀ p₁ ha.p₁_le_p₀ F x₀ a) f α uStar ≤
        ensembleObjective T q μ R (trackingTerm T μ ν p₀ p₁ ha.p₁_le_p₀ F x₀ a) f α u) ∧
    (¬ ∃ ϑStar ∈ riskSubdifferential μ R (trackingTerm T μ ν p₀ p₁ ha.p₁_le_p₀ F x₀ a uStar),
      ∀ δu ∈ posTangentConeAt U uStar,
        0 ≤ ∫ θ, ϑStar θ *
            trackingTermFDerivCLM T q μ ν p₀ p₁ (by norm_num) (by norm_num) ha.one_le_p₁
              ha.p₁_le_p₀ F hF hFs hx₀ a uStar δu θ ∂μ +
          α * directionalDeriv (runningCost T q f) uStar δu) := by
  intro T q p₀ p₁ α μ ν F x₀ a R f _ _ _ _ U uStar hF hFs hx₀ ha
  have hT : 0 < T := by norm_num
  have hq : 1 < q := by norm_num
  have _ : IsFiniteMeasure (timeMeasure T) := ⟨by simp⟩
  let U₀ : Set (ControlLp T 2 q) :=
    {u | (∀ᵐ t ∂timeMeasure T, u t 1 = 0) ∧ (∀ᵐ t ∂timeMeasure T, 0 ≤ u t 0)}
  let U₁ : Set (ControlLp T 2 q) :=
    {u | (∀ᵐ t ∂timeMeasure T, u t 0 = 0) ∧ (∀ᵐ t ∂timeMeasure T, 0 ≤ u t 1)}
  have hU_eq : U = U₀ ∪ U₁ := rfl
  have hbranch_wclosed (i j : Fin 2) :
      IsWeaklyClosed
        {u : ControlLp T 2 q |
          (∀ᵐ t ∂timeMeasure T, u t j = 0) ∧ (∀ᵐ t ∂timeMeasure T, 0 ≤ u t i)} := by
    let S : Set (ControlLp T 2 q) :=
      (controlToCoordCLM T q j) ⁻¹' {0} ∩
        (controlToCoordCLM T q i) ⁻¹' (Ici (0 : Lp ℝ (ENNReal.ofReal q) (timeMeasure T)))
    have hS_eq :
        {u : ControlLp T 2 q |
          (∀ᵐ t ∂timeMeasure T, u t j = 0) ∧ (∀ᵐ t ∂timeMeasure T, 0 ≤ u t i)} = S := by
      ext u
      simp only [S, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_Ici, mem_ofPred_eq]
      constructor <;> rintro ⟨h1, h2⟩
      · refine ⟨Lp.ext_iff.mpr ?_, ?_⟩
        · filter_upwards [coeFn_controlToCoordCLM T q j u,
            Lp.coeFn_zero ℝ (ENNReal.ofReal q) (timeMeasure T), h1] with t ha hb hc
          rw [ha, hb, Pi.zero_apply, hc]
        · rw [← Lp.coeFn_nonneg]
          filter_upwards [coeFn_controlToCoordCLM T q i u, h2] with t ha hb
          rw [Pi.zero_apply, ha]; exact hb
      · refine ⟨?_, ?_⟩
        · have hz := Lp.ext_iff.mp h1
          filter_upwards [coeFn_controlToCoordCLM T q j u,
            Lp.coeFn_zero ℝ (ENNReal.ofReal q) (timeMeasure T), hz] with t ha hb hc
          rw [← ha, hc, hb, Pi.zero_apply]
        · rw [← Lp.coeFn_nonneg] at h2
          filter_upwards [coeFn_controlToCoordCLM T q i u, h2] with t ha hb
          rw [← ha]; exact hb
    have hS_conv : Convex ℝ S := by
      intro x hx y hy c₁ c₂ hc₁ hc₂ _
      rcases hx with ⟨hx0, hx1⟩
      rcases hy with ⟨hy0, hy1⟩
      refine ⟨?_, ?_⟩
      · rw [mem_preimage, mem_singleton_iff] at hx0 hy0 ⊢
        simp only [map_add, map_smul, hx0, hy0, smul_zero, add_zero]
      · simp only [mem_preimage, mem_Ici] at hx1 hy1 ⊢
        rw [map_add, map_smul, map_smul, ← Lp.coeFn_nonneg]
        filter_upwards [Lp.coeFn_add (c₁ • controlToCoordCLM T q i x)
            (c₂ • controlToCoordCLM T q i y),
          Lp.coeFn_smul c₁ (controlToCoordCLM T q i x),
          Lp.coeFn_smul c₂ (controlToCoordCLM T q i y),
          (Lp.coeFn_nonneg _).mpr hx1, (Lp.coeFn_nonneg _).mpr hy1] with t hadd hsm1 hsm2 hx_t hy_t
        rw [Pi.zero_apply] at hx_t hy_t ⊢
        rw [hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        exact add_nonneg (mul_nonneg hc₁ hx_t) (mul_nonneg hc₂ hy_t)
    have hS_closed : IsClosed S :=
      (isClosed_singleton.preimage (controlToCoordCLM T q j).continuous).inter
        (isClosed_Ici.preimage (controlToCoordCLM T q i).continuous)
    rw [hS_eq, isWeaklyClosed_iff]
    have hcl := hS_conv.toWeakSpace_closure ℝ
    rw [hS_closed.closure_eq] at hcl
    rw [hcl]
    exact isClosed_closure
  have hwclosed : IsWeaklyClosed U := by
    rw [isWeaklyClosed_iff, hU_eq, image_union]
    exact (isWeaklyClosed_iff.mp (hbranch_wclosed 0 1)).union
      (isWeaklyClosed_iff.mp (hbranch_wclosed 1 0))
  have huStar_mem : uStar ∈ U := by
    left
    refine ⟨?_, ?_⟩ <;>
      filter_upwards [Lp.coeFn_zero (ControlVec 2) (ENNReal.ofReal q) (timeMeasure T)] with t ht
    · rw [show uStar = 0 from rfl, ht]; simp
    · rw [show uStar = 0 from rfl, ht]; simp
  have hUne : U.Nonempty := ⟨uStar, huStar_mem⟩
  have hθ_good (θ : Fin 2) : GoodFieldParam F 1 2 θ := by
    rw [goodFieldParam_iff]
    refine ⟨fun _ _ _ ↦ by simp [F], fun i ↦ ?_⟩
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    fin_cases i <;> fin_cases θ <;> simp [F]
  have h_traj_eval (w : ControlLp T 2 q) (θ : Fin 2) :
      pointwiseTraj T F x₀ w θ T =
        WithLp.toLp 2 ![∫ s in (0 : ℝ)..T, ∑ i : Fin 2, w s i * (F i 0 θ) 0] := by
    have hlin : pointwiseTraj T F x₀ w θ T =
        ∫ s in (0 : ℝ)..T, pointwiseRHS F w θ s (pointwiseTraj T F x₀ w θ s) := by
      simpa [x₀] using pointwiseTraj_eq_add_intervalIntegral hT.le x₀ (hθ_good θ) hq w T
        ⟨hT.le, le_rfl⟩
    have hcongr : ∫ s in (0 : ℝ)..T, pointwiseRHS F w θ s (pointwiseTraj T F x₀ w θ s) =
        ∫ s in (0 : ℝ)..T, ∑ i : Fin 2, w s i • F i 0 θ :=
      intervalIntegral.integral_congr fun s _ ↦ by
        rw [pointwiseRHS_apply]
    rw [hlin, hcongr]
    ext j; fin_cases j; dsimp
    have hint_f (i : Fin 2) : IntervalIntegrable (fun s ↦ w s i • F i 0 θ) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
        (((EuclideanSpace.proj (𝕜 := ℝ) i : ControlVec 2 →L[ℝ] ℝ).integrableOn_comp
          (integrableOn_control hq w)).smul_const (F i 0 θ))
    let hproj : StateVec 1 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
    have hmap := hproj.intervalIntegral_comp_comm
      (IntervalIntegrable.sum Finset.univ fun i _ ↦ hint_f i)
    simp only [Finset.sum_apply] at hmap
    change hproj (∫ s in (0 : ℝ)..T, ∑ i : Fin 2, w s i • F i 0 θ) = _
    rw [← hmap]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp [hproj]
  have hmin : ∀ u ∈ U,
      ensembleObjective T q μ R (trackingTerm T μ ν p₀ p₁ ha.p₁_le_p₀ F x₀ a) f α uStar ≤
        ensembleObjective T q μ R (trackingTerm T μ ν p₀ p₁ ha.p₁_le_p₀ F x₀ a) f α u := by
    have hJ0 : ∀ᵐ θ ∂μ, (trackingTerm T μ ν p₀ p₁ ha.p₁_le_p₀ F x₀ a uStar : Fin 2 → ℝ) θ = 4 := by
      filter_upwards [coeFn_trackingTerm_ae (ν := ν) hT hq ha.p₁_le_p₀ hF hx₀ ha uStar] with θ hθ
      rw [hθ, setIntegral_dirac _ T (Icc 0 T),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hT.le, le_rfl⟩), h_traj_eval uStar θ]
      have h0 :
          ∫ s in (0 : ℝ)..T, ∑ i : Fin 2, (uStar : ℝ → ControlVec 2) s i * (F i 0 θ) 0 = 0 := by
        refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
        filter_upwards [ae_restrict_Ioc_of_ae_timeMeasure ⟨hT.le, le_rfl⟩
          (Lp.coeFn_zero (ControlVec 2) (ENNReal.ofReal q) (timeMeasure T))] with s hs hs_mem
        rw [show uStar = 0 from rfl, hs hs_mem]
        simp
      rw [h0]; norm_num [a]
    have hR0 : R (trackingTerm T μ ν p₀ p₁ ha.p₁_le_p₀ F x₀ a uStar) = ((4 : ℝ) : EReal) := by
      rw [show R = avarRiskMeasure μ (1 / 2) from rfl, avarRiskMeasure_apply,
        l1ExpectedShortfall_uniformOn_fin2, forall_of_ae_uniformOn_fin hJ0 0,
        forall_of_ae_uniformOn_fin hJ0 1, max_self]
    have hρ0 : runningCost T q f uStar = 0 := by
      have hae : (fun t ↦ f t (uStar t)) =ᵐ[timeMeasure T] fun _ ↦ 0 := by
        filter_upwards [Lp.coeFn_zero (ControlVec 2) (ENNReal.ofReal q) (timeMeasure T)] with t ht
        dsimp only [f]
        rw [show uStar = 0 from rfl, ht]
        simp
      rw [runningCost_apply, integral_congr_ae hae, integral_zero]
    intro u hu
    have hρ_nn : 0 ≤ runningCost T q f u := by
      rw [runningCost_apply]
      exact integral_nonneg fun t ↦ by dsimp only [f]; rw [halfSqControlCost_apply]; positivity
    have h4_le_R : ((4 : ℝ) : EReal) ≤ R (trackingTerm T μ ν p₀ p₁ ha.p₁_le_p₀ F x₀ a u) := by
      rw [show R = avarRiskMeasure μ (1 / 2) from rfl, avarRiskMeasure_apply,
        l1ExpectedShortfall_uniformOn_fin2, EReal.coe_le_coe_iff]
      have haeJ := coeFn_trackingTerm_ae (ν := ν) hT hq ha.p₁_le_p₀ hF hx₀ ha u
      rcases hu with ⟨hu1, hu0⟩ | ⟨hu0, hu1⟩
      · have hJ_at0 : 4 ≤ (trackingTerm T μ ν p₀ p₁ ha.p₁_le_p₀ F x₀ a u : Fin 2 → ℝ) 0 := by
          rw [forall_of_ae_uniformOn_fin haeJ 0]
          dsimp only [ν]
          rw [setIntegral_dirac _ T (Icc 0 T),
            ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hT.le, le_rfl⟩), h_traj_eval u 0]
          have hcongr : ∫ s in (0 : ℝ)..T, ∑ i : Fin 2, (u : ℝ → ControlVec 2) s i * (F i 0 0) 0 =
              ∫ s in (0 : ℝ)..T, (u : ℝ → ControlVec 2) s 0 := by
            refine intervalIntegral.integral_congr_ae ?_
            filter_upwards [ae_restrict_Ioc_of_ae_timeMeasure ⟨hT.le, le_rfl⟩ hu1] with s hs hs_mem
            rw [Fin.sum_univ_two, hs hs_mem, zero_mul, add_zero]
            simp [F]
          have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..T, (u : ℝ → ControlVec 2) s 0 := by
            rw [intervalIntegral.integral_of_le hT.le]
            exact integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset
              (Ioc_subset_Icc_self) hu0)
          rw [hcongr]
          simp only [a, Matrix.cons_val_zero, sub_neg_eq_add]
          nlinarith
        exact hJ_at0.trans (le_max_left _ _)
      · have hJ_at1 : 4 ≤ (trackingTerm T μ ν p₀ p₁ ha.p₁_le_p₀ F x₀ a u : Fin 2 → ℝ) 1 := by
          rw [forall_of_ae_uniformOn_fin haeJ 1]
          dsimp only [ν]
          rw [setIntegral_dirac _ T (Icc 0 T),
            ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hT.le, le_rfl⟩), h_traj_eval u 1]
          have hcongr : ∫ s in (0 : ℝ)..T, ∑ i : Fin 2, (u : ℝ → ControlVec 2) s i * (F i 0 1) 0 =
              ∫ s in (0 : ℝ)..T, (u : ℝ → ControlVec 2) s 1 := by
            refine intervalIntegral.integral_congr_ae ?_
            filter_upwards [ae_restrict_Ioc_of_ae_timeMeasure ⟨hT.le, le_rfl⟩ hu0] with s hs hs_mem
            rw [Fin.sum_univ_two, hs hs_mem, zero_mul, zero_add]
            simp [F]
          have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..T, (u : ℝ → ControlVec 2) s 1 := by
            rw [intervalIntegral.integral_of_le hT.le]
            exact integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset
              (Ioc_subset_Icc_self) hu1)
          rw [hcongr]
          simp only [a, Matrix.cons_val_zero, sub_neg_eq_add]
          nlinarith
        exact hJ_at1.trans (le_max_right _ _)
    rw [ensembleObjective_apply, ensembleObjective_apply, hR0, hρ0, mul_zero, EReal.coe_zero,
      add_zero]
    exact le_trans h4_le_R
      (le_add_of_nonneg_right (EReal.coe_nonneg.mpr (mul_nonneg zero_le_one hρ_nn)))
  refine ⟨hUne, hwclosed, huStar_mem, hmin, ?_⟩
  rintro ⟨ϑStar, hϑ_mem, hnosup⟩
  have hβ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have ⟨hϑ_bnd, hϑ_int⟩ := mem_riskSubdifferential_avarRiskMeasure_bounds hβ hϑ_mem
  have hϑ0_nn : 0 ≤ ϑStar 0 := (forall_of_ae_uniformOn_fin hϑ_bnd 0).1
  have hϑ1_nn : 0 ≤ ϑStar 1 := (forall_of_ae_uniformOn_fin hϑ_bnd 1).1
  have hϑ_sum : ϑStar 0 + ϑStar 1 = 2 := by
    rw [TauCeti.Probability.integral_uniformOn_univ, Fin.sum_univ_two, Fintype.card_fin] at hϑ_int
    norm_num [smul_eq_mul] at hϑ_int
    linarith
  let e₀ : ControlVec 2 := WithLp.toLp 2 ![1, 0]
  let e₁ : ControlVec 2 := WithLp.toLp 2 ![0, 1]
  let δu₀ : ControlLp T 2 q := constCtrl T q e₀
  let δu₁ : ControlLp T 2 q := constCtrl T q e₁
  have hδu₀_mem : δu₀ ∈ posTangentConeAt U uStar := by
    rw [mem_posTangentConeAt_iff_seq huStar_mem]
    refine ⟨fun _ ↦ δu₀, fun m ↦ 1 / ((m : ℝ) + 1), tendsto_const_nhds,
      fun m ↦ by positivity, tendsto_one_div_add_atTop_nhds_zero_nat, fun m ↦ ?_⟩
    left
    refine ⟨?_, ?_⟩ <;>
      filter_upwards [Lp.coeFn_add uStar (((1 : ℝ) / ((m : ℝ) + 1)) • δu₀),
        Lp.coeFn_zero (ControlVec 2) (ENNReal.ofReal q) (timeMeasure T),
        Lp.coeFn_smul ((1 : ℝ) / ((m : ℝ) + 1)) δu₀,
        coeFn_constCtrl T q e₀] with t hadd hz hsmul hconst
    · rw [hadd, Pi.add_apply, show uStar = 0 from rfl, hz, Pi.zero_apply, zero_add, hsmul,
        Pi.smul_apply, hconst, Function.const_apply]
      simp [e₀]
    · rw [hadd, Pi.add_apply, show uStar = 0 from rfl, hz, Pi.zero_apply, zero_add, hsmul,
        Pi.smul_apply, hconst, Function.const_apply]
      simp only [Fin.isValue, Matrix.cons_val_zero, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, mul_one, e₀]
      positivity
  have hδu₁_mem : δu₁ ∈ posTangentConeAt U uStar := by
    rw [mem_posTangentConeAt_iff_seq huStar_mem]
    refine ⟨fun _ ↦ δu₁, fun m ↦ 1 / ((m : ℝ) + 1), tendsto_const_nhds,
      fun m ↦ by positivity, tendsto_one_div_add_atTop_nhds_zero_nat, fun m ↦ ?_⟩
    right
    refine ⟨?_, ?_⟩ <;>
      filter_upwards [Lp.coeFn_add uStar (((1 : ℝ) / ((m : ℝ) + 1)) • δu₁),
        Lp.coeFn_zero (ControlVec 2) (ENNReal.ofReal q) (timeMeasure T),
        Lp.coeFn_smul ((1 : ℝ) / ((m : ℝ) + 1)) δu₁,
        coeFn_constCtrl T q e₁] with t hadd hz hsmul hconst
    · rw [hadd, Pi.add_apply, show uStar = 0 from rfl, hz, Pi.zero_apply, zero_add, hsmul,
        Pi.smul_apply, hconst, Function.const_apply]
      simp [e₁]
    · rw [hadd, Pi.add_apply, show uStar = 0 from rfl, hz, Pi.zero_apply, zero_add, hsmul,
        Pi.smul_apply, hconst, Function.const_apply]
      simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul, mul_one, e₁]
      positivity
  have h_dir0 (δu : ControlLp T 2 q) : directionalDeriv (runningCost T q f) uStar δu = 0 := by
    have hρ_zero : runningCost T q f uStar = 0 := by
      have hae : (fun t ↦ f t (uStar t)) =ᵐ[timeMeasure T] fun _ ↦ 0 := by
        filter_upwards [Lp.coeFn_zero (ControlVec 2) (ENNReal.ofReal q) (timeMeasure T)] with t ht
        dsimp only [f]
        rw [show uStar = 0 from rfl, ht]
        simp
      rw [runningCost_apply, integral_congr_ae hae, integral_zero]
    have hquot : ∀ τ : ℝ, 0 < τ →
        (runningCost T q f (uStar + τ • δu) - runningCost T q f uStar) / τ =
          τ * runningCost T q f δu := by
      intro τ hτ
      have hae : (fun t ↦ f t ((uStar + τ • δu) t)) =ᵐ[timeMeasure T]
          fun t ↦ τ ^ 2 * f t (δu t) := by
        filter_upwards [Lp.coeFn_add uStar (τ • δu),
          Lp.coeFn_zero (ControlVec 2) (ENNReal.ofReal q) (timeMeasure T),
          Lp.coeFn_smul τ δu] with t hadd hz hsmul
        dsimp only [f]
        rw [hadd, Pi.add_apply, show uStar = 0 from rfl, hz, Pi.zero_apply, zero_add, hsmul,
          Pi.smul_apply, halfSqControlCost_apply, halfSqControlCost_apply, norm_smul,
          Real.norm_of_nonneg hτ.le, mul_pow]
        ring
      rw [hρ_zero, sub_zero, runningCost_apply, integral_congr_ae hae, integral_const_mul,
        ← runningCost_apply]
      field_simp [hτ.ne']
    have htend : Tendsto (fun τ : ℝ ↦ (runningCost T q f (uStar + τ • δu) -
        runningCost T q f uStar) / τ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have ht0 : Tendsto (fun τ : ℝ ↦ τ * runningCost T q f δu) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using ((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds).mul_const
          (runningCost T q f δu)
      exact ht0.congr' (eventually_nhdsWithin_of_forall fun τ hτ ↦ (hquot τ hτ).symm)
    exact Tendsto.directionalDeriv_eq htend
  have hDJ_val (v : ControlLp T 2 q) (vVal : ControlVec 2)
      (hv : (v : ℝ → ControlVec 2) =ᵐ[timeMeasure T] Function.const ℝ vVal) (θ : Fin 2) :
      (trackingTermFDerivCLM T q μ ν p₀ p₁ hT.le hq ha.one_le_p₁ ha.p₁_le_p₀
        F hF hFs hx₀ a uStar v : Fin 2 → ℝ) θ = 4 * (∑ i : Fin 2, vVal i * (F i 0 θ) 0) := by
    have hae := coeFn_trackingTermFDerivCLM_ae_stateGrad (ν := ν) hT hq hF hFs hx₀ ha uStar v
    have htraj0 : pointwiseTraj T F x₀ uStar θ T = 0 := by
      have h0 := scalar_pointwiseTraj_eq hT.le hq x₀ (hθ_good θ) rfl uStar 0
        (Lp.coeFn_zero _ _ _) (φ := fun _ ↦ 0) (φ' := fun _ ↦ 0) rfl
        (fun _ ↦ hasDerivAt_const _ 0) continuous_const (fun _ _ ↦ by simp) T ⟨hT.le, le_rfl⟩
      simpa [show (WithLp.toLp 2 ![0] : StateVec 1) = 0 by ext j; fin_cases j; simp] using h0
    have hsm_all : GoodSmoothParam F 1 θ := by
      rw [goodSmoothParam_iff]
      refine ⟨fun _ ↦ contDiff_const, fun i x₁ x₂ ↦ ?_⟩
      have hder (x : StateVec 1) : fderiv ℝ (fun y : StateVec 1 ↦ F i y θ) x = 0 := by
        exact (hasFDerivAt_const (F i 0 θ) x).fderiv
      rw [hder x₁, hder x₂, sub_self, norm_zero]
      exact mul_nonneg zero_le_one (norm_nonneg _)
    have hy := scalar_pointwiseLinTraj_zero_eq hT.le zero_le_one hq x₀ (hθ_good θ)
      hsm_all rfl v vVal hv (c := ∑ i : Fin 2, vVal i * (F i 0 θ) 0) (by simp) T ⟨hT.le, le_rfl⟩
    have hy' : pointwiseLinTraj T F x₀ uStar v θ T =
        WithLp.toLp 2 ![(∑ i : Fin 2, vVal i * (F i 0 θ) 0) * T] := by
      simpa only [show (0 : ControlLp T 2 q) = uStar from rfl] using hy
    have hgrad : fderiv ℝ (fun z : StateVec 1 ↦ (z 0 - (-2)) ^ 2) 0 =
        (4 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 0 := by
      let p0 : StateVec 1 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
      have h1 : HasFDerivAt (fun z : StateVec 1 ↦ (z 0 - (-2)) ^ 2)
          ((2 • (p0 0 - (-2)) ^ (2 - 1)) • p0) 0 :=
        ((p0.hasFDerivAt (x := (0 : StateVec 1))).sub_const (-2 : ℝ)).pow 2
      have h2 : HasFDerivAt (fun z : StateVec 1 ↦ (z 0 - (-2)) ^ 2) ((4 : ℝ) • p0) 0 :=
        HasFDerivAt.congr_fderiv h1 (by ext w; simp [p0]; norm_num)
      exact h2.fderiv
    rw [forall_of_ae_uniformOn_fin hae θ]
    dsimp only [ν]
    rw [setIntegral_dirac _ T (Icc 0 T),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hT.le, le_rfl⟩), htraj0, hy',
      inner_stateGrad_left, hgrad]
    simp [T, smul_eq_mul, mul_comm]
  have hineq0 := hnosup δu₀ hδu₀_mem
  have hineq1 := hnosup δu₁ hδu₁_mem
  rw [h_dir0 δu₀, mul_zero, add_zero, TauCeti.Probability.integral_uniformOn_univ,
    Fin.sum_univ_two, Fintype.card_fin] at hineq0
  rw [h_dir0 δu₁, mul_zero, add_zero, TauCeti.Probability.integral_uniformOn_univ,
    Fin.sum_univ_two, Fintype.card_fin] at hineq1
  rw [hDJ_val δu₀ e₀ (coeFn_constCtrl T q e₀) 0, hDJ_val δu₀ e₀ (coeFn_constCtrl T q e₀) 1]
    at hineq0
  rw [hDJ_val δu₁ e₁ (coeFn_constCtrl T q e₁) 0, hDJ_val δu₁ e₁ (coeFn_constCtrl T q e₁) 1]
    at hineq1
  simp only [Fin.sum_univ_two, e₀, e₁, F, smul_eq_mul] at hineq0 hineq1
  norm_num at hineq0 hineq1
  linarith

end NonconvexControlErrata

end Papers.arxiv_2605_02791
