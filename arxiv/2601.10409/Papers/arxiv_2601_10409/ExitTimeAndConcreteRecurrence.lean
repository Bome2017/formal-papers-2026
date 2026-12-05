module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marcin Kotowski and Michał Oszmaniec, "Tight bounds on recurrence time in closed quantum systems",
arXiv:2601.10409 (v3), https://arxiv.org/abs/2601.10409. Original paper copyright (c) 2026 Marcin
Kotowski and Michał Oszmaniec, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
licensors is implied. See README.md. -/

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2601_10409.ConcreteStatePacking
public import Papers.arxiv_2601_10409.InverseSpeedLimit
public import Papers.arxiv_2601_10409.StateRecurrence

import PaperLib.Dynamics.Torus.KroneckerContinuous
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.NumberTheory.Real.Irrational

/-!
# Double-Commutator Operator Norm, Concrete State Recurrence, and Exit-Time Criterion

This module formalizes four components of Marcin Kotowski and Michał Oszmaniec, *"Tight bounds on
recurrence time in closed quantum systems"* (`arXiv:2601.10409v3`), proved under standard Lean
axioms:

1. **Operator-norm bound for `doubleCommutator`**: upgrades `abs_inner_doubleCommutator_le` via
   spectral diagonalization to `‖X_H v‖ ≤ (⟨ΔH²⟩ + √⟨ΔH⁴⟩) ‖v‖`
   (`norm_doubleCommutator_toEuclideanLin_le`) and `‖X_H‖ ≤ ⟨ΔH²⟩ + √⟨ΔH⁴⟩`
   (`opNorm_doubleCommutator_le`).
2. **Concrete state recurrence bound**: proves `t_rec(ε) ≤ (ε / √(2 ⟨ΔH²⟩)) (2π / ε + 1)^{d - 1}`
   for `0 < ε < ε_* / 2` (`state_recTime_le_concrete`) across all dimensions `d`.
3. **Rational-independence criterion for finite exit time**: proves the necessary bound
   `(max (2 |a_k|² - 1) 0)² ≤ 1 - ε²`, the sufficient strict bound under `ℚ`-linearly independent
   eigenvalues, and the exact strict-threshold equivalence for both eigenbasis and general Hermitian
   evolutions, together with `2`- and `3`-dimensional counterexamples.
4. **Exact Mandelstam–Tamm lower bound**: proves `arcsin ε / √⟨ΔH²⟩ ≤ t_exit(ε)`
   (`PRL_main.tex:309`) via Cauchy–Schwarz and the Mean Value Theorem on
   `θ(t) = arcsin √(1 - F(t))`.

## Main declarations

* `norm_doubleCommutator_toEuclideanLin_le`, `opNorm_doubleCommutator_le`: operator-norm bounds on
  `doubleCommutator H ψ₀`.
* `state_recTime_le_concrete`: concrete state recurrence bound below `criticalScale ψ₀.1 H / 2`.
* `max_two_mul_norm_sq_sub_one_le_norm_inner_eigenEvolveVec`, `pureTraceDist_eigenEvolveVec_sq_le`,
  `le_one_sub_sq_of_hasFiniteExitTime`, `hasFiniteExitTime_of_linearIndependent`,
  `exists_pos_lt_pureTraceDist_eigenEvolveVec_iff`: eigenbasis finite-exit-time criterion.
* `le_one_sub_sq_of_hasFiniteExitTime_evolvePureState`,
  `hasFiniteExitTime_evolvePureState_of_linearIndependent`,
  `exists_pos_lt_pureTraceDist_evolveVec_iff`: general Hermitian finite-exit-time criterion.
* `counterexample_propS8_unsquared`, `counterexample_propS8_boundary`: counterexamples for the
  unsquared right-hand side (`d = 2`) and the non-strict boundary equality (`d = 3`).
* `arcsin_div_sqrt_variance_le_exitTime`: exact Mandelstam–Tamm lower bound
  `Real.arcsin ε / √⟨ΔH²⟩ ≤ t_exit(ε)`.

## Source correspondence

*  (`PRL_appendix.tex:210-233`) ↔
  `norm_doubleCommutator_toEuclideanLin_le`, `opNorm_doubleCommutator_le`.
*  (`PRL_main.tex:311-316`) ↔ `state_recTime_le_concrete`.
* `PRL_main.tex:309` (Mandelstam–Tamm `arcsin ε / √⟨ΔH²⟩ ≤ t_exit(ε)`) ↔
  `arcsin_div_sqrt_variance_le_exitTime`.
* `PRL_supplement.tex:508-561` (Proposition S9, , lines `519-524`) ↔
  `max_two_mul_norm_sq_sub_one_le_norm_inner_eigenEvolveVec`, `pureTraceDist_eigenEvolveVec_sq_le`,
  `le_one_sub_sq_of_hasFiniteExitTime`, `hasFiniteExitTime_of_linearIndependent`,
  `exists_pos_lt_pureTraceDist_eigenEvolveVec_iff`,
  `le_one_sub_sq_of_hasFiniteExitTime_evolvePureState`,
  `hasFiniteExitTime_evolvePureState_of_linearIndependent`,
  `exists_pos_lt_pureTraceDist_evolveVec_iff`.

## Formalization notes

* In `PRL_supplement.tex:522` (`arXiv:2601.10409v3`), `1 - ε² ≥ max{2 max_k |a_k|² - 1, 0}` omits
  the square from `(2 p₁ - 1)²` (`counterexample_propS8_unsquared`) and includes boundary equality,
  where the torus infimum need not be attained at finite `t > 0` (`counterexample_propS8_boundary`).
-/

public section

namespace Papers.arxiv_2601_10409

open scoped InnerProductSpace Matrix

/-! ### 1. Operator-Norm Bound for the Double Commutator `X_H` -/

section DoubleCommutatorOpNorm

variable {d : ℕ}

private lemma abs_eigenvalues_doubleCommutator_le {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) {ψ₀ : EuclideanSpace ℂ (Fin d)} (hψ : IsPureStateVec ψ₀) (k : Fin d) :
    |(isHermitian_doubleCommutator hH ψ₀).eigenvalues k| ≤
      hamiltonianVariance ψ₀ H + Real.sqrt (hamiltonianFourthMoment ψ₀ H) := by
  let X := doubleCommutator H ψ₀
  let hX := isHermitian_doubleCommutator hH ψ₀
  let e : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single k 1
  let u : EuclideanSpace ℂ (Fin d) := fromEigenbasis X hX e
  have he_norm_sq : ‖e‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ x : Fin d, ‖e x‖ ^ 2 = if x = k then 1 else 0 := fun x ↦ by
      by_cases hx : x = k <;> simp [e, PiLp.single_apply, hx]
    simp [hterm]
  have hu_norm_sq : ‖u‖ ^ 2 = 1 := by
    rw [norm_fromEigenbasis X hX e, he_norm_sq]
  have hinner : (⟪u, X.toEuclideanLin u⟫_ℂ).re = hX.eigenvalues k := by
    have hc : ⟪u, X.toEuclideanLin u⟫_ℂ = (hX.eigenvalues k : ℂ) := by
      rw [← inner_toEigenbasis X hX u (X.toEuclideanLin u), toEigenbasis_toEuclideanLin X hX u,
        show toEigenbasis X hX u = e from toEigenbasis_fromEigenbasis X hX e]
      simp [e, diagonalHamiltonian_def, PiLp.inner_apply, PiLp.single_apply, Matrix.toLpLin_apply]
    rw [hc, Complex.ofReal_re]
  have hbd := abs_inner_doubleCommutator_le hH hψ u
  rwa [hinner, hu_norm_sq, mul_one] at hbd

/-- Euclidean vector-norm bound for the Hermitian double commutator `doubleCommutator H ψ₀`:
for every pure state vector `ψ₀` and vector `v`,
`‖(doubleCommutator H ψ₀).toEuclideanLin v‖ ≤ (⟨ΔH²⟩ + √⟨ΔH⁴⟩) ‖v‖`. -/
theorem norm_doubleCommutator_toEuclideanLin_le {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) {ψ₀ : EuclideanSpace ℂ (Fin d)} (hψ : IsPureStateVec ψ₀)
    (v : EuclideanSpace ℂ (Fin d)) :
    ‖(doubleCommutator H ψ₀).toEuclideanLin v‖ ≤
      (hamiltonianVariance ψ₀ H + Real.sqrt (hamiltonianFourthMoment ψ₀ H)) * ‖v‖ := by
  let X := doubleCommutator H ψ₀
  let hX := isHermitian_doubleCommutator hH ψ₀
  let B : ℝ := hamiltonianVariance ψ₀ H + Real.sqrt (hamiltonianFourthMoment ψ₀ H)
  have hB_nn : 0 ≤ B := add_nonneg (hamiltonianVariance_nonneg hH) (Real.sqrt_nonneg _)
  let w : EuclideanSpace ℂ (Fin d) := toEigenbasis X hX v
  have hw_norm : ‖w‖ = ‖v‖ := norm_toEigenbasis X hX v
  have hnorm_eq : ‖X.toEuclideanLin v‖ =
      ‖(diagonalHamiltonian hX.eigenvalues).toEuclideanLin w‖ := by
    rw [← norm_toEigenbasis X hX (X.toEuclideanLin v), toEigenbasis_toEuclideanLin X hX v]
  have hsq_le : ‖(diagonalHamiltonian hX.eigenvalues).toEuclideanLin w‖ ^ 2 ≤ (B * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, ← hw_norm, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk_eq : ((diagonalHamiltonian hX.eigenvalues).toEuclideanLin w) k =
        (hX.eigenvalues k : ℂ) * w k := by
      simp [diagonalHamiltonian_def, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    have hk_bd : |hX.eigenvalues k| ^ 2 ≤ B ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_eigenvalues_doubleCommutator_le hH hψ k) 2
    rw [hk_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right hk_bd (sq_nonneg _)
  rw [← hnorm_eq] at hsq_le
  nlinarith [norm_nonneg (X.toEuclideanLin v), mul_nonneg hB_nn (norm_nonneg v)]

/-- Operator-norm bound on `doubleCommutator H ψ₀` viewed as a continuous linear operator on
`EuclideanSpace ℂ (Fin d)`: `‖X_H‖ ≤ ⟨ΔH²⟩ + √⟨ΔH⁴⟩`. -/
theorem opNorm_doubleCommutator_le {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) {ψ₀ : EuclideanSpace ℂ (Fin d)} (hψ : IsPureStateVec ψ₀) :
    ‖LinearMap.toContinuousLinearMap (doubleCommutator H ψ₀).toEuclideanLin‖ ≤
      hamiltonianVariance ψ₀ H + Real.sqrt (hamiltonianFourthMoment ψ₀ H) := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg (hamiltonianVariance_nonneg hH) (Real.sqrt_nonneg _)) fun v ↦ ?_
  simpa using norm_doubleCommutator_toEuclideanLin_le hH hψ v

end DoubleCommutatorOpNorm

/-! ### 2. Concrete State Recurrence Bound Below Half the Critical Scale -/

section ConcreteStateRecurrence

private lemma norm_exp_I_ofReal_aux (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_neg_I_mul_mul (a b : ℝ) :
    ‖Complex.exp (-Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  rw [show -Complex.I * (a : ℂ) * (b : ℂ) = Complex.I * ((-(a * b) : ℝ) : ℂ) by
    push_cast; ring]
  exact norm_exp_I_ofReal_aux (-(a * b))

private lemma criticalScale_le_one_half {d : ℕ} {ψ₀ : EuclideanSpace ℂ (Fin d)}
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (hψ : IsPureStateVec ψ₀) :
    criticalScale ψ₀ H ≤ 1 / 2 := by
  let V := hamiltonianVariance ψ₀ H
  let M₄ := hamiltonianFourthMoment ψ₀ H
  have hV_nn : 0 ≤ V := hamiltonianVariance_nonneg hH
  have hV_le : V ≤ Real.sqrt M₄ :=
    Real.le_sqrt_of_sq_le (sq_hamiltonianVariance_le_hamiltonianFourthMoment hH hψ)
  rw [criticalScale_def]
  by_cases hV0 : V = 0
  · simp [V, hV0]
  · have hV_pos : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm hV0)
    have hden_pos : 0 < V + Real.sqrt M₄ := by linarith
    rw [div_le_div_iff₀ hden_pos two_pos]
    linarith

private lemma hamiltonianVariance_diagonalHamiltonian_eq {d : ℕ}
    (lam : Fin d → ℝ) (a : EuclideanSpace ℂ (Fin d)) :
    hamiltonianVariance a (diagonalHamiltonian lam) =
      ∑ k : Fin d, ‖a k‖ ^ 2 * (lam k - ∑ j : Fin d, ‖a j‖ ^ 2 * lam j) ^ 2 := by
  let c : ℝ := ∑ j : Fin d, ‖a j‖ ^ 2 * lam j
  have hexp : expectation a (diagonalHamiltonian lam) = c := by
    simpa [c, pow_one] using expectation_diagonalHamiltonian_pow lam a 1
  have hshift : shiftedHamiltonian a (diagonalHamiltonian lam) =
      diagonalHamiltonian (fun k ↦ lam k - c) := by
    ext i j
    rw [shiftedHamiltonian_def, hexp, diagonalHamiltonian_def, diagonalHamiltonian_def]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  rw [hamiltonianVariance_def, hshift, expectation_diagonalHamiltonian_pow]

private lemma state_recTime_le_concrete_two (H : Matrix (Fin 2) (Fin 2) ℂ) (hH : H.IsHermitian)
    (ψ₀ : PureState 2) {ε : ℝ} (hε₀ : 0 < ε) (hε_lt : ε < criticalScale ψ₀.1 H)
    (hV_pos : 0 < hamiltonianVariance ψ₀.1 H) :
    recTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε ≤
      (ε / Real.sqrt (2 * hamiltonianVariance ψ₀.1 H)) * (2 * Real.pi / ε + 1) ^ (2 - 1) := by
  let a := toEigenbasis H hH ψ₀.1
  let lam := hH.eigenvalues
  let V := hamiltonianVariance ψ₀.1 H
  let G : ℝ := |lam 1 - lam 0|
  have ha : IsPureStateVec a := isPureStateVec_toEigenbasis hH ψ₀.2
  have ha_sum : ‖a 0‖ ^ 2 + ‖a 1‖ ^ 2 = 1 := by
    simpa [Fin.sum_univ_two] using isPureStateVec_iff_sum_norm_sq.mp ha
  have hV_eq : V = ‖a 0‖ ^ 2 * ‖a 1‖ ^ 2 * G ^ 2 := by
    have h1 : V = hamiltonianVariance a (diagonalHamiltonian lam) :=
      hamiltonianVariance_eq_eigenbasis hH ψ₀.2
    have hq : ‖a 1‖ ^ 2 = 1 - ‖a 0‖ ^ 2 := by linarith
    rw [h1, hamiltonianVariance_diagonalHamiltonian_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp only [G]
    rw [sq_abs, hq]
    ring
  have hpq_le : ‖a 0‖ ^ 2 * ‖a 1‖ ^ 2 ≤ 1 / 4 := by
    nlinarith [sq_nonneg (‖a 0‖ ^ 2 - ‖a 1‖ ^ 2), ha_sum]
  have hV_le : V ≤ (G / 2) ^ 2 := by rw [hV_eq]; nlinarith [sq_nonneg G, hpq_le]
  have hG_pos : 0 < G := by
    by_contra! hG_le
    have hG0 : G = 0 := le_antisymm hG_le (abs_nonneg _)
    rw [hG0] at hV_eq; linarith [hV_pos]
  have hsqrtV_pos : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV_pos
  have hsqrtV_le : 2 * Real.sqrt V ≤ G := by
    have hle : Real.sqrt V ≤ G / 2 := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ G / 2)]; exact Real.sqrt_le_sqrt hV_le
    linarith
  let T_per : ℝ := 2 * Real.pi / G
  have hT_pos : 0 < T_per := div_pos (by positivity) hG_pos
  let c : ℂ := Complex.exp (-Complex.I * (lam 0 : ℂ) * (T_per : ℂ))
  have hc_norm : ‖c‖ = 1 := norm_exp_neg_I_mul_mul (lam 0) T_per
  have heig_per : eigenEvolveVec lam T_per a = c • a := by
    have hm : ∃ m : ℤ, -lam 1 * T_per = -lam 0 * T_per + (m : ℝ) * (2 * Real.pi) := by
      by_cases hle : lam 0 ≤ lam 1
      · refine ⟨-1, ?_⟩
        have hG_val : G = lam 1 - lam 0 := abs_of_nonneg (sub_nonneg.mpr hle)
        have hprod : (lam 1 - lam 0) * T_per = 2 * Real.pi := by
          dsimp [T_per]; rw [← hG_val]; exact mul_div_cancel₀ _ hG_pos.ne'
        push_cast; linarith
      · refine ⟨1, ?_⟩
        have hG_val : G = -(lam 1 - lam 0) := abs_of_neg (sub_neg.mpr (lt_of_not_ge hle))
        have hprod : (lam 1 - lam 0) * T_per = -(2 * Real.pi) := by
          have hGT : G * T_per = 2 * Real.pi := mul_div_cancel₀ _ hG_pos.ne'
          rw [hG_val, neg_mul] at hGT; linarith
        push_cast; linarith
    rcases hm with ⟨m, hm_eq⟩
    ext k; fin_cases k
    · simp [eigenEvolveVec_apply, c, mul_comm]
    · simp only [Fin.mk_one, eigenEvolveVec_apply, PiLp.smul_apply, smul_eq_mul, c]
      have hexp1 : Complex.exp (-Complex.I * (lam 1 : ℂ) * (T_per : ℂ)) =
          Complex.exp (-Complex.I * (lam 0 : ℂ) * (T_per : ℂ)) := by
        rw [show -Complex.I * (lam 1 : ℂ) * (T_per : ℂ) =
            Complex.I * ((-lam 1 * T_per : ℝ) : ℂ) by push_cast; ring,
          hm_eq, show Complex.I * ((-lam 0 * T_per + (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
            -Complex.I * (lam 0 : ℂ) * (T_per : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) by
            push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hexp1, mul_comm]
  let x : ℝ → PureState 2 := fun t ↦ evolvePureState H hH t ψ₀
  have hx0 : x 0 = ψ₀ := Subtype.ext (by simp [x, evolvePureState_coe])
  have hdist_per : ∀ t : ℝ, dist ψ₀ (x (t + T_per)) = dist ψ₀ (x t) := fun t ↦ by
    have hvec : eigenEvolveVec lam (t + T_per) a = c • eigenEvolveVec lam t a := by
      rw [eigenEvolveVec_add, heig_per]; ext k; simp [eigenEvolveVec_apply, mul_assoc]
    simp only [x, PureState.dist_eq, evolvePureState_coe, pureTraceDist_evolveVec_eq_eigenEvolveVec]
    change pureTraceDist a (eigenEvolveVec lam (t + T_per) a) =
      pureTraceDist a (eigenEvolveVec lam t a)
    rw [hvec, pureTraceDist_smul_right hc_norm]
  have hdist_T : dist ψ₀ (x T_per) = 0 := by simpa [hx0] using hdist_per 0
  have hfin : HasFiniteExitTime x ψ₀ ε :=
    hasFiniteExitTime_of_lt_criticalScale hH ψ₀ hε₀ hε_lt
  have hexit_lt : exitTime x ψ₀ ε < T_per := by
    by_contra! hge
    let τ := exitTime x ψ₀ ε
    have hlt : dist ψ₀ (x (τ - T_per)) < ε :=
      dist_lt_of_lt_exitTime hx0 hε₀ (by linarith) (by linarith)
    have hper : dist ψ₀ (x τ) = dist ψ₀ (x (τ - T_per)) := by
      simpa [sub_add_cancel] using hdist_per (τ - T_per)
    have heq : dist ψ₀ (x τ) = ε :=
      dist_exitTime_eq (continuous_evolvePureState H hH ψ₀) hx0 hε₀ hfin
    linarith
  have hrec_le_T : recTime x ψ₀ ε ≤ T_per :=
    recTime_le_of_mem hexit_lt (hdist_T.trans_le hε₀.le)
  have hT_le_pi : T_per ≤ Real.pi / Real.sqrt V := by
    calc
      T_per = 2 * Real.pi / G := rfl
      _ ≤ 2 * Real.pi / (2 * Real.sqrt V) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrtV_le
      _ = Real.pi / Real.sqrt V := by field_simp [hsqrtV_pos.ne']
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have h1_le_sqrt2 : 1 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hrhs_eq : (ε / Real.sqrt (2 * V)) * (2 * Real.pi / ε + 1) ^ (2 - 1) =
      (Real.sqrt 2 * Real.pi) / Real.sqrt V + ε / Real.sqrt (2 * V) := by
    have h2_div : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
      rw [div_eq_iff hsqrt2_pos.ne', Real.mul_self_sqrt zero_le_two]
    calc
      (ε / Real.sqrt (2 * V)) * (2 * Real.pi / ε + 1) ^ (2 - 1)
          = (ε / (Real.sqrt 2 * Real.sqrt V)) * (2 * Real.pi / ε + 1) := by
        rw [show 2 - 1 = 1 by rfl, pow_one, Real.sqrt_mul zero_le_two V]
      _ = ((2 / Real.sqrt 2) * Real.pi) / Real.sqrt V + ε / (Real.sqrt 2 * Real.sqrt V) := by
        rw [mul_add, mul_one, show (ε / (Real.sqrt 2 * Real.sqrt V)) * (2 * Real.pi / ε) =
          ((2 / Real.sqrt 2) * Real.pi) / Real.sqrt V from by field_simp [hε₀.ne']]
      _ = (Real.sqrt 2 * Real.pi) / Real.sqrt V + ε / Real.sqrt (2 * V) := by
        rw [h2_div, Real.sqrt_mul zero_le_two V]
  calc
    recTime x ψ₀ ε ≤ T_per := hrec_le_T
    _ ≤ 1 * (Real.pi / Real.sqrt V) := by rw [one_mul]; exact hT_le_pi
    _ ≤ Real.sqrt 2 * (Real.pi / Real.sqrt V) :=
      mul_le_mul_of_nonneg_right h1_le_sqrt2 (by positivity)
    _ ≤ (Real.sqrt 2 * Real.pi) / Real.sqrt V + ε / Real.sqrt (2 * V) := by
      rw [mul_div_assoc']; exact le_add_of_nonneg_right (by positivity)
    _ = (ε / Real.sqrt (2 * V)) * (2 * Real.pi / ε + 1) ^ (2 - 1) := hrhs_eq.symm

/-- Explicit concrete state recurrence bound below half the critical scale: for any Hermitian
Hamiltonian `H`, initial pure state `ψ₀ : PureState d`, and `0 < ε < criticalScale ψ₀.1 H / 2`,
`recTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε ≤ (ε / √(2 ⟨ΔH²⟩)) * (2π / ε + 1) ^ (d - 1)`. -/
theorem state_recTime_le_concrete {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (ψ₀ : PureState d) {ε : ℝ} (hε₀ : 0 < ε)
    (hε_lt : ε < criticalScale ψ₀.1 H / 2) :
    recTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε ≤
      (ε / Real.sqrt (2 * hamiltonianVariance ψ₀.1 H)) * (2 * Real.pi / ε + 1) ^ (d - 1) := by
  let V := hamiltonianVariance ψ₀.1 H
  have hcrit_le_half : criticalScale ψ₀.1 H ≤ 1 / 2 := criticalScale_le_one_half hH ψ₀.2
  have hε_lt_crit : ε < criticalScale ψ₀.1 H := by linarith
  have hcrit_pos : 0 < criticalScale ψ₀.1 H := hε₀.trans hε_lt_crit
  have hε_quarter : ε < 1 / 4 := by linarith
  have hV_pos : 0 < V := by
    by_contra! hV_le
    have hV0 : hamiltonianVariance ψ₀.1 H = 0 :=
      le_antisymm hV_le (hamiltonianVariance_nonneg hH)
    rw [criticalScale_def, hV0, zero_div] at hcrit_pos
    exact lt_irrefl 0 hcrit_pos
  rcases d with _ | _ | _ | m
  · exfalso; have hsum := isPureStateVec_iff_sum_norm_sq.mp ψ₀.2; simp at hsum
  · exfalso
    let a := toEigenbasis H hH ψ₀.1
    have ha_sum : ‖a 0‖ ^ 2 = 1 := by
      simpa using isPureStateVec_iff_sum_norm_sq.mp (isPureStateVec_toEigenbasis hH ψ₀.2)
    have hV0 : V = 0 := by
      dsimp only [V]
      rw [hamiltonianVariance_eq_eigenbasis hH ψ₀.2, hamiltonianVariance_diagonalHamiltonian_eq]
      simp [a, ha_sum]
    linarith
  · exact state_recTime_le_concrete_two H hH ψ₀ hε₀ hε_lt_crit hV_pos
  · let x : ℝ → PureState (m + 3) := fun t ↦ evolvePureState H hH t ψ₀
    have hrec_pack := recTime_le_exitTime_mul_packingNumber (isIsometricFlow_evolvePureState H hH)
      (fun t ↦ evolvePureState_mem_stateTorus H hH t ψ₀) (continuous_evolvePureState H hH ψ₀)
      hε₀ (bddAbove_packingCardSet_stateTorus H hH ψ₀ hε₀)
    have hexit_le := exitTime_le_sqrt_two_mul_div_of_lt_half_criticalScale hH ψ₀ hε₀ hε_lt
    have htwo_pack := two_mul_packingNumber_stateTorus_le (by omega : 3 ≤ m + 3)
      H hH ψ₀ hε₀ hε_quarter
    have hpack_le : (packingNumber (stateTorus H hH ψ₀) ε : ℝ) ≤
        (1 / 2 : ℝ) * (2 * Real.pi / ε + 1) ^ (m + 2) := by
      rw [show m + 3 - 1 = m + 2 by omega] at htwo_pack
      linarith
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    have hsqrt2_div : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
      rw [div_eq_div_iff two_ne_zero hsqrt2_pos.ne', one_mul, Real.mul_self_sqrt zero_le_two]
    calc
      recTime x ψ₀ ε
          ≤ ((Real.sqrt 2 * ε) / Real.sqrt V) *
              ((1 / 2 : ℝ) * (2 * Real.pi / ε + 1) ^ (m + 2)) :=
            hrec_pack.trans (mul_le_mul hexit_le hpack_le (Nat.cast_nonneg _) (by positivity))
      _ = (Real.sqrt 2 / 2) * ((ε / Real.sqrt V) * (2 * Real.pi / ε + 1) ^ (m + 2)) := by ring
      _ = (1 / Real.sqrt 2) * ((ε / Real.sqrt V) * (2 * Real.pi / ε + 1) ^ (m + 2)) := by
          rw [hsqrt2_div]
      _ = (ε / Real.sqrt (2 * V)) * (2 * Real.pi / ε + 1) ^ (m + 3 - 1) := by
          rw [show m + 3 - 1 = m + 2 by omega, Real.sqrt_mul zero_le_two V]
          ring

end ConcreteStateRecurrence

/-! ### 3. Rational Independence Criterion for Finite Exit Time and Counterexamples -/

section ExitTimeCriterion

variable {d : ℕ}

private lemma nonempty_fin_of_pureState (ψ₀ : PureState d) : Nonempty (Fin d) := by
  by_contra hne; rw [not_nonempty_iff] at hne
  have h1 : ∑ k : Fin d, ‖ψ₀.1 k‖ ^ 2 = 1 := isPureStateVec_iff_sum_norm_sq.mp ψ₀.2
  simp at h1

private lemma norm_exp_I_sub_exp_I_le (x y : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖ ≤ |x - y| := by
  have hre : (Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))).re =
      Real.cos x - Real.cos y := by
    rw [Complex.sub_re, mul_comm Complex.I (x : ℂ), mul_comm Complex.I (y : ℂ),
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re]
  have him : (Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))).im =
      Real.sin x - Real.sin y := by
    rw [Complex.sub_im, mul_comm Complex.I (x : ℂ), mul_comm Complex.I (y : ℂ),
      Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im]
  have hnsq : ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖ ^ 2 =
      4 * Real.sin ((x - y) / 2) ^ 2 := by
    have h1 : ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖ ^ 2 =
        (Real.cos x - Real.cos y) ^ 2 + (Real.sin x - Real.sin y) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]; ring
    have h2 : 1 - Real.cos (x - y) = 2 * Real.sin ((x - y) / 2) ^ 2 := by
      nth_rw 1 [show x - y = 2 * ((x - y) / 2) by ring]; rw [Real.cos_two_mul]
      linarith [Real.cos_sq_add_sin_sq ((x - y) / 2)]
    linarith [Real.cos_sq_add_sin_sq x, Real.cos_sq_add_sin_sq y, Real.cos_sub x y]
  have hsin_le : 4 * Real.sin ((x - y) / 2) ^ 2 ≤ |x - y| ^ 2 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := (x - y) / 2)) 2
    rw [sq_abs, sq_abs] at hsq; rw [sq_abs]; linarith
  have hsq := hnsq.trans_le hsin_le
  nlinarith [norm_nonneg (Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))),
    abs_nonneg (x - y)]

/-- Reverse-triangle lower bound on the modulus of the survival amplitude along any eigenbasis
evolution: `max (2 * ‖ψ₀.1 k‖ ^ 2 - 1) 0 ≤ ‖⟪ψ₀.1, eigenEvolveVec lam t ψ₀.1⟫_ℂ‖`. -/
theorem max_two_mul_norm_sq_sub_one_le_norm_inner_eigenEvolveVec (ψ₀ : PureState d)
    (lam : Fin d → ℝ) (t : ℝ) (k : Fin d) :
    max (2 * ‖ψ₀.1 k‖ ^ 2 - 1) 0 ≤ ‖⟪ψ₀.1, eigenEvolveVec lam t ψ₀.1⟫_ℂ‖ := by
  refine max_le ?_ (norm_nonneg _)
  rw [inner_eigenEvolveVec]
  let term : Fin d → ℂ :=
    fun j ↦ (‖ψ₀.1 j‖ ^ 2 : ℂ) * Complex.exp (-Complex.I * (lam j : ℂ) * (t : ℂ))
  have hnorm_term : ∀ j : Fin d, ‖term j‖ = ‖ψ₀.1 j‖ ^ 2 := fun j ↦ by
    simp only [term, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg (ψ₀.1 j)), norm_exp_neg_I_mul_mul, mul_one]
  have hnorm_rest : ‖∑ j ∈ Finset.univ.erase k, term j‖ ≤ 1 - ‖ψ₀.1 k‖ ^ 2 := by
    have hsum_er : ∑ j ∈ Finset.univ.erase k, ‖term j‖ = 1 - ‖ψ₀.1 k‖ ^ 2 := by
      rw [Finset.sum_congr rfl fun j _ ↦ hnorm_term j]
      linarith [Finset.add_sum_erase Finset.univ (fun j ↦ ‖ψ₀.1 j‖ ^ 2) (Finset.mem_univ k),
        isPureStateVec_iff_sum_norm_sq.mp ψ₀.2]
    exact (norm_sum_le _ _).trans_eq hsum_er
  have htri : ‖term k‖ ≤ ‖∑ j : Fin d, term j‖ + ‖∑ j ∈ Finset.univ.erase k, term j‖ := by
    have h := (Finset.add_sum_erase Finset.univ term (Finset.mem_univ k)).symm
    rw [show term k = (∑ j : Fin d, term j) - ∑ j ∈ Finset.univ.erase k, term j by
      rw [h, add_sub_cancel_right]]
    exact norm_sub_le _ _
  change 2 * ‖ψ₀.1 k‖ ^ 2 - 1 ≤ ‖∑ j : Fin d, term j‖
  linarith [hnorm_term k]

/-- Upper bound on the squared trace distance along any eigenbasis evolution:
`pureTraceDist ψ₀.1 (eigenEvolveVec lam t ψ₀.1) ^ 2 ≤ 1 - (max (2 * ‖ψ₀.1 k‖ ^ 2 - 1) 0) ^ 2`. -/
theorem pureTraceDist_eigenEvolveVec_sq_le (ψ₀ : PureState d) (lam : Fin d → ℝ) (t : ℝ)
    (k : Fin d) :
    pureTraceDist ψ₀.1 (eigenEvolveVec lam t ψ₀.1) ^ 2 ≤
      1 - (max (2 * ‖ψ₀.1 k‖ ^ 2 - 1) 0) ^ 2 := by
  have hsq : (max (2 * ‖ψ₀.1 k‖ ^ 2 - 1) 0) ^ 2 ≤ ‖⟪ψ₀.1, eigenEvolveVec lam t ψ₀.1⟫_ℂ‖ ^ 2 :=
    pow_le_pow_left₀ (le_max_right _ _)
      (max_two_mul_norm_sq_sub_one_le_norm_inner_eigenEvolveVec ψ₀ lam t k) 2
  rw [sq_pureTraceDist ψ₀.2 (isPureStateVec_eigenEvolveVec ψ₀.2), pureFidelity_def]
  linarith

/-- Necessary condition for finite exit time in the eigenbasis: if `0 ≤ ε` and
`HasFiniteExitTime (fun t ↦ eigenEvolvePureState lam t ψ₀) ψ₀ ε`, then for every `k : Fin d`,
`(max (2 * ‖ψ₀.1 k‖ ^ 2 - 1) 0) ^ 2 ≤ 1 - ε ^ 2`. -/
theorem le_one_sub_sq_of_hasFiniteExitTime {ψ₀ : PureState d} {lam : Fin d → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε)
    (hfin : HasFiniteExitTime (fun t ↦ eigenEvolvePureState lam t ψ₀) ψ₀ ε) (k : Fin d) :
    (max (2 * ‖ψ₀.1 k‖ ^ 2 - 1) 0) ^ 2 ≤ 1 - ε ^ 2 := by
  rcases hfin with ⟨t, _, hdist⟩
  rw [PureState.dist_eq, eigenEvolvePureState_coe] at hdist
  have hsq : ε ^ 2 ≤ pureTraceDist ψ₀.1 (eigenEvolveVec lam t ψ₀.1) ^ 2 :=
    pow_le_pow_left₀ hε hdist 2
  linarith [pureTraceDist_eigenEvolveVec_sq_le ψ₀ lam t k]

private lemma exists_angles_zero_sum_three {A B C : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hC0 : 0 ≤ C)
    (hA : A ≤ 1 / 2) (hB : B ≤ 1 / 2) (hC : C ≤ 1 / 2) (hsum : A + B + C = 1) :
    ∃ θ₁ θ₃ : ℝ,
      (A : ℂ) * Complex.exp (Complex.I * (θ₁ : ℂ)) + (B : ℂ) +
        (C : ℂ) * Complex.exp (Complex.I * (θ₃ : ℂ)) = 0 := by
  by_cases hA_zero : A = 0
  · refine ⟨0, Real.pi, ?_⟩
    rw [hA_zero, show B = 1 / 2 by linarith, show C = 1 / 2 by linarith, Complex.ofReal_zero,
      zero_mul, zero_add, mul_comm Complex.I _, Complex.exp_pi_mul_I]; push_cast; ring
  · by_cases hB_zero : B = 0
    · refine ⟨0, Real.pi, ?_⟩
      rw [show A = 1 / 2 by linarith, hB_zero, show C = 1 / 2 by linarith, Complex.ofReal_zero,
        add_zero, mul_zero, Complex.exp_zero, mul_one, mul_comm Complex.I _,
        Complex.exp_pi_mul_I]; push_cast; ring
    · by_cases hC_zero : C = 0
      · refine ⟨Real.pi, 0, ?_⟩
        rw [show A = 1 / 2 by linarith, show B = 1 / 2 by linarith, hC_zero, Complex.ofReal_zero,
          zero_mul, add_zero, mul_comm Complex.I _, Complex.exp_pi_mul_I]; push_cast; ring
      · have hAp : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA_zero)
        have hBp : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB_zero)
        have hCp : 0 < C := lt_of_le_of_ne hC0 (Ne.symm hC_zero)
        let u₁ : ℝ := (C ^ 2 - A ^ 2 - B ^ 2) / (2 * A * B)
        let u₃ : ℝ := (A ^ 2 - B ^ 2 - C ^ 2) / (2 * B * C)
        have hu₁_lo : -1 ≤ u₁ := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
        have hu₁_hi : u₁ ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
        have hu₃_lo : -1 ≤ u₃ := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
        have hu₃_hi : u₃ ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
        refine ⟨Real.arccos u₁, -Real.arccos u₃, ?_⟩
        have hexp1 : Complex.exp (Complex.I * (Real.arccos u₁ : ℂ)) =
            (u₁ : ℂ) + (Real.sqrt (1 - u₁ ^ 2) : ℂ) * Complex.I := by
          rw [mul_comm, Complex.exp_ofReal_mul_I, Real.cos_arccos hu₁_lo hu₁_hi, Real.sin_arccos]
        have hexp3 : Complex.exp (Complex.I * ((-Real.arccos u₃ : ℝ) : ℂ)) =
            (u₃ : ℂ) - (Real.sqrt (1 - u₃ ^ 2) : ℂ) * Complex.I := by
          rw [mul_comm, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
            Real.cos_arccos hu₃_lo hu₃_hi, Real.sin_arccos]; push_cast; ring
        have hre_eq : A * u₁ + B + C * u₃ = 0 := by
          dsimp [u₁, u₃]; field_simp [hAp.ne', hBp.ne', hCp.ne']; ring
        have him_sq : (A * Real.sqrt (1 - u₁ ^ 2)) ^ 2 = (C * Real.sqrt (1 - u₃ ^ 2)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith)]
          dsimp [u₁, u₃]; field_simp [hAp.ne', hBp.ne', hCp.ne']; ring
        have him_eq : A * Real.sqrt (1 - u₁ ^ 2) = C * Real.sqrt (1 - u₃ ^ 2) := by
          nlinarith [mul_nonneg hAp.le (Real.sqrt_nonneg (1 - u₁ ^ 2)),
            mul_nonneg hCp.le (Real.sqrt_nonneg (1 - u₃ ^ 2))]
        rw [hexp1, hexp3]; apply Complex.ext <;> [simp [hre_eq]; (simp; linarith)]

private lemma exists_alpha_norm_sum_lt [Nonempty (Fin d)] {p : Fin d → ℝ}
    (hp_nonneg : ∀ k, 0 ≤ p k) (hp_sum : ∑ k : Fin d, p k = 1) {B : ℝ} (hB_pos : 0 < B)
    (hlt : ∀ k : Fin d, max (2 * p k - 1) 0 < B) :
    ∃ α : Fin d → ℝ,
      ‖∑ k : Fin d, (p k : ℂ) * Complex.exp (-Complex.I * ((2 * Real.pi * α k : ℝ) : ℂ))‖ < B := by
  classical
  by_cases hbig : ∃ k₀ : Fin d, 1 / 2 < p k₀
  · rcases hbig with ⟨k₀, hk₀⟩
    refine ⟨fun k ↦ if k = k₀ then 0 else 1 / 2, ?_⟩
    have hsum_val : ∑ k : Fin d, (p k : ℂ) *
        Complex.exp (-Complex.I * ((2 * Real.pi * (if k = k₀ then 0 else 1 / 2) : ℝ) : ℂ)) =
        ((2 * p k₀ - 1 : ℝ) : ℂ) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
      have hpi : Complex.exp (-Complex.I * ((2 * Real.pi * (1 / 2) : ℝ) : ℂ)) = -1 := by
        rw [show -Complex.I * ((2 * Real.pi * (1 / 2) : ℝ) : ℂ) = -(Real.pi * Complex.I) by
          push_cast; ring, Complex.exp_neg_pi_mul_I]
      have hcongr : ∑ k ∈ Finset.univ.erase k₀, (p k : ℂ) * Complex.exp (-Complex.I *
          ((2 * Real.pi * (if k = k₀ then 0 else 1 / 2) : ℝ) : ℂ)) =
          ∑ k ∈ Finset.univ.erase k₀, -(p k : ℂ) := Finset.sum_congr rfl fun k hk ↦ by
        simp only [(Finset.mem_erase.mp hk).1, ↓reduceIte, hpi, mul_neg, mul_one]
      have hsum_er : ∑ k ∈ Finset.univ.erase k₀, p k = 1 - p k₀ := by
        linarith [Finset.add_sum_erase Finset.univ p (Finset.mem_univ k₀)]
      simp only [↓reduceIte, mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one]
      rw [hcongr, Finset.sum_neg_distrib, ← Complex.ofReal_sum, hsum_er]; push_cast; ring
    rw [hsum_val, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    simpa [max_eq_left (by linarith : 0 ≤ 2 * p k₀ - 1)] using hlt k₀
  · push Not at hbig
    let F : Finset (Fin d) :=
      Finset.univ.filter fun m ↦ 1 / 2 ≤ ∑ k : Fin d, if k ≤ m then p k else 0
    have hF_ne : F.Nonempty := by
      have hd_pos : 0 < d := Fin.pos (Classical.arbitrary (Fin d))
      let m_max : Fin d := ⟨d - 1, Nat.sub_lt hd_pos zero_lt_one⟩
      refine ⟨m_max, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simp [show ∀ k : Fin d, k ≤ m_max from fun k ↦ Nat.le_pred_of_lt k.2, hp_sum]; norm_num
    let m₀ : Fin d := F.min' hF_ne
    have hm₀_ge : 1 / 2 ≤ ∑ k : Fin d, if k ≤ m₀ then p k else 0 :=
      (Finset.mem_filter.mp (Finset.min'_mem F hF_ne)).2
    let A : ℝ := ∑ k : Fin d, if k < m₀ then p k else 0
    let B_val : ℝ := p m₀
    let C : ℝ := ∑ k : Fin d, if m₀ < k then p k else 0
    have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun k _ ↦ by
      split_ifs <;> [exact hp_nonneg k; exact le_rfl]
    have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun k _ ↦ by
      split_ifs <;> [exact hp_nonneg k; exact le_rfl]
    have hB_ite : B_val = ∑ k : Fin d, if k = m₀ then p k else 0 := by simp [B_val]
    have hABC_sum : A + B_val + C = 1 := by
      have hpart : ∀ k : Fin d, (if k < m₀ then p k else 0) + (if k = m₀ then p k else 0) +
          (if m₀ < k then p k else 0) = p k := fun k ↦ by
        rcases lt_trichotomy k m₀ with hlt' | rfl | hgt' <;>
          simp [*, ne_of_lt, ne_of_gt, not_lt_of_gt]
      dsimp only [A, C]; rw [hB_ite, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun k _ ↦ hpart k).trans hp_sum
    have hA_le_sum : A + B_val = ∑ k : Fin d, if k ≤ m₀ then p k else 0 := by
      have hpart : ∀ k : Fin d, (if k < m₀ then p k else 0) + (if k = m₀ then p k else 0) =
          if k ≤ m₀ then p k else 0 := fun k ↦ by
        rcases lt_trichotomy k m₀ with hlt' | rfl | hgt' <;>
          simp [*, le_of_lt, ne_of_lt, ne_of_gt, not_lt_of_gt, not_le_of_gt]
      dsimp only [A]; rw [hB_ite, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ hpart k
    have hA_le : A ≤ 1 / 2 := by
      by_cases hm₀_zero : m₀.1 = 0
      · have hA0 : A = 0 := Finset.sum_eq_zero fun k _ ↦ by
          split_ifs with hk <;> [ (exfalso; have : k.1 < m₀.1 := hk; omega); rfl ]
        linarith
      · let m' : Fin d := ⟨m₀.1 - 1, by omega⟩
        have hm'_sum : (∑ k : Fin d, if k ≤ m' then p k else 0) < 1 / 2 := by
          have : m' ∉ F :=
            fun hm' ↦ (Finset.min'_le F m' hm').not_gt (show m₀.1 - 1 < m₀.1 by omega)
          simpa [F] using this
        have hA_eq : A = ∑ k : Fin d, if k ≤ m' then p k else 0 := Finset.sum_congr rfl fun k _ ↦ by
          simp [show k < m₀ ↔ k ≤ m' by change k.1 < m₀.1 ↔ k.1 ≤ m₀.1 - 1; omega]
        linarith
    rcases exists_angles_zero_sum_three hA_nonneg (hp_nonneg m₀) hC_nonneg hA_le (hbig m₀)
      (by linarith) hABC_sum with ⟨θ₁, θ₃, hzero⟩
    let α : Fin d → ℝ := fun k ↦
      if k < m₀ then -θ₁ / (2 * Real.pi) else if k = m₀ then 0 else -θ₃ / (2 * Real.pi)
    refine ⟨α, ?_⟩
    have hsum_zero : ∑ k : Fin d, (p k : ℂ) *
        Complex.exp (-Complex.I * ((2 * Real.pi * α k : ℝ) : ℂ)) = 0 := by
      have hpi : (2 * Real.pi) ≠ 0 := by positivity
      have hterm : ∀ k : Fin d,
          (p k : ℂ) * Complex.exp (-Complex.I * ((2 * Real.pi * α k : ℝ) : ℂ)) =
            ((if k < m₀ then p k else 0 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ₁ : ℂ)) +
            ((if k = m₀ then p k else 0 : ℝ) : ℂ) +
            ((if m₀ < k then p k else 0 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ₃ : ℂ)) := by
        intro k; rcases lt_trichotomy k m₀ with hlt' | rfl | hgt'
        · simp [α, hlt', hlt'.ne, hlt'.not_gt,
            show 2 * Real.pi * (-θ₁ / (2 * Real.pi)) = -θ₁ by field_simp [hpi]]
        · simp [α]
        · simp [α, hgt', hgt'.ne', hgt'.not_gt,
            show 2 * Real.pi * (-θ₃ / (2 * Real.pi)) = -θ₃ by field_simp [hpi]]
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
      simpa only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, A, B_val, C] using hzero
    rw [hsum_zero, norm_zero]; exact hB_pos

/-- Sufficient condition for finite exit time in the eigenbasis under rational independence:
if `LinearIndependent ℚ lam`, `0 < ε`, and `(max (2 * ‖ψ₀.1 k‖ ^ 2 - 1) 0) ^ 2 < 1 - ε ^ 2` for
every `k : Fin d`, then `HasFiniteExitTime (fun t ↦ eigenEvolvePureState lam t ψ₀) ψ₀ ε`. -/
theorem hasFiniteExitTime_of_linearIndependent {lam : Fin d → ℝ}
    (hli : LinearIndependent ℚ lam) (ψ₀ : PureState d) {ε : ℝ} (hε : 0 < ε)
    (hlt : ∀ k : Fin d, (max (2 * ‖ψ₀.1 k‖ ^ 2 - 1) 0) ^ 2 < 1 - ε ^ 2) :
    HasFiniteExitTime (fun t ↦ eigenEvolvePureState lam t ψ₀) ψ₀ ε := by
  have : Nonempty (Fin d) := nonempty_fin_of_pureState ψ₀
  let p : Fin d → ℝ := fun k ↦ ‖ψ₀.1 k‖ ^ 2
  have hp_nonneg : ∀ k, 0 ≤ p k := fun k ↦ sq_nonneg _
  have hp_sum : ∑ k : Fin d, p k = 1 := isPureStateVec_iff_sum_norm_sq.mp ψ₀.2
  have h1ε_pos : 0 < 1 - ε ^ 2 := by
    obtain ⟨k⟩ := ‹Nonempty (Fin d)›; exact (sq_nonneg _).trans_lt (hlt k)
  let B : ℝ := Real.sqrt (1 - ε ^ 2)
  have hB_pos : 0 < B := Real.sqrt_pos.mpr h1ε_pos
  have hB_sq : B ^ 2 = 1 - ε ^ 2 := Real.sq_sqrt h1ε_pos.le
  have hlt_B : ∀ k : Fin d, max (2 * p k - 1) 0 < B := fun k ↦ by
    have hsq : max (2 * p k - 1) 0 ^ 2 < B ^ 2 := by rw [hB_sq]; exact hlt k
    nlinarith [le_max_right (2 * p k - 1) 0, hB_pos]
  rcases exists_alpha_norm_sum_lt hp_nonneg hp_sum hB_pos hlt_B with ⟨α, hα⟩
  let Sα : ℂ := ∑ k : Fin d, (p k : ℂ) * Complex.exp (-Complex.I * ((2 * Real.pi * α k : ℝ) : ℂ))
  let δ_approx : ℝ := (B - ‖Sα‖) / (2 * Real.pi)
  have hδ_pos : 0 < δ_approx := div_pos (sub_pos.mpr hα) (by positivity)
  rcases UnitAddTorus.exists_pos_abs_mul_sub_sub_lt hli α hδ_pos with ⟨r, m, hr_pos, hrm⟩
  let t : ℝ := 2 * Real.pi * r
  refine ⟨t, mul_pos (by positivity) hr_pos, ?_⟩
  rw [PureState.dist_eq, eigenEvolvePureState_coe]
  let St : ℂ := ∑ k : Fin d, (p k : ℂ) * Complex.exp (-Complex.I * (lam k : ℂ) * (t : ℂ))
  have hdiff_lt : ‖St - Sα‖ < B - ‖Sα‖ := by
    have hterm_lt : ∀ k : Fin d, ‖Complex.exp (-Complex.I * (lam k : ℂ) * (t : ℂ)) -
        Complex.exp (-Complex.I * ((2 * Real.pi * α k : ℝ) : ℂ))‖ < B - ‖Sα‖ := fun k ↦ by
      rw [show -Complex.I * (lam k : ℂ) * (t : ℂ) =
          Complex.I * ((-(2 * Real.pi * (r * lam k - (m k : ℝ))) : ℝ) : ℂ) +
            ((-m k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by dsimp [t]; push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
        show -Complex.I * ((2 * Real.pi * α k : ℝ) : ℂ) =
          Complex.I * ((-(2 * Real.pi * α k) : ℝ) : ℂ) by push_cast; ring]
      refine (norm_exp_I_sub_exp_I_le _ _).trans_lt ?_
      rw [show -(2 * Real.pi * (r * lam k - (m k : ℝ))) - -(2 * Real.pi * α k) =
          -(2 * Real.pi) * (r * lam k - (m k : ℝ) - α k) by ring,
        abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      calc
        2 * Real.pi * |r * lam k - (m k : ℝ) - α k| < 2 * Real.pi * δ_approx :=
          mul_lt_mul_of_pos_left (hrm k) (by positivity)
        _ = B - ‖Sα‖ := by dsimp [δ_approx]; field_simp [(by positivity : 2 * Real.pi ≠ 0)]
    have hle : ‖St - Sα‖ ≤ ∑ k : Fin d, p k * ‖Complex.exp (-Complex.I * (lam k : ℂ) * (t : ℂ)) -
        Complex.exp (-Complex.I * ((2 * Real.pi * α k : ℝ) : ℂ))‖ := by
      dsimp [St, Sα]; rw [← Finset.sum_sub_distrib]
      rw [show ∑ k : Fin d, ((p k : ℂ) * Complex.exp (-Complex.I * (lam k : ℂ) * (t : ℂ)) -
          (p k : ℂ) * Complex.exp (-Complex.I * ((2 * Real.pi * α k : ℝ) : ℂ))) =
          ∑ k : Fin d, (p k : ℂ) * (Complex.exp (-Complex.I * (lam k : ℂ) * (t : ℂ)) -
            Complex.exp (-Complex.I * ((2 * Real.pi * α k : ℝ) : ℂ))) from
        Finset.sum_congr rfl fun k _ ↦ by ring]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp_nonneg k)])
    have hex_p : ∃ k : Fin d, 0 < p k := by
      by_contra! hp0; exact absurd (Finset.sum_nonpos fun k _ ↦ hp0 k) (by linarith [hp_sum])
    rcases hex_p with ⟨k₀, hk₀⟩
    have hlt_sum : ∑ k : Fin d, p k * ‖Complex.exp (-Complex.I * (lam k : ℂ) * (t : ℂ)) -
        Complex.exp (-Complex.I * ((2 * Real.pi * α k : ℝ) : ℂ))‖ < ∑ k : Fin d, p k * (B - ‖Sα‖) :=
      Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_left (hterm_lt k).le (hp_nonneg k))
        ⟨k₀, Finset.mem_univ k₀, mul_lt_mul_of_pos_left (hterm_lt k₀) hk₀⟩
    rw [← Finset.sum_mul, hp_sum, one_mul] at hlt_sum
    exact hle.trans_lt hlt_sum
  have hSt_lt : ‖St‖ < B := by
    have := norm_add_le Sα (St - Sα); rw [add_sub_cancel] at this; linarith [hdiff_lt]
  have hSt_sq_lt : ‖St‖ ^ 2 < 1 - ε ^ 2 := by
    rw [← hB_sq]; exact pow_lt_pow_left₀ hSt_lt (norm_nonneg _) (by norm_num)
  have hdist_sq : pureTraceDist ψ₀.1 (eigenEvolveVec lam t ψ₀.1) ^ 2 = 1 - ‖St‖ ^ 2 := by
    simpa [St, p] using pureTraceDist_sq_eigenEvolveVec ψ₀.2 t
  nlinarith [pureTraceDist_nonneg ψ₀.1 (eigenEvolveVec lam t ψ₀.1)]

/-- Exact strict-threshold characterization in the eigenbasis under rational independence:
for `0 ≤ δ < 1` and `ℚ`-linearly independent `lam`, there exists `t > 0` with
`δ < pureTraceDist ψ₀.1 (eigenEvolveVec lam t ψ₀.1)` if and only if
`(max (2 * ‖ψ₀.1 k‖ ^ 2 - 1) 0) ^ 2 < 1 - δ ^ 2` for all `k : Fin d`. -/
theorem exists_pos_lt_pureTraceDist_eigenEvolveVec_iff {lam : Fin d → ℝ}
    (hli : LinearIndependent ℚ lam) (ψ₀ : PureState d) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (∃ t : ℝ, 0 < t ∧ δ < pureTraceDist ψ₀.1 (eigenEvolveVec lam t ψ₀.1)) ↔
      ∀ k : Fin d, (max (2 * ‖ψ₀.1 k‖ ^ 2 - 1) 0) ^ 2 < 1 - δ ^ 2 := by
  have : Nonempty (Fin d) := nonempty_fin_of_pureState ψ₀
  constructor
  · rintro ⟨t, _, hdist⟩ k
    have hsq := pow_lt_pow_left₀ hdist hδ0 (by norm_num : 2 ≠ 0)
    linarith [pureTraceDist_eigenEvolveVec_sq_le ψ₀ lam t k]
  · intro hlt
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin d ↦ (max (2 * ‖ψ₀.1 k‖ ^ 2 - 1) 0) ^ 2)
    have hM_lt : M < 1 - δ ^ 2 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun k _ ↦ hlt k
    have hM_nonneg : 0 ≤ M := by
      obtain ⟨k⟩ := ‹Nonempty (Fin d)›
      exact (sq_nonneg _).trans (Finset.le_sup' (f := fun k ↦ (max (2 * ‖ψ₀.1 k‖ ^ 2 - 1) 0) ^ 2)
        (Finset.mem_univ k))
    let ε : ℝ := Real.sqrt (1 - (M + (1 - δ ^ 2)) / 2)
    have hε_arg_pos : 0 < 1 - (M + (1 - δ ^ 2)) / 2 := by nlinarith
    have hε_pos : 0 < ε := Real.sqrt_pos.mpr hε_arg_pos
    have hε_sq : ε ^ 2 = 1 - (M + (1 - δ ^ 2)) / 2 := Real.sq_sqrt hε_arg_pos.le
    have hδ_lt_ε : δ < ε := by nlinarith [Real.sqrt_nonneg (1 - (M + (1 - δ ^ 2)) / 2)]
    have hlt_ε : ∀ k : Fin d, (max (2 * ‖ψ₀.1 k‖ ^ 2 - 1) 0) ^ 2 < 1 - ε ^ 2 := fun k ↦ by
      have hk_le : (max (2 * ‖ψ₀.1 k‖ ^ 2 - 1) 0) ^ 2 ≤ M :=
        Finset.le_sup' (f := fun k ↦ (max (2 * ‖ψ₀.1 k‖ ^ 2 - 1) 0) ^ 2) (Finset.mem_univ k)
      linarith
    rcases hasFiniteExitTime_of_linearIndependent hli ψ₀ hε_pos hlt_ε with ⟨t, ht_pos, hdist⟩
    rw [PureState.dist_eq, eigenEvolvePureState_coe] at hdist
    exact ⟨t, ht_pos, hδ_lt_ε.trans_le hdist⟩

/-- Necessary condition for finite exit time under a general Hermitian Hamiltonian `H`:
if `0 ≤ ε` and `HasFiniteExitTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε`, then for every
eigenbasis index `k : Fin d`, `(max (2 * ‖toEigenbasis H hH ψ₀.1 k‖ ^ 2 - 1) 0) ^ 2 ≤ 1 - ε ^ 2`. -/
theorem le_one_sub_sq_of_hasFiniteExitTime_evolvePureState
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) {ψ₀ : PureState d} {ε : ℝ}
    (hε : 0 ≤ ε)
    (hfin : HasFiniteExitTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε) (k : Fin d) :
    (max (2 * ‖toEigenbasis H hH ψ₀.1 k‖ ^ 2 - 1) 0) ^ 2 ≤ 1 - ε ^ 2 := by
  let ψ₀_eig : PureState d := ⟨toEigenbasis H hH ψ₀.1, isPureStateVec_toEigenbasis hH ψ₀.2⟩
  have hfin_eig : HasFiniteExitTime (fun t ↦ eigenEvolvePureState hH.eigenvalues t ψ₀_eig)
      ψ₀_eig ε := by
    rcases hfin with ⟨t, ht_pos, hdist⟩
    rw [PureState.dist_eq, evolvePureState_coe, pureTraceDist_evolveVec_eq_eigenEvolveVec] at hdist
    refine ⟨t, ht_pos, ?_⟩
    rw [PureState.dist_eq, eigenEvolvePureState_coe]
    exact hdist
  exact le_one_sub_sq_of_hasFiniteExitTime hε hfin_eig k

/-- Sufficient condition for finite exit time under a general Hermitian Hamiltonian `H` with
`ℚ`-linearly independent eigenvalues: if `0 < ε` and
`(max (2 * ‖toEigenbasis H hH ψ₀.1 k‖ ^ 2 - 1) 0) ^ 2 < 1 - ε ^ 2` for every `k : Fin d`, then
`HasFiniteExitTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε`. -/
theorem hasFiniteExitTime_evolvePureState_of_linearIndependent
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    (hli : LinearIndependent ℚ hH.eigenvalues) (ψ₀ : PureState d) {ε : ℝ} (hε : 0 < ε)
    (hlt : ∀ k : Fin d, (max (2 * ‖toEigenbasis H hH ψ₀.1 k‖ ^ 2 - 1) 0) ^ 2 < 1 - ε ^ 2) :
    HasFiniteExitTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε := by
  let ψ₀_eig : PureState d := ⟨toEigenbasis H hH ψ₀.1, isPureStateVec_toEigenbasis hH ψ₀.2⟩
  rcases hasFiniteExitTime_of_linearIndependent hli ψ₀_eig hε hlt with ⟨t, ht_pos, hdist⟩
  rw [PureState.dist_eq, eigenEvolvePureState_coe] at hdist
  refine ⟨t, ht_pos, ?_⟩
  rw [PureState.dist_eq, evolvePureState_coe, pureTraceDist_evolveVec_eq_eigenEvolveVec]
  exact hdist

/-- Exact strict-threshold characterization for a general Hermitian Hamiltonian `H` with
`ℚ`-linearly independent eigenvalues: for `0 ≤ δ < 1`, there exists `t > 0` with
`δ < pureTraceDist ψ₀.1 (evolveVec H hH t ψ₀.1)` if and only if
`(max (2 * ‖toEigenbasis H hH ψ₀.1 k‖ ^ 2 - 1) 0) ^ 2 < 1 - δ ^ 2` for all `k : Fin d`. -/
theorem exists_pos_lt_pureTraceDist_evolveVec_iff
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    (hli : LinearIndependent ℚ hH.eigenvalues) (ψ₀ : PureState d) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (∃ t : ℝ, 0 < t ∧ δ < pureTraceDist ψ₀.1 (evolveVec H hH t ψ₀.1)) ↔
      ∀ k : Fin d, (max (2 * ‖toEigenbasis H hH ψ₀.1 k‖ ^ 2 - 1) 0) ^ 2 < 1 - δ ^ 2 := by
  let ψ₀_eig : PureState d := ⟨toEigenbasis H hH ψ₀.1, isPureStateVec_toEigenbasis hH ψ₀.2⟩
  simp_rw [pureTraceDist_evolveVec_eq_eigenEvolveVec H hH _ ψ₀.1]
  exact exists_pos_lt_pureTraceDist_eigenEvolveVec_iff hli ψ₀_eig hδ0 hδ1

/-- Concrete `2`-dimensional counterexample to an unsquared right-hand side in the rational
independence exit-time criterion: for `lam = ![1, √2]`, `ψ₀ = ![√3 / 2, 1 / 2]`, and
`ε = √(5 / 8)`, `lam` is `ℚ`-linearly independent and `eigenEvolvePureState lam · ψ₀` has finite
`ε`-exit time (witnessed at `t = π / (√2 - 1)`), yet
`1 - ε ^ 2 = 3 / 8 < 1 / 2 = max (2 * ‖ψ₀ 0‖ ^ 2 - 1) 0`, whereas
`(max (2 * ‖ψ₀ 0‖ ^ 2 - 1) 0) ^ 2 = 1 / 4 ≤ 3 / 8 = 1 - ε ^ 2`. -/
theorem counterexample_propS8_unsquared :
    let lam : Fin 2 → ℝ := ![1, Real.sqrt 2]
    let ψ₀_vec : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 ![((Real.sqrt 3 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)]
    let ε : ℝ := Real.sqrt (5 / 8)
    LinearIndependent ℚ lam ∧
    ∃ hψ₀ : IsPureStateVec ψ₀_vec,
      HasFiniteExitTime (fun t ↦ eigenEvolvePureState lam t ⟨ψ₀_vec, hψ₀⟩) ⟨ψ₀_vec, hψ₀⟩ ε ∧
      1 - ε ^ 2 < max (2 * ‖ψ₀_vec 0‖ ^ 2 - 1) 0 ∧
      (max (2 * ‖ψ₀_vec 0‖ ^ 2 - 1) 0) ^ 2 ≤ 1 - ε ^ 2 := by
  intro lam ψ₀_vec ε
  have hv0 : ‖ψ₀_vec 0‖ ^ 2 = 3 / 4 := by
    simp [ψ₀_vec, Complex.norm_real, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hv1 : ‖ψ₀_vec 1‖ ^ 2 = 1 / 4 := by simp [ψ₀_vec]; norm_num
  have hψ₀ : IsPureStateVec ψ₀_vec := by
    rw [isPureStateVec_iff_sum_norm_sq, Fin.sum_univ_two, hv0, hv1]; norm_num
  have hε_sq : ε ^ 2 = 5 / 8 := Real.sq_sqrt (by norm_num)
  refine ⟨UnitAddTorus.linearIndependent_vecCons_one_sqrt_two, hψ₀, ?_,
    by rw [hv0, hε_sq]; norm_num, by rw [hv0, hε_sq]; norm_num⟩
  have hsqrt2_gt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  let t : ℝ := Real.pi / (Real.sqrt 2 - 1)
  let ψ₀ : PureState 2 := ⟨ψ₀_vec, hψ₀⟩
  refine ⟨t, div_pos Real.pi_pos (sub_pos.mpr hsqrt2_gt), ?_⟩
  change ε ≤ dist ψ₀ (eigenEvolvePureState lam t ψ₀)
  rw [PureState.dist_eq, eigenEvolvePureState_coe]
  have hinner : ⟪ψ₀_vec, eigenEvolveVec lam t ψ₀_vec⟫_ℂ =
      ((1 / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (t : ℂ)) := by
    rw [inner_eigenEvolveVec, Fin.sum_univ_two]
    have hlam0 : lam 0 = 1 := rfl
    have hlam1 : lam 1 = Real.sqrt 2 := rfl
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, hv0, hv1, hlam0, hlam1]
    have hR : Real.sqrt 2 * t = t + Real.pi := by
      dsimp [t]; field_simp [(sub_pos.mpr hsqrt2_gt).ne']; ring
    have hexp1 : Complex.exp (-Complex.I * (Real.sqrt 2 : ℂ) * (t : ℂ)) =
        -Complex.exp (-Complex.I * (t : ℂ)) := by
      rw [mul_assoc, show (Real.sqrt 2 : ℂ) * (t : ℂ) = (t : ℂ) + (Real.pi : ℂ) from
          by exact_mod_cast hR,
        mul_add, Complex.exp_add,
        show -Complex.I * (Real.pi : ℂ) = -(Real.pi * Complex.I) by ring,
        Complex.exp_neg_pi_mul_I]
      ring
    rw [Complex.ofReal_one, mul_one, hexp1]; push_cast; ring
  have hdist_sq : pureTraceDist ψ₀_vec (eigenEvolveVec lam t ψ₀_vec) ^ 2 = 3 / 4 := by
    rw [sq_pureTraceDist hψ₀ (isPureStateVec_eigenEvolveVec hψ₀), pureFidelity_def, hinner,
      norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show ‖Complex.exp (-Complex.I * (t : ℂ))‖ = 1 by
        simpa using norm_exp_neg_I_mul_mul t 1, mul_one]
    norm_num
  nlinarith [pureTraceDist_nonneg ψ₀_vec (eigenEvolveVec lam t ψ₀_vec), Real.sqrt_nonneg (5 / 8)]

private lemma linearIndependent_one_sqrt_two_sqrt_three :
    LinearIndependent ℚ (![1, Real.sqrt 2, Real.sqrt 3] : Fin 3 → ℝ) := by
  have hirr3 : Irrational (Real.sqrt 3) := by
    rw [irrational_sqrt_ofNat_iff]; rintro ⟨k, hk⟩
    rcases le_or_gt k 1 with h | h <;> [ (interval_cases k <;> omega); nlinarith ]
  have hirr6 : Irrational (Real.sqrt 6) := by
    rw [irrational_sqrt_ofNat_iff]; rintro ⟨k, hk⟩
    rcases le_or_gt k 2 with h | h <;> [ (interval_cases k <;> omega); nlinarith ]
  rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_three] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Rat.smul_def,
    mul_one] at hg
  have h01 : g 0 * g 1 = 0 := by
    by_contra hne
    have hsq : ((g 0 : ℝ) + (g 1 : ℝ) * Real.sqrt 2) ^ 2 = (-(g 2 : ℝ) * Real.sqrt 3) ^ 2 :=
      congrArg (· ^ 2) (by linarith)
    have hsq' : (g 0 : ℝ) ^ 2 + 2 * (g 0 : ℝ) * (g 1 : ℝ) * Real.sqrt 2 + 2 * (g 1 : ℝ) ^ 2 =
        3 * (g 2 : ℝ) ^ 2 := by
      calc
        (g 0 : ℝ) ^ 2 + 2 * (g 0 : ℝ) * (g 1 : ℝ) * Real.sqrt 2 + 2 * (g 1 : ℝ) ^ 2
            = (g 0 : ℝ) ^ 2 + 2 * (g 0 : ℝ) * (g 1 : ℝ) * Real.sqrt 2 +
                (g 1 : ℝ) ^ 2 * Real.sqrt 2 ^ 2 := by rw [Real.sq_sqrt zero_le_two]; ring
        _ = (-(g 2 : ℝ) * Real.sqrt 3) ^ 2 := by rw [← hsq]; ring
        _ = 3 * (g 2 : ℝ) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
    have hden : 2 * (g 0 : ℝ) * (g 1 : ℝ) ≠ 0 := by
      exact_mod_cast mul_ne_zero (mul_ne_zero two_ne_zero (left_ne_zero_of_mul hne))
        (right_ne_zero_of_mul hne)
    have hrat : Real.sqrt 2 =
        (((3 * g 2 ^ 2 - g 0 ^ 2 - 2 * g 1 ^ 2) / (2 * g 0 * g 1) : ℚ) : ℝ) := by
      push_cast; rw [eq_div_iff hden]; linarith
    exact irrational_sqrt_two.ne_rat _ hrat
  rcases mul_eq_zero.mp h01 with hg₀ | hg₁
  · have hmul : (g 1 : ℝ) * Real.sqrt 6 + 3 * (g 2 : ℝ) = 0 := by
      have hg' : (g 1 : ℝ) * Real.sqrt 2 + (g 2 : ℝ) * Real.sqrt 3 = 0 := by simpa [hg₀] using hg
      have hm := congrArg (· * Real.sqrt 3) hg'
      have h23 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
        rw [← Real.sqrt_mul zero_le_two]; norm_num
      have h33 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      calc
        (g 1 : ℝ) * Real.sqrt 6 + 3 * (g 2 : ℝ)
            = ((g 1 : ℝ) * Real.sqrt 2 + (g 2 : ℝ) * Real.sqrt 3) * Real.sqrt 3 := by
                rw [add_mul, mul_assoc, h23, mul_assoc, h33]; ring
        _ = 0 := by simpa using hm
    have hg₁ : g 1 = 0 := by
      by_contra hne
      have hden : (g 1 : ℝ) ≠ 0 := by exact_mod_cast hne
      exact hirr6.ne_rat (-3 * g 2 / g 1) (by push_cast; rw [eq_div_iff hden]; linarith)
    have hg₂ : g 2 = 0 := by
      rw [show (g 1 : ℝ) = 0 by exact_mod_cast hg₁, zero_mul, zero_add] at hmul
      exact_mod_cast (by linarith : (g 2 : ℝ) = 0)
    intro i; fin_cases i <;> assumption
  · have hg' : (g 0 : ℝ) + (g 2 : ℝ) * Real.sqrt 3 = 0 := by simpa [hg₁] using hg
    have hg₂ : g 2 = 0 := by
      by_contra hne
      have hden : (g 2 : ℝ) ≠ 0 := by exact_mod_cast hne
      exact hirr3.ne_rat (-g 0 / g 2) (by push_cast; rw [eq_div_iff hden]; linarith)
    have hg₀ : g 0 = 0 := by
      rw [show (g 2 : ℝ) = 0 by exact_mod_cast hg₂, zero_mul, add_zero] at hg'
      exact_mod_cast hg'
    intro i; fin_cases i <;> assumption

/-- Concrete `3`-dimensional boundary counterexample showing that non-strict equality
`(max (2 * ‖ψ₀ k‖ ^ 2 - 1) 0) ^ 2 = 1 - ε ^ 2` does not imply finite exit time even when the
eigenvalues are `ℚ`-linearly independent: for `lam = ![1, √2, √3]`,
`ψ₀ = ![√(3 / 5), √(1 / 5), √(1 / 5)]`, and `ε = √(24 / 25)`, the necessary bound holds for all
`k` (with equality at `k = 0`), yet `eigenEvolvePureState lam · ψ₀` never reaches distance `ε` at
any `t > 0`. -/
theorem counterexample_propS8_boundary :
    let lam : Fin 3 → ℝ := ![1, Real.sqrt 2, Real.sqrt 3]
    let ψ₀_vec : EuclideanSpace ℂ (Fin 3) :=
      WithLp.toLp 2 ![((Real.sqrt (3 / 5) : ℝ) : ℂ),
        ((Real.sqrt (1 / 5) : ℝ) : ℂ), ((Real.sqrt (1 / 5) : ℝ) : ℂ)]
    let ε : ℝ := Real.sqrt (24 / 25)
    LinearIndependent ℚ lam ∧
    ∃ hψ₀ : IsPureStateVec ψ₀_vec,
      (∀ k : Fin 3, (max (2 * ‖ψ₀_vec k‖ ^ 2 - 1) 0) ^ 2 ≤ 1 - ε ^ 2) ∧
      (max (2 * ‖ψ₀_vec 0‖ ^ 2 - 1) 0) ^ 2 = 1 - ε ^ 2 ∧
      ¬ HasFiniteExitTime (fun t ↦ eigenEvolvePureState lam t ⟨ψ₀_vec, hψ₀⟩) ⟨ψ₀_vec, hψ₀⟩ ε := by
  intro lam ψ₀_vec ε
  have hv0 : ‖ψ₀_vec 0‖ ^ 2 = 3 / 5 := by
    simp only [ψ₀_vec, Matrix.cons_val_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (by norm_num)
  have hv1 : ‖ψ₀_vec 1‖ ^ 2 = 1 / 5 := by
    simp only [ψ₀_vec, Matrix.cons_val_one, Matrix.cons_val_zero, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (by norm_num)
  have hv2 : ‖ψ₀_vec 2‖ ^ 2 = 1 / 5 := by
    simp only [ψ₀_vec, Matrix.cons_val, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (by norm_num)
  have hψ₀ : IsPureStateVec ψ₀_vec := by
    rw [isPureStateVec_iff_sum_norm_sq, Fin.sum_univ_three, hv0, hv1, hv2]; norm_num
  have hε_sq : ε ^ 2 = 24 / 25 := Real.sq_sqrt (by norm_num)
  have hli : LinearIndependent ℚ lam := linearIndependent_one_sqrt_two_sqrt_three
  let ψ₀ : PureState 3 := ⟨ψ₀_vec, hψ₀⟩
  refine ⟨hli, hψ₀, fun k ↦ ?_, by rw [hv0, hε_sq]; norm_num, ?_⟩
  · fin_cases k
    · change (max (2 * ‖ψ₀_vec 0‖ ^ 2 - 1) 0) ^ 2 ≤ 1 - ε ^ 2; rw [hv0, hε_sq]; norm_num
    · change (max (2 * ‖ψ₀_vec 1‖ ^ 2 - 1) 0) ^ 2 ≤ 1 - ε ^ 2; rw [hv1, hε_sq]; norm_num
    · change (max (2 * ‖ψ₀_vec 2‖ ^ 2 - 1) 0) ^ 2 ≤ 1 - ε ^ 2; rw [hv2, hε_sq]; norm_num
  · rintro ⟨t, ht_pos, hdist⟩
    change ε ≤ dist ψ₀ (eigenEvolvePureState lam t ψ₀) at hdist
    rw [PureState.dist_eq, eigenEvolvePureState_coe] at hdist
    have hdist_sq : 24 / 25 ≤ pureTraceDist ψ₀_vec (eigenEvolveVec lam t ψ₀_vec) ^ 2 := by
      rw [← hε_sq]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hdist 2
    rw [pureTraceDist_sq_eigenEvolveVec hψ₀ t, Fin.sum_univ_three] at hdist_sq
    have hlam0 : lam 0 = 1 := rfl
    have hlam1 : lam 1 = Real.sqrt 2 := rfl
    have hlam2 : lam 2 = Real.sqrt 3 := rfl
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      hv0, hv1, hv2, hlam0, hlam1, hlam2] at hdist_sq
    let S : ℂ := ((3 / 5 : ℝ) : ℂ) * Complex.exp (-Complex.I * (1 : ℝ) * (t : ℂ)) +
      ((1 / 5 : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.sqrt 2 : ℂ) * (t : ℂ)) +
      ((1 / 5 : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.sqrt 3 : ℂ) * (t : ℂ))
    have hS_sq : ‖S‖ ^ 2 ≤ 1 / 25 := by
      change 24 / 25 ≤ 1 - ‖S‖ ^ 2 at hdist_sq; linarith
    let θ₁ : ℝ := -(Real.sqrt 2 - 1) * t
    let θ₂ : ℝ := -(Real.sqrt 3 - 1) * t
    let W : ℂ := Complex.exp (Complex.I * (t : ℂ)) * S
    have hW_norm_sq : ‖W‖ ^ 2 ≤ 1 / 25 := by
      rw [show ‖W‖ = ‖S‖ by dsimp [W]; rw [norm_mul, norm_exp_I_ofReal_aux t, one_mul]]
      exact hS_sq
    have hW_eq : W = ((3 / 5 : ℝ) : ℂ) +
        ((1 / 5 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ₁ : ℂ)) +
        ((1 / 5 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ₂ : ℂ)) := by
      dsimp only [W, S, θ₁, θ₂]
      have he0 : Complex.exp (Complex.I * (t : ℂ)) *
          Complex.exp (-Complex.I * (1 : ℝ) * (t : ℂ)) = 1 := by
        rw [← Complex.exp_add, show Complex.I * (t : ℂ) + -Complex.I * (1 : ℝ) * (t : ℂ) = 0 by
          push_cast; ring, Complex.exp_zero]
      have he1 : Complex.exp (Complex.I * (t : ℂ)) *
          Complex.exp (-Complex.I * (Real.sqrt 2 : ℂ) * (t : ℂ)) =
          Complex.exp (Complex.I * ((-(Real.sqrt 2 - 1) * t : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have he2 : Complex.exp (Complex.I * (t : ℂ)) *
          Complex.exp (-Complex.I * (Real.sqrt 3 : ℂ) * (t : ℂ)) =
          Complex.exp (Complex.I * ((-(Real.sqrt 3 - 1) * t : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination ((3 / 5 : ℝ) : ℂ) * he0 + ((1 / 5 : ℝ) : ℂ) * he1 +
        ((1 / 5 : ℝ) : ℂ) * he2
    have hW_re : W.re = 3 / 5 + (1 / 5) * Real.cos θ₁ + (1 / 5) * Real.cos θ₂ := by
      rw [hW_eq, Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_comm Complex.I (θ₁ : ℂ),
        mul_comm Complex.I (θ₂ : ℂ), Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re]
      ring
    have hre_sq_le : W.re ^ 2 ≤ 1 / 25 := by
      refine (?_ : W.re ^ 2 ≤ ‖W‖ ^ 2).trans hW_norm_sq
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith [sq_nonneg W.im]
    have hcos1_ge : -1 ≤ Real.cos θ₁ := Real.neg_one_le_cos θ₁
    have hcos2_ge : -1 ≤ Real.cos θ₂ := Real.neg_one_le_cos θ₂
    have hre_eq_fifth : W.re = 1 / 5 := by nlinarith [hW_re]
    have hcos1_eq : Real.cos θ₁ = -1 := by linarith [hW_re]
    have hcos2_eq : Real.cos θ₂ = -1 := by linarith [hW_re]
    rcases (Real.cos_eq_one_iff (θ₁ - Real.pi)).mp
      (by rw [Real.cos_sub_pi, hcos1_eq, neg_neg]) with ⟨n₁, hn₁⟩
    rcases (Real.cos_eq_one_iff (θ₂ - Real.pi)).mp
      (by rw [Real.cos_sub_pi, hcos2_eq, neg_neg]) with ⟨n₂, hn₂⟩
    let k₁ : ℤ := -2 * n₁ - 1
    let k₂ : ℤ := -2 * n₂ - 1
    have hk₁_ne : k₁ ≠ 0 := by omega
    have hrel1 : (Real.sqrt 2 - 1) * t = (k₁ : ℝ) * Real.pi := by
      dsimp only [θ₁] at hn₁; dsimp only [k₁]; push_cast; linarith
    have hrel2 : (Real.sqrt 3 - 1) * t = (k₂ : ℝ) * Real.pi := by
      dsimp only [θ₂] at hn₂; dsimp only [k₂]; push_cast; linarith
    have hcross : (k₂ : ℝ) * (Real.sqrt 2 - 1) = (k₁ : ℝ) * (Real.sqrt 3 - 1) :=
      mul_right_cancel₀ ht_pos.ne' (by linear_combination (k₂ : ℝ) * hrel1 - (k₁ : ℝ) * hrel2)
    let coeff : Fin 3 → ℚ := ![((k₁ - k₂ : ℤ) : ℚ), (k₂ : ℚ), (-k₁ : ℚ)]
    have hsum_zero : ∑ i : Fin 3, coeff i • lam i = 0 := by
      rw [Fin.sum_univ_three]
      simp only [coeff, lam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Rat.smul_def, mul_one]
      push_cast; linarith
    have hc2 : (-k₁ : ℚ) = 0 := (Fintype.linearIndependent_iff.mp hli) coeff hsum_zero 2
    exact hk₁_ne (neg_eq_zero.mp (by exact_mod_cast hc2))

end ExitTimeCriterion

/-! ### 4. Exact Mandelstam–Tamm Exit-Time Lower Bound -/

section MandelstamTammArcsin

private lemma hasDerivAt_cos_sum {d : ℕ} (p μ : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∑ k : Fin d, p k * Real.cos (μ k * s))
      (-∑ k : Fin d, p k * μ k * Real.sin (μ k * t)) t := by
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin d)),
      HasDerivAt (fun s : ℝ ↦ p k * Real.cos (μ k * s))
        (-(p k * μ k * Real.sin (μ k * t))) t := fun k _ ↦ by
    have hmul : HasDerivAt (fun s : ℝ ↦ μ k * s) (μ k) t := by
      simpa using (hasDerivAt_id t).const_mul (μ k)
    exact (((Real.hasDerivAt_cos (μ k * t)).comp t hmul).const_mul (p k)).congr_deriv
      (by ring)
  simpa [Finset.sum_neg_distrib] using HasDerivAt.fun_sum hterm

private lemma hasDerivAt_neg_sin_sum {d : ℕ} (p μ : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -∑ k : Fin d, p k * Real.sin (μ k * s))
      (-∑ k : Fin d, p k * μ k * Real.cos (μ k * t)) t := by
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin d)),
      HasDerivAt (fun s : ℝ ↦ p k * Real.sin (μ k * s)) (p k * μ k * Real.cos (μ k * t)) t :=
    fun k _ ↦ by
      have hmul : HasDerivAt (fun s : ℝ ↦ μ k * s) (μ k) t := by
        simpa using (hasDerivAt_id t).const_mul (μ k)
      exact (((Real.hasDerivAt_sin (μ k * t)).comp t hmul).const_mul (p k)).congr_deriv
        (by ring)
  exact (HasDerivAt.fun_sum hterm).neg

/-- Exact Mandelstam–Tamm lower bound (`PRL_main.tex:309`): for any Hermitian Hamiltonian `H`,
initial pure state `ψ₀ : PureState d`, and `0 < ε` with finite exit time,
`Real.arcsin ε / √⟨ΔH²⟩ ≤ exitTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε`. -/
theorem arcsin_div_sqrt_variance_le_exitTime {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (ψ₀ : PureState d) {ε : ℝ} (hε0 : 0 < ε)
    (hfin : HasFiniteExitTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε) :
    Real.arcsin ε / Real.sqrt (hamiltonianVariance ψ₀.1 H) ≤
      exitTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε := by
  let x : ℝ → PureState d := fun t ↦ evolvePureState H hH t ψ₀
  let τ : ℝ := exitTime x ψ₀ ε
  have hx0 : x 0 = ψ₀ := Subtype.ext (by simp [x, evolvePureState_coe, evolveVec_zero])
  have hcont : Continuous x := continuous_evolvePureState H hH ψ₀
  have hτ_pos : 0 < τ := exitTime_pos hcont hx0 hε0 hfin
  have hε1 : ε ≤ 1 := by
    rcases hfin with ⟨t, _, ht⟩
    exact ht.trans (by rw [PureState.dist_eq]; exact pureTraceDist_le_one _ _)
  have hdist_τ : pureTraceDist ψ₀.1 (evolveVec H hH τ ψ₀.1) = ε := by
    simpa [x, PureState.dist_eq, evolvePureState_coe] using
      dist_exitTime_eq hcont hx0 hε0 hfin
  let V : ℝ := hamiltonianVariance ψ₀.1 H
  have hV_pos : 0 < V := by
    by_contra! hV_le
    have hV0 : V = 0 := le_antisymm hV_le (hamiltonianVariance_nonneg hH)
    have hlip := pureTraceDist_evolveVec_sub_le hH ψ₀.2 0 τ
    rw [evolveVec_zero, hdist_τ, show hamiltonianVariance ψ₀.1 H = 0 from hV0,
      Real.sqrt_zero, zero_mul] at hlip
    exact hε0.not_ge hlip
  have hsqrtV_pos : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV_pos
  let a : EuclideanSpace ℂ (Fin d) := toEigenbasis H hH ψ₀.1
  let p : Fin d → ℝ := fun k ↦ ‖a k‖ ^ 2
  let c₀ : ℝ := expectation ψ₀.1 H
  let μ : Fin d → ℝ := fun k ↦ hH.eigenvalues k - c₀
  have ha_pure : IsPureStateVec a := isPureStateVec_toEigenbasis hH ψ₀.2
  have hp_nn : ∀ k : Fin d, 0 ≤ p k := fun k ↦ sq_nonneg _
  have hp_sum : ∑ k : Fin d, p k = 1 := isPureStateVec_iff_sum_norm_sq.mp ha_pure
  have hc₀_eq : ∑ k : Fin d, p k * hH.eigenvalues k = c₀ := by
    have h1 : ∑ k : Fin d, p k * hH.eigenvalues k ^ 1 =
        expectation a (diagonalHamiltonian hH.eigenvalues ^ 1) :=
      (expectation_diagonalHamiltonian_pow hH.eigenvalues a 1).symm
    simpa [pow_one, p, a, c₀, expectation_def, ← toEigenbasis_toEuclideanLin H hH ψ₀.1,
      inner_toEigenbasis] using h1
  have hV_eq : ∑ k : Fin d, p k * μ k ^ 2 = V := by
    have h1 : V = hamiltonianVariance a (diagonalHamiltonian hH.eigenvalues) :=
      hamiltonianVariance_eq_eigenbasis hH ψ₀.2
    have hc₀_eq' : ∑ k : Fin d, ‖a k‖ ^ 2 * hH.eigenvalues k = c₀ := hc₀_eq
    rw [h1, hamiltonianVariance_diagonalHamiltonian_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [p, μ]
    rw [hc₀_eq']
  let u₁ : ℝ → ℝ := fun t ↦ ∑ k : Fin d, p k * Real.cos (μ k * t)
  let u₂ : ℝ → ℝ := fun t ↦ -∑ k : Fin d, p k * Real.sin (μ k * t)
  let v₁ : ℝ → ℝ := fun t ↦ -∑ k : Fin d, p k * μ k * Real.sin (μ k * t)
  let v₂ : ℝ → ℝ := fun t ↦ -∑ k : Fin d, p k * μ k * Real.cos (μ k * t)
  let F : ℝ → ℝ := fun t ↦ u₁ t ^ 2 + u₂ t ^ 2
  have hF_eq : ∀ t : ℝ, F t = pureFidelity ψ₀.1 (evolveVec H hH t ψ₀.1) := fun t ↦ by
    rw [← pureFidelity_toEigenbasis H hH, toEigenbasis_evolveVec, pureFidelity_def,
      inner_eigenEvolveVec]
    let Z : ℂ := ∑ k : Fin d, (p k : ℂ) * Complex.exp (-Complex.I * (μ k : ℂ) * (t : ℂ))
    have hphase_eq : Complex.exp (Complex.I * (c₀ : ℂ) * (t : ℂ)) *
        ∑ k : Fin d, (‖a k‖ ^ 2 : ℂ) *
          Complex.exp (-Complex.I * (hH.eigenvalues k : ℂ) * (t : ℂ)) = Z := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Complex.ofReal_pow, show (‖a k‖ ^ 2 : ℝ) = p k from rfl,
        show Complex.exp (Complex.I * (c₀ : ℂ) * (t : ℂ)) *
          ((p k : ℂ) * Complex.exp (-Complex.I * (hH.eigenvalues k : ℂ) * (t : ℂ))) =
          (p k : ℂ) * (Complex.exp (Complex.I * (c₀ : ℂ) * (t : ℂ)) *
            Complex.exp (-Complex.I * (hH.eigenvalues k : ℂ) * (t : ℂ))) by ring,
        ← Complex.exp_add]
      congr 2; simp only [μ]; push_cast; ring
    have hnorm_eq : ‖∑ k : Fin d, (‖a k‖ ^ 2 : ℂ) *
        Complex.exp (-Complex.I * (hH.eigenvalues k : ℂ) * (t : ℂ))‖ = ‖Z‖ := by
      rw [← hphase_eq, norm_mul, mul_assoc Complex.I, ← Complex.ofReal_mul,
        norm_exp_I_ofReal_aux (c₀ * t), one_mul]
    have hexp_re : ∀ k : Fin d, (Complex.exp (-Complex.I * (μ k : ℂ) * (t : ℂ))).re =
        Real.cos (μ k * t) := fun k ↦ by
      rw [show -Complex.I * (μ k : ℂ) * (t : ℂ) = ((-(μ k * t) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have hexp_im : ∀ k : Fin d, (Complex.exp (-Complex.I * (μ k : ℂ) * (t : ℂ))).im =
        -Real.sin (μ k * t) := fun k ↦ by
      rw [show -Complex.I * (μ k : ℂ) * (t : ℂ) = ((-(μ k * t) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    have hZ_re : Z.re = u₁ t := by
      dsimp only [Z, u₁]; rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hexp_re]
    have hZ_im : Z.im = u₂ t := by
      dsimp only [Z, u₂]; rw [Complex.im_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hexp_im,
        mul_neg]
    rw [hnorm_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hZ_re, hZ_im]
    dsimp only [F]; ring
  have hF_le_one : ∀ t : ℝ, F t ≤ 1 := fun t ↦ by
    rw [hF_eq t]; exact pureFidelity_le_one ψ₀.2 (isPureStateVec_evolveVec hH ψ₀.2)
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (2 * (u₁ t * v₁ t + u₂ t * v₂ t)) t := fun t ↦ by
    have hu₁ : HasDerivAt u₁ (v₁ t) t := hasDerivAt_cos_sum p μ t
    have hu₂ : HasDerivAt u₂ (v₂ t) t := hasDerivAt_neg_sin_sum p μ t
    exact ((hu₁.pow 2).add (hu₂.pow 2)).congr_deriv (by ring)
  have hF_cont : Continuous F :=
    continuous_iff_continuousAt.mpr fun t ↦ (hF_deriv t).continuousAt
  have hcs : ∀ t : ℝ, (u₁ t * v₁ t + u₂ t * v₂ t) ^ 2 ≤ V * (F t * (1 - F t)) := fun t ↦ by
    let α : Fin d → ℝ := fun k ↦ u₁ t * Real.cos (μ k * t) - u₂ t * Real.sin (μ k * t)
    let β : Fin d → ℝ := fun k ↦ -u₁ t * Real.sin (μ k * t) - u₂ t * Real.cos (μ k * t)
    have hαβ_sq : ∀ k : Fin d, α k ^ 2 + β k ^ 2 = F t := fun k ↦ by
      have hcs_trig := Real.cos_sq_add_sin_sq (μ k * t)
      dsimp only [α, β, F]
      linear_combination (u₁ t ^ 2 + u₂ t ^ 2) * hcs_trig
    have hsum_αβ : (∑ k : Fin d, p k * α k ^ 2) + (∑ k : Fin d, p k * β k ^ 2) = F t := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ k : Fin d, p k * α k ^ 2 + p k * β k ^ 2 = p k * F t := fun k ↦ by
        rw [← mul_add, hαβ_sq]
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.sum_mul, hp_sum, one_mul]
    have hsum_α : ∑ k : Fin d, p k * α k = F t := by
      have hterm : ∀ k : Fin d, p k * α k =
          u₁ t * (p k * Real.cos (μ k * t)) - u₂ t * (p k * Real.sin (μ k * t)) := fun k ↦ by
        dsimp only [α]; ring
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum]
      dsimp only [u₁, u₂, F]; ring
    have hF_sq_le : F t ^ 2 ≤ ∑ k : Fin d, p k * α k ^ 2 := by
      have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
        (fun k ↦ Real.sqrt (p k)) (fun k ↦ Real.sqrt (p k) * α k)
      have hlhs : (∑ k : Fin d, Real.sqrt (p k) * (Real.sqrt (p k) * α k)) = F t := by
        rw [← hsum_α]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_assoc, Real.mul_self_sqrt (hp_nn k)]
      have hr1 : (∑ k : Fin d, Real.sqrt (p k) ^ 2) = 1 := by
        rw [← hp_sum]; exact Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (hp_nn k)
      have hr2 : (∑ k : Fin d, (Real.sqrt (p k) * α k) ^ 2) = ∑ k : Fin d, p k * α k ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_pow, Real.sq_sqrt (hp_nn k)]
      rw [hlhs, hr1, hr2, one_mul] at hcs1
      exact hcs1
    have hsum_β_le : ∑ k : Fin d, p k * β k ^ 2 ≤ F t * (1 - F t) := by linarith
    have hprod_eq : (∑ k : Fin d, (Real.sqrt (p k) * μ k) * (Real.sqrt (p k) * β k)) =
        u₁ t * v₁ t + u₂ t * v₂ t := by
      have hterm : ∀ k : Fin d, (Real.sqrt (p k) * μ k) * (Real.sqrt (p k) * β k) =
          u₁ t * (-(p k * μ k * Real.sin (μ k * t))) +
            u₂ t * (-(p k * μ k * Real.cos (μ k * t))) := fun k ↦ by
        rw [show (Real.sqrt (p k) * μ k) * (Real.sqrt (p k) * β k) =
            (Real.sqrt (p k) * Real.sqrt (p k)) * μ k * β k by ring,
          Real.mul_self_sqrt (hp_nn k)]
        dsimp only [β]; ring
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, Finset.sum_neg_distrib, Finset.sum_neg_distrib]
    have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun k ↦ Real.sqrt (p k) * μ k) (fun k ↦ Real.sqrt (p k) * β k)
    have hr1 : (∑ k : Fin d, (Real.sqrt (p k) * μ k) ^ 2) = V := by
      rw [← hV_eq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hp_nn k)]
    have hr2 : (∑ k : Fin d, (Real.sqrt (p k) * β k) ^ 2) = ∑ k : Fin d, p k * β k ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hp_nn k)]
    rw [hprod_eq, hr1, hr2] at hcs2
    exact hcs2.trans (mul_le_mul_of_nonneg_left hsum_β_le hV_pos.le)
  have hF0 : F 0 = 1 := by rw [hF_eq 0, evolveVec_zero, pureFidelity_self ψ₀.2]
  have hFτ : 1 - F τ = ε ^ 2 := by
    rw [hF_eq τ, ← sq_pureTraceDist ψ₀.2 (isPureStateVec_evolveVec hH ψ₀.2), hdist_τ]
  let S : Set ℝ := Set.Icc 0 τ ∩ { t : ℝ | F t = 1 }
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_eq hF_cont continuous_const)
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, hτ_pos.le⟩, hF0⟩
  have hS_bdd : BddAbove S := ⟨τ, fun _ ht ↦ ht.1.2⟩
  let t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht₀_lt : t₀ < τ := by
    refine ht₀_mem.1.2.lt_of_ne fun hEq ↦ ?_
    have hFτ1 : F τ = 1 := hEq ▸ ht₀_mem.2
    rw [hFτ1, sub_self] at hFτ
    nlinarith [hε0]
  have hF_bounds : ∀ t ∈ Set.Ioo t₀ τ, 0 < F t ∧ 0 < 1 - F t := fun t ht ↦ by
    have ht_Icc : t ∈ Set.Icc 0 τ := ⟨ht₀_mem.1.1.trans ht.1.le, ht.2.le⟩
    have h1F_pos : 0 < 1 - F t := by
      have hne1 : F t ≠ 1 := fun h1 ↦ ht.1.not_ge (le_csSup hS_bdd ⟨ht_Icc, h1⟩)
      exact sub_pos.mpr ((hF_le_one t).lt_of_ne hne1)
    have hF_pos : 0 < F t := by
      have hdist_lt : pureTraceDist ψ₀.1 (evolveVec H hH t ψ₀.1) < ε := by
        simpa [x, PureState.dist_eq, evolvePureState_coe] using
          dist_lt_of_lt_exitTime hx0 hε0 ht_Icc.1 ht.2
      have hsq_lt : 1 - F t < 1 := by
        rw [hF_eq t, ← sq_pureTraceDist ψ₀.2 (isPureStateVec_evolveVec hH ψ₀.2)]
        have hsq1 : pureTraceDist ψ₀.1 (evolveVec H hH t ψ₀.1) ^ 2 < ε ^ 2 :=
          pow_lt_pow_left₀ hdist_lt (pureTraceDist_nonneg _ _) (by decide : 2 ≠ 0)
        have hsq2 : ε ^ 2 ≤ 1 := by nlinarith [hε0, hε1]
        linarith
      linarith
    exact ⟨hF_pos, h1F_pos⟩
  let θ : ℝ → ℝ := fun t ↦ Real.arcsin (Real.sqrt (1 - F t))
  let θ' : ℝ → ℝ := fun t ↦ -(u₁ t * v₁ t + u₂ t * v₂ t) / (Real.sqrt (F t) * Real.sqrt (1 - F t))
  have hθ_cont : ContinuousOn θ (Set.Icc t₀ τ) :=
    (Real.continuous_arcsin.comp
      (Real.continuous_sqrt.comp (continuous_const.sub hF_cont))).continuousOn
  have hθ_deriv : ∀ t ∈ Set.Ioo t₀ τ, HasDerivAt θ (θ' t) t := fun t ht ↦ by
    obtain ⟨hF_pos, h1F_pos⟩ := hF_bounds t ht
    have hsq1F_pos : 0 < Real.sqrt (1 - F t) := Real.sqrt_pos.mpr h1F_pos
    have hsq1F_lt : Real.sqrt (1 - F t) < 1 := by
      calc
        Real.sqrt (1 - F t) < Real.sqrt 1 := Real.sqrt_lt_sqrt h1F_pos.le (by linarith)
        _ = 1 := Real.sqrt_one
    have hsub_deriv : HasDerivAt (fun y ↦ 1 - F y) (-2 * (u₁ t * v₁ t + u₂ t * v₂ t)) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hF_deriv t)).congr_deriv (by ring)
    have hsqrt_deriv : HasDerivAt (fun y ↦ Real.sqrt (1 - F y))
        (-(u₁ t * v₁ t + u₂ t * v₂ t) / Real.sqrt (1 - F t)) t := by
      refine (hsub_deriv.sqrt h1F_pos.ne').congr_deriv ?_
      field_simp [hsq1F_pos.ne']
    have harcsin_deriv := (Real.hasDerivAt_arcsin (by linarith) hsq1F_lt.ne).comp t hsqrt_deriv
    refine harcsin_deriv.congr_deriv ?_
    dsimp only [θ']
    rw [Real.sq_sqrt h1F_pos.le, show 1 - (1 - F t) = F t by ring]
    field_simp [(Real.sqrt_pos.mpr hF_pos).ne', hsq1F_pos.ne']
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope θ θ' ht₀_lt hθ_cont hθ_deriv
  have hc_le : θ' c ≤ Real.sqrt V := by
    obtain ⟨hFc_pos, h1Fc_pos⟩ := hF_bounds c hc_mem
    have hden_pos : 0 < F c * (1 - F c) := mul_pos hFc_pos h1Fc_pos
    have hsq_le : θ' c ^ 2 ≤ V := by
      dsimp only [θ']
      rw [div_pow, neg_sq, mul_pow, Real.sq_sqrt hFc_pos.le, Real.sq_sqrt h1Fc_pos.le]
      exact (div_le_iff₀ hden_pos).mpr (hcs c)
    nlinarith [hsqrtV_pos, Real.sq_sqrt hV_pos.le]
  have ht₀_F : F t₀ = 1 := ht₀_mem.2
  have hθ_t₀ : θ t₀ = 0 := by simp [θ, ht₀_F]
  have hθ_τ : θ τ = Real.arcsin ε := by simp [θ, hFτ, Real.sqrt_sq hε0.le]
  have hnum_le : Real.arcsin ε ≤ Real.sqrt V * τ := by
    have hdiff_pos : 0 < τ - t₀ := sub_pos.mpr ht₀_lt
    have hmul_eq : θ' c * (τ - t₀) = Real.arcsin ε := by
      rw [hc_eq, hθ_t₀, hθ_τ, sub_zero, div_mul_cancel₀ _ hdiff_pos.ne']
    calc
      Real.arcsin ε = θ' c * (τ - t₀) := hmul_eq.symm
      _ ≤ Real.sqrt V * (τ - t₀) := mul_le_mul_of_nonneg_right hc_le hdiff_pos.le
      _ ≤ Real.sqrt V * τ := mul_le_mul_of_nonneg_left (sub_le_self τ ht₀_mem.1.1) hsqrtV_pos.le
  exact (div_le_iff₀ hsqrtV_pos).mpr (by linarith)

end MandelstamTammArcsin

end Papers.arxiv_2601_10409

end
