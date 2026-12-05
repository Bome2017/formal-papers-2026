module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raffaele Sarno, "Quantum Amplitude
   Estimation in Gradient-Based Stochastic Optimization", arXiv:2607.00040,
   https://arxiv.org/abs/2607.00040. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Register
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2607_00040.GroverRotation

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# QAE Circuit, QPE Measurement Concentration, and Amplitude Error Bound

This module formalizes Sections 3.2.4–3.2.6, Proposition 3.2 (`prop:qpe`), Section 3.3,
Proposition 3.3 (`prop:qae_bound`), and Remark 3.4 (`rem:prob`) of Raffaele Sarno,
*Quantum Amplitude Estimation in Gradient-Based Stochastic Optimization* (`arXiv:2607.00040`):

* Controlled Grover powers `Λ(Q)` (`main.tex:315-344`) and inverse QFT `F_M⁻¹` (`main.tex:346-358`),
  yielding the QAE circuit state `qaeFinalState` and first-register measurement distribution
  `qaeOutcomePMF` on `ZMod M`.
* **Proposition 3.2 (`prop:qpe`, `main.tex:375-394`)** — exact derivation and two formalization
  notes (with compiling counterexamples and sharp repairs):
  1. The circuit measurement probability is `qaeProb M θ y` with prefactor `(2 M²)⁻¹` (summing to
     `1`), whereas the literal `(4 M²)⁻¹` prefactor in `main.tex:380` sums to `1/2`
     (`sum_paperQpeProb_eq_half`, `paperQpeProb_ne_circuit_prob_witness`).
  2. Even with the normalized `(2 M²)⁻¹` distribution, the two-outcome set `{y*, M - y*}` for the
     nearest integer `y*` only guarantees probability `≥ 4 / π²`
     (`qpe_two_outcome_ge_four_div_pi_sq`) and fails `≥ 8 / π²` at `M = 4, a = 3/4`
     (`two_outcome_bound_counterexample`), whereas the four-outcome Brassard–Høyer–Mosca–Tapp
     bracketing set `qaeGoodOutcomes M θ` achieves `≥ 8 / π² > 0.81`
     (`qpe_bracketing_ge_eight_div_pi_sq`).
* **Proposition 3.3 (`prop:qae_bound`, `main.tex:481-519`)** and **Remark 3.4 (`rem:prob`,
  `main.tex:528-536`)**: for every outcome `y ∈ qaeGoodOutcomes M (qaeAngle a)`,
  `|a - sin²(π y / M)| ≤ 2π √(a(1-a)) / M + π² / M² = O(1 / M)`, holding with probability
  `≥ 8 / π² > 0.81`.

## Main definitions

* `Papers.arxiv_2607_00040.controlledPow`: controlled Grover-power unitary `Λ(Q)`.
* `Papers.arxiv_2607_00040.qaeCircuitState`, `qaeFinalState`, `qaeOutcomePMF`: QAE circuit
  states (before and after `F_M⁻¹`) and counting-register measurement PMF.
* `Papers.arxiv_2607_00040.dirichletKernelSq`, `qaeProb`, `paperQpeProb`: squared Dirichlet
  kernel, normalized QAE probability distribution, and the paper's `(4 M²)⁻¹` expression.
* `Papers.arxiv_2607_00040.qaeGoodOutcomes`: bracketing outcome set
  `{⌊Mθ/π⌋, ⌈Mθ/π⌉, -⌊Mθ/π⌋, -⌈Mθ/π⌉} ⊆ ZMod M`.
* `Papers.arxiv_2607_00040.qaeEstimator`, `qaeErrorBound`: amplitude estimator `sin²(π y / M)`
  and error bound `2π √(a(1-a)) / M + π² / M²`.

## Main results

* `Papers.arxiv_2607_00040.qaeOutcomePMF_apply`: exact QAE measurement distribution derived from
  `qaeFinalState`.
* `Papers.arxiv_2607_00040.sum_paperQpeProb_eq_half`,
  `paperQpeProb_ne_circuit_prob_witness`: counterexamples to the `(4 M²)⁻¹` prefactor.
* `Papers.arxiv_2607_00040.two_outcome_bound_counterexample`: counterexample to the
  two-outcome `≥ 8 / π²` bound at `M = 4, a = 3/4`.
* `Papers.arxiv_2607_00040.qpe_two_outcome_ge_four_div_pi_sq`,
  `qpe_bracketing_ge_eight_div_pi_sq`: sharp `4 / π²` and `8 / π²` concentration bounds.
* `Papers.arxiv_2607_00040.qae_error_bound`, `isBigO_qaeErrorBound`,
  `qae_error_bound_high_prob`: Proposition 3.3 and Remark 3.4.
-/

public section

namespace Papers.arxiv_2607_00040

open Cslib.Quantum Matrix Finset Filter Asymptotics
open scoped Real

section ControlledAndCircuit

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Controlled powers `Λ(Q) : |j⟩|y⟩ ↦ |j⟩ (Q^j |y⟩)` on `ZMod M × κ` (`main.tex:317-324`). -/
noncomputable def controlledPow {M : ℕ} [NeZero M] (Q : unitaryGroup κ ℂ) :
    unitaryGroup (ZMod M × κ) ℂ :=
  ⟨Matrix.of fun p q =>
      if p.1 = q.1 then ((Q ^ p.1.val : unitaryGroup κ ℂ) : Matrix κ κ ℂ) p.2 q.2 else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext ⟨j, a⟩ ⟨k, b⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hstar : ∀ (j' : ZMod M) (c : κ),
        (star (Matrix.of fun p q : ZMod M × κ =>
          if p.1 = q.1 then ((Q ^ p.1.val : unitaryGroup κ ℂ) : Matrix κ κ ℂ) p.2 q.2 else 0))
          (j', c) (k, b) =
        if k = j' then (star ((Q ^ k.val : unitaryGroup κ ℂ) : Matrix κ κ ℂ)) c b else 0 := by
      intro j' c
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.of_apply]
      by_cases h : k = j'
      · simp [h]
      · simp [h]
    simp only [Matrix.of_apply, hstar]
    rw [Finset.sum_eq_single j]
    · by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte, Matrix.one_apply, Prod.mk.injEq, true_and]
        have hu := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp (Q ^ j.val).2) a) b
        rw [Matrix.mul_apply, Matrix.one_apply] at hu
        simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          Complex.star_def] using hu
      · have hkj : k ≠ j := Ne.symm hjk
        simp [hjk, hkj]
    · intro j' _ hj'
      simp [Ne.symm hj']
    · intro hj; exact absurd (mem_univ j) hj⟩

theorem unitaryEquiv_controlledPow_prodState {M : ℕ} [NeZero M] (Q : unitaryGroup κ ℂ)
    (j : ZMod M) (v : EuclideanSpace ℂ κ) :
    unitaryEquiv (controlledPow Q) (prodState (ket j) v) =
      prodState (ket j) (unitaryEquiv (Q ^ j.val) v) := by
  ext ⟨k, a⟩
  rw [unitaryEquiv_apply, prodState_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · simp only [controlledPow, Matrix.of_apply, prodState_apply, ket_apply, ↓reduceIte, one_mul,
      unitaryEquiv_apply, Matrix.mulVec, dotProduct]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  · intro j' _ hj'
    simp [prodState_apply, ket_apply, hj']
  · intro hj; exact absurd (mem_univ j) hj

theorem unitaryEquiv_onFirst_prodState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) (φ : EuclideanSpace ℂ ι) (ψ : EuclideanSpace ℂ κ) :
    unitaryEquiv (onFirst U) (prodState φ ψ) = prodState (unitaryEquiv U φ) ψ := by
  ext ⟨i, k⟩
  rw [unitaryEquiv_apply, coe_onFirst, kronecker_mulVec_prodState, prodState_apply,
    unitaryEquiv_apply]
  simp

theorem unitaryEquiv_onSecond_prodState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup κ ℂ) (φ : EuclideanSpace ℂ ι) (ψ : EuclideanSpace ℂ κ) :
    unitaryEquiv (onSecond U) (prodState φ ψ) = prodState φ (unitaryEquiv U ψ) := by
  ext ⟨i, k⟩
  rw [unitaryEquiv_apply, coe_onSecond, kronecker_mulVec_prodState, prodState_apply,
    unitaryEquiv_apply]
  simp

/-- QAE system state `|ξ⟩` immediately after the controlled Grover powers `Λ(Q)` and before
applying `F_M⁻¹` (`main.tex:339-344`). -/
noncomputable def qaeCircuitState (M : ℕ) [NeZero M] (A : unitaryGroup κ ℂ) (s₀ : κ)
    (good : κ → Prop) [DecidablePred good] : EuclideanSpace ℂ (ZMod M × κ) :=
  unitaryEquiv (controlledPow (groverOp A s₀ good))
    (unitaryEquiv (onSecond A) (unitaryEquiv (onFirst (qft M)) (ket ((0 : ZMod M), s₀))))

/-- Final QAE system state `(F_M⁻¹ ⊗ I) |ξ⟩` immediately before measuring the counting register
(`main.tex:346-358`). -/
noncomputable def qaeFinalState (M : ℕ) [NeZero M] (A : unitaryGroup κ ℂ) (s₀ : κ)
    (good : κ → Prop) [DecidablePred good] : EuclideanSpace ℂ (ZMod M × κ) :=
  unitaryEquiv (onFirst (qft M)⁻¹) (qaeCircuitState M A s₀ good)

theorem norm_qaeFinalState (M : ℕ) [NeZero M] (A : unitaryGroup κ ℂ) (s₀ : κ)
    (good : κ → Prop) [DecidablePred good] :
    ‖qaeFinalState M A s₀ good‖ = 1 := by
  simp [qaeFinalState, qaeCircuitState]

/-- Counting-register measurement outcome distribution `PMF (ZMod M)` of the QAE circuit
(`main.tex:360-368`). -/
noncomputable def qaeOutcomePMF (M : ℕ) [NeZero M] (A : unitaryGroup κ ℂ) (s₀ : κ)
    (good : κ → Prop) [DecidablePred good] : PMF (ZMod M) :=
  (measure (qaeFinalState M A s₀ good) (norm_qaeFinalState M A s₀ good)).map Prod.fst

/-- Explicit eigenbasis expansion of `|ξ⟩ = qaeCircuitState M A s₀ good` (`main.tex:339-344`). -/
theorem qaeCircuitState_eq_sum (M : ℕ) [NeZero M] (A : unitaryGroup κ ℂ) (s₀ : κ)
    (good : κ → Prop) [DecidablePred good] :
    qaeCircuitState M A s₀ good =
      ∑ j : ZMod M, (((Real.sqrt M)⁻¹ : ℝ) : ℂ) •
        prodState (ket j)
          (unitaryEquiv (groverOp A s₀ good ^ j.val) (unitaryEquiv A (ket s₀))) := by
  unfold qaeCircuitState
  rw [← prodState_ket, unitaryEquiv_onFirst_prodState, unitaryEquiv_qft_ket_zero,
    unitaryEquiv_onSecond_prodState]
  have hsum : prodState (uniformState M) (unitaryEquiv A (ket s₀)) =
      ∑ j : ZMod M, (((Real.sqrt M)⁻¹ : ℝ) : ℂ) •
        prodState (ket j) (unitaryEquiv A (ket s₀)) := by
    ext ⟨k, a⟩
    rw [prodState_apply, uniformState_apply, WithLp.ofLp_sum]
    simp [Finset.sum_apply, prodState_apply, ket_apply]
  rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, unitaryEquiv_controlledPow_prodState]

/-- Conditional state on the second register after measuring outcome `y : ZMod M` in the counting
register of `qaeFinalState`. -/
theorem condState_qaeFinalState (M : ℕ) [NeZero M] (A : unitaryGroup κ ℂ) (s₀ : κ)
    (good : κ → Prop) [DecidablePred good]
    (ha0 : 0 < goodAmplitude good (unitaryEquiv A (ket s₀)))
    (ha1 : goodAmplitude good (unitaryEquiv A (ket s₀)) < 1) (y : ZMod M) :
    condState y (qaeFinalState M A s₀ good) =
      ((-Complex.I / (Real.sqrt 2 : ℂ)) * (M : ℂ)⁻¹ *
          Complex.exp (Complex.I * qaeAngle (goodAmplitude good (unitaryEquiv A (ket s₀)))) *
          ∑ j : ZMod M,
            Complex.exp (2 * Complex.I * j.val *
              (qaeAngle (goodAmplitude good (unitaryEquiv A (ket s₀))) -
                π * y.val / M))) •
        groverEigenPlus A s₀ good -
      ((-Complex.I / (Real.sqrt 2 : ℂ)) * (M : ℂ)⁻¹ *
          Complex.exp (-(Complex.I * qaeAngle (goodAmplitude good (unitaryEquiv A (ket s₀))))) *
          ∑ j : ZMod M,
            Complex.exp (-(2 * Complex.I * j.val *
              (qaeAngle (goodAmplitude good (unitaryEquiv A (ket s₀))) +
                π * y.val / M)))) •
        groverEigenMinus A s₀ good := by
  set θ := qaeAngle (goodAmplitude good (unitaryEquiv A (ket s₀)))
  unfold qaeFinalState
  rw [qaeCircuitState_eq_sum, map_sum, map_sum]
  have hinv_entry : ∀ j : ZMod M,
      (unitaryEquiv (qft M)⁻¹ (ket j)).ofLp y =
        Complex.exp (-(2 * π * Complex.I * j.val * y.val / M)) / (Real.sqrt M : ℂ) := by
    intro j
    rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
    · simp only [ket_apply, ↓reduceIte, mul_one]
      have hinv : (((qft M)⁻¹ : unitaryGroup (ZMod M) ℂ) : Matrix (ZMod M) (ZMod M) ℂ) =
          star ((qft M : unitaryGroup (ZMod M) ℂ) : Matrix (ZMod M) (ZMod M) ℂ) := by
        have hmul : (((qft M)⁻¹ : unitaryGroup (ZMod M) ℂ) : Matrix (ZMod M) (ZMod M) ℂ) *
            (qft M : Matrix (ZMod M) (ZMod M) ℂ) = 1 :=
          congrArg Subtype.val (inv_mul_cancel (qft M))
        calc (((qft M)⁻¹ : unitaryGroup (ZMod M) ℂ) : Matrix (ZMod M) (ZMod M) ℂ)
            = (((qft M)⁻¹ : unitaryGroup (ZMod M) ℂ) : Matrix (ZMod M) (ZMod M) ℂ) *
                ((qft M : Matrix (ZMod M) (ZMod M) ℂ) *
                  star (qft M : Matrix (ZMod M) (ZMod M) ℂ)) := by
              rw [Matrix.mem_unitaryGroup_iff.mp (qft M).2, mul_one]
          _ = ((((qft M)⁻¹ : unitaryGroup (ZMod M) ℂ) : Matrix (ZMod M) (ZMod M) ℂ) *
                (qft M : Matrix (ZMod M) (ZMod M) ℂ)) *
                star (qft M : Matrix (ZMod M) (ZMod M) ℂ) := by rw [Matrix.mul_assoc]
          _ = star (qft M : Matrix (ZMod M) (ZMod M) ℂ) := by rw [hmul, one_mul]
      rw [hinv, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, qft_apply_eq_exp,
        Complex.star_def, map_div₀, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        map_natCast]
      ring
    · intro k _ hk; simp [ket_apply, hk]
    · intro hj; exact absurd (mem_univ j) hj
  have hterm : ∀ j : ZMod M,
      condState y (unitaryEquiv (onFirst (qft M)⁻¹)
        ((((Real.sqrt M)⁻¹ : ℝ) : ℂ) •
          prodState (ket j) (unitaryEquiv (groverOp A s₀ good ^ j.val)
            (unitaryEquiv A (ket s₀))))) =
        ((-Complex.I / (Real.sqrt 2 : ℂ)) * (M : ℂ)⁻¹ *
            Complex.exp (Complex.I * θ) *
            Complex.exp (2 * Complex.I * j.val * (θ - π * y.val / M))) •
          groverEigenPlus A s₀ good -
        ((-Complex.I / (Real.sqrt 2 : ℂ)) * (M : ℂ)⁻¹ *
            Complex.exp (-(Complex.I * θ)) *
            Complex.exp (-(2 * Complex.I * j.val * (θ + π * y.val / M)))) •
          groverEigenMinus A s₀ good := by
    intro j
    rw [map_smul, map_smul, unitaryEquiv_onFirst_prodState, condState_prodState, hinv_entry j,
      unitaryEquiv_groverOp_pow_statePrep_eigenbasis A s₀ good ha0 ha1 j.val]
    have hMinv : (((Real.sqrt M)⁻¹ : ℝ) : ℂ) *
        (Complex.exp (-(2 * π * Complex.I * j.val * y.val / M)) / (Real.sqrt M : ℂ)) =
        (M : ℂ)⁻¹ * Complex.exp (-(2 * π * Complex.I * j.val * y.val / M)) := by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_left_comm, sqrt_inv_mul_sqrt_inv, mul_comm]
    rw [smul_smul, hMinv, smul_smul, smul_sub, smul_smul, smul_smul]
    congr 1
    · congr 1
      have hexp1 : Complex.exp (-(2 * π * Complex.I * j.val * y.val / M)) *
          (Complex.exp (Complex.I * θ) * Complex.exp (2 * Complex.I * j.val * θ)) =
          Complex.exp (Complex.I * θ) *
            Complex.exp (2 * Complex.I * j.val * (θ - π * y.val / M)) := by
        rw [mul_left_comm, ← Complex.exp_add]
        congr 2; ring
      calc (M : ℂ)⁻¹ * Complex.exp (-(2 * π * Complex.I * j.val * y.val / M)) *
              (-Complex.I / (Real.sqrt 2 : ℂ)) *
              (Complex.exp (Complex.I * θ) * Complex.exp (2 * Complex.I * j.val * θ))
          = (-Complex.I / (Real.sqrt 2 : ℂ)) * (M : ℂ)⁻¹ *
              (Complex.exp (-(2 * π * Complex.I * j.val * y.val / M)) *
                (Complex.exp (Complex.I * θ) * Complex.exp (2 * Complex.I * j.val * θ))) := by
            ring
        _ = (-Complex.I / (Real.sqrt 2 : ℂ)) * (M : ℂ)⁻¹ * Complex.exp (Complex.I * θ) *
              Complex.exp (2 * Complex.I * j.val * (θ - π * y.val / M)) := by
            rw [hexp1]; ring
    · congr 1
      have hexp2 : Complex.exp (-(2 * π * Complex.I * j.val * y.val / M)) *
          (Complex.exp (-(Complex.I * θ)) * Complex.exp (-(2 * Complex.I * j.val * θ))) =
          Complex.exp (-(Complex.I * θ)) *
            Complex.exp (-(2 * Complex.I * j.val * (θ + π * y.val / M))) := by
        rw [mul_left_comm, ← Complex.exp_add]
        congr 2; ring
      calc (M : ℂ)⁻¹ * Complex.exp (-(2 * π * Complex.I * j.val * y.val / M)) *
              (-Complex.I / (Real.sqrt 2 : ℂ)) *
              (Complex.exp (-(Complex.I * θ)) * Complex.exp (-(2 * Complex.I * j.val * θ)))
          = (-Complex.I / (Real.sqrt 2 : ℂ)) * (M : ℂ)⁻¹ *
              (Complex.exp (-(2 * π * Complex.I * j.val * y.val / M)) *
                (Complex.exp (-(Complex.I * θ)) *
                  Complex.exp (-(2 * Complex.I * j.val * θ)))) := by ring
        _ = (-Complex.I / (Real.sqrt 2 : ℂ)) * (M : ℂ)⁻¹ * Complex.exp (-(Complex.I * θ)) *
              Complex.exp (-(2 * Complex.I * j.val * (θ + π * y.val / M))) := by
            rw [hexp2]; ring
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_sub_distrib, ← Finset.sum_smul,
    ← Finset.sum_smul, ← Finset.mul_sum, ← Finset.mul_sum]

end ControlledAndCircuit

section DirichletKernelAndProb

/-- Squared Dirichlet kernel `D_M(φ) = M²` if `sin φ = 0`, else `(sin(M φ) / sin φ)²`
(`main.tex:382-388`). -/
noncomputable def dirichletKernelSq (M : ℕ) (φ : ℝ) : ℝ :=
  if Real.sin φ = 0 then (M : ℝ) ^ 2 else (Real.sin (M * φ) / Real.sin φ) ^ 2

theorem dirichletKernelSq_nonneg (M : ℕ) (φ : ℝ) : 0 ≤ dirichletKernelSq M φ := by
  unfold dirichletKernelSq
  split_ifs <;> positivity

theorem dirichletKernelSq_periodic_pi (M : ℕ) (φ : ℝ) (k : ℤ) :
    dirichletKernelSq M (φ + k * π) = dirichletKernelSq M φ := by
  unfold dirichletKernelSq
  have hsin1 : |Real.sin (φ + k * π)| = |Real.sin φ| := by
    rw [Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, _root_.one_zpow, one_mul]
  have hzero : Real.sin (φ + k * π) = 0 ↔ Real.sin φ = 0 := by
    rw [← abs_eq_zero, hsin1, abs_eq_zero]
  have hsinM : |Real.sin (M * (φ + k * π))| = |Real.sin (M * φ)| := by
    have harg : (M : ℝ) * (φ + (k : ℝ) * π) = (M : ℝ) * φ + ((M * k : ℤ) : ℝ) * π := by
      push_cast; ring
    rw [harg, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, _root_.one_zpow,
      one_mul]
  by_cases h : Real.sin φ = 0
  · rw [ite_eq_left_iff.mpr (fun hn => absurd (hzero.mpr h) hn),
      ite_eq_left_iff.mpr (fun hn => absurd h hn)]
  · rw [ite_eq_right_iff.mpr (fun hc => absurd (hzero.mp hc) h),
      ite_eq_right_iff.mpr (fun hc => absurd hc h),
      div_pow, div_pow, ← sq_abs (Real.sin (M * (φ + k * π))), hsinM, sq_abs,
      ← sq_abs (Real.sin (φ + k * π)), hsin1, sq_abs]

theorem dirichletKernelSq_neg (M : ℕ) (φ : ℝ) :
    dirichletKernelSq M (-φ) = dirichletKernelSq M φ := by
  unfold dirichletKernelSq
  simp only [Real.sin_neg, neg_eq_zero, mul_neg, neg_div_neg_eq]

private lemma norm_exp_two_I_sub_one (α : ℝ) :
    ‖Complex.exp (2 * Complex.I * α) - 1‖ = 2 * |Real.sin α| := by
  have hfact : Complex.exp (2 * Complex.I * α) - 1 =
      Complex.exp (α * Complex.I) * (2 * Complex.I * (Real.sin α : ℂ)) := by
    have h2 : Complex.exp (α * Complex.I) * Complex.exp (-(α * Complex.I)) = 1 := by
      rw [← Complex.exp_add]; simp
    have h3 : Complex.exp (α * Complex.I) * Complex.exp (α * Complex.I) =
        Complex.exp (2 * Complex.I * α) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hsin : 2 * Complex.I * (Real.sin α : ℂ) =
        Complex.exp (α * Complex.I) - Complex.exp (-(α * Complex.I)) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have hneg : (-((α : ℂ) * Complex.I)) = -(α : ℂ) * Complex.I := by ring
      rw [← hneg]
      calc 2 * Complex.I *
            ((Complex.exp (-(α * Complex.I)) - Complex.exp (α * Complex.I)) * Complex.I / 2)
          = Complex.I ^ 2 * (Complex.exp (-(α * Complex.I)) - Complex.exp (α * Complex.I)) := by
            ring
        _ = Complex.exp (α * Complex.I) - Complex.exp (-(α * Complex.I)) := by
            rw [Complex.I_sq]; ring
    rw [hsin, mul_sub, h3, h2]
  rw [hfact, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- Squared modulus of the finite geometric exponential sum equals `dirichletKernelSq M φ`
(`main.tex:415-437`). -/
theorem norm_geom_sum_exp_sq (M : ℕ) (φ : ℝ) :
    ‖∑ j ∈ Finset.range M, Complex.exp (2 * Complex.I * j * φ)‖ ^ 2 =
      dirichletKernelSq M φ := by
  have hpow : ∀ j : ℕ, Complex.exp (2 * Complex.I * j * φ) =
      (Complex.exp (2 * Complex.I * φ)) ^ j := by
    intro j
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  simp_rw [hpow]
  unfold dirichletKernelSq
  by_cases hsin : Real.sin φ = 0
  · rw [ite_eq_left_iff.mpr (fun hn => absurd hsin hn)]
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
    have hexp1 : Complex.exp (2 * Complex.I * φ) = 1 := by
      rw [← hn, Complex.ofReal_mul, Complex.ofReal_intCast]
      have hEq : 2 * Complex.I * ((n : ℂ) * (π : ℂ)) = (n : ℂ) * (2 * (π : ℂ) * Complex.I) := by
        ring
      rw [hEq, Complex.exp_int_mul_two_pi_mul_I]
    simp [hexp1]
  · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hsin)]
    have hne1 : Complex.exp (2 * Complex.I * φ) ≠ 1 := by
      intro h
      have hnorm : ‖Complex.exp (2 * Complex.I * φ) - 1‖ = 0 := by rw [h, sub_self, norm_zero]
      rw [norm_exp_two_I_sub_one] at hnorm
      have : |Real.sin φ| = 0 := by linarith
      exact hsin (abs_eq_zero.mp this)
    rw [geom_sum_eq hne1 M, norm_div, ← Complex.exp_nat_mul,
      show (M : ℂ) * (2 * Complex.I * φ) = 2 * Complex.I * ((M : ℝ) * φ : ℝ) by push_cast; ring,
      norm_exp_two_I_sub_one, norm_exp_two_I_sub_one,
      mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), ← abs_div, sq_abs]

theorem norm_geom_sum_exp_neg_sq (M : ℕ) (φ : ℝ) :
    ‖∑ j ∈ Finset.range M, Complex.exp (-(2 * Complex.I * j * φ))‖ ^ 2 =
      dirichletKernelSq M φ := by
  have h := norm_geom_sum_exp_sq M (-φ)
  rw [dirichletKernelSq_neg] at h
  convert h using 3
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1; push_cast; ring

/-- Normalized QAE measurement probability distribution on `ZMod M` (Repaired Eq. `eq:qpe_prob`,
`main.tex:378-388`, with prefactor `1 / (2 M²)`). -/
noncomputable def qaeProb (M : ℕ) (θ : ℝ) (y : ZMod M) : ℝ :=
  (2 * (M : ℝ) ^ 2)⁻¹ *
    (dirichletKernelSq M (θ - π * y.val / M) + dirichletKernelSq M (θ + π * y.val / M))

/-- The literal expression in `main.tex:380` with prefactor `1 / (4 M²)`, which sums to `1/2`
instead of `1`. -/
noncomputable def paperQpeProb (M : ℕ) (θ : ℝ) (y : ZMod M) : ℝ :=
  (4 * (M : ℝ) ^ 2)⁻¹ *
    (dirichletKernelSq M (θ - π * y.val / M) + dirichletKernelSq M (θ + π * y.val / M))

theorem qaeProb_nonneg (M : ℕ) (θ : ℝ) (y : ZMod M) : 0 ≤ qaeProb M θ y := by
  unfold qaeProb
  have h1 := dirichletKernelSq_nonneg M (θ - π * y.val / M)
  have h2 := dirichletKernelSq_nonneg M (θ + π * y.val / M)
  positivity

/-- **Repaired Proposition 3.2 (Part 1 — Exact QAE measurement distribution)**
(`prop:qpe`, `eq:qpe_prob`, `main.tex:378-388`): measuring the counting register of `qaeFinalState`
yields outcome `y : ZMod M` with exact probability `qaeProb M θ y` (with prefactor `1 / (2 M²)`). -/
theorem qaeOutcomePMF_apply {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : ℕ) [NeZero M] (A : unitaryGroup κ ℂ) (s₀ : κ)
    (good : κ → Prop) [DecidablePred good]
    (ha0 : 0 < goodAmplitude good (unitaryEquiv A (ket s₀)))
    (ha1 : goodAmplitude good (unitaryEquiv A (ket s₀)) < 1) (y : ZMod M) :
    qaeOutcomePMF M A s₀ good y =
      ENNReal.ofReal (qaeProb M (qaeAngle (goodAmplitude good (unitaryEquiv A (ket s₀)))) y) := by
  unfold qaeOutcomePMF
  rw [measure_map_fst_apply]
  congr 1
  set θ := qaeAngle (goodAmplitude good (unitaryEquiv A (ket s₀)))
  rw [condState_qaeFinalState M A s₀ good ha0 ha1 y]
  set cPlus : ℂ := (-Complex.I / (Real.sqrt 2 : ℂ)) * (M : ℂ)⁻¹ *
      Complex.exp (Complex.I * θ) *
      ∑ j : ZMod M, Complex.exp (2 * Complex.I * j.val * (θ - π * y.val / M))
  set cMinus : ℂ := (-Complex.I / (Real.sqrt 2 : ℂ)) * (M : ℂ)⁻¹ *
      Complex.exp (-(Complex.I * θ)) *
      ∑ j : ZMod M, Complex.exp (-(2 * Complex.I * j.val * (θ + π * y.val / M)))
  have horth :
      inner ℂ (cPlus • groverEigenPlus A s₀ good) (cMinus • groverEigenMinus A s₀ good) = 0 := by
    rw [inner_smul_left, inner_smul_right, inner_groverEigenPlus_groverEigenMinus A s₀ good ha0 ha1,
      mul_zero, mul_zero]
  rw [norm_sub_sq (𝕜 := ℂ), horth, map_zero, mul_zero, sub_zero, norm_smul, norm_smul,
    norm_groverEigenPlus A s₀ good ha0 ha1, norm_groverEigenMinus A s₀ good ha0 ha1,
    mul_one, mul_one]
  have hsum_zmod : ∀ (f : ℕ → ℂ), ∑ j : ZMod M, f j.val = ∑ j ∈ Finset.range M, f j := by
    intro f
    refine Finset.sum_nbij' (fun j : ZMod M => j.val) (fun n : ℕ => (n : ZMod M))
      (fun j _ => Finset.mem_range.mpr (ZMod.val_lt j))
      (fun _ _ => mem_univ _)
      (fun j _ => ZMod.natCast_zmod_val j)
      (fun n hn => ZMod.val_natCast_of_lt (Finset.mem_range.mp hn))
      (fun _ _ => rfl)
  have hpref : ‖(-Complex.I / (Real.sqrt 2 : ℂ)) * (M : ℂ)⁻¹‖ ^ 2 = (2 * (M : ℝ) ^ 2)⁻¹ := by
    rw [norm_mul, norm_div, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), norm_inv, Complex.norm_natCast, mul_pow, div_pow,
      one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), inv_pow]
    ring
  have hcast_sub : (θ : ℂ) - (π : ℂ) * (y.val : ℂ) / (M : ℂ) =
      ((θ - π * y.val / M : ℝ) : ℂ) := by push_cast; rfl
  have hcast_add : (θ : ℂ) + (π : ℂ) * (y.val : ℂ) / (M : ℂ) =
      ((θ + π * y.val / M : ℝ) : ℂ) := by push_cast; rfl
  have hcPlus : ‖cPlus‖ ^ 2 = (2 * (M : ℝ) ^ 2)⁻¹ * dirichletKernelSq M (θ - π * y.val / M) := by
    change ‖(-Complex.I / (Real.sqrt 2 : ℂ)) * (M : ℂ)⁻¹ * Complex.exp (Complex.I * θ) *
        ∑ j : ZMod M, Complex.exp (2 * Complex.I * j.val * (θ - π * y.val / M))‖ ^ 2 = _
    rw [norm_mul, norm_mul, mul_pow, mul_pow, hpref,
      show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, one_pow, mul_one,
      hsum_zmod (fun j => Complex.exp (2 * Complex.I * j * (θ - π * y.val / M)))]
    simp_rw [hcast_sub]
    rw [norm_geom_sum_exp_sq]
  have hcMinus : ‖cMinus‖ ^ 2 = (2 * (M : ℝ) ^ 2)⁻¹ * dirichletKernelSq M (θ + π * y.val / M) := by
    change ‖(-Complex.I / (Real.sqrt 2 : ℂ)) * (M : ℂ)⁻¹ * Complex.exp (-(Complex.I * θ)) *
        ∑ j : ZMod M, Complex.exp (-(2 * Complex.I * j.val * (θ + π * y.val / M)))‖ ^ 2 = _
    rw [norm_mul, norm_mul, mul_pow, mul_pow, hpref,
      show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_pow, mul_one,
      hsum_zmod (fun j => Complex.exp (-(2 * Complex.I * j * (θ + π * y.val / M))))]
    simp_rw [hcast_add]
    rw [norm_geom_sum_exp_neg_sq]
  rw [hcPlus, hcMinus, ← mul_add]
  rfl

/-- Total probability of the squared Dirichlet kernel summed over `ZMod M` equals `M²`
(discrete Parseval identity). -/
theorem sum_dirichletKernelSq_sub (M : ℕ) [NeZero M] (θ : ℝ) :
    ∑ y : ZMod M, dirichletKernelSq M (θ - π * y.val / M) = (M : ℝ) ^ 2 := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  suffices hC : ((∑ y : ZMod M, dirichletKernelSq M (θ - π * y.val / M) : ℝ) : ℂ) =
      ((M : ℝ) ^ 2 : ℂ) by
    exact_mod_cast hC
  rw [Complex.ofReal_sum]
  have hterm : ∀ y : ZMod M, (dirichletKernelSq M (θ - π * y.val / M) : ℂ) =
      ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
        Complex.exp (2 * Complex.I * ((j : ℂ) - k) * θ) *
          (ZMod.stdAddChar (((k : ℤ) - j : ZMod M) * y) : ℂ) := by
    intro y
    rw [← norm_geom_sum_exp_sq, Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have hconj : (starRingEnd ℂ) (2 * Complex.I * (k : ℂ) * ((θ - π * y.val / M : ℝ) : ℂ)) =
        -(2 * Complex.I * (k : ℂ) * ((θ - π * y.val / M : ℝ) : ℂ)) := by
      simp only [map_mul, map_ofNat, Complex.conj_I, map_natCast, Complex.conj_ofReal]
      ring
    rw [hconj]
    have hstd : (ZMod.stdAddChar (((k : ℤ) - j : ZMod M) * y) : ℂ) =
        Complex.exp (2 * π * Complex.I * ((k : ℂ) - j) * y.val / M) := by
      have hz : (((k : ℤ) - j : ZMod M) * y) = ((((k : ℤ) - j) * (y.val : ℤ) : ℤ) : ZMod M) := by
        simp
      rw [ZMod.stdAddChar_apply, hz, ZMod.toCircle_intCast]
      push_cast; congr 1; ring
    rw [hstd, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [Finset.sum_congr rfl fun y _ => hterm y, Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.range M,
      ∑ y : ZMod M, ∑ k ∈ Finset.range M,
        Complex.exp (2 * Complex.I * ((j : ℂ) - k) * θ) *
          (ZMod.stdAddChar (((k : ℤ) - j : ZMod M) * y) : ℂ) = (M : ℂ) := by
    intro j hj
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k hk hkj
      rw [← Finset.mul_sum]
      have hne : ((k : ℤ) - j : ZMod M) ≠ 0 := by
        intro h0
        have hklt : k < M := Finset.mem_range.mp hk
        have hjlt : j < M := Finset.mem_range.mp hj
        have heq : (k : ZMod M) = (j : ZMod M) := by
          have : ((k : ZMod M) - (j : ZMod M)) = 0 := by simpa using h0
          exact sub_eq_zero.mp this
        have hval := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt hklt, ZMod.val_natCast_of_lt hjlt] at hval
        exact hkj hval
      have hchar : ∑ y : ZMod M, (ZMod.stdAddChar (((k : ℤ) - j : ZMod M) * y) : ℂ) = 0 := by
        have hsum := AddChar.sum_mulShift (((k : ℤ) - j : ZMod M)) (ZMod.isPrimitive_stdAddChar M)
        have hne' : (k : ZMod M) - (j : ZMod M) ≠ 0 := by simpa using hne
        simpa [hne', mul_comm] using hsum
      rw [hchar, mul_zero]
    · intro h; exact absurd hj h
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

theorem sum_dirichletKernelSq_add (M : ℕ) [NeZero M] (θ : ℝ) :
    ∑ y : ZMod M, dirichletKernelSq M (θ + π * y.val / M) = (M : ℝ) ^ 2 := by
  have h := sum_dirichletKernelSq_sub M (-θ)
  convert h using 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← dirichletKernelSq_neg]
  congr 1; ring

/-- The normalized QAE probabilities sum to `1` over `ZMod M` for every `M ≥ 1` and `θ : ℝ`. -/
theorem sum_qaeProb_eq_one (M : ℕ) [NeZero M] (θ : ℝ) :
    ∑ y : ZMod M, qaeProb M θ y = 1 := by
  unfold qaeProb
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_dirichletKernelSq_sub,
    sum_dirichletKernelSq_add]
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  field_simp [hM]
  ring

/-- Weighted expectation splitting of `qaeProb` into its `+θ` and `-θ` Dirichlet-kernel halves. -/
theorem sum_qaeProb_mul (M : ℕ) [NeZero M] (θ : ℝ) (f : ZMod M → ℝ) :
    ∑ y : ZMod M, qaeProb M θ y * f y =
      (2 * (M : ℝ) ^ 2)⁻¹ *
        ((∑ y : ZMod M, dirichletKernelSq M (θ - π * y.val / M) * f y) +
         (∑ y : ZMod M, dirichletKernelSq M (θ + π * y.val / M) * f y)) := by
  unfold qaeProb
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => by ring

/-- **Formalization Note 1 (Disproof of literal `eq:qpe_prob` prefactor `1 / (4 M²)`)**
(`main.tex:380`): the literal formula `paperQpeProb` sums to `1/2`, not `1`. -/
theorem sum_paperQpeProb_eq_half (M : ℕ) [NeZero M] (θ : ℝ) :
    ∑ y : ZMod M, paperQpeProb M θ y = 1 / 2 := by
  unfold paperQpeProb
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_dirichletKernelSq_sub,
    sum_dirichletKernelSq_add]
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  field_simp [hM]
  ring

/-- Concrete circuit witness refuting the `1 / (4 M²)` prefactor at `M = 4`, `a = 1/2`, `y = 1`:
the true QAE circuit gives probability `1/2`, while `paperQpeProb` gives `1/4`. -/
theorem paperQpeProb_ne_circuit_prob_witness :
    let A := ryGate (π / 4)
    let a := goodAmplitude (fun b : Bool => b = true) (unitaryEquiv A (ket false))
    a = 1 / 2 ∧
      qaeOutcomePMF 4 A false (fun b : Bool => b = true) (1 : ZMod 4) = ENNReal.ofReal (1 / 2) ∧
      paperQpeProb 4 (qaeAngle a) (1 : ZMod 4) = 1 / 4 ∧
      paperQpeProb 4 (qaeAngle a) (1 : ZMod 4) ≠ qaeProb 4 (qaeAngle a) (1 : ZMod 4) := by
  intro A a
  have ha_sin : a = Real.sin (π / 4) ^ 2 := goodAmplitude_ryGate (π / 4)
  have ha : a = 1 / 2 := by
    rw [ha_sin, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hθ : qaeAngle a = π / 4 := by
    rw [ha_sin]
    exact qaeAngle_sin_sq (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hval1 : ((1 : ZMod 4).val : ℝ) = 1 := by
    have : (1 : ZMod 4).val = 1 := rfl
    exact_mod_cast this
  have hker1 : dirichletKernelSq 4 (π / 4 - π * ((1 : ZMod 4).val : ℝ) / ((4 : ℕ) : ℝ)) = 16 := by
    rw [hval1]
    push_cast
    rw [show π / 4 - π * 1 / 4 = 0 by ring]
    unfold dirichletKernelSq
    simp; norm_num
  have hker2 : dirichletKernelSq 4 (π / 4 + π * ((1 : ZMod 4).val : ℝ) / ((4 : ℕ) : ℝ)) = 0 := by
    rw [hval1]
    push_cast
    rw [show π / 4 + π * 1 / 4 = π / 2 by ring]
    unfold dirichletKernelSq
    rw [Real.sin_pi_div_two, ite_eq_right_iff.mpr (by norm_num)]
    push_cast
    rw [show (4 : ℝ) * (π / 2) = 2 * π by ring, Real.sin_two_pi]
    norm_num
  have hq : qaeProb 4 (qaeAngle a) (1 : ZMod 4) = 1 / 2 := by
    rw [hθ]; unfold qaeProb; rw [hker1, hker2]; norm_num
  have hp : paperQpeProb 4 (qaeAngle a) (1 : ZMod 4) = 1 / 4 := by
    rw [hθ]; unfold paperQpeProb; rw [hker1, hker2]; norm_num
  have ha0 : 0 < a := by linarith
  have ha1 : a < 1 := by linarith
  have hpmf : qaeOutcomePMF 4 A false (fun b : Bool => b = true) (1 : ZMod 4) =
      ENNReal.ofReal (1 / 2) := by
    rw [qaeOutcomePMF_apply 4 A false (fun b : Bool => b = true) ha0 ha1 (1 : ZMod 4), hq]
  refine ⟨ha, hpmf, hp, by rw [hp, hq]; norm_num⟩

end DirichletKernelAndProb

section ConcentrationBounds

/-- Nearest-integer two-outcome counterexample at `M = 4`, `a = 3/4` (`θ = π/3`, `Mθ/π = 4/3`,
unique nearest integer `y* = 1`, mirror `M - y* = 3`): the exact QAE circuit probability of
`{1, 3}` is `3/4 < 8/π²`, refuting the literal two-outcome bound in `main.tex:389-393`. -/
theorem two_outcome_bound_counterexample :
    let A := ryGate (π / 3)
    let a := goodAmplitude (fun b : Bool => b = true) (unitaryEquiv A (ket false))
    let θ := qaeAngle a
    a = 3 / 4 ∧ θ = π / 3 ∧
      |(4 : ℝ) * θ / π - 1| < 1 / 2 ∧
      qaeProb 4 θ (1 : ZMod 4) + qaeProb 4 θ (3 : ZMod 4) = 3 / 4 ∧
      (3 : ℝ) / 4 < 8 / π ^ 2 := by
  intro A a θ
  have ha_sin : a = Real.sin (π / 3) ^ 2 := goodAmplitude_ryGate (π / 3)
  have ha : a = 3 / 4 := by
    rw [ha_sin, Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hθ : θ = π / 3 := by
    change qaeAngle a = π / 3
    rw [ha_sin]
    exact qaeAngle_sin_sq (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hnear : |(4 : ℝ) * θ / π - 1| < 1 / 2 := by
    rw [hθ]
    have hpi : π ≠ 0 := Real.pi_pos.ne'
    rw [show (4 : ℝ) * (π / 3) / π - 1 = 1 / 3 by field_simp [hpi]; ring]
    norm_num
  have hsin_pi12 : Real.sin (π / 12) ^ 2 = (2 - Real.sqrt 3) / 4 := by
    have h := Real.cos_two_mul' (π / 12)
    have h2 : 2 * (π / 12) = π / 6 := by ring
    rw [h2, Real.cos_pi_div_six] at h
    linarith [Real.cos_sq_add_sin_sq (π / 12)]
  have hsin_7pi12 : Real.sin (7 * π / 12) ^ 2 = (2 + Real.sqrt 3) / 4 := by
    have h := Real.cos_two_mul' (7 * π / 12)
    have h2 : 2 * (7 * π / 12) = π / 6 + π := by ring
    rw [h2, Real.cos_add_pi, Real.cos_pi_div_six] at h
    linarith [Real.cos_sq_add_sin_sq (7 * π / 12)]
  have hne1 : Real.sin (π / 12) ≠ 0 := by
    intro h
    have h0 : Real.sin (π / 12) ^ 2 = 0 := by rw [h]; norm_num
    rw [hsin_pi12] at h0
    have hsq3 : Real.sqrt 3 = 2 := by linarith
    have : (Real.sqrt 3) ^ 2 = 4 := by rw [hsq3]; norm_num
    rw [Real.sq_sqrt (by norm_num)] at this
    norm_num at this
  have hne2 : Real.sin (7 * π / 12) ≠ 0 := by
    intro h
    have h0 : Real.sin (7 * π / 12) ^ 2 = 0 := by rw [h]; norm_num
    rw [hsin_7pi12] at h0
    linarith [Real.sqrt_nonneg 3]
  have hker_pi12 : dirichletKernelSq 4 (π / 12) = 3 / (2 - Real.sqrt 3) := by
    unfold dirichletKernelSq
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne1), div_pow]
    push_cast
    rw [show (4 : ℝ) * (π / 12) = π / 3 by ring, Real.sin_pi_div_three, hsin_pi12, div_pow,
      Real.sq_sqrt (by norm_num)]
    have hden : 2 - Real.sqrt 3 ≠ 0 := by
      intro h
      have hsq : Real.sqrt 3 ^ 2 = 4 := by nlinarith
      rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
    field_simp [hden]; norm_num
  have hker_7pi12 : dirichletKernelSq 4 (7 * π / 12) = 3 / (2 + Real.sqrt 3) := by
    unfold dirichletKernelSq
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne2), div_pow]
    push_cast
    rw [show (4 : ℝ) * (7 * π / 12) = π / 3 + 2 * π by ring, Real.sin_add_two_pi,
      Real.sin_pi_div_three, hsin_7pi12, div_pow, Real.sq_sqrt (by norm_num)]
    have hden : 2 + Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hden]; norm_num
  have hsum_ker : dirichletKernelSq 4 (π / 12) + dirichletKernelSq 4 (7 * π / 12) = 12 := by
    rw [hker_pi12, hker_7pi12]
    have hd1 : 2 - Real.sqrt 3 ≠ 0 := by
      intro h
      have hsq : Real.sqrt 3 ^ 2 = 4 := by nlinarith
      rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
    have hd2 : 2 + Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hd1, hd2]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [hsq3]
  have hp1 : qaeProb 4 θ (1 : ZMod 4) = 3 / 8 := by
    rw [hθ]; unfold qaeProb
    have hv : ((1 : ZMod 4).val : ℝ) = 1 := by
      have : (1 : ZMod 4).val = 1 := rfl
      exact_mod_cast this
    rw [hv]
    push_cast
    rw [show π / 3 - π * 1 / 4 = π / 12 by ring,
      show π / 3 + π * 1 / 4 = 7 * π / 12 by ring, hsum_ker]
    norm_num
  have hp3 : qaeProb 4 θ (3 : ZMod 4) = 3 / 8 := by
    rw [hθ]; unfold qaeProb
    have hv : ((3 : ZMod 4).val : ℝ) = 3 := by
      have : (3 : ZMod 4).val = 3 := rfl
      exact_mod_cast this
    rw [hv]
    push_cast
    rw [show π / 3 - π * 3 / 4 = 7 * π / 12 + ((-1 : ℤ) : ℝ) * π by push_cast; ring,
      show π / 3 + π * 3 / 4 = π / 12 + ((1 : ℤ) : ℝ) * π by push_cast; ring,
      dirichletKernelSq_periodic_pi, dirichletKernelSq_periodic_pi, add_comm, hsum_ker]
    norm_num
  have hlt : (3 : ℝ) / 4 < 8 / π ^ 2 := by
    have hpi_lt : π < 3.15 := Real.pi_lt_d2
    rw [div_lt_div_iff₀ (by norm_num) (sq_pos_of_pos Real.pi_pos)]
    nlinarith [Real.pi_pos]
  exact ⟨ha, hθ, hnear, by rw [hp1, hp3]; norm_num, hlt⟩

/-- Elementary trigonometric lower bound `sin²(π r) (r⁻² + (1 - r)⁻²) ≥ 8` for `r ∈ (0, 1)`,
the analytic core of the Brassard–Høyer–Mosca–Tapp `8 / π²` concentration theorem. -/
private lemma sin_sq_mul_inv_sq_add_ge_eight {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    8 ≤ Real.sin (π * r) ^ 2 * (r⁻¹ ^ 2 + (1 - r)⁻¹ ^ 2) := by
  -- Reduce by symmetry `r ↔ 1 - r` to `r ∈ (0, 1/2]`.
  suffices hhalf : ∀ s : ℝ, 0 < s → s ≤ 1 / 2 →
      8 ≤ Real.sin (π * s) ^ 2 * (s⁻¹ ^ 2 + (1 - s)⁻¹ ^ 2) by
    rcases le_or_gt r (1 / 2) with hr | hr
    · exact hhalf r hr0 hr
    · have h1 : Real.sin (π * (1 - r)) = Real.sin (π * r) := by
        rw [mul_sub, mul_one, Real.sin_pi_sub]
      have := hhalf (1 - r) (by linarith) (by linarith)
      rw [h1, show 1 - (1 - r) = r by ring, add_comm] at this
      exact this
  intro s hs0 hs_half
  have hpi_gt : (3.14 : ℝ) < π := Real.pi_gt_d2
  have hpi_lt : π < (3.15 : ℝ) := Real.pi_lt_d2
  by_cases hs : s ≤ 1 / 5
  · -- Case `s ∈ (0, 1/5]`: `sin(π s) > π s - (π s)^3 / 6 > 2.9 s`, so `sin²(π s) / s² > 8`.
    have hxs : 0 < π * s := mul_pos Real.pi_pos hs0
    have hsin := Real.sin_gt_sub_cube hxs
    have hpi2 : π ^ 2 < 10 := by nlinarith
    have hs2 : s ^ 2 ≤ 1 / 25 := by nlinarith
    have hfactor : (2.9 : ℝ) * s < Real.sin (π * s) := by
      have h1 : π * s - (π * s) ^ 3 / 6 = π * s * (1 - π ^ 2 * s ^ 2 / 6) := by ring
      have h2 : π ^ 2 * s ^ 2 ≤ 10 / 25 := by nlinarith
      have h3 : (2.9 : ℝ) * s < π * s * (1 - π ^ 2 * s ^ 2 / 6) := by nlinarith
      linarith
    have hsq : (2.9 : ℝ) ^ 2 * s ^ 2 ≤ Real.sin (π * s) ^ 2 := by nlinarith
    have hterm1 : 8 ≤ Real.sin (π * s) ^ 2 * s⁻¹ ^ 2 := by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hs0)]
      nlinarith
    have hterm2 : 0 ≤ Real.sin (π * s) ^ 2 * (1 - s)⁻¹ ^ 2 := by positivity
    nlinarith
  · -- Case `s ∈ (1/5, 1/2]`: write `u = 1/2 - s ∈ [0, 3/10]` and use `cos(π u) ≥ 1 - (π u)^2/2`.
    push Not at hs
    set u : ℝ := 1 / 2 - s with hu_def
    have hu0 : 0 ≤ u := by linarith
    have hu_le : u ≤ 3 / 10 := by linarith
    have hsin_eq : Real.sin (π * s) = Real.cos (π * u) := by
      rw [show π * s = π / 2 - π * u by rw [hu_def]; ring, Real.sin_pi_div_two_sub]
    have hcos := Real.one_sub_sq_div_two_le_cos (x := π * u)
    set t : ℝ := u ^ 2 with ht_def
    have ht0 : 0 ≤ t := sq_nonneg u
    have ht_le : t ≤ 9 / 100 := by nlinarith
    have hpi2 : π ^ 2 < 10 := by nlinarith
    have hsin_lb : 1 - 5 * t ≤ Real.sin (π * s) := by
      rw [hsin_eq]
      have : (π * u) ^ 2 / 2 ≤ 5 * t := by
        have : (π * u) ^ 2 = π ^ 2 * t := by rw [ht_def]; ring
        rw [this]; nlinarith
      linarith
    have h1sub5t : 0 ≤ 1 - 5 * t := by linarith
    have hsin_sq : (1 - 5 * t) ^ 2 ≤ Real.sin (π * s) ^ 2 := by nlinarith
    have hs_eq : s = 1 / 2 - u := by linarith
    have h1m4t : 0 < 1 - 4 * t := by linarith
    have hden_pos : 0 < (1 - 4 * t) ^ 2 := sq_pos_of_pos h1m4t
    have hsum_inv : s⁻¹ ^ 2 + (1 - s)⁻¹ ^ 2 = 8 * (1 + 4 * t) / (1 - 4 * t) ^ 2 := by
      rw [hs_eq, show (1 : ℝ) - (1 / 2 - u) = 1 / 2 + u by ring, inv_pow, inv_pow,
        ← one_div, ← one_div]
      have h1 : (1 / 2 - u : ℝ) ≠ 0 := by linarith
      have h2 : (1 / 2 + u : ℝ) ≠ 0 := by linarith
      have h3 : (1 - 4 * t : ℝ) ≠ 0 := h1m4t.ne'
      rw [div_add_div _ _ (pow_ne_zero 2 h1) (pow_ne_zero 2 h2),
        div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 h1) (pow_ne_zero 2 h2)) (pow_ne_zero 2 h3),
        ht_def]
      ring
    rw [hsum_inv]
    have hpoly : (1 - 4 * t) ^ 2 ≤ (1 - 5 * t) ^ 2 * (1 + 4 * t) := by
      have hfact : (1 - 5 * t) ^ 2 * (1 + 4 * t) - (1 - 4 * t) ^ 2 =
          t * ((10 * t - 9 / 10) * (10 * t - 22 / 10) + 2 / 100) := by ring
      have hprod : 0 ≤ (10 * t - 9 / 10) * (10 * t - 22 / 10) := by nlinarith
      nlinarith
    have hmul : 8 * (1 - 4 * t) ^ 2 ≤ Real.sin (π * s) ^ 2 * (8 * (1 + 4 * t)) := by
      have : 0 ≤ 1 + 4 * t := by linarith
      nlinarith
    rw [← mul_div_assoc, le_div_iff₀ hden_pos]
    exact hmul

/-- Lower bound `dirichletKernelSq M δ / M² ≥ 4 / π²` whenever `|δ| ≤ π / (2 M)`. -/
private lemma dirichletKernelSq_ge_four_div_pi_sq {M : ℕ} (hM : 0 < M) {δ : ℝ}
    (hδ : |δ| ≤ π / (2 * M)) :
    4 / π ^ 2 * (M : ℝ) ^ 2 ≤ dirichletKernelSq M δ := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  unfold dirichletKernelSq
  by_cases hsin : Real.sin δ = 0
  · rw [ite_eq_left_iff.mpr (fun hn => absurd hsin hn)]
    have hpi : (3 : ℝ) < π := by linarith [Real.pi_gt_d2]
    have h4 : 4 / π ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos Real.pi_pos)]; nlinarith
    nlinarith [sq_nonneg (M : ℝ)]
  · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hsin)]
    have hδ0 : δ ≠ 0 := fun h => hsin (by simp [h])
    have habs_pos : 0 < |δ| := abs_pos.mpr hδ0
    have hMδ_le : (M : ℝ) * |δ| ≤ π / 2 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M)] at hδ
      linarith
    have hjordan : 2 / π * ((M : ℝ) * |δ|) ≤ Real.sin ((M : ℝ) * |δ|) :=
      Real.mul_le_sin (by positivity) hMδ_le
    have hsinM : 2 / π * ((M : ℝ) * |δ|) ≤ |Real.sin ((M : ℝ) * δ)| := by
      rcases le_or_gt 0 δ with hd | hd
      · rw [abs_of_nonneg hd] at hjordan ⊢
        exact hjordan.trans (le_abs_self _)
      · rw [abs_of_neg hd] at hjordan ⊢
        rw [show (M : ℝ) * -δ = -((M : ℝ) * δ) by ring, Real.sin_neg] at hjordan
        have : -Real.sin ((M : ℝ) * δ) ≤ |Real.sin ((M : ℝ) * δ)| := neg_le_abs _
        linarith
    have hsin_le : |Real.sin δ| ≤ |δ| := Real.abs_sin_le_abs
    have hsin_abs_pos : 0 < |Real.sin δ| := abs_pos.mpr hsin
    have hdiv : 2 / π * M ≤ |Real.sin ((M : ℝ) * δ)| / |Real.sin δ| := by
      rw [le_div_iff₀ hsin_abs_pos]
      calc 2 / π * M * |Real.sin δ| ≤ 2 / π * M * |δ| := by
            gcongr
        _ = 2 / π * (M * |δ|) := by ring
        _ ≤ |Real.sin ((M : ℝ) * δ)| := hsinM
    rw [div_pow, ← sq_abs (Real.sin (M * δ)), ← sq_abs (Real.sin δ), ← div_pow]
    have hsq : (2 / π * M) ^ 2 ≤ (|Real.sin (M * δ)| / |Real.sin δ|) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdiv 2
    calc 4 / π ^ 2 * (M : ℝ) ^ 2 = (2 / π * M) ^ 2 := by ring
      _ ≤ (|Real.sin (M * δ)| / |Real.sin δ|) ^ 2 := hsq

/-- **Sharp Repair 1 of Proposition 3.2 (Two-outcome concentration bound)**: for any nearest
integer `yStar : ℤ` with `|θ - π yStar / M| ≤ π / (2 M)`, the two-outcome set `{yStar, -yStar}`
in `ZMod M` captures probability at least `4 / π²` (`main.tex:453-470`). -/
theorem qpe_two_outcome_ge_four_div_pi_sq (M : ℕ) [NeZero M] (θ : ℝ) (yStar : ℤ)
    (hnear : |θ - π * yStar / M| ≤ π / (2 * M)) :
    4 / π ^ 2 ≤ ∑ y ∈ ({(yStar : ZMod M), -(yStar : ZMod M)} : Finset (ZMod M)),
      qaeProb M θ y := by
  have hMpos : 0 < M := NeZero.pos M
  have hMreal : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
  have hMne : (M : ℝ) ≠ 0 := hMreal.ne'
  set y₁ : ZMod M := (yStar : ZMod M)
  set y₂ : ZMod M := -(yStar : ZMod M)
  have hsub_per : dirichletKernelSq M (θ - π * y₁.val / M) =
      dirichletKernelSq M (θ - π * yStar / M) := by
    obtain ⟨q, hq⟩ : ∃ q : ℤ, (yStar : ℤ) = (y₁.val : ℤ) + q * M := by
      have hmod : (yStar : ZMod M) = ((y₁.val : ℤ) : ZMod M) := by simp [y₁]
      have hdvd : (M : ℤ) ∣ yStar - (y₁.val : ℤ) := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
        hmod.symm
      obtain ⟨q, hq⟩ := hdvd
      exact ⟨q, by linarith⟩
    have harg : θ - π * (y₁.val : ℝ) / M = (θ - π * yStar / M) + (q : ℝ) * π := by
      have hqR : (yStar : ℝ) = (y₁.val : ℝ) + (q : ℝ) * M := by exact_mod_cast hq
      rw [hqR]; field_simp [hMne]; ring
    rw [harg, dirichletKernelSq_periodic_pi]
  have hadd_per : dirichletKernelSq M (θ + π * y₂.val / M) =
      dirichletKernelSq M (θ - π * yStar / M) := by
    obtain ⟨q, hq⟩ : ∃ q : ℤ, (y₂.val : ℤ) = -yStar + q * M := by
      have hmod : ((y₂.val : ℤ) : ZMod M) = ((-yStar : ℤ) : ZMod M) := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_neg]
      have hdvd : (M : ℤ) ∣ (y₂.val : ℤ) - (-yStar) :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hmod.symm
      obtain ⟨q, hq⟩ := hdvd
      exact ⟨q, by linarith⟩
    have harg : θ + π * (y₂.val : ℝ) / M = (θ - π * yStar / M) + (q : ℝ) * π := by
      have hqR : (y₂.val : ℝ) = -(yStar : ℝ) + (q : ℝ) * M := by exact_mod_cast hq
      rw [hqR]; field_simp [hMne]; ring
    rw [harg, dirichletKernelSq_periodic_pi]
  have hker := dirichletKernelSq_ge_four_div_pi_sq hMpos hnear
  have hsum_split : ∑ y ∈ ({y₁, y₂} : Finset (ZMod M)), qaeProb M θ y =
      (2 * (M : ℝ) ^ 2)⁻¹ *
        ((∑ y ∈ ({y₁, y₂} : Finset (ZMod M)), dirichletKernelSq M (θ - π * y.val / M)) +
         (∑ y ∈ ({y₁, y₂} : Finset (ZMod M)), dirichletKernelSq M (θ + π * y.val / M))) := by
    unfold qaeProb
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [hsum_split]
  have h1 : dirichletKernelSq M (θ - π * y₁.val / M) ≤
      ∑ y ∈ ({y₁, y₂} : Finset (ZMod M)), dirichletKernelSq M (θ - π * y.val / M) :=
    Finset.single_le_sum (f := fun y : ZMod M => dirichletKernelSq M (θ - π * y.val / M))
      (fun y _ => dirichletKernelSq_nonneg M _) (Finset.mem_insert_self y₁ _)
  have h2 : dirichletKernelSq M (θ + π * y₂.val / M) ≤
      ∑ y ∈ ({y₁, y₂} : Finset (ZMod M)), dirichletKernelSq M (θ + π * y.val / M) :=
    Finset.single_le_sum (f := fun y : ZMod M => dirichletKernelSq M (θ + π * y.val / M))
      (fun y _ => dirichletKernelSq_nonneg M _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self y₂))
  rw [hsub_per] at h1
  rw [hadd_per] at h2
  have htot : 2 * (4 / π ^ 2 * (M : ℝ) ^ 2) ≤
      (∑ y ∈ ({y₁, y₂} : Finset (ZMod M)), dirichletKernelSq M (θ - π * y.val / M)) +
      (∑ y ∈ ({y₁, y₂} : Finset (ZMod M)), dirichletKernelSq M (θ + π * y.val / M)) := by
    linarith
  calc 4 / π ^ 2 = (2 * (M : ℝ) ^ 2)⁻¹ * (2 * (4 / π ^ 2 * (M : ℝ) ^ 2)) := by
        field_simp [hMne]
    _ ≤ (2 * (M : ℝ) ^ 2)⁻¹ *
          ((∑ y ∈ ({y₁, y₂} : Finset (ZMod M)), dirichletKernelSq M (θ - π * y.val / M)) +
           (∑ y ∈ ({y₁, y₂} : Finset (ZMod M)), dirichletKernelSq M (θ + π * y.val / M))) := by
        gcongr

/-- The Brassard–Høyer–Mosca–Tapp bracketing outcome set in `ZMod M`:
`{⌊Mθ/π⌋, ⌊Mθ/π⌋ + 1, -⌊Mθ/π⌋, -(⌊Mθ/π⌋ + 1)}`. -/
noncomputable def qaeGoodOutcomes (M : ℕ) (θ : ℝ) : Finset (ZMod M) :=
  let k : ℤ := ⌊(M : ℝ) * θ / π⌋
  {(k : ZMod M), ((k + 1 : ℤ) : ZMod M), -(k : ZMod M), -((k + 1 : ℤ) : ZMod M)}

/-- **Sharp Repair 2 of Proposition 3.2 (BHMT `8 / π²` concentration bound)**
(`prop:qpe`, `main.tex:389-393, 471-473`): for every `M ≥ 1` and `θ : ℝ`, the bracketing outcome
set `qaeGoodOutcomes M θ` has total QAE probability at least `8 / π²`. -/
theorem qpe_bracketing_ge_eight_div_pi_sq (M : ℕ) [NeZero M] (θ : ℝ) :
    8 / π ^ 2 ≤ ∑ y ∈ qaeGoodOutcomes M θ, qaeProb M θ y := by
  have hMpos : 0 < M := NeZero.pos M
  have hMreal : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
  have hMne : (M : ℝ) ≠ 0 := hMreal.ne'
  have h8lt1 : 8 / π ^ 2 ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos Real.pi_pos)]
    have := Real.pi_gt_d2
    nlinarith
  by_cases hM1 : M = 1
  · subst hM1
    have huniv : qaeGoodOutcomes 1 θ = Finset.univ := by
      ext y
      simp only [qaeGoodOutcomes, mem_insert, mem_singleton, mem_univ, iff_true]
      left; exact Subsingleton.elim _ _
    rw [huniv, sum_qaeProb_eq_one]
    exact h8lt1
  have hM2 : 2 ≤ M := by omega
  have hM2R : (2 : ℝ) ≤ M := by exact_mod_cast hM2
  set k : ℤ := ⌊(M : ℝ) * θ / π⌋
  set r : ℝ := (M : ℝ) * θ / π - k
  have hr0 : 0 ≤ r := sub_nonneg.mpr (Int.floor_le _)
  have hr1 : r < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)
  set S := qaeGoodOutcomes M θ
  have hsum_split : ∑ y ∈ S, qaeProb M θ y =
      (2 * (M : ℝ) ^ 2)⁻¹ *
        ((∑ y ∈ S, dirichletKernelSq M (θ - π * y.val / M)) +
         (∑ y ∈ S, dirichletKernelSq M (θ + π * y.val / M))) := by
    unfold qaeProb
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [hsum_split]
  -- Helper relating `ZMod M` casts to periodic shifts by `q * π`.
  have hper_sub : ∀ z : ℤ,
      dirichletKernelSq M (θ - π * ((z : ZMod M).val : ℝ) / M) =
        dirichletKernelSq M (θ - π * z / M) := by
    intro z
    have hmod : (z : ZMod M) = (((z : ZMod M).val : ℤ) : ZMod M) := by simp
    obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hmod.symm
    have hqR : (z : ℝ) = ((z : ZMod M).val : ℝ) + (q : ℝ) * M := by
      have : z = ((z : ZMod M).val : ℤ) + M * q := by linarith
      exact_mod_cast (by linarith : z = ((z : ZMod M).val : ℤ) + q * M)
    have harg : θ - π * ((z : ZMod M).val : ℝ) / M = (θ - π * z / M) + (q : ℝ) * π := by
      rw [hqR]; field_simp [hMne]; ring
    rw [harg, dirichletKernelSq_periodic_pi]
  have hper_add : ∀ z : ℤ,
      dirichletKernelSq M (θ + π * ((-(z : ZMod M)).val : ℝ) / M) =
        dirichletKernelSq M (θ - π * z / M) := by
    intro z
    have hmod : (((-(z : ZMod M)).val : ℤ) : ZMod M) = ((-z : ℤ) : ZMod M) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_neg]
    obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hmod.symm
    have hqR : ((-(z : ZMod M)).val : ℝ) = -(z : ℝ) + (q : ℝ) * M := by
      exact_mod_cast (by linarith : ((-(z : ZMod M)).val : ℤ) = -z + q * M)
    have harg : θ + π * ((-(z : ZMod M)).val : ℝ) / M = (θ - π * z / M) + (q : ℝ) * π := by
      rw [hqR]; field_simp [hMne]; ring
    rw [harg, dirichletKernelSq_periodic_pi]
  have hker_pair : 8 / π ^ 2 * (M : ℝ) ^ 2 ≤
      dirichletKernelSq M (θ - π * k / M) +
      dirichletKernelSq M (θ - π * ((k + 1 : ℤ) : ℝ) / M) := by
    by_cases hr_zero : r = 0
    · have hθk : θ - π * k / M = 0 := by
        have : (M : ℝ) * θ / π = k := by linarith
        have hpi := Real.pi_pos.ne'
        field_simp [hMne] at this ⊢
        linarith
      have h1 : dirichletKernelSq M (θ - π * k / M) = (M : ℝ) ^ 2 := by
        rw [hθk]; simp [dirichletKernelSq]
      have h2 := dirichletKernelSq_nonneg M (θ - π * ((k + 1 : ℤ) : ℝ) / M)
      nlinarith
    · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
      have harg1 : θ - π * k / M = π * r / M := by
        simp only [r]; field_simp [hMne, Real.pi_pos.ne']
      have harg2 : θ - π * ((k + 1 : ℤ) : ℝ) / M = -(π * (1 - r) / M) := by
        simp only [r]; push_cast; field_simp [hMne, Real.pi_pos.ne']; ring
      have hsin1_pos : 0 < Real.sin (π * r / M) := by
        apply Real.sin_pos_of_pos_of_lt_pi
        · positivity
        · have : r / M < 1 := by
            rw [div_lt_one hMreal]; linarith
          calc π * r / M = π * (r / M) := by ring
            _ < π * 1 := by gcongr
            _ = π := mul_one _
      have hsin2_pos : 0 < Real.sin (π * (1 - r) / M) := by
        apply Real.sin_pos_of_pos_of_lt_pi
        · have : 0 < 1 - r := by linarith
          positivity
        · have : (1 - r) / M < 1 := by
            rw [div_lt_one hMreal]; linarith
          calc π * (1 - r) / M = π * ((1 - r) / M) := by ring
            _ < π * 1 := by gcongr
            _ = π := mul_one _
      have hsin_pi_r_nn : 0 ≤ Real.sin (π * r) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
      have h1 : (Real.sin (π * r) / (π * r / M)) ^ 2 ≤ dirichletKernelSq M (θ - π * k / M) := by
        rw [harg1, dirichletKernelSq, ite_eq_right_iff.mpr (fun h => absurd h hsin1_pos.ne'),
          show (M : ℝ) * (π * r / M) = π * r by field_simp [hMne]]
        have hle : Real.sin (π * r / M) ≤ π * r / M :=
          (le_abs_self _).trans (Real.abs_sin_le_abs.trans (by rw [abs_of_pos (by positivity)]))
        exact pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_left hsin_pi_r_nn hsin1_pos hle) 2
      have h2 : (Real.sin (π * r) / (π * (1 - r) / M)) ^ 2 ≤
          dirichletKernelSq M (θ - π * ((k + 1 : ℤ) : ℝ) / M) := by
        rw [harg2, dirichletKernelSq_neg, dirichletKernelSq,
          ite_eq_right_iff.mpr (fun h => absurd h hsin2_pos.ne'),
          show (M : ℝ) * (π * (1 - r) / M) = π - π * r by field_simp [hMne],
          Real.sin_pi_sub]
        have h1mr_pos : 0 < 1 - r := by linarith
        have hpos2 : 0 < π * (1 - r) / M := by positivity
        have hle : Real.sin (π * (1 - r) / M) ≤ π * (1 - r) / M :=
          (le_abs_self _).trans (Real.abs_sin_le_abs.trans (by rw [abs_of_pos hpos2]))
        exact pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_left hsin_pi_r_nn hsin2_pos hle) 2
      have hcore := sin_sq_mul_inv_sq_add_ge_eight hrpos hr1
      have hEq : (Real.sin (π * r) / (π * r / M)) ^ 2 +
          (Real.sin (π * r) / (π * (1 - r) / M)) ^ 2 =
          (Real.sin (π * r) ^ 2 * (r⁻¹ ^ 2 + (1 - r)⁻¹ ^ 2)) * (M : ℝ) ^ 2 / π ^ 2 := by
        have hrne : r ≠ 0 := hrpos.ne'
        have h1mrne : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
        have hpine : π ≠ 0 := Real.pi_pos.ne'
        field_simp [hrne, h1mrne, hpine, hMne]
      calc 8 / π ^ 2 * (M : ℝ) ^ 2 = 8 * (M : ℝ) ^ 2 / π ^ 2 := by ring
        _ ≤ (Real.sin (π * r) ^ 2 * (r⁻¹ ^ 2 + (1 - r)⁻¹ ^ 2)) * (M : ℝ) ^ 2 / π ^ 2 := by
            gcongr
        _ = (Real.sin (π * r) / (π * r / M)) ^ 2 +
            (Real.sin (π * r) / (π * (1 - r) / M)) ^ 2 := hEq.symm
        _ ≤ dirichletKernelSq M (θ - π * k / M) +
            dirichletKernelSq M (θ - π * ((k + 1 : ℤ) : ℝ) / M) := add_le_add h1 h2
  have hne_pos : (k : ZMod M) ≠ ((k + 1 : ℤ) : ZMod M) := by
    intro h
    have h1 : (1 : ZMod M) = 0 := by
      have : ((k : ZMod M) + 1) = (k : ZMod M) + 0 := by
        simpa [Int.cast_add, add_zero] using h.symm
      exact add_left_cancel this
    have hval := congrArg ZMod.val h1
    rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hval
    omega
  have hne_neg : -(k : ZMod M) ≠ -((k + 1 : ℤ) : ZMod M) := fun h => hne_pos (neg_inj.mp h)
  have hsum1 : 8 / π ^ 2 * (M : ℝ) ^ 2 ≤
      ∑ y ∈ S, dirichletKernelSq M (θ - π * y.val / M) := by
    have hsub : ({(k : ZMod M), ((k + 1 : ℤ) : ZMod M)} : Finset (ZMod M)) ⊆ S := by
      intro x hx; simp only [S, qaeGoodOutcomes, mem_insert, mem_singleton] at hx ⊢; tauto
    calc 8 / π ^ 2 * (M : ℝ) ^ 2
        ≤ dirichletKernelSq M (θ - π * k / M) +
            dirichletKernelSq M (θ - π * ((k + 1 : ℤ) : ℝ) / M) := hker_pair
      _ = ∑ y ∈ ({(k : ZMod M), ((k + 1 : ℤ) : ZMod M)} : Finset (ZMod M)),
            dirichletKernelSq M (θ - π * y.val / M) := by
          rw [Finset.sum_pair hne_pos, hper_sub k, hper_sub (k + 1)]
      _ ≤ ∑ y ∈ S, dirichletKernelSq M (θ - π * y.val / M) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => dirichletKernelSq_nonneg M _
  have hsum2 : 8 / π ^ 2 * (M : ℝ) ^ 2 ≤
      ∑ y ∈ S, dirichletKernelSq M (θ + π * y.val / M) := by
    have hsub : ({-(k : ZMod M), -((k + 1 : ℤ) : ZMod M)} : Finset (ZMod M)) ⊆ S := by
      intro x hx; simp only [S, qaeGoodOutcomes, mem_insert, mem_singleton] at hx ⊢; tauto
    calc 8 / π ^ 2 * (M : ℝ) ^ 2
        ≤ dirichletKernelSq M (θ - π * k / M) +
            dirichletKernelSq M (θ - π * ((k + 1 : ℤ) : ℝ) / M) := hker_pair
      _ = ∑ y ∈ ({-(k : ZMod M), -((k + 1 : ℤ) : ZMod M)} : Finset (ZMod M)),
            dirichletKernelSq M (θ + π * y.val / M) := by
          rw [Finset.sum_pair hne_neg, hper_add k, hper_add (k + 1)]
      _ ≤ ∑ y ∈ S, dirichletKernelSq M (θ + π * y.val / M) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => dirichletKernelSq_nonneg M _
  calc 8 / π ^ 2 = (2 * (M : ℝ) ^ 2)⁻¹ * (8 / π ^ 2 * (M : ℝ) ^ 2 + 8 / π ^ 2 * (M : ℝ) ^ 2) := by
        field_simp [hMne]; ring
    _ ≤ (2 * (M : ℝ) ^ 2)⁻¹ *
          ((∑ y ∈ S, dirichletKernelSq M (θ - π * y.val / M)) +
           (∑ y ∈ S, dirichletKernelSq M (θ + π * y.val / M))) := by
        gcongr

/-- Numerical lower bound `0.81 < 8 / π²` (`main.tex:392, 531`). -/
theorem eight_div_pi_sq_gt : (81 : ℝ) / 100 < 8 / π ^ 2 := by
  have hpi : π < 3.142 := by linarith [Real.pi_lt_d4]
  rw [div_lt_div_iff₀ (by norm_num) (sq_pos_of_pos Real.pi_pos)]
  nlinarith [Real.pi_pos]

/-- Circuit-level `8 / π²` concentration bound on `qaeOutcomePMF`. -/
theorem qaeOutcomePMF_goodOutcomes_ge {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : ℕ) [NeZero M] (A : unitaryGroup κ ℂ) (s₀ : κ)
    (good : κ → Prop) [DecidablePred good]
    (ha0 : 0 < goodAmplitude good (unitaryEquiv A (ket s₀)))
    (ha1 : goodAmplitude good (unitaryEquiv A (ket s₀)) < 1) :
    ENNReal.ofReal (8 / π ^ 2) ≤
      (qaeOutcomePMF M A s₀ good).toOuterMeasure
        (qaeGoodOutcomes M (qaeAngle (goodAmplitude good (unitaryEquiv A (ket s₀)))) :
          Set (ZMod M)) := by
  set θ := qaeAngle (goodAmplitude good (unitaryEquiv A (ket s₀)))
  rw [PMF.toOuterMeasure_apply_finset]
  simp_rw [qaeOutcomePMF_apply M A s₀ good ha0 ha1]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => qaeProb_nonneg M θ y)]
  exact ENNReal.ofReal_le_ofReal (qpe_bracketing_ge_eight_div_pi_sq M θ)

end ConcentrationBounds

section ErrorAnalysis

/-- QAE amplitude estimator `ã(y) = sin²(π y / M)` (`main.tex:365-367`). -/
noncomputable def qaeEstimator (M : ℕ) (y : ZMod M) : ℝ :=
  Real.sin (π * y.val / M) ^ 2

/-- Half-angle cosine identity for `qaeEstimator`:
`qaeEstimator M y = (1 - cos(2π y / M)) / 2`. -/
theorem qaeEstimator_eq_one_sub_cos_div_two (M : ℕ) (y : ZMod M) :
    qaeEstimator M y = (1 - Real.cos (2 * π * (1 : ℕ) * y.val / M)) / 2 := by
  unfold qaeEstimator
  have h := Real.cos_two_mul' (π * y.val / M)
  have h2 : 2 * (π * y.val / M) = 2 * π * (1 : ℕ) * y.val / M := by push_cast; ring
  rw [h2] at h
  linarith [Real.cos_sq_add_sin_sq (π * y.val / M)]

/-- Theoretical QAE error bound `2π √(a(1 - a)) / M + π² / M²` (`eq:qae_bound`,
`main.tex:488`). -/
noncomputable def qaeErrorBound (M : ℕ) (a : ℝ) : ℝ :=
  2 * π * Real.sqrt (a * (1 - a)) / M + π ^ 2 / (M : ℝ) ^ 2

theorem qaeErrorBound_nonneg (M : ℕ) (a : ℝ) : 0 ≤ qaeErrorBound M a := by
  unfold qaeErrorBound
  positivity

/-- Factored form `qaeErrorBound M a = (2π √(a(1 - a)) + π² / M) / M` for `M ≠ 0`. -/
theorem qaeErrorBound_eq_div {M : ℕ} (hM : M ≠ 0) (a : ℝ) :
    qaeErrorBound M a = (2 * π * Real.sqrt (a * (1 - a)) + π ^ 2 / M) / M := by
  unfold qaeErrorBound
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  field_simp [hMne]

/-- Exact trigonometric perturbation bound (Brassard–Høyer–Mosca–Tapp 2002, Lemma 7):
for `θ ∈ [0, π/2]` and any `δ : ℝ`,
`|sin²(θ) - sin²(θ + δ)| ≤ 2 √(a(1 - a)) |δ| + δ²` where `a = sin²(θ)`. -/
theorem abs_sin_sq_sub_sin_sq_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ π / 2) (δ : ℝ) :
    |Real.sin θ ^ 2 - Real.sin (θ + δ) ^ 2| ≤
      2 * Real.sqrt (Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2)) * |δ| + δ ^ 2 := by
  have hdiff : Real.sin (θ + δ) ^ 2 - Real.sin θ ^ 2 =
      Real.sin δ * Real.sin (2 * θ + δ) := by
    rw [Real.sin_add, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
    have hcs := Real.cos_sq_add_sin_sq θ
    have hcsδ := Real.cos_sq_add_sin_sq δ
    nlinarith [Real.cos_sq_add_sin_sq θ, Real.cos_sq_add_sin_sq δ]
  have habs_eq : |Real.sin θ ^ 2 - Real.sin (θ + δ) ^ 2| =
      |Real.sin δ| * |Real.sin (2 * θ) * Real.cos δ + Real.cos (2 * θ) * Real.sin δ| := by
    rw [abs_sub_comm, hdiff, abs_mul, Real.sin_add]
  rw [habs_eq]
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith)
  have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθ1⟩
  have hsqrt : Real.sqrt (Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2)) = Real.sin θ * Real.cos θ := by
    have h1 : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
    rw [h1, ← mul_pow, Real.sqrt_sq (mul_nonneg hsin_nn hcos_nn)]
  rw [hsqrt]
  have hsin2 : |Real.sin (2 * θ)| = 2 * (Real.sin θ * Real.cos θ) := by
    rw [Real.sin_two_mul, abs_of_nonneg (by positivity)]; ring
  have htri : |Real.sin (2 * θ) * Real.cos δ + Real.cos (2 * θ) * Real.sin δ| ≤
      2 * (Real.sin θ * Real.cos θ) + |δ| := by
    calc |Real.sin (2 * θ) * Real.cos δ + Real.cos (2 * θ) * Real.sin δ|
        ≤ |Real.sin (2 * θ) * Real.cos δ| + |Real.cos (2 * θ) * Real.sin δ| := abs_add_le _ _
      _ = |Real.sin (2 * θ)| * |Real.cos δ| + |Real.cos (2 * θ)| * |Real.sin δ| := by
          rw [abs_mul, abs_mul]
      _ ≤ |Real.sin (2 * θ)| * 1 + 1 * |δ| := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one δ) (abs_nonneg _)
          · exact mul_le_mul (Real.abs_cos_le_one (2 * θ)) Real.abs_sin_le_abs
              (abs_nonneg _) zero_le_one
      _ = 2 * (Real.sin θ * Real.cos θ) + |δ| := by rw [hsin2]; ring
  calc |Real.sin δ| * |Real.sin (2 * θ) * Real.cos δ + Real.cos (2 * θ) * Real.sin δ|
      ≤ |δ| * (2 * (Real.sin θ * Real.cos θ) + |δ|) :=
        mul_le_mul Real.abs_sin_le_abs htri (abs_nonneg _) (abs_nonneg _)
    _ = 2 * (Real.sin θ * Real.cos θ) * |δ| + δ ^ 2 := by rw [mul_add, ← sq, sq_abs]; ring

/-- **Proposition 3.3 (QAE error bound)** (`prop:qae_bound`, `eq:qae_bound`, `main.tex:481-519`):
for `a ∈ (0, 1)`, `M ≥ 1`, and any outcome `y` in the bracketing set `qaeGoodOutcomes M θ`
(where `θ = arcsin(√a)`), `|a - sin²(π y / M)| ≤ 2π √(a(1 - a)) / M + π² / M²`. -/
theorem qae_error_bound (M : ℕ) [NeZero M] {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {y : ZMod M} (hy : y ∈ qaeGoodOutcomes M (qaeAngle a)) :
    |a - qaeEstimator M y| ≤ qaeErrorBound M a := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
  set θ := qaeAngle a
  set k : ℤ := ⌊(M : ℝ) * θ / π⌋
  have hθ0 : 0 ≤ θ := (qaeAngle_pos ha0).le
  have hθ1 : θ ≤ π / 2 := (qaeAngle_lt_pi_div_two ha1).le
  have hsin_sq : Real.sin θ ^ 2 = a := sin_sq_qaeAngle ha0.le ha1.le
  -- Every `y ∈ qaeGoodOutcomes M θ` satisfies `sin²(π y / M) = sin²(θ + δ)` for some `|δ| ≤ π/M`.
  have hδ_exists : ∃ δ : ℝ, qaeEstimator M y = Real.sin (θ + δ) ^ 2 ∧ |δ| ≤ π / M := by
    have hsin_eq_cast : ∀ z : ℤ, Real.sin (π * ((z : ZMod M).val : ℝ) / M) ^ 2 =
        Real.sin (π * z / M) ^ 2 := by
      intro z
      have hmod : (z : ZMod M) = (((z : ZMod M).val : ℤ) : ZMod M) := by simp
      obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hmod.symm
      have hqR : ((z : ZMod M).val : ℝ) = (z : ℝ) - (q : ℝ) * M := by
        exact_mod_cast (by linarith : ((z : ZMod M).val : ℤ) = z - q * M)
      have harg : π * ((z : ZMod M).val : ℝ) / M = π * z / M + ((-q : ℤ) : ℝ) * π := by
        rw [hqR]; push_cast; field_simp [hMne]; ring
      have hneg1 : ((-1 : ℝ) ^ (-q)) ^ 2 = 1 := by
        rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm (-q), _root_.zpow_mul]
        norm_num
      rw [harg, Real.sin_add_int_mul_pi, mul_pow, hneg1, one_mul]
    have hsin_neg : ∀ z : ℤ, Real.sin (π * ((-(z : ZMod M)).val : ℝ) / M) ^ 2 =
        Real.sin (π * z / M) ^ 2 := by
      intro z
      have : (-(z : ZMod M)) = ((-z : ℤ) : ZMod M) := by simp
      rw [this, hsin_eq_cast (-z)]
      simp [mul_neg, neg_div, Real.sin_neg]
    have hk_le : (k : ℝ) ≤ (M : ℝ) * θ / π := Int.floor_le _
    have hk_lt : (M : ℝ) * θ / π < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hbound_k : |π * k / M - θ| ≤ π / M := by
      rw [abs_le]
      have h1 : π * k / M ≤ θ := by
        rw [div_le_iff₀ hMpos]
        have := (le_div_iff₀ Real.pi_pos).mp hk_le
        linarith
      have h2 : θ - π / M < π * k / M := by
        have := (div_lt_iff₀ Real.pi_pos).mp hk_lt
        rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hMpos]
        linarith
      constructor <;> linarith
    have hbound_k1 : |π * ((k + 1 : ℤ) : ℝ) / M - θ| ≤ π / M := by
      rw [abs_le]
      have h1 : θ < π * ((k + 1 : ℤ) : ℝ) / M := by
        have := (div_lt_iff₀ Real.pi_pos).mp hk_lt
        rw [lt_div_iff₀ hMpos]; push_cast; linarith
      have h2 : π * ((k + 1 : ℤ) : ℝ) / M - θ ≤ π / M := by
        have := (le_div_iff₀ Real.pi_pos).mp hk_le
        rw [sub_le_iff_le_add, div_le_iff₀ hMpos]
        push_cast
        have hmul : (π / M + θ) * M = θ * M + π := by field_simp [hMne]; ring
        rw [hmul]; linarith
      constructor <;> linarith
    simp only [qaeGoodOutcomes, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact ⟨π * k / M - θ, by unfold qaeEstimator; rw [hsin_eq_cast k]; congr 2; ring, hbound_k⟩
    · exact ⟨π * ((k + 1 : ℤ) : ℝ) / M - θ,
        by unfold qaeEstimator; rw [hsin_eq_cast (k + 1)]; congr 2; ring, hbound_k1⟩
    · exact ⟨π * k / M - θ, by unfold qaeEstimator; rw [hsin_neg k]; congr 2; ring, hbound_k⟩
    · exact ⟨π * ((k + 1 : ℤ) : ℝ) / M - θ,
        by unfold qaeEstimator; rw [hsin_neg (k + 1)]; congr 2; ring, hbound_k1⟩
  obtain ⟨δ, hEst, hδ⟩ := hδ_exists
  rw [hEst]
  have hmain := abs_sin_sq_sub_sin_sq_le hθ0 hθ1 δ
  rw [hsin_sq] at hmain
  have hδsq : δ ^ 2 ≤ π ^ 2 / (M : ℝ) ^ 2 := by
    rw [← sq_abs δ, ← div_pow]
    exact pow_le_pow_left₀ (abs_nonneg δ) hδ 2
  unfold qaeErrorBound
  calc |a - Real.sin (θ + δ) ^ 2|
      ≤ 2 * Real.sqrt (a * (1 - a)) * |δ| + δ ^ 2 := hmain
    _ ≤ 2 * Real.sqrt (a * (1 - a)) * (π / M) + π ^ 2 / (M : ℝ) ^ 2 := by
        gcongr
    _ = 2 * π * Real.sqrt (a * (1 - a)) / M + π ^ 2 / (M : ℝ) ^ 2 := by ring

/-- Asymptotic `O(1 / M)` scaling of `qaeErrorBound M a` (`eq:qae_bound`, `main.tex:489`). -/
theorem isBigO_qaeErrorBound (a : ℝ) :
    (fun M : ℕ => qaeErrorBound M a) =O[atTop] (fun M : ℕ => (M : ℝ)⁻¹) := by
  refine IsBigO.of_bound (2 * π * Real.sqrt (a * (1 - a)) + π ^ 2) ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hMge1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < M := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (qaeErrorBound_nonneg M a),
    abs_of_nonneg (inv_nonneg.mpr hMpos.le)]
  unfold qaeErrorBound
  have hinv_sq : π ^ 2 / (M : ℝ) ^ 2 ≤ π ^ 2 * (M : ℝ)⁻¹ := by
    rw [div_eq_mul_inv, ← inv_pow]
    have hle : ((M : ℝ)⁻¹) ^ 2 ≤ (M : ℝ)⁻¹ := by
      rw [sq]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hMpos.le) (inv_le_one_of_one_le₀ hMge1)
    gcongr
  have hlin : 2 * π * Real.sqrt (a * (1 - a)) / M =
      2 * π * Real.sqrt (a * (1 - a)) * (M : ℝ)⁻¹ := div_eq_mul_inv _ _
  linarith

/-- **Remark 3.4 (Probability guarantee)** (`rem:prob`, `main.tex:528-536`): combining the repaired
Proposition 3.2 and Proposition 3.3, the QAE circuit achieves `|a - ã(Y)| ≤ qaeErrorBound M a`
with probability at least `8 / π² > 0.81`. -/
theorem qae_error_bound_high_prob {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : ℕ) [NeZero M] (A : unitaryGroup κ ℂ) (s₀ : κ)
    (good : κ → Prop) [DecidablePred good]
    (ha0 : 0 < goodAmplitude good (unitaryEquiv A (ket s₀)))
    (ha1 : goodAmplitude good (unitaryEquiv A (ket s₀)) < 1) :
    let a := goodAmplitude good (unitaryEquiv A (ket s₀))
    ENNReal.ofReal (8 / π ^ 2) ≤
      (qaeOutcomePMF M A s₀ good).toOuterMeasure
        {y : ZMod M | |a - qaeEstimator M y| ≤ qaeErrorBound M a} := by
  intro a
  refine (qaeOutcomePMF_goodOutcomes_ge M A s₀ good ha0 ha1).trans ?_
  refine (qaeOutcomePMF M A s₀ good).toOuterMeasure.mono ?_
  intro y hy
  exact qae_error_bound M ha0 ha1 hy

end ErrorAnalysis

end Papers.arxiv_2607_00040
