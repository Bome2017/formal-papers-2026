module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yash Prabhat, Snigdha Thakur, Ankur Raina,
   "Ancilla-mediated fixed-point quantum search using Grover iterations", arXiv:2608.29839,
   https://arxiv.org/abs/2608.29839. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29839.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Operators, Gate-Level Realization, and Measurement Dynamics

Formalization of all Section 2 results of Yash Prabhat, Snigdha Thakur, and Ankur Raina,
*Ancilla-mediated fixed-point quantum search using Grover iterations* (`arXiv:2608.29839`).

## Main results

* `Papers.arxiv_2608_29839.phaseOracle_ket`, `phaseOracle_eq_id_sub_two_proj`,
  `phaseOracle_of_solution`, `phaseOracle_of_nonSolution`: oracle identities (Eq. (1),
  `eq: oracle`).
* `Papers.arxiv_2608_29839.groverOp_angleState`, `groverOp_initial`,
  `groverOp_iterate_angleState`, `groverOp_iterate_initial`, `groverCircuitOp_eq_neg_groverOp`,
  `allNot_multiCtrlZ_allNot_qubits`: amplitude amplification rotation by `2θ` per step and Fig. 1
  circuit realization (Eqs. (3)–(4), `eq: amplitude_ampli_G`, `eq: Gag`).
* `Papers.arxiv_2608_29839.flagOp_apply_coord`, `flagOp_prodState_nonSolution`,
  `flagOp_prodState_solution`, `ancillaHadamard_dataLift_phaseOracle_ancillaHadamard`: Step 1
  ancilla-flag operator `Ĉ_S = H_a (c-Ô) H_a` and necessity of the ancilla control
  (Eq. (15), `eq:Fgates`).
* `Papers.arxiv_2608_29839.refZeroAncilla_eq_reflection`,
  `allNot_multiCtrlZ_allNot_withAncilla`, `condReflectOp_prodState_false`,
  `condReflectOp_prodState_true`: Step 2 conditional reflection `D̂` and Fig. 2 gate realization.
* `Papers.arxiv_2608_29839.fixedPointMatrix_orthogonal`, `fixedPointOp_eq_fixedPointMatrix`,
  `fixedPointOp_zero_nonSolution`, `fixedPointOp_zero_solution`: orthogonality `F̂† F̂ = I₄` and
  exact agreement of the gate-level unitary `F̂ = D̂ Ĉ_S` with the `4 × 4` matrix `F̂(θ)|_V` on the
  invariant subspace `V` (Eqs. (13)–(15), `eq:F4`, `eq:Fbasis`, `eq:Fgates`).
* `Papers.arxiv_2608_29839.fixedPointOp_prodState_angleState`, `measure_fixedPointOp_ancilla`,
  `postMeasure_fixedPointOp_true`, `postMeasure_fixedPointOp_false`: full-state action on
  `|0_a⟩(cos φ |R⟩ + sin φ |S⟩)` and ancilla measurement probabilities and collapse/reset
  (Eqs. (16)–(21), `eq: Foptheta`, `eq: psieas`).
* `Papers.arxiv_2608_29839.walshHadamard_ket_zeroBits`, `uniform_state_decomposition`:
  uniform `n`-qubit preparation `H^{⊗ n}|0⟩^{⊗ n}` and canonical `cos θ |R⟩ + sin θ |S⟩`
  decomposition with `θ = arcsin(√(M / N))` (Eqs. (2), (5), (7)–(8)).
-/

public section

namespace Papers.arxiv_2608_29839

open Finset Complex
open Cslib.Quantum
open scoped Matrix

section InnerProductHelpers

variable {ι : Type*} [Fintype ι]

/-- States supported on disjoint subsets `Sᶜ` and `S` are orthogonal (`⟨R|S⟩ = 0`). -/
theorem inner_eq_zero_of_disjoint_support {S : Finset ι} {R S_vec : EuclideanSpace ℂ ι}
    (hR : ∀ x, x ∈ S → R.ofLp x = 0) (hS : ∀ x, x ∉ S → S_vec.ofLp x = 0) :
    inner ℂ R S_vec = 0 := by
  classical
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hx : x ∈ S
  · simp [hR x hx]
  · simp [hS x hx]

/-- Inner product `⟨angleState R S_vec θ, R⟩ = cos θ` for orthonormal `R`, `S_vec`. -/
theorem inner_angleState_left_nonSolution {R S_vec : EuclideanSpace ℂ ι}
    (hR : ‖R‖ = 1) (hRS : inner ℂ R S_vec = 0) (θ : ℝ) :
    inner ℂ (angleState R S_vec θ) R = (Real.cos θ : ℂ) := by
  have hSR : inner ℂ S_vec R = 0 := by
    rw [← inner_conj_symm, hRS, map_zero]
  have hRR : inner ℂ R R = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hR]
    simp
  rw [angleState_eq_add, inner_add_left, inner_smul_left, inner_smul_left, hSR, mul_zero,
    add_zero, hRR, mul_one, Complex.conj_ofReal]

/-- Inner product `⟨angleState R S_vec θ, S_vec⟩ = sin θ` for orthonormal `R`, `S_vec`. -/
theorem inner_angleState_left_solution {R S_vec : EuclideanSpace ℂ ι}
    (hS : ‖S_vec‖ = 1) (hRS : inner ℂ R S_vec = 0) (θ : ℝ) :
    inner ℂ (angleState R S_vec θ) S_vec = (Real.sin θ : ℂ) := by
  have hSS : inner ℂ S_vec S_vec = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hS]
    simp
  rw [angleState_eq_add, inner_add_left, inner_smul_left, inner_smul_left, hRS, mul_zero,
    zero_add, hSS, mul_one, Complex.conj_ofReal]

/-- Any real-plane state `cos φ |R⟩ + sin φ |S⟩` built from orthonormal `|R⟩, |S⟩` is a unit
vector. -/
theorem norm_angleState {R S_vec : EuclideanSpace ℂ ι}
    (hR : ‖R‖ = 1) (hS : ‖S_vec‖ = 1) (hRS : inner ℂ R S_vec = 0) (φ : ℝ) :
    ‖angleState R S_vec φ‖ = 1 := by
  have hSR : inner ℂ S_vec R = 0 := by
    rw [← inner_conj_symm, hRS, map_zero]
  have hRR : inner ℂ R R = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hR]
    simp
  have hSS : inner ℂ S_vec S_vec = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hS]
    simp
  have hsc : Real.cos φ * Real.cos φ + Real.sin φ * Real.sin φ = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq φ]
  have hinner : inner ℂ (angleState R S_vec φ) (angleState R S_vec φ) = 1 := by
    rw [angleState_eq_add, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      hRS, hSR, hRR, hSS]
    simp only [Complex.conj_ofReal, mul_zero, add_zero, zero_add, mul_one]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, hsc, Complex.ofReal_one]
  rw [inner_self_eq_norm_sq_to_K] at hinner
  have hsq : ‖angleState R S_vec φ‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using hinner)
  nlinarith [norm_nonneg (angleState R S_vec φ)]

private theorem reflection_singleton_of_norm_eq_one {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    (v : EuclideanSpace ℂ ι) :
    (ℂ ∙ ψ).reflection v = ((2 : ℂ) * inner ℂ ψ v) • ψ - v := by
  rw [Submodule.reflection_singleton_apply, hψ]
  simp [two_smul, mul_smul]

private theorem reflection_orthogonal_singleton_of_norm_eq_one {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (v : EuclideanSpace ℂ ι) :
    (ℂ ∙ ψ)ᗮ.reflection v = v - ((2 : ℂ) * inner ℂ ψ v) • ψ := by
  rw [Submodule.reflection_orthogonal_apply, reflection_singleton_of_norm_eq_one hψ, neg_sub]

/-- Action of `I - 2|ψ⟩⟨ψ|` on `|R⟩` (`main.tex:398–403`, Step 2):
`(I - 2|ψ⟩⟨ψ|)|R⟩ = -cos(2θ)|R⟩ - sin(2θ)|S⟩`. -/
theorem reflection_orthogonal_nonSolution {R S_vec : EuclideanSpace ℂ ι}
    (hR_norm : ‖R‖ = 1) (hS_norm : ‖S_vec‖ = 1) (hRS : inner ℂ R S_vec = 0) (θ : ℝ) :
    (ℂ ∙ angleState R S_vec θ)ᗮ.reflection R = -angleState R S_vec (2 * θ) := by
  have hnorm : ‖angleState R S_vec θ‖ = 1 := norm_angleState hR_norm hS_norm hRS θ
  rw [reflection_orthogonal_singleton_of_norm_eq_one hnorm,
    inner_angleState_left_nonSolution hR_norm hRS θ]
  ext x
  simp only [angleState_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  have hc : (Real.cos (2 * θ) : ℂ) = 2 * (Real.cos θ : ℂ) ^ 2 - 1 := by
    exact_mod_cast Real.cos_two_mul θ
  have hs : (Real.sin (2 * θ) : ℂ) = 2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) := by
    exact_mod_cast Real.sin_two_mul θ
  rw [hc, hs]
  ring

/-- Action of `I - 2|ψ⟩⟨ψ|` on `|S⟩` (Step 2, needed for column 4 of Eq. (13)):
`(I - 2|ψ⟩⟨ψ|)|S⟩ = -sin(2θ)|R⟩ + cos(2θ)|S⟩`. -/
theorem reflection_orthogonal_solution {R S_vec : EuclideanSpace ℂ ι}
    (hR_norm : ‖R‖ = 1) (hS_norm : ‖S_vec‖ = 1) (hRS : inner ℂ R S_vec = 0) (θ : ℝ) :
    (ℂ ∙ angleState R S_vec θ)ᗮ.reflection S_vec =
      (-Real.sin (2 * θ) : ℂ) • R + (Real.cos (2 * θ) : ℂ) • S_vec := by
  have hnorm : ‖angleState R S_vec θ‖ = 1 := norm_angleState hR_norm hS_norm hRS θ
  rw [reflection_orthogonal_singleton_of_norm_eq_one hnorm,
    inner_angleState_left_solution hS_norm hRS θ]
  ext x
  simp only [angleState_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hc_real : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
    rw [Real.cos_two_mul']
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hc : (Real.cos (2 * θ) : ℂ) = 1 - 2 * (Real.sin θ : ℂ) ^ 2 := by
    exact_mod_cast hc_real
  have hs : (Real.sin (2 * θ) : ℂ) = 2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) := by
    exact_mod_cast Real.sin_two_mul θ
  rw [hc, hs]
  ring

/-- The ordered 4-element basis `(|0_a⟩|R⟩, |0_a⟩|S⟩, |1_a⟩|R⟩, |1_a⟩|S⟩)` of the invariant
subspace `V` (`main.tex:335–340`). -/
noncomputable def invariantBasis (R S_vec : EuclideanSpace ℂ ι) :
    Fin 4 → EuclideanSpace ℂ (Bool × ι)
  | ⟨0, _⟩ => prodState (ket false) R
  | ⟨1, _⟩ => prodState (ket false) S_vec
  | ⟨2, _⟩ => prodState (ket true) R
  | ⟨3, _⟩ => prodState (ket true) S_vec

/-- The 4 basis vectors of `V` are orthonormal (`main.tex:335–340`). -/
theorem orthonormal_invariantBasis {S : Finset ι} {R S_vec : EuclideanSpace ℂ ι}
    (hR_supp : ∀ x, x ∈ S → R.ofLp x = 0) (hS_supp : ∀ x, x ∉ S → S_vec.ofLp x = 0)
    (hR_norm : ‖R‖ = 1) (hS_norm : ‖S_vec‖ = 1) :
    Orthonormal ℂ (invariantBasis R S_vec) := by
  have hRS : inner ℂ R S_vec = 0 := inner_eq_zero_of_disjoint_support hR_supp hS_supp
  have hSR : inner ℂ S_vec R = 0 := by rw [← inner_conj_symm, hRS, map_zero]
  have h01 : inner ℂ (ket false) (ket true) = 0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have h10 : inner ℂ (ket true) (ket false) = 0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> simp [invariantBasis, norm_prodState, hR_norm, hS_norm]
  · fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | simp [invariantBasis, inner_prodState, hRS, hSR, h01, h10]

end InnerProductHelpers

section OracleAndAmplification

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem inner_ket_left (x : ι) (ψ : EuclideanSpace ℂ ι) :
    inner ℂ (ket x) ψ = ψ.ofLp x := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

/-- Action of `phaseOracle` on computational basis states `|x⟩` (Eq. (1), `eq: oracle`). -/
theorem phaseOracle_ket (S : Finset ι) (x : ι) :
    phaseOracle S (ket x) = if x ∈ S then -ket x else ket x := by
  ext y
  by_cases hxy : y = x
  · subst hxy
    by_cases hy : y ∈ S <;> simp [hy]
  · by_cases hy : y ∈ S <;> by_cases hx : x ∈ S <;> simp [hxy, hy, hx]

/-- Projector representation `Ô = I - 2 ∑_{s ∈ S} |s⟩⟨s|` (Eq. (1), `eq: oracle`). -/
theorem phaseOracle_eq_id_sub_two_proj (S : Finset ι) (ψ : EuclideanSpace ℂ ι) :
    phaseOracle S ψ = ψ - (2 : ℂ) • ∑ s ∈ S, inner ℂ (ket s) ψ • ket s := by
  ext x
  simp only [phaseOracle_apply, PiLp.sub_apply, PiLp.smul_apply, WithLp.ofLp_sum,
    Finset.sum_apply, smul_eq_mul, inner_ket_left, ket_apply, mul_ite, mul_one, mul_zero]
  have hsum : (∑ s ∈ S, if x = s then ψ.ofLp s else 0) = if x ∈ S then ψ.ofLp x else 0 := by
    by_cases hx : x ∈ S
    · simp only [hx, ite_true]
      rw [Finset.sum_eq_single x]
      · simp
      · intro b _ hbx
        simp [Ne.symm hbx]
      · intro h
        exact (h hx).elim
    · simp only [hx, ite_false]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hxb : x ≠ b := fun h ↦ hx (h ▸ hb)
      simp [hxb]
  rw [hsum]
  by_cases hx : x ∈ S <;> simp [hx]
  ring

/-- `phaseOracle` is an involution (`Ô² = I`). -/
theorem phaseOracle_involutive (S : Finset ι) (ψ : EuclideanSpace ℂ ι) :
    phaseOracle S (phaseOracle S ψ) = ψ := by
  ext x
  by_cases hx : x ∈ S <;> simp [hx]

/-- `Ô|S⟩ = -|S⟩` for any collective solution state `|S⟩` supported on `S` (`main.tex:233`). -/
theorem phaseOracle_of_solution {S : Finset ι} {v : EuclideanSpace ℂ ι}
    (hv : ∀ x, x ∉ S → v.ofLp x = 0) :
    phaseOracle S v = -v := by
  ext x
  by_cases hx : x ∈ S
  · simp [hx]
  · simp [hx, hv x hx]

/-- `Ô|R⟩ = |R⟩` for any collective non-solution state `|R⟩` supported on `Sᶜ` (`main.tex:233`). -/
theorem phaseOracle_of_nonSolution {S : Finset ι} {v : EuclideanSpace ℂ ι}
    (hv : ∀ x, x ∈ S → v.ofLp x = 0) :
    phaseOracle S v = v := by
  ext x
  by_cases hx : x ∈ S
  · simp [hx, hv x hx]
  · simp [hx]

/-- `Ô` reflects the solution component:
`Ô(cos φ |R⟩ + sin φ |S⟩) = cos φ |R⟩ - sin φ |S⟩`. -/
theorem phaseOracle_angleState {S : Finset ι} {R S_vec : EuclideanSpace ℂ ι}
    (hR : ∀ x, x ∈ S → R.ofLp x = 0) (hS : ∀ x, x ∉ S → S_vec.ofLp x = 0) (φ : ℝ) :
    phaseOracle S (angleState R S_vec φ) =
      (Real.cos φ : ℂ) • R + (-Real.sin φ : ℂ) • S_vec := by
  rw [angleState_eq_add, map_add, map_smul, map_smul, phaseOracle_of_nonSolution hR,
    phaseOracle_of_solution hS]
  simp [smul_neg, neg_smul]

/-- Gate-level Fig. 1 circuit `groverCircuitOp` equals `-groverOp` (identical up to global
phase `-1`). -/
theorem groverCircuitOp_eq_neg_groverOp (P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (x₀ : ι) (S : Finset ι) (ψ : EuclideanSpace ℂ ι) :
    groverCircuitOp P x₀ S ψ = -groverOp P x₀ S ψ := by
  have hnorm_x0 : ‖ket x₀‖ = 1 := norm_ket x₀
  have hnorm_Px0 : ‖P (ket x₀)‖ = 1 := by rw [P.norm_map, hnorm_x0]
  rw [groverCircuitOp_apply, groverOp_apply,
    reflection_orthogonal_singleton_of_norm_eq_one hnorm_x0,
    reflection_singleton_of_norm_eq_one hnorm_Px0, map_sub, map_smul, P.apply_symm_apply]
  have hinner : inner ℂ (ket x₀) (P.symm (phaseOracle S ψ)) =
      inner ℂ (P (ket x₀)) (phaseOracle S ψ) := by
    simpa [P.apply_symm_apply] using
      (P.inner_map_map (ket x₀) (P.symm (phaseOracle S ψ))).symm
  rw [hinner, neg_sub]

/-- Each application of `groverOp` rotates any real-plane state by `2θ`:
`Ĝ(cos φ |R⟩ + sin φ |S⟩) = cos(φ + 2θ)|R⟩ + sin(φ + 2θ)|S⟩`. -/
theorem groverOp_angleState {P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι} {x₀ : ι}
    {S : Finset ι} {R S_vec : EuclideanSpace ℂ ι} {θ : ℝ}
    (hR_supp : ∀ x, x ∈ S → R.ofLp x = 0) (hS_supp : ∀ x, x ∉ S → S_vec.ofLp x = 0)
    (hR_norm : ‖R‖ = 1) (hS_norm : ‖S_vec‖ = 1)
    (hψ : P (ket x₀) = angleState R S_vec θ) (φ : ℝ) :
    groverOp P x₀ S (angleState R S_vec φ) = angleState R S_vec (φ + 2 * θ) := by
  have hRS : inner ℂ R S_vec = 0 := inner_eq_zero_of_disjoint_support hR_supp hS_supp
  have hnorm : ‖angleState R S_vec θ‖ = 1 := norm_angleState hR_norm hS_norm hRS θ
  rw [groverOp_apply, hψ, phaseOracle_angleState hR_supp hS_supp φ,
    reflection_singleton_of_norm_eq_one hnorm, inner_add_right, inner_smul_right,
    inner_smul_right, inner_angleState_left_nonSolution hR_norm hRS θ,
    inner_angleState_left_solution hS_norm hRS θ]
  ext x
  simp only [angleState_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hc : (Real.cos (φ + 2 * θ) : ℂ) =
      (Real.cos φ : ℂ) * (2 * (Real.cos θ : ℂ) ^ 2 - 1) -
        (Real.sin φ : ℂ) * (2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ)) := by
    exact_mod_cast (by
      rw [Real.cos_add, Real.cos_two_mul, Real.sin_two_mul] :
        Real.cos (φ + 2 * θ) =
          Real.cos φ * (2 * Real.cos θ ^ 2 - 1) - Real.sin φ * (2 * Real.sin θ * Real.cos θ))
  have hs_real : Real.sin (φ + 2 * θ) =
      Real.sin φ * (1 - 2 * Real.sin θ ^ 2) + Real.cos φ * (2 * Real.sin θ * Real.cos θ) := by
    have hcs : Real.cos θ ^ 2 - Real.sin θ ^ 2 = 1 - 2 * Real.sin θ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    rw [Real.sin_add, Real.cos_two_mul', Real.sin_two_mul, hcs]
  have hs : (Real.sin (φ + 2 * θ) : ℂ) =
      (Real.sin φ : ℂ) * (1 - 2 * (Real.sin θ : ℂ) ^ 2) +
        (Real.cos φ : ℂ) * (2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ)) := by
    exact_mod_cast hs_real
  rw [hc, hs]
  ring

/-- Single Grover step on the initial state: `Ĝ|ψ⟩ = cos(3θ)|R⟩ + sin(3θ)|S⟩`
(Eq. (3), `eq: amplitude_ampli_G`). -/
theorem groverOp_initial {P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι} {x₀ : ι}
    {S : Finset ι} {R S_vec : EuclideanSpace ℂ ι} {θ : ℝ}
    (hR_supp : ∀ x, x ∈ S → R.ofLp x = 0) (hS_supp : ∀ x, x ∉ S → S_vec.ofLp x = 0)
    (hR_norm : ‖R‖ = 1) (hS_norm : ‖S_vec‖ = 1)
    (hψ : P (ket x₀) = angleState R S_vec θ) :
    groverOp P x₀ S (P (ket x₀)) = angleState R S_vec (3 * θ) := by
  rw [hψ, groverOp_angleState hR_supp hS_supp hR_norm hS_norm hψ θ]
  congr 1
  ring

/-- `k` Grover iterations rotate `cos φ |R⟩ + sin φ |S⟩` by `2kθ`. -/
theorem groverOp_iterate_angleState {P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι} {x₀ : ι}
    {S : Finset ι} {R S_vec : EuclideanSpace ℂ ι} {θ : ℝ}
    (hR_supp : ∀ x, x ∈ S → R.ofLp x = 0) (hS_supp : ∀ x, x ∉ S → S_vec.ofLp x = 0)
    (hR_norm : ‖R‖ = 1) (hS_norm : ‖S_vec‖ = 1)
    (hψ : P (ket x₀) = angleState R S_vec θ) (φ : ℝ) (k : ℕ) :
    (groverOp P x₀ S)^[k] (angleState R S_vec φ) = angleState R S_vec (φ + 2 * (k : ℝ) * θ) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih,
      groverOp_angleState hR_supp hS_supp hR_norm hS_norm hψ]
    congr 1
    push_cast
    ring

/-- `k` Grover iterations on `|ψ⟩`: `Ĝ^k|ψ⟩ = cos(θ + 2kθ)|R⟩ + sin(θ + 2kθ)|S⟩`
(Eq. (4), `eq: Gag`). -/
theorem groverOp_iterate_initial {P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι} {x₀ : ι}
    {S : Finset ι} {R S_vec : EuclideanSpace ℂ ι} {θ : ℝ}
    (hR_supp : ∀ x, x ∈ S → R.ofLp x = 0) (hS_supp : ∀ x, x ∉ S → S_vec.ofLp x = 0)
    (hR_norm : ‖R‖ = 1) (hS_norm : ‖S_vec‖ = 1)
    (hψ : P (ket x₀) = angleState R S_vec θ) (k : ℕ) :
    (groverOp P x₀ S)^[k] (P (ket x₀)) = angleState R S_vec (θ + 2 * (k : ℝ) * θ) := by
  rw [hψ, groverOp_iterate_angleState hR_supp hS_supp hR_norm hS_norm hψ θ k]

/-- Gate-level Fig. 1 reflection realization on `n` qubits:
`X^{⊗ n} · MCZ · X^{⊗ n} = I - 2|0⟩^{⊗ n}⟨0|^{⊗ n}`. -/
theorem allNot_multiCtrlZ_allNot_qubits (n : ℕ) (ψ : Qubits n) :
    allNotQubits n (multiCtrlZQubits n (allNotQubits n ψ)) =
      (ℂ ∙ ket (zeroBits n))ᗮ.reflection ψ := by
  rw [reflection_orthogonal_singleton_of_norm_eq_one (norm_ket (zeroBits n)), inner_ket_left]
  ext x
  have hiff : (fun i : Fin n ↦ !x i) = (fun _ ↦ true) ↔ x = zeroBits n := by
    constructor
    · intro h
      funext i
      have hi := congrFun h i
      cases hx : x i <;> simp [zeroBits_apply, hx] at hi ⊢
    · intro h
      subst h
      funext i
      simp [zeroBits_apply]
  simp only [allNotQubits_apply, multiCtrlZQubits_apply, Bool.not_not, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, ket_apply, hiff]
  by_cases hx : x = zeroBits n
  · subst hx
    simp only [ite_true]
    ring
  · simp [hx]

end OracleAndAmplification

section FixedPointOperator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Step 1 (`flagOp` coordinate action, `main.tex:378–388`):
`Ĉ_S = H_a (c-Ô) H_a` flips the ancilla qubit if and only if the data basis state lies in `S`. -/
theorem flagOp_apply_coord (S : Finset ι) (Ψ : EuclideanSpace ℂ (Bool × ι)) (b : Bool) (x : ι) :
    (flagOp S Ψ).ofLp (b, x) = Ψ.ofLp (if x ∈ S then !b else b, x) := by
  have hinv2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [flagOp_apply]
  simp only [ancillaHadamard_apply, ctrlOracle_apply, Fintype.sum_bool, Gate.hadamardMatrix]
  cases b <;> by_cases hx : x ∈ S <;> simp [hx] <;> ring_nf <;> rw [hinv2] <;> ring

/-- Step 1 on non-solutions: `Ĉ_S(|b_a⟩|R⟩) = |b_a⟩|R⟩` (`main.tex:381`). -/
theorem flagOp_prodState_nonSolution {S : Finset ι} {R : EuclideanSpace ℂ ι}
    (hR : ∀ x, x ∈ S → R.ofLp x = 0) (b : Bool) :
    flagOp S (prodState (ket b) R) = prodState (ket b) R := by
  ext ⟨c, x⟩
  rw [flagOp_apply_coord]
  by_cases hx : x ∈ S
  · simp [hx, hR x hx]
  · simp [hx]

/-- Step 1 on solutions: `Ĉ_S(|b_a⟩|S⟩) = |(!b)_a⟩|S⟩` (`main.tex:382`). -/
theorem flagOp_prodState_solution {S : Finset ι} {S_vec : EuclideanSpace ℂ ι}
    (hS : ∀ x, x ∉ S → S_vec.ofLp x = 0) (b : Bool) :
    flagOp S (prodState (ket b) S_vec) = prodState (ket (!b)) S_vec := by
  ext ⟨c, x⟩
  rw [flagOp_apply_coord]
  by_cases hx : x ∈ S
  · simp only [hx, ite_true, prodState_apply, ket_apply]
    cases b <;> cases c <;> simp
  · simp [hx, hS x hx]

/-- Necessity of ancilla control (`main.tex:386–388`): sandwiching an *uncontrolled* oracle
`I_a ⊗ Ô` between `H_a` gates leaves it unchanged (`H_a (I_a ⊗ Ô) H_a = I_a ⊗ Ô`) and does not
flip the ancilla. -/
theorem ancillaHadamard_dataLift_phaseOracle_ancillaHadamard (S : Finset ι)
    (Ψ : EuclideanSpace ℂ (Bool × ι)) :
    ancillaHadamard (dataLift (phaseOracle S) (ancillaHadamard Ψ)) =
      dataLift (phaseOracle S) Ψ := by
  have hinv2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  ext ⟨b, x⟩
  simp only [ancillaHadamard_apply, dataLift_apply, condState_apply, phaseOracle_apply,
    Fintype.sum_bool, Gate.hadamardMatrix]
  cases b <;> by_cases hx : x ∈ S <;> simp [hx] <;> ring_nf <;> rw [hinv2] <;> ring

/-- `refZeroAncilla x₀` equals the orthogonal reflection `I - 2|0_a, x₀⟩⟨0_a, x₀|`
(Eq. (15), `eq:Fgates`). -/
theorem refZeroAncilla_eq_reflection (x₀ : ι) (Ψ : EuclideanSpace ℂ (Bool × ι)) :
    refZeroAncilla x₀ Ψ = (ℂ ∙ ket (false, x₀))ᗮ.reflection Ψ := by
  rw [reflection_orthogonal_singleton_of_norm_eq_one (norm_ket (false, x₀)), inner_ket_left]
  ext p
  simp only [refZeroAncilla_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
  by_cases hp : p = (false, x₀)
  · subst hp
    simp only [ite_true]
    ring
  · simp [hp]

/-- Gate-level Fig. 2 realization of `R̂₀^{(a=0)}` on `n` data qubits plus 1 ancilla:
`(X_a ⊗ X^{⊗ n}) · MCZ_{n+1} · (X_a ⊗ X^{⊗ n}) = R̂₀^{(a=0)}` (`main.tex:373–376`). -/
theorem allNot_multiCtrlZ_allNot_withAncilla (n : ℕ)
    (Ψ : EuclideanSpace ℂ (Bool × (Fin n → Bool))) :
    allNotWithAncilla n (multiCtrlZWithAncilla n (allNotWithAncilla n Ψ)) =
      refZeroAncilla (zeroBits n) Ψ := by
  ext ⟨b, x⟩
  have hiff : (!b, fun i : Fin n ↦ !x i) = (true, fun _ ↦ true) ↔ (b, x) = (false, zeroBits n) := by
    constructor
    · intro h
      have hb : !b = true := congrArg Prod.fst h
      have hx : (fun i : Fin n ↦ !x i) = (fun _ ↦ true) := congrArg Prod.snd h
      refine Prod.ext (by cases b <;> simp at hb ⊢) (funext fun i ↦ ?_)
      have hi := congrFun hx i
      cases hxi : x i <;> simp [zeroBits_apply, hxi] at hi ⊢
    · intro h
      have hb : b = false := congrArg Prod.fst h
      have hx : x = zeroBits n := congrArg Prod.snd h
      subst hb
      subst hx
      refine Prod.ext rfl (funext fun i ↦ ?_)
      simp [zeroBits_apply]
  simp only [allNotWithAncilla_apply, multiCtrlZWithAncilla_apply, Bool.not_not,
    refZeroAncilla_apply, hiff]

/-- Step 2 (`condReflectOp` on `|0_a⟩|v⟩`, `main.tex:394–395`):
`D̂(|0_a⟩|v⟩) = |0_a⟩ ⊗ (I - 2|ψ⟩⟨ψ|)|v⟩`. -/
theorem condReflectOp_prodState_false (P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (x₀ : ι) (v : EuclideanSpace ℂ ι) :
    condReflectOp P x₀ (prodState (ket false) v) =
      prodState (ket false) ((ℂ ∙ P (ket x₀))ᗮ.reflection v) := by
  have hnorm_x0 : ‖ket x₀‖ = 1 := norm_ket x₀
  have hnorm_Px0 : ‖P (ket x₀)‖ = 1 := by rw [P.norm_map, hnorm_x0]
  have href : refZeroAncilla x₀ (prodState (ket false) (P.symm v)) =
      prodState (ket false) ((ℂ ∙ ket x₀)ᗮ.reflection (P.symm v)) := by
    rw [reflection_orthogonal_singleton_of_norm_eq_one hnorm_x0, inner_ket_left]
    ext ⟨b, x⟩
    cases b
    · simp only [refZeroAncilla_apply, prodState_apply, ket_apply, ite_true, one_mul,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      by_cases hx : x = x₀
      · subst hx
        simp only [ite_true]
        ring
      · simp [hx]
    · simp
  rw [condReflectOp_apply, dataLift_prodState, href, dataLift_prodState]
  congr 1
  rw [reflection_orthogonal_singleton_of_norm_eq_one hnorm_x0,
    reflection_orthogonal_singleton_of_norm_eq_one hnorm_Px0, map_sub, map_smul,
    P.apply_symm_apply]
  have hinner : inner ℂ (ket x₀) (P.symm v) = inner ℂ (P (ket x₀)) v := by
    simpa [P.apply_symm_apply] using (P.inner_map_map (ket x₀) (P.symm v)).symm
  rw [hinner]

/-- Step 2 (`condReflectOp` on `|1_a⟩|v⟩`, `main.tex:394–395`):
`D̂(|1_a⟩|v⟩) = |1_a⟩|v⟩`. -/
theorem condReflectOp_prodState_true (P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (x₀ : ι) (v : EuclideanSpace ℂ ι) :
    condReflectOp P x₀ (prodState (ket true) v) = prodState (ket true) v := by
  have href : refZeroAncilla x₀ (prodState (ket true) (P.symm v)) =
      prodState (ket true) (P.symm v) := by
    ext ⟨b, x⟩
    cases b <;> simp
  rw [condReflectOp_apply, dataLift_prodState, href, dataLift_prodState, P.apply_symm_apply]

/-- Orthogonality of the `4 × 4` real matrix `F̂(θ)|_V` (Eq. (13), `eq:F4`):
`F₄(θ)ᵀ F₄(θ) = I₄` (hence `F₄(θ)† F₄(θ) = I₄`). -/
theorem fixedPointMatrix_orthogonal (θ : ℝ) :
    (fixedPointMatrix θ)ᵀ * fixedPointMatrix θ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.transpose_apply, fixedPointMatrix_apply] <;>
    nlinarith [Real.sin_sq_add_cos_sq (2 * θ)]

/-- Eq. (14) (`eq:Fbasis`, first identity):
`F̂(|0_a⟩|R⟩) = -cos(2θ)|0_a⟩|R⟩ - sin(2θ)|0_a⟩|S⟩`. -/
theorem fixedPointOp_zero_nonSolution {P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι} {x₀ : ι}
    {S : Finset ι} {R S_vec : EuclideanSpace ℂ ι} {θ : ℝ}
    (hR_supp : ∀ x, x ∈ S → R.ofLp x = 0) (hS_supp : ∀ x, x ∉ S → S_vec.ofLp x = 0)
    (hR_norm : ‖R‖ = 1) (hS_norm : ‖S_vec‖ = 1)
    (hψ : P (ket x₀) = angleState R S_vec θ) :
    fixedPointOp P x₀ S (prodState (ket false) R) =
      (-Real.cos (2 * θ) : ℂ) • prodState (ket false) R +
        (-Real.sin (2 * θ) : ℂ) • prodState (ket false) S_vec := by
  have hRS : inner ℂ R S_vec = 0 := inner_eq_zero_of_disjoint_support hR_supp hS_supp
  rw [fixedPointOp_apply, flagOp_prodState_nonSolution hR_supp false,
    condReflectOp_prodState_false, hψ,
    reflection_orthogonal_nonSolution hR_norm hS_norm hRS θ]
  ext ⟨b, x⟩
  cases b <;> simp [angleState_apply]
  ring

/-- Eq. (14) (`eq:Fbasis`, second identity): `F̂(|0_a⟩|S⟩) = |1_a⟩|S⟩`. -/
theorem fixedPointOp_zero_solution {P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι} {x₀ : ι}
    {S : Finset ι} {S_vec : EuclideanSpace ℂ ι} (hS_supp : ∀ x, x ∉ S → S_vec.ofLp x = 0) :
    fixedPointOp P x₀ S (prodState (ket false) S_vec) = prodState (ket true) S_vec := by
  rw [fixedPointOp_apply, flagOp_prodState_solution hS_supp false]
  exact condReflectOp_prodState_true P x₀ S_vec

/-- Column 3 of Eq. (13) (`eq:F4`): `F̂(|1_a⟩|R⟩) = |1_a⟩|R⟩`. -/
theorem fixedPointOp_one_nonSolution {P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι} {x₀ : ι}
    {S : Finset ι} {R : EuclideanSpace ℂ ι} (hR_supp : ∀ x, x ∈ S → R.ofLp x = 0) :
    fixedPointOp P x₀ S (prodState (ket true) R) = prodState (ket true) R := by
  rw [fixedPointOp_apply, flagOp_prodState_nonSolution hR_supp true]
  exact condReflectOp_prodState_true P x₀ R

/-- Column 4 of Eq. (13) (`eq:F4`): `F̂(|1_a⟩|S⟩) = -sin(2θ)|0_a⟩|R⟩ + cos(2θ)|0_a⟩|S⟩`. -/
theorem fixedPointOp_one_solution {P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι} {x₀ : ι}
    {S : Finset ι} {R S_vec : EuclideanSpace ℂ ι} {θ : ℝ}
    (hR_supp : ∀ x, x ∈ S → R.ofLp x = 0) (hS_supp : ∀ x, x ∉ S → S_vec.ofLp x = 0)
    (hR_norm : ‖R‖ = 1) (hS_norm : ‖S_vec‖ = 1)
    (hψ : P (ket x₀) = angleState R S_vec θ) :
    fixedPointOp P x₀ S (prodState (ket true) S_vec) =
      (-Real.sin (2 * θ) : ℂ) • prodState (ket false) R +
        (Real.cos (2 * θ) : ℂ) • prodState (ket false) S_vec := by
  have hRS : inner ℂ R S_vec = 0 := inner_eq_zero_of_disjoint_support hR_supp hS_supp
  rw [fixedPointOp_apply, flagOp_prodState_solution hS_supp true, Bool.not_true,
    condReflectOp_prodState_false, hψ,
    reflection_orthogonal_solution hR_norm hS_norm hRS θ]
  ext ⟨b, x⟩
  cases b <;> simp [mul_add]

/-- Exact 4×4 matrix representation of the gate-level fixed-point operator `F̂ = D̂ Ĉ_S` on the
invariant subspace `V` (Eqs. (13), (15), `eq:F4`, `eq:Fgates`):
`F̂(v_j) = ∑_{i : Fin 4} (fixedPointMatrix θ i j) • v_i`. -/
theorem fixedPointOp_eq_fixedPointMatrix {P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι}
    {x₀ : ι} {S : Finset ι} {R S_vec : EuclideanSpace ℂ ι} {θ : ℝ}
    (hR_supp : ∀ x, x ∈ S → R.ofLp x = 0) (hS_supp : ∀ x, x ∉ S → S_vec.ofLp x = 0)
    (hR_norm : ‖R‖ = 1) (hS_norm : ‖S_vec‖ = 1)
    (hψ : P (ket x₀) = angleState R S_vec θ) (j : Fin 4) :
    fixedPointOp P x₀ S (invariantBasis R S_vec j) =
      ∑ i : Fin 4, (fixedPointMatrix θ i j : ℂ) • invariantBasis R S_vec i := by
  rw [Fin.sum_univ_four]
  fin_cases j
  · simpa [invariantBasis, fixedPointMatrix_apply] using
      fixedPointOp_zero_nonSolution hR_supp hS_supp hR_norm hS_norm hψ
  · simpa [invariantBasis, fixedPointMatrix_apply] using
      fixedPointOp_zero_solution (P := P) (x₀ := x₀) hS_supp
  · simpa [invariantBasis, fixedPointMatrix_apply] using
      fixedPointOp_one_nonSolution (P := P) (x₀ := x₀) hR_supp
  · simpa [invariantBasis, fixedPointMatrix_apply] using
      fixedPointOp_one_solution hR_supp hS_supp hR_norm hS_norm hψ

/-- Full-state action of `F̂` on `|0_a⟩(cos φ |R⟩ + sin φ |S⟩)` (Eq. (19), and Eq. (16)
`eq: Foptheta` at `φ = θ`):
`F̂(|0_a⟩|φ⟩) = -cos(φ)|0_a⟩(cos(2θ)|R⟩ + sin(2θ)|S⟩) + sin(φ)|1_a⟩|S⟩`. -/
theorem fixedPointOp_prodState_angleState {P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι}
    {x₀ : ι} {S : Finset ι} {R S_vec : EuclideanSpace ℂ ι} {θ : ℝ}
    (hR_supp : ∀ x, x ∈ S → R.ofLp x = 0) (hS_supp : ∀ x, x ∉ S → S_vec.ofLp x = 0)
    (hR_norm : ‖R‖ = 1) (hS_norm : ‖S_vec‖ = 1)
    (hψ : P (ket x₀) = angleState R S_vec θ) (φ : ℝ) :
    fixedPointOp P x₀ S (prodState (ket false) (angleState R S_vec φ)) =
      (-Real.cos φ : ℂ) • prodState (ket false) (angleState R S_vec (2 * θ)) +
        (Real.sin φ : ℂ) • prodState (ket true) S_vec := by
  have hlin : prodState (ket false) (angleState R S_vec φ) =
      (Real.cos φ : ℂ) • prodState (ket false) R +
        (Real.sin φ : ℂ) • prodState (ket false) S_vec := by
    ext ⟨b, x⟩
    cases b <;> simp [angleState_apply, mul_add]
  rw [hlin, map_add, map_smul, map_smul,
    fixedPointOp_zero_nonSolution hR_supp hS_supp hR_norm hS_norm hψ,
    fixedPointOp_zero_solution hS_supp]
  ext ⟨b, x⟩
  cases b <;> simp [angleState_apply]
  ring

/-- Conditional data state on ancilla outcome `|1_a⟩` (`true`): `sin(φ) |S⟩`. -/
theorem condState_fixedPointOp_true {P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι}
    {x₀ : ι} {S : Finset ι} {R S_vec : EuclideanSpace ℂ ι} {θ : ℝ}
    (hR_supp : ∀ x, x ∈ S → R.ofLp x = 0) (hS_supp : ∀ x, x ∉ S → S_vec.ofLp x = 0)
    (hR_norm : ‖R‖ = 1) (hS_norm : ‖S_vec‖ = 1)
    (hψ : P (ket x₀) = angleState R S_vec θ) (φ : ℝ) :
    condState true (fixedPointOp P x₀ S (prodState (ket false) (angleState R S_vec φ))) =
      (Real.sin φ : ℂ) • S_vec := by
  rw [fixedPointOp_prodState_angleState hR_supp hS_supp hR_norm hS_norm hψ φ,
    map_add, map_smul, map_smul, condState_prodState, condState_prodState]
  simp

/-- Conditional data state on ancilla outcome `|0_a⟩` (`false`):
`-cos(φ) (cos(2θ)|R⟩ + sin(2θ)|S⟩)`. -/
theorem condState_fixedPointOp_false {P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι}
    {x₀ : ι} {S : Finset ι} {R S_vec : EuclideanSpace ℂ ι} {θ : ℝ}
    (hR_supp : ∀ x, x ∈ S → R.ofLp x = 0) (hS_supp : ∀ x, x ∉ S → S_vec.ofLp x = 0)
    (hR_norm : ‖R‖ = 1) (hS_norm : ‖S_vec‖ = 1)
    (hψ : P (ket x₀) = angleState R S_vec θ) (φ : ℝ) :
    condState false (fixedPointOp P x₀ S (prodState (ket false) (angleState R S_vec φ))) =
      (-Real.cos φ : ℂ) • angleState R S_vec (2 * θ) := by
  rw [fixedPointOp_prodState_angleState hR_supp hS_supp hR_norm hS_norm hψ φ,
    map_add, map_smul, map_smul, condState_prodState, condState_prodState]
  simp

/-- Measuring ancilla `a` after `F̂(|0_a⟩(cos φ |R⟩ + sin φ |S⟩))` yields `|1_a⟩` with
probability `sin² φ` and `|0_a⟩` with probability `cos² φ` (`main.tex:441–442, 468`). -/
theorem measure_fixedPointOp_ancilla {P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι}
    {x₀ : ι} {S : Finset ι} {R S_vec : EuclideanSpace ℂ ι} {θ : ℝ}
    (hR_supp : ∀ x, x ∈ S → R.ofLp x = 0) (hS_supp : ∀ x, x ∉ S → S_vec.ofLp x = 0)
    (hR_norm : ‖R‖ = 1) (hS_norm : ‖S_vec‖ = 1)
    (hψ : P (ket x₀) = angleState R S_vec θ) (φ : ℝ) :
    let Ψ := fixedPointOp P x₀ S (prodState (ket false) (angleState R S_vec φ))
    ∃ hΨ : ‖Ψ‖ = 1,
      (measure Ψ hΨ).map Prod.fst true = ENNReal.ofReal (Real.sin φ ^ 2) ∧
      (measure Ψ hΨ).map Prod.fst false = ENNReal.ofReal (Real.cos φ ^ 2) := by
  intro Ψ
  have hRS : inner ℂ R S_vec = 0 := inner_eq_zero_of_disjoint_support hR_supp hS_supp
  have hΨ : ‖Ψ‖ = 1 := by
    rw [(fixedPointOp P x₀ S).norm_map, norm_prodState, norm_ket,
      norm_angleState hR_norm hS_norm hRS φ, one_mul]
  refine ⟨hΨ, ?_, ?_⟩
  · rw [measure_map_fst_apply,
      condState_fixedPointOp_true hR_supp hS_supp hR_norm hS_norm hψ φ,
      norm_smul, hS_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · rw [measure_map_fst_apply,
      condState_fixedPointOp_false hR_supp hS_supp hR_norm hS_norm hψ φ,
      norm_smul, norm_angleState hR_norm hS_norm hRS (2 * θ), mul_one,
      norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Post-measurement collapse on ancilla outcome `|1_a⟩` (`main.tex:441, 469`):
when `sin φ ≠ 0`, the normalized data state equals `(sin φ / |sin φ|) |S⟩` (up to global sign
`±1`), and measuring the data register yields a solution in `S` with probability `1`. -/
theorem postMeasure_fixedPointOp_true {P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι}
    {x₀ : ι} {S : Finset ι} {R S_vec : EuclideanSpace ℂ ι} {θ : ℝ}
    (hR_supp : ∀ x, x ∈ S → R.ofLp x = 0) (hS_supp : ∀ x, x ∉ S → S_vec.ofLp x = 0)
    (hR_norm : ‖R‖ = 1) (hS_norm : ‖S_vec‖ = 1)
    (hψ : P (ket x₀) = angleState R S_vec θ) {φ : ℝ} (hsin : Real.sin φ ≠ 0) :
    let Ψ := fixedPointOp P x₀ S (prodState (ket false) (angleState R S_vec φ))
    postMeasure true Ψ = (((Real.sin φ / |Real.sin φ|) : ℝ) : ℂ) • S_vec ∧
      measureProb (postMeasure true Ψ) S = 1 := by
  intro Ψ
  have hcond := condState_fixedPointOp_true hR_supp hS_supp hR_norm hS_norm hψ φ
  have hpm : postMeasure true Ψ = (((Real.sin φ / |Real.sin φ|) : ℝ) : ℂ) • S_vec := by
    rw [postMeasure_def, hcond, norm_smul, hS_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      smul_smul, ← Complex.ofReal_mul, div_eq_inv_mul]
  refine ⟨hpm, ?_⟩
  rw [hpm, measureProb_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_abs,
    div_self (abs_ne_zero.mpr hsin), one_pow, one_mul]
  have hcompl : measureProb S_vec Sᶜ = 0 := by
    rw [measureProb]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [hS_supp x (Finset.mem_compl.mp hx), norm_zero, zero_pow two_ne_zero]
  have htot := measureProb_compl S_vec S
  rw [hcompl, hS_norm, one_pow] at htot
  linarith

/-- Post-measurement reset on ancilla outcome `|0_a⟩` (Eqs. (17), (20)–(21), `eq: psieas`):
when `cos φ ≠ 0`, the normalized data state is a unit vector equal to
`(-cos φ / |cos φ|)(cos(2θ)|R⟩ + sin(2θ)|S⟩)`, recovering angle `2θ` up to an unobservable
global sign `±1` independent of `φ`. -/
theorem postMeasure_fixedPointOp_false {P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι}
    {x₀ : ι} {S : Finset ι} {R S_vec : EuclideanSpace ℂ ι} {θ : ℝ}
    (hR_supp : ∀ x, x ∈ S → R.ofLp x = 0) (hS_supp : ∀ x, x ∉ S → S_vec.ofLp x = 0)
    (hR_norm : ‖R‖ = 1) (hS_norm : ‖S_vec‖ = 1)
    (hψ : P (ket x₀) = angleState R S_vec θ) {φ : ℝ} (hcos : Real.cos φ ≠ 0) :
    let Ψ := fixedPointOp P x₀ S (prodState (ket false) (angleState R S_vec φ))
    postMeasure false Ψ =
        (((-Real.cos φ / |Real.cos φ|) : ℝ) : ℂ) • angleState R S_vec (2 * θ) ∧
      ‖postMeasure false Ψ‖ = 1 := by
  intro Ψ
  have hRS : inner ℂ R S_vec = 0 := inner_eq_zero_of_disjoint_support hR_supp hS_supp
  have hcond := condState_fixedPointOp_false hR_supp hS_supp hR_norm hS_norm hψ φ
  have hpm : postMeasure false Ψ =
      (((-Real.cos φ / |Real.cos φ|) : ℝ) : ℂ) • angleState R S_vec (2 * θ) := by
    rw [postMeasure_def, hcond, norm_smul, norm_angleState hR_norm hS_norm hRS (2 * θ), mul_one,
      norm_neg, Complex.norm_real, Real.norm_eq_abs, smul_smul]
    congr 1
    have hreal : (|Real.cos φ| : ℝ)⁻¹ * -Real.cos φ = -Real.cos φ / |Real.cos φ| := by
      rw [div_eq_inv_mul]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, hreal]
  refine ⟨hpm, ?_⟩
  rw [hpm, norm_smul, norm_angleState hR_norm hS_norm hRS (2 * θ), mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_div, abs_neg, abs_abs, div_self (abs_ne_zero.mpr hcos)]

end FixedPointOperator

section UniformAndQubitPreparation

/-- The `n`-qubit Walsh–Hadamard transform prepares the exact uniform superposition
`2^{-n/2} ∑_y |y⟩` from `|0⟩^{⊗ n}` (Eq. (2), `eq: initial`). -/
theorem walshHadamard_ket_zeroBits (n : ℕ) (y : Fin n → Bool) :
    (walshHadamard n (ket (zeroBits n))).ofLp y =
      ((Real.sqrt ((2 ^ n : ℕ) : ℝ) : ℝ)⁻¹ : ℂ) := by
  rw [walshHadamard_apply]
  have hsum : ∑ x : Fin n → Bool, walshHadamardEntry n y x * (ket (zeroBits n)).ofLp x =
      walshHadamardEntry n y (zeroBits n) := by
    rw [Finset.sum_eq_single (zeroBits n)]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  rw [hsum, walshHadamardEntry_eq_prod]
  have hfac : ∀ i : Fin n, Gate.hadamardMatrix (y i) (zeroBits n i) =
      (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) := by
    intro i
    simp [zeroBits_apply, Gate.hadamardMatrix]
  simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpow : Real.sqrt 2 ^ n = Real.sqrt ((2 ^ n : ℕ) : ℝ) := by
    have hsq : (Real.sqrt 2 ^ n) ^ 2 = ((2 ^ n : ℕ) : ℝ) := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      push_cast
      rfl
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2 ^ n), hsq]
  rw [← Complex.ofReal_pow, inv_pow, hpow, Complex.ofReal_inv]

/-- Normalized uniform superposition over the marked set `S` (Eq. (7), `aeq: KetS`). -/
noncomputable def uniformSolState {ι : Type*} [DecidableEq ι] (S : Finset ι) :
    EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun x ↦ if x ∈ S then ((Real.sqrt (S.card : ℝ) : ℝ)⁻¹ : ℂ) else 0

/-- `uniformSolState S` is supported on `S`. -/
theorem uniformSolState_support {ι : Type*} [DecidableEq ι] (S : Finset ι) (x : ι)
    (hx : x ∉ S) :
    (uniformSolState S).ofLp x = 0 := by
  simp [uniformSolState, hx]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Normalized uniform superposition over the unmarked complement `Sᶜ` (Eq. (8), `aeq: KetR`). -/
noncomputable def uniformNonSolState (S : Finset ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun x ↦
    if x ∉ S then ((Real.sqrt ((Fintype.card ι - S.card : ℕ) : ℝ) : ℝ)⁻¹ : ℂ) else 0

/-- `uniformNonSolState S` is supported on `Sᶜ`. -/
theorem uniformNonSolState_support (S : Finset ι) (x : ι) (hx : x ∈ S) :
    (uniformNonSolState S).ofLp x = 0 := by
  simp [uniformNonSolState, hx]

/-- `uniformSolState S` is a unit vector whenever `S` is nonempty. -/
theorem norm_uniformSolState {S : Finset ι} (hS : S.Nonempty) :
    ‖uniformSolState S‖ = 1 := by
  have hM : 0 < S.card := Finset.card_pos.mpr hS
  have hsq : ‖uniformSolState S‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ x : ι, ‖(uniformSolState S).ofLp x‖ ^ 2 =
        ∑ x ∈ Finset.univ.filter (fun x : ι ↦ x ∈ S),
          (((Real.sqrt (S.card : ℝ) : ℝ)⁻¹) ^ 2) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ S <;> simp [uniformSolState, hx]
    have hfilt : Finset.univ.filter (fun x : ι ↦ x ∈ S) = S := by
      ext x
      simp
    rw [hsum, hfilt, Finset.sum_const, nsmul_eq_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hM' : (S.card : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    field_simp
  nlinarith [norm_nonneg (uniformSolState S)]

/-- `uniformNonSolState S` is a unit vector whenever `S.card < Fintype.card ι`. -/
theorem norm_uniformNonSolState {S : Finset ι} (hS : S.card < Fintype.card ι) :
    ‖uniformNonSolState S‖ = 1 := by
  have hR : 0 < Fintype.card ι - S.card := by omega
  have hcard : (Finset.univ.filter fun x : ι ↦ x ∉ S).card = Fintype.card ι - S.card := by
    have hcomp : Finset.univ.filter (fun x : ι ↦ x ∉ S) = Sᶜ := by
      ext x
      simp
    rw [hcomp, Finset.card_compl]
  have hsq : ‖uniformNonSolState S‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ x : ι, ‖(uniformNonSolState S).ofLp x‖ ^ 2 =
        ∑ x ∈ Finset.univ.filter (fun x : ι ↦ x ∉ S),
          (((Real.sqrt ((Fintype.card ι - S.card : ℕ) : ℝ) : ℝ)⁻¹) ^ 2) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∉ S <;> simp [uniformNonSolState, hx]
    rw [hsum, Finset.sum_const, hcard, nsmul_eq_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hR' : ((Fintype.card ι - S.card : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
    field_simp
  nlinarith [norm_nonneg (uniformNonSolState S)]

/-- Canonical decomposition of any uniform superposition `ψ` on `ι` (Eqs. (2), (5), (7)–(8)):
for `1 ≤ |S| < |ι|`, `ψ = cos θ |R⟩ + sin θ |S⟩` with `θ = arcsin(√(|S| / |ι|))`. -/
theorem uniform_state_decomposition {S : Finset ι} {ψ : EuclideanSpace ℂ ι}
    (hM : 1 ≤ S.card) (hMN : S.card < Fintype.card ι)
    (hunif : ∀ x : ι, ψ.ofLp x = ((Real.sqrt (Fintype.card ι : ℝ) : ℝ)⁻¹ : ℂ)) :
    ψ = angleState (uniformNonSolState S) (uniformSolState S)
      (fpSearchAngle (Fintype.card ι) S.card) := by
  have hN0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  have hM0 : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
  have hMN' : (S.card : ℝ) < Fintype.card ι := by exact_mod_cast hMN
  have hR0 : (0 : ℝ) < (Fintype.card ι - S.card : ℕ) := by
    exact_mod_cast (by omega : 0 < Fintype.card ι - S.card)
  have hsin : Real.sin (fpSearchAngle (Fintype.card ι) S.card) =
      Real.sqrt (S.card : ℝ) / Real.sqrt (Fintype.card ι : ℝ) := by
    rw [sin_searchAngle hMN.le, Real.sqrt_div (Nat.cast_nonneg _)]
  have hcos : Real.cos (fpSearchAngle (Fintype.card ι) S.card) =
      Real.sqrt ((Fintype.card ι - S.card : ℕ) : ℝ) / Real.sqrt (Fintype.card ι : ℝ) := by
    rw [cos_searchAngle, Nat.cast_sub hMN.le]
    have hsub : (1 : ℝ) - (S.card : ℝ) / (Fintype.card ι : ℝ) =
        ((Fintype.card ι : ℝ) - S.card) / (Fintype.card ι : ℝ) := by field_simp
    rw [hsub, Real.sqrt_div (by linarith)]
  ext x
  rw [hunif x, angleState_apply]
  by_cases hx : x ∈ S
  · simp only [uniformNonSolState, uniformSolState, hx, not_true_eq_false, ite_false, ite_true,
      PiLp.toLp_apply, mul_zero, zero_add]
    rw [hsin]
    have hsM : Real.sqrt (S.card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM0).ne'
    have hreal : (Real.sqrt (S.card : ℝ) / Real.sqrt (Fintype.card ι : ℝ)) *
        (Real.sqrt (S.card : ℝ))⁻¹ = (Real.sqrt (Fintype.card ι : ℝ))⁻¹ := by
      field_simp
    exact_mod_cast hreal.symm
  · simp only [uniformNonSolState, uniformSolState, hx, not_false_eq_true, ite_true, ite_false,
      PiLp.toLp_apply, mul_zero, add_zero]
    rw [hcos]
    have hsR : Real.sqrt ((Fintype.card ι - S.card : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hR0).ne'
    have hreal : (Real.sqrt ((Fintype.card ι - S.card : ℕ) : ℝ) /
          Real.sqrt (Fintype.card ι : ℝ)) *
        (Real.sqrt ((Fintype.card ι - S.card : ℕ) : ℝ))⁻¹ =
        (Real.sqrt (Fintype.card ι : ℝ))⁻¹ := by
      field_simp
    exact_mod_cast hreal.symm

end UniformAndQubitPreparation

end Papers.arxiv_2608_29839
