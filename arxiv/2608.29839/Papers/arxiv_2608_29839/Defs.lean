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

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import CslibFrontier.Foundations.Quantum.Bipartite
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions for Ancilla-Mediated Fixed-Point Quantum Search

Core Hilbert-space operators, gate-level circuit realizations, deterministic schedule definitions,
probability formulas, oracle-cost counters, and quantum-instrument execution states for
Yash Prabhat, Snigdha Thakur, and Ankur Raina, *Ancilla-mediated fixed-point quantum search using
Grover iterations* (`arXiv:2608.29839`).

## Main definitions

* `Papers.arxiv_2608_29839.phaseOracle`: the phase oracle `Ô = I - 2 ∑_{s ∈ S} |s⟩⟨s|`
  (Eq. (1), `eq: oracle`).
* `Papers.arxiv_2608_29839.groverOp`: the amplitude-amplification operator
  `Ĝ = (2|ψ⟩⟨ψ| - I) Ô` (Eqs. (3)–(4), `eq: amplitude_ampli_G`, `eq: Gag`).
* `Papers.arxiv_2608_29839.groverCircuitOp`: the gate-level circuit of Fig. 1
  `P̂ (I - 2|x₀⟩⟨x₀|) P̂† Ô`.
* `Papers.arxiv_2608_29839.ancillaHadamard`, `ctrlOracle`, `flagOp`, `refZeroAncilla`,
  `condReflectOp`, `fixedPointOp`: the unitary building blocks of the fixed-point operator
  `F̂ = D̂ Ĉ_S` on the bipartite ancilla-data Hilbert space `ℂ^{Bool × ι}` (Eq. (15),
  `eq:Fgates`; Fig. 2, `FP_circ`).
* `Papers.arxiv_2608_29839.fixedPointMatrix`: the `4 × 4` orthogonal matrix `F̂(θ)|_V` on the
  invariant subspace `V` (Eq. (13), `eq:F4`).
* `Papers.arxiv_2608_29839.scheduleLen`, `groverCount`, `checkAngle`, `stepSuccessProb`,
  `twoCheckProb`, `firstSuccessProb`, `cumSuccessProb`, `stepOracleCost`, `cumOracleCost`,
  `expectedConvergedQueries`, `expectedTotalQueries`: schedule, probability, and query-complexity
  quantities of Section 3 (`eq: t_max_iter`–`eq: OT`, Eqs. (22)–(39)).
* `Papers.arxiv_2608_29839.algoUnconvergedState`, `algoSuccessBranch`, `algoFirstSuccessProb`,
  `algoCumSuccessProb`, `algoExpectedQueries`: subnormalized quantum-instrument semantics of
  Algorithm 1 (`alg: FPS`).
* `Papers.arxiv_2608_29839.walshHadamard`, `allNotQubits`, `multiCtrlZQubits`,
  `allNotWithAncilla`, `multiCtrlZWithAncilla`: concrete `n`-qubit gate realizations on
  `Cslib.Quantum.Qubits n`.
-/

public section

namespace Papers.arxiv_2608_29839

open Finset Complex
open Cslib.Quantum

section PureStateHelpers

variable {ι : Type*}

/-- The real-plane state `cos φ |R⟩ + sin φ |S⟩` spanned by non-solution and solution states
`|R⟩` and `|S⟩` (Eqs. (2), (4), (18)). -/
noncomputable def angleState (R S : EuclideanSpace ℂ ι) (φ : ℝ) : EuclideanSpace ℂ ι :=
  (Real.cos φ : ℂ) • R + (Real.sin φ : ℂ) • S

/-- Expansion of `angleState` as a linear combination of `R` and `S`. -/
theorem angleState_eq_add (R S : EuclideanSpace ℂ ι) (φ : ℝ) :
    angleState R S φ = (Real.cos φ : ℂ) • R + (Real.sin φ : ℂ) • S := by
  rfl

/-- Coordinate evaluation of `angleState`. -/
@[simp] theorem angleState_apply (R S : EuclideanSpace ℂ ι) (φ : ℝ) (x : ι) :
    (angleState R S φ).ofLp x = (Real.cos φ : ℂ) * R.ofLp x + (Real.sin φ : ℂ) * S.ofLp x := by
  rfl

/-- Orthogonal projector `Π_b = |b_a⟩⟨b_a| ⊗ I` onto ancilla measurement outcome `b : Bool`. -/
noncomputable def ancillaProj (b : Bool) :
    EuclideanSpace ℂ (Bool × ι) →ₗ[ℂ] EuclideanSpace ℂ (Bool × ι) where
  toFun Ψ := WithLp.toLp 2 fun p ↦ if p.1 = b then Ψ.ofLp p else 0
  map_add' Ψ Φ := by
    ext p
    by_cases h : p.1 = b <;> simp [h]
  map_smul' c Ψ := by
    ext p
    by_cases h : p.1 = b <;> simp [h]

/-- Coordinate evaluation of `ancillaProj`. -/
@[simp] theorem ancillaProj_apply (b : Bool) (Ψ : EuclideanSpace ℂ (Bool × ι)) (p : Bool × ι) :
    (ancillaProj b Ψ).ofLp p = if p.1 = b then Ψ.ofLp p else 0 := by
  rfl

/-- `ancillaProj b Ψ` equals the product state `|b_a⟩ ⊗ (⟨b_a| ⊗ I)Ψ`. -/
theorem ancillaProj_eq_prodState_condState (b : Bool) (Ψ : EuclideanSpace ℂ (Bool × ι)) :
    ancillaProj b Ψ = prodState (ket b) (condState b Ψ) := by
  ext ⟨c, x⟩
  by_cases h : c = b <;> simp [h]

/-- The `4 × 4` real orthogonal matrix representing `F̂(θ)|_V` in the ordered basis
`(|0_a⟩|R⟩, |0_a⟩|S⟩, |1_a⟩|R⟩, |1_a⟩|S⟩)` (Eq. (13), `eq:F4`). -/
noncomputable def fixedPointMatrix (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => -Real.cos (2 * θ)
    | 0, 3 => -Real.sin (2 * θ)
    | 1, 0 => -Real.sin (2 * θ)
    | 1, 3 => Real.cos (2 * θ)
    | 2, 2 => 1
    | 3, 1 => 1
    | _, _ => 0

/-- Entry formula for `fixedPointMatrix`. -/
theorem fixedPointMatrix_apply (θ : ℝ) (i j : Fin 4) :
    fixedPointMatrix θ i j =
      match i.val, j.val with
      | 0, 0 => -Real.cos (2 * θ)
      | 0, 3 => -Real.sin (2 * θ)
      | 1, 0 => -Real.sin (2 * θ)
      | 1, 3 => Real.cos (2 * θ)
      | 2, 2 => 1
      | 3, 1 => 1
      | _, _ => 0 := by
  rfl

end PureStateHelpers

section BipartiteUnitaries

variable {ι : Type*} [Fintype ι]

/-- The squared norm of `ancillaProj b Ψ` equals `‖condState b Ψ‖²`. -/
theorem norm_ancillaProj_sq (b : Bool) (Ψ : EuclideanSpace ℂ (Bool × ι)) :
    ‖ancillaProj b Ψ‖ ^ 2 = ‖condState b Ψ‖ ^ 2 := by
  rw [ancillaProj_eq_prodState_condState, norm_prodState, norm_ket, one_mul]

/-- Lift a unitary operator `U` on the data register to `I_a ⊗ U` on the ancilla-data register
`ℂ^{Bool × ι}`. -/
noncomputable def dataLift (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ (Bool × ι) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × ι) where
  toFun Ψ := WithLp.toLp 2 fun p ↦ (U (condState p.1 Ψ)).ofLp p.2
  map_add' Ψ Φ := by
    ext ⟨b, x⟩
    simp
  map_smul' c Ψ := by
    ext ⟨b, x⟩
    simp
  invFun Ψ := WithLp.toLp 2 fun p ↦ (U.symm (condState p.1 Ψ)).ofLp p.2
  left_inv Ψ := by
    ext ⟨b, x⟩
    have hcond : condState b (WithLp.toLp 2 fun p : Bool × ι ↦ (U (condState p.1 Ψ)).ofLp p.2) =
        U (condState b Ψ) := by
      ext y
      simp
    simp [hcond]
  right_inv Ψ := by
    ext ⟨b, x⟩
    have hcond : condState b
        (WithLp.toLp 2 fun p : Bool × ι ↦ (U.symm (condState p.1 Ψ)).ofLp p.2) =
        U.symm (condState b Ψ) := by
      ext y
      simp
    simp [hcond]
  norm_map' Ψ := by
    have hsq : ‖WithLp.toLp 2 (fun p : Bool × ι ↦ (U (condState p.1 Ψ)).ofLp p.2)‖ ^ 2 =
        ‖Ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hl : ∑ y : ι, ‖(U (condState b Ψ)).ofLp y‖ ^ 2 = ‖U (condState b Ψ)‖ ^ 2 :=
        (EuclideanSpace.norm_sq_eq _).symm
      have hr : ∑ y : ι, ‖Ψ.ofLp (b, y)‖ ^ 2 = ‖condState b Ψ‖ ^ 2 := by
        simpa [condState_apply] using (EuclideanSpace.norm_sq_eq (condState b Ψ)).symm
      simpa [U.norm_map, hr] using hl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Coordinate evaluation of `dataLift`. -/
@[simp] theorem dataLift_apply (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (Ψ : EuclideanSpace ℂ (Bool × ι)) (p : Bool × ι) :
    (dataLift U Ψ).ofLp p = (U (condState p.1 Ψ)).ofLp p.2 := by
  rfl

/-- Applying `dataLift U` commutes with conditioning on the ancilla qubit. -/
@[simp] theorem condState_dataLift (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (b : Bool)
    (Ψ : EuclideanSpace ℂ (Bool × ι)) :
    condState b (dataLift U Ψ) = U (condState b Ψ) := by
  ext x
  simp

/-- Applying `dataLift U` to a product state acts on the data factor alone. -/
theorem dataLift_prodState (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (ψa : EuclideanSpace ℂ Bool) (ψd : EuclideanSpace ℂ ι) :
    dataLift U (prodState ψa ψd) = prodState ψa (U ψd) := by
  ext ⟨b, x⟩
  simp [condState_prodState]

/-- Hadamard gate `H_a ⊗ I` on the ancilla qubit, constructed from
`Cslib.Quantum.Gate.hadamardMatrix` (Eq. (15), `eq:Fgates`). -/
noncomputable def ancillaHadamard :
    EuclideanSpace ℂ (Bool × ι) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × ι) where
  toFun Ψ := WithLp.toLp 2 fun p ↦ ∑ c : Bool, Gate.hadamardMatrix p.1 c * Ψ.ofLp (c, p.2)
  map_add' Ψ Φ := by
    ext ⟨b, x⟩
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a Ψ := by
    ext ⟨b, x⟩
    simp only [Fintype.sum_bool, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  invFun Ψ := WithLp.toLp 2 fun p ↦ ∑ c : Bool, Gate.hadamardMatrix p.1 c * Ψ.ofLp (c, p.2)
  left_inv Ψ := by
    ext ⟨b, x⟩
    have hmul : Gate.hadamardMatrix * Gate.hadamardMatrix = 1 := by
      have hu := Gate.hadamardMatrix_mem_unitaryGroup
      rw [Matrix.mem_unitaryGroup_iff', Gate.star_hadamardMatrix] at hu
      exact hu
    have hentry : ∀ d : Bool,
        ∑ c : Bool, Gate.hadamardMatrix b c * Gate.hadamardMatrix c d = if b = d then 1 else 0 := by
      intro d
      have h := congrFun (congrFun hmul b) d
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    trans ∑ d : Bool, (∑ c : Bool, Gate.hadamardMatrix b c * Gate.hadamardMatrix c d) *
        Ψ.ofLp (d, x)
    · refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    · simp_rw [hentry]
      simp
  right_inv Ψ := by
    ext ⟨b, x⟩
    have hmul : Gate.hadamardMatrix * Gate.hadamardMatrix = 1 := by
      have hu := Gate.hadamardMatrix_mem_unitaryGroup
      rw [Matrix.mem_unitaryGroup_iff', Gate.star_hadamardMatrix] at hu
      exact hu
    have hentry : ∀ d : Bool,
        ∑ c : Bool, Gate.hadamardMatrix b c * Gate.hadamardMatrix c d = if b = d then 1 else 0 := by
      intro d
      have h := congrFun (congrFun hmul b) d
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    trans ∑ d : Bool, (∑ c : Bool, Gate.hadamardMatrix b c * Gate.hadamardMatrix c d) *
        Ψ.ofLp (d, x)
    · refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    · simp_rw [hentry]
      simp
  norm_map' Ψ := by
    have hinv2 : ((Real.sqrt 2 : ℝ)⁻¹ : ℝ) ^ 2 = (1 / 2 : ℝ) := by
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
    have hsq : ‖WithLp.toLp 2 (fun p : Bool × ι ↦
        ∑ c : Bool, Gate.hadamardMatrix p.1 c * Ψ.ofLp (c, p.2))‖ ^ 2 = ‖Ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [Fintype.sum_bool, Gate.hadamardMatrix, Bool.true_and, Bool.false_and,
        Bool.false_eq_true, ite_true, ite_false, one_mul, neg_mul]
      set u := Ψ.ofLp (false, x)
      set v := Ψ.ofLp (true, x)
      have h1 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * v + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * u =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (u + v) := by ring
      have h2 : -((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * v) + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * u =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (u - v) := by ring
      rw [h1, h2, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, hinv2]
      have hpar := parallelogram_law_with_norm ℝ u v
      simp only [sq] at hpar ⊢
      linarith
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Coordinate evaluation of `ancillaHadamard`. -/
@[simp] theorem ancillaHadamard_apply (Ψ : EuclideanSpace ℂ (Bool × ι)) (p : Bool × ι) :
    (ancillaHadamard Ψ).ofLp p = ∑ c : Bool, Gate.hadamardMatrix p.1 c * Ψ.ofLp (c, p.2) := by
  rfl

end BipartiteUnitaries

section OracleAndFixedPointOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The phase oracle `Ô` marking solutions `S ⊆ ι` by a `-1` phase (Eq. (1), `eq: oracle`):
`Ô|x⟩ = -|x⟩` if `x ∈ S` and `Ô|x⟩ = |x⟩` otherwise. -/
noncomputable def phaseOracle (S : Finset ι) : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι where
  toFun ψ := WithLp.toLp 2 fun x ↦ (if x ∈ S then (-1 : ℂ) else 1) * ψ.ofLp x
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp [mul_left_comm]
  invFun ψ := WithLp.toLp 2 fun x ↦ (if x ∈ S then (-1 : ℂ) else 1) * ψ.ofLp x
  left_inv ψ := by
    ext x
    by_cases hx : x ∈ S <;> simp [hx]
  right_inv ψ := by
    ext x
    by_cases hx : x ∈ S <;> simp [hx]
  norm_map' ψ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ S <;> simp [hx]

/-- Coordinate evaluation of `phaseOracle`. -/
@[simp] theorem phaseOracle_apply (S : Finset ι) (ψ : EuclideanSpace ℂ ι) (x : ι) :
    (phaseOracle S ψ).ofLp x = (if x ∈ S then (-1 : ℂ) else 1) * ψ.ofLp x := by
  rfl

/-- The amplitude-amplification (Grover) operator `Ĝ = (2|ψ⟩⟨ψ| - I) Ô`, where `|ψ⟩ = P̂|x₀⟩`
(Eqs. (3)–(4), `eq: amplitude_ampli_G`, `eq: Gag`). -/
noncomputable def groverOp (P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (x₀ : ι)
    (S : Finset ι) : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  (phaseOracle S).trans (ℂ ∙ P (ket x₀)).reflection

/-- Evaluation of `groverOp` as reflection about `P̂|x₀⟩` composed with `phaseOracle`. -/
theorem groverOp_apply (P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (x₀ : ι)
    (S : Finset ι) (ψ : EuclideanSpace ℂ ι) :
    groverOp P x₀ S ψ = (ℂ ∙ P (ket x₀)).reflection (phaseOracle S ψ) := by
  rfl

/-- The gate-level amplitude-amplification circuit of Fig. 1 (`Fig: amp_amplification_circ`):
`P̂ (I - 2|x₀⟩⟨x₀|) P̂† Ô`, which equals `-Ĝ` (differing from `groverOp` by global phase `-1`). -/
noncomputable def groverCircuitOp (P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (x₀ : ι)
    (S : Finset ι) : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  (phaseOracle S).trans (P.symm.trans ((ℂ ∙ ket x₀)ᗮ.reflection.trans P))

/-- Evaluation of `groverCircuitOp`. -/
theorem groverCircuitOp_apply (P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (x₀ : ι)
    (S : Finset ι) (ψ : EuclideanSpace ℂ ι) :
    groverCircuitOp P x₀ S ψ = P ((ℂ ∙ ket x₀)ᗮ.reflection (P.symm (phaseOracle S ψ))) := by
  rfl

/-- Ancilla-controlled phase oracle `c-Ô` (Eq. (15), `eq:Fgates`): applies `Ô` to the data
register when the ancilla is `|1_a⟩` (`true`), and the identity when the ancilla is `|0_a⟩`
(`false`). -/
noncomputable def ctrlOracle (S : Finset ι) :
    EuclideanSpace ℂ (Bool × ι) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × ι) where
  toFun Ψ := WithLp.toLp 2 fun p ↦ (if p.1 && decide (p.2 ∈ S) then (-1 : ℂ) else 1) * Ψ.ofLp p
  map_add' Ψ Φ := by
    ext p
    simp [mul_add]
  map_smul' c Ψ := by
    ext p
    simp [mul_left_comm]
  invFun Ψ := WithLp.toLp 2 fun p ↦ (if p.1 && decide (p.2 ∈ S) then (-1 : ℂ) else 1) * Ψ.ofLp p
  left_inv Ψ := by
    ext ⟨b, x⟩
    cases b <;> by_cases hx : x ∈ S <;> simp [hx]
  right_inv Ψ := by
    ext ⟨b, x⟩
    cases b <;> by_cases hx : x ∈ S <;> simp [hx]
  norm_map' Ψ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun ⟨b, x⟩ _ ↦ ?_
    cases b <;> by_cases hx : x ∈ S <;> simp [hx]

/-- Coordinate evaluation of `ctrlOracle`. -/
@[simp] theorem ctrlOracle_apply (S : Finset ι) (Ψ : EuclideanSpace ℂ (Bool × ι))
    (p : Bool × ι) :
    (ctrlOracle S Ψ).ofLp p =
      (if p.1 && decide (p.2 ∈ S) then (-1 : ℂ) else 1) * Ψ.ofLp p := by
  rfl

/-- Ancilla flag operator `Ĉ_S = H_a (c-Ô) H_a` (Eq. (15), `eq:Fgates`, Step 1): converts phase
kickback on solutions into an ancilla bit flip. -/
noncomputable def flagOp (S : Finset ι) :
    EuclideanSpace ℂ (Bool × ι) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × ι) :=
  ancillaHadamard.trans ((ctrlOracle S).trans ancillaHadamard)

/-- Evaluation of `flagOp` as `H_a (c-Ô (H_a Ψ))`. -/
theorem flagOp_apply (S : Finset ι) (Ψ : EuclideanSpace ℂ (Bool × ι)) :
    flagOp S Ψ = ancillaHadamard (ctrlOracle S (ancillaHadamard Ψ)) := by
  rfl

/-- Conditional reflection about `|0_a⟩|x₀⟩`: `R̂₀^{(a=0)} = I - 2|0_a⟩⟨0_a| ⊗ |x₀⟩⟨x₀|`
(Eq. (15), `eq:Fgates`). -/
noncomputable def refZeroAncilla (x₀ : ι) :
    EuclideanSpace ℂ (Bool × ι) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × ι) where
  toFun Ψ := WithLp.toLp 2 fun p ↦ (if p = (false, x₀) then (-1 : ℂ) else 1) * Ψ.ofLp p
  map_add' Ψ Φ := by
    ext p
    simp [mul_add]
  map_smul' c Ψ := by
    ext p
    simp [mul_left_comm]
  invFun Ψ := WithLp.toLp 2 fun p ↦ (if p = (false, x₀) then (-1 : ℂ) else 1) * Ψ.ofLp p
  left_inv Ψ := by
    ext p
    by_cases h : p = (false, x₀) <;> simp [h]
  right_inv Ψ := by
    ext p
    by_cases h : p = (false, x₀) <;> simp [h]
  norm_map' Ψ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h : p = (false, x₀) <;> simp [h]

/-- Coordinate evaluation of `refZeroAncilla`. -/
@[simp] theorem refZeroAncilla_apply (x₀ : ι) (Ψ : EuclideanSpace ℂ (Bool × ι)) (p : Bool × ι) :
    (refZeroAncilla x₀ Ψ).ofLp p = (if p = (false, x₀) then (-1 : ℂ) else 1) * Ψ.ofLp p := by
  rfl

/-- Conditional reflection operator `D̂ = (I_a ⊗ P̂) R̂₀^{(a=0)} (I_a ⊗ P̂†)` (Eq. (15),
`eq:Fgates`, Step 2). -/
noncomputable def condReflectOp (P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (x₀ : ι) :
    EuclideanSpace ℂ (Bool × ι) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × ι) :=
  (dataLift P.symm).trans ((refZeroAncilla x₀).trans (dataLift P))

/-- Evaluation of `condReflectOp`. -/
theorem condReflectOp_apply (P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (x₀ : ι)
    (Ψ : EuclideanSpace ℂ (Bool × ι)) :
    condReflectOp P x₀ Ψ = dataLift P (refZeroAncilla x₀ (dataLift P.symm Ψ)) := by
  rfl

/-- The gate-level fixed-point operator `F̂ = D̂ Ĉ_S` (Eq. (15), `eq:Fgates`; Fig. 2, `FP_circ`).
It depends only on `P̂`, `x₀`, and the oracle `S`, requiring no knowledge of `θ` or `M`. -/
noncomputable def fixedPointOp (P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (x₀ : ι)
    (S : Finset ι) : EuclideanSpace ℂ (Bool × ι) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × ι) :=
  (flagOp S).trans (condReflectOp P x₀)

/-- Evaluation of `fixedPointOp` as `D̂ (Ĉ_S Ψ)`. -/
theorem fixedPointOp_apply (P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (x₀ : ι)
    (S : Finset ι) (Ψ : EuclideanSpace ℂ (Bool × ι)) :
    fixedPointOp P x₀ S Ψ = condReflectOp P x₀ (flagOp S Ψ) := by
  rfl

end OracleAndFixedPointOperators

section QubitGates

/-- The all-zeros `n`-qubit computational basis index `0^n` representing `|0⟩^{⊗ n}`. -/
def zeroBits (n : ℕ) : Fin n → Bool := fun _ ↦ false

/-- Every bit of `zeroBits n` is `false`. -/
@[simp] theorem zeroBits_apply (n : ℕ) (i : Fin n) : zeroBits n i = false := by
  rfl

/-- The `n`-qubit layer of Pauli-`X` gates `X^{⊗ n}` flipping every data qubit
(Fig. 1, `Fig: amp_amplification_circ`). -/
noncomputable def allNotQubits (n : ℕ) : Qubits n ≃ₗᵢ[ℂ] Qubits n where
  toFun ψ := WithLp.toLp 2 fun x ↦ ψ.ofLp (fun i ↦ !x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun ψ := WithLp.toLp 2 fun x ↦ ψ.ofLp (fun i ↦ !x i)
  left_inv ψ := by
    ext x
    simp
  right_inv ψ := by
    ext x
    simp
  norm_map' ψ := by
    let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun x i ↦ !x i
        invFun := fun x i ↦ !x i
        left_inv := fun x ↦ funext fun i ↦ Bool.not_not (x i)
        right_inv := fun x ↦ funext fun i ↦ Bool.not_not (x i) }
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

/-- Coordinate evaluation of `allNotQubits`. -/
@[simp] theorem allNotQubits_apply (n : ℕ) (ψ : Qubits n) (x : Fin n → Bool) :
    (allNotQubits n ψ).ofLp x = ψ.ofLp (fun i ↦ !x i) := by
  rfl

/-- Multi-controlled `Z` gate on `n` data qubits: applies `-1` to `|1⟩^{⊗ n}` and `+1` to all
other computational basis states (Fig. 1). -/
noncomputable def multiCtrlZQubits (n : ℕ) : Qubits n ≃ₗᵢ[ℂ] Qubits n where
  toFun ψ := WithLp.toLp 2 fun x ↦ (if x = fun _ ↦ true then (-1 : ℂ) else 1) * ψ.ofLp x
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp [mul_left_comm]
  invFun ψ := WithLp.toLp 2 fun x ↦ (if x = fun _ ↦ true then (-1 : ℂ) else 1) * ψ.ofLp x
  left_inv ψ := by
    ext x
    by_cases h : x = fun _ ↦ true <;> simp [h]
  right_inv ψ := by
    ext x
    by_cases h : x = fun _ ↦ true <;> simp [h]
  norm_map' ψ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h : x = fun _ ↦ true <;> simp [h]

/-- Coordinate evaluation of `multiCtrlZQubits`. -/
@[simp] theorem multiCtrlZQubits_apply (n : ℕ) (ψ : Qubits n) (x : Fin n → Bool) :
    (multiCtrlZQubits n ψ).ofLp x =
      (if x = fun _ ↦ true then (-1 : ℂ) else 1) * ψ.ofLp x := by
  rfl

/-- The `(n + 1)`-qubit layer `X_a ⊗ X^{⊗ n}` flipping the ancilla and all `n` data qubits
(Fig. 2, `FP_circ`). -/
noncomputable def allNotWithAncilla (n : ℕ) :
    EuclideanSpace ℂ (Bool × (Fin n → Bool)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × (Fin n → Bool)) where
  toFun Ψ := WithLp.toLp 2 fun p ↦ Ψ.ofLp (!p.1, fun i ↦ !p.2 i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun Ψ := WithLp.toLp 2 fun p ↦ Ψ.ofLp (!p.1, fun i ↦ !p.2 i)
  left_inv Ψ := by
    ext ⟨b, x⟩
    simp
  right_inv Ψ := by
    ext ⟨b, x⟩
    simp
  norm_map' Ψ := by
    let e : (Bool × (Fin n → Bool)) ≃ (Bool × (Fin n → Bool)) :=
      { toFun := fun p ↦ (!p.1, fun i ↦ !p.2 i)
        invFun := fun p ↦ (!p.1, fun i ↦ !p.2 i)
        left_inv := fun ⟨b, x⟩ ↦ Prod.ext (Bool.not_not b) (funext fun i ↦ Bool.not_not (x i))
        right_inv := fun ⟨b, x⟩ ↦ Prod.ext (Bool.not_not b) (funext fun i ↦ Bool.not_not (x i)) }
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

/-- Coordinate evaluation of `allNotWithAncilla`. -/
@[simp] theorem allNotWithAncilla_apply (n : ℕ) (Ψ : EuclideanSpace ℂ (Bool × (Fin n → Bool)))
    (p : Bool × (Fin n → Bool)) :
    (allNotWithAncilla n Ψ).ofLp p = Ψ.ofLp (!p.1, fun i ↦ !p.2 i) := by
  rfl

/-- Multi-controlled `Z` gate on `n` data qubits and ancilla `a`: applies `-1` to
`|1_a⟩|1⟩^{⊗ n}` and `+1` to all other basis states (Fig. 2, `FP_circ`). -/
noncomputable def multiCtrlZWithAncilla (n : ℕ) :
    EuclideanSpace ℂ (Bool × (Fin n → Bool)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × (Fin n → Bool)) where
  toFun Ψ :=
    WithLp.toLp 2 fun p ↦ (if p = (true, fun _ ↦ true) then (-1 : ℂ) else 1) * Ψ.ofLp p
  map_add' Ψ Φ := by
    ext p
    simp [mul_add]
  map_smul' c Ψ := by
    ext p
    simp [mul_left_comm]
  invFun Ψ :=
    WithLp.toLp 2 fun p ↦ (if p = (true, fun _ ↦ true) then (-1 : ℂ) else 1) * Ψ.ofLp p
  left_inv Ψ := by
    ext p
    by_cases h : p = (true, fun _ ↦ true) <;> simp [h]
  right_inv Ψ := by
    ext p
    by_cases h : p = (true, fun _ ↦ true) <;> simp [h]
  norm_map' Ψ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h : p = (true, fun _ ↦ true) <;> simp [h]

/-- Coordinate evaluation of `multiCtrlZWithAncilla`. -/
@[simp] theorem multiCtrlZWithAncilla_apply (n : ℕ)
    (Ψ : EuclideanSpace ℂ (Bool × (Fin n → Bool))) (p : Bool × (Fin n → Bool)) :
    (multiCtrlZWithAncilla n Ψ).ofLp p =
      (if p = (true, fun _ ↦ true) then (-1 : ℂ) else 1) * Ψ.ofLp p := by
  rfl

/-- Matrix entry of the `n`-qubit Walsh–Hadamard transform `H^{⊗ n}`, defined as the tensor
product of `Cslib.Quantum.Gate.hadamardMatrix`. -/
noncomputable def walshHadamardEntry (n : ℕ) (y x : Fin n → Bool) : ℂ :=
  ∏ i : Fin n, Gate.hadamardMatrix (y i) (x i)

/-- Product expansion of `walshHadamardEntry`. -/
theorem walshHadamardEntry_eq_prod (n : ℕ) (y x : Fin n → Bool) :
    walshHadamardEntry n y x = ∏ i : Fin n, Gate.hadamardMatrix (y i) (x i) := by
  rfl

private theorem sum_walshHadamardEntry_mul (n : ℕ) (y z : Fin n → Bool) :
    ∑ x : Fin n → Bool, walshHadamardEntry n y x * walshHadamardEntry n x z =
      if y = z then 1 else 0 := by
  have hmul : Gate.hadamardMatrix * Gate.hadamardMatrix = 1 := by
    have hu := Gate.hadamardMatrix_mem_unitaryGroup
    rw [Matrix.mem_unitaryGroup_iff', Gate.star_hadamardMatrix] at hu
    exact hu
  have h1 : ∀ a b : Bool,
      ∑ c : Bool, Gate.hadamardMatrix a c * Gate.hadamardMatrix c b = if a = b then 1 else 0 := by
    intro a b
    have h := congrFun (congrFun hmul a) b
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have hprod :
      ∑ x : Fin n → Bool, walshHadamardEntry n y x * walshHadamardEntry n x z =
        ∏ i : Fin n, ∑ c : Bool, Gate.hadamardMatrix (y i) c * Gate.hadamardMatrix c (z i) := by
    simp only [walshHadamardEntry, ← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum fun i c ↦
      Gate.hadamardMatrix (y i) c * Gate.hadamardMatrix c (z i)).symm
  rw [hprod]
  simp only [h1]
  by_cases hyz : y = z
  · subst hyz
    simp
  · simp only [hyz, ite_false]
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ z i := by
      by_contra hall
      push Not at hall
      exact hyz (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private theorem star_walshHadamardEntry (n : ℕ) (y x : Fin n → Bool) :
    star (walshHadamardEntry n y x) = walshHadamardEntry n x y := by
  rw [walshHadamardEntry, walshHadamardEntry, star_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hs := congrFun (congrFun Gate.star_hadamardMatrix (x i)) (y i)
  simpa [Matrix.conjTranspose_apply] using hs

/-- The `n`-qubit Walsh–Hadamard unitary `H^{⊗ n}` on `Cslib.Quantum.Qubits n`, preparing the
uniform superposition from `|0⟩^{⊗ n}`. -/
noncomputable def walshHadamard (n : ℕ) : Qubits n ≃ₗᵢ[ℂ] Qubits n where
  toFun ψ := WithLp.toLp 2 fun y ↦ ∑ x : Fin n → Bool, walshHadamardEntry n y x * ψ.ofLp x
  map_add' ψ φ := by
    ext y
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext y
    simp [Finset.mul_sum, mul_left_comm]
  invFun ψ := WithLp.toLp 2 fun y ↦ ∑ x : Fin n → Bool, walshHadamardEntry n y x * ψ.ofLp x
  left_inv ψ := by
    ext y
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    trans ∑ z : Fin n → Bool,
        (∑ x : Fin n → Bool, walshHadamardEntry n y x * walshHadamardEntry n x z) * ψ.ofLp z
    · refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    · simp_rw [sum_walshHadamardEntry_mul]
      simp
  right_inv ψ := by
    ext y
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    trans ∑ z : Fin n → Bool,
        (∑ x : Fin n → Bool, walshHadamardEntry n y x * walshHadamardEntry n x z) * ψ.ofLp z
    · refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    · simp_rw [sum_walshHadamardEntry_mul]
      simp
  norm_map' ψ := by
    let φ : Qubits n :=
      WithLp.toLp 2 fun y ↦ ∑ x : Fin n → Bool, walshHadamardEntry n y x * ψ.ofLp x
    have hinner : inner ℂ φ φ = inner ℂ ψ ψ := by
      have hterm : ∀ y : Fin n → Bool,
          φ.ofLp y * star (φ.ofLp y) =
            ∑ x : Fin n → Bool, ∑ z : Fin n → Bool,
              (walshHadamardEntry n x y * walshHadamardEntry n y z) *
                (star (ψ.ofLp x) * ψ.ofLp z) := by
        intro y
        rw [mul_comm]
        change star (∑ x : Fin n → Bool, walshHadamardEntry n y x * ψ.ofLp x) *
            (∑ z : Fin n → Bool, walshHadamardEntry n y z * ψ.ofLp z) = _
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [star_mul', star_walshHadamardEntry, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ by ring
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, dotProduct]
      simp only [Pi.star_apply, hterm]
      rw [Finset.sum_comm]
      trans ∑ x : Fin n → Bool, ∑ z : Fin n → Bool,
          (∑ y : Fin n → Bool, walshHadamardEntry n x y * walshHadamardEntry n y z) *
            (star (ψ.ofLp x) * ψ.ofLp z)
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.sum_mul]
      · simp_rw [sum_walshHadamardEntry_mul]
        simp [mul_comm]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
    have hsq : ‖φ‖ ^ 2 = ‖ψ‖ ^ 2 := by exact_mod_cast hinner
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Coordinate evaluation of `walshHadamard`. -/
@[simp] theorem walshHadamard_apply (n : ℕ) (ψ : Qubits n) (y : Fin n → Bool) :
    (walshHadamard n ψ).ofLp y = ∑ x : Fin n → Bool, walshHadamardEntry n y x * ψ.ofLp x := by
  rfl

end QubitGates

section ScheduleAndProbabilities

/-- The search angle `θ = arcsin(√(M / N))` (Eq. (5), `eq: theta`), reusing
`Cslib.Quantum.searchAngle`. -/
noncomputable abbrev fpSearchAngle (N M : ℕ) : ℝ := Cslib.Quantum.searchAngle N M

/-- The small-`θ` optimal Grover iteration count `ε = ⌊(π / 4) √(N / M) - 1 / 2⌋`
(Eq. (6), `eq: epsilon`). -/
noncomputable def groverOptIter (N M : ℕ) : ℕ :=
  ⌊Real.pi / 4 * Real.sqrt ((N : ℝ) / M) - 1 / 2⌋₊

/-- Floor formula for `groverOptIter`. -/
theorem groverOptIter_eq_floor (N M : ℕ) :
    groverOptIter N M = ⌊Real.pi / 4 * Real.sqrt ((N : ℝ) / M) - 1 / 2⌋₊ := by
  rfl

/-- The worst-case (`M = 1`) upper bound on Grover iterations
`ε₀ = ⌊(π / 4) √N - 1 / 2⌋` (Eq. (22), `eq: t_max_iter`). -/
noncomputable def maxGroverIter (N : ℕ) : ℕ :=
  groverOptIter N 1

/-- `maxGroverIter N` is `groverOptIter N 1`. -/
theorem maxGroverIter_eq (N : ℕ) : maxGroverIter N = groverOptIter N 1 := by
  rfl

/-- The deterministic schedule length `a = ⌈log₂(π √N)⌉` (Eq. (24), `eq: 2^a`). -/
noncomputable def scheduleLen (N : ℕ) : ℕ :=
  ⌈Real.logb 2 (Real.pi * Real.sqrt N)⌉₊

/-- Ceiling formula for `scheduleLen`. -/
theorem scheduleLen_eq_ceil (N : ℕ) :
    scheduleLen N = ⌈Real.logb 2 (Real.pi * Real.sqrt N)⌉₊ := by
  rfl

/-- The number of amplitude-amplification iterations `g_j` preceding check `j`:
`g₀ = 0` and `g_j = 2^{j - 1} - 1` for `j ≥ 1` (Eq. (25), `eq: setK2_j`). -/
def groverCount (j : ℕ) : ℕ :=
  if j = 0 then 0 else 2 ^ (j - 1) - 1

/-- `g₀ = 0`. -/
@[simp] theorem groverCount_zero : groverCount 0 = 0 := by
  rfl

/-- `g_{j+1} = 2^j - 1`. -/
@[simp] theorem groverCount_succ (j : ℕ) : groverCount (j + 1) = 2 ^ j - 1 := by
  rfl

/-- The geometrically doubling angle `φ_j = 2^j θ` at check `j` (Eq. (23), `eq: setK`). -/
def checkAngle (θ : ℝ) (j : ℕ) : ℝ :=
  (2 : ℝ) ^ j * θ

/-- Formula `φ_j = 2^j θ`. -/
theorem checkAngle_eq_mul (θ : ℝ) (j : ℕ) : checkAngle θ j = (2 : ℝ) ^ j * θ := by
  rfl

/-- `φ₀ = θ`. -/
@[simp] theorem checkAngle_zero (θ : ℝ) : checkAngle θ 0 = θ := by
  simp [checkAngle]

/-- `φ_{j+1} = 2 φ_j`. -/
theorem checkAngle_succ (θ : ℝ) (j : ℕ) : checkAngle θ (j + 1) = 2 * checkAngle θ j := by
  simp only [checkAngle, pow_succ]
  ring

/-- Conditional convergence probability `p_s = sin²(2^j θ)` at check `j` (Eq. (27),
`eq14`). -/
noncomputable def stepSuccessProb (θ : ℝ) (j : ℕ) : ℝ :=
  Real.sin (checkAngle θ j) ^ 2

/-- Formula `p_s = sin²(2^j θ)`. -/
theorem stepSuccessProb_eq_sin_sq (θ : ℝ) (j : ℕ) :
    stepSuccessProb θ j = Real.sin (checkAngle θ j) ^ 2 := by
  rfl

/-- Two-check convergence probability `p_{c,1}(x) = sin²(x) + sin²(2x) cos²(x)`
(Eqs. (29)–(30), `eq: P_Sj1`, `eq: pc1x`). -/
noncomputable def twoCheckProb (x : ℝ) : ℝ :=
  Real.sin x ^ 2 + Real.sin (2 * x) ^ 2 * Real.cos x ^ 2

/-- Sum formula for `twoCheckProb`. -/
theorem twoCheckProb_eq_add (x : ℝ) :
    twoCheckProb x = Real.sin x ^ 2 + Real.sin (2 * x) ^ 2 * Real.cos x ^ 2 := by
  rfl

/-- Probability `P_{S_j} = sin²(2^j θ) ∏_{m=0}^{j-1} cos²(2^m θ)` of first converging at check `j`
(Eq. (31), `eq: PSj`). -/
noncomputable def firstSuccessProb (θ : ℝ) (j : ℕ) : ℝ :=
  Real.sin (checkAngle θ j) ^ 2 * ∏ m ∈ Finset.range j, Real.cos (checkAngle θ m) ^ 2

/-- Product formula for `firstSuccessProb`. -/
theorem firstSuccessProb_eq_mul (θ : ℝ) (j : ℕ) :
    firstSuccessProb θ j =
      Real.sin (checkAngle θ j) ^ 2 * ∏ m ∈ Finset.range j, Real.cos (checkAngle θ m) ^ 2 := by
  rfl

/-- Cumulative convergence probability `P_j = ∑_{l=0}^j P_{S_l}` by check `j`
(Eq. (32), `Eq: Pj`). -/
noncomputable def cumSuccessProb (θ : ℝ) (j : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (j + 1), firstSuccessProb θ l

/-- Sum formula for `cumSuccessProb`. -/
theorem cumSuccessProb_eq_sum (θ : ℝ) (j : ℕ) :
    cumSuccessProb θ j = ∑ l ∈ Finset.range (j + 1), firstSuccessProb θ l := by
  rfl

/-- Base case `P₀ = P_{S_0}`. -/
@[simp] theorem cumSuccessProb_zero_idx (θ : ℝ) :
    cumSuccessProb θ 0 = firstSuccessProb θ 0 := by
  simp [cumSuccessProb]

/-- Recurrence `P_{j+1} = P_j + P_{S_{j+1}}`. -/
theorem cumSuccessProb_succ (θ : ℝ) (j : ℕ) :
    cumSuccessProb θ (j + 1) = cumSuccessProb θ j + firstSuccessProb θ (j + 1) := by
  simp [cumSuccessProb, Finset.sum_range_succ]

/-- Number of oracle calls `o_j = 1 + g_j` incurred at check `j` (Eq. (34), `eq: oc`). -/
def stepOracleCost (j : ℕ) : ℕ :=
  1 + groverCount j

/-- `o₀ = 1`. -/
@[simp] theorem stepOracleCost_zero : stepOracleCost 0 = 1 := by
  rfl

/-- `o_{j+1} = 2^j`. -/
@[simp] theorem stepOracleCost_succ (j : ℕ) : stepOracleCost (j + 1) = 2 ^ j := by
  have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  simp only [stepOracleCost, groverCount_succ]
  omega

/-- Cumulative oracle calls `O_j = ∑_{l=0}^j o_l` through check `j` (Eq. (35)). -/
def cumOracleCost (j : ℕ) : ℕ :=
  ∑ l ∈ Finset.range (j + 1), stepOracleCost l

/-- Sum formula for `cumOracleCost`. -/
theorem cumOracleCost_eq_sum (j : ℕ) :
    cumOracleCost j = ∑ l ∈ Finset.range (j + 1), stepOracleCost l := by
  rfl

/-- Base case `O₀ = 1`. -/
@[simp] theorem cumOracleCost_zero : cumOracleCost 0 = 1 := by
  simp [cumOracleCost]

/-- Recurrence `O_{j+1} = O_j + o_{j+1}`. -/
theorem cumOracleCost_succ (j : ℕ) :
    cumOracleCost (j + 1) = cumOracleCost j + stepOracleCost (j + 1) := by
  simp [cumOracleCost, Finset.sum_range_succ]

/-- Truncated expected oracle calls `𝔼(O_j) = ∑_{l=0}^j O_l P_{S_l}` weighted by first-convergence
events through check `j` (Eq. (37)). -/
noncomputable def expectedConvergedQueries (θ : ℝ) (j : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (j + 1), (cumOracleCost l : ℝ) * firstSuccessProb θ l

/-- Sum formula for `expectedConvergedQueries`. -/
theorem expectedConvergedQueries_eq_sum (θ : ℝ) (j : ℕ) :
    expectedConvergedQueries θ j =
      ∑ l ∈ Finset.range (j + 1), (cumOracleCost l : ℝ) * firstSuccessProb θ l := by
  rfl

/-- Exact expected total oracle calls executed by Algorithm 1 through check `j`, including the
cost `O_j` paid on the non-converging branch of probability `∏_{m=0}^j cos²(2^m θ)`. -/
noncomputable def expectedTotalQueries (θ : ℝ) (j : ℕ) : ℝ :=
  expectedConvergedQueries θ j +
    (cumOracleCost j : ℝ) * ∏ m ∈ Finset.range (j + 1), Real.cos (checkAngle θ m) ^ 2

/-- Sum decomposition of `expectedTotalQueries`. -/
theorem expectedTotalQueries_eq_add (θ : ℝ) (j : ℕ) :
    expectedTotalQueries θ j =
      expectedConvergedQueries θ j +
        (cumOracleCost j : ℝ) * ∏ m ∈ Finset.range (j + 1), Real.cos (checkAngle θ m) ^ 2 := by
  rfl

end ScheduleAndProbabilities

section AlgorithmSemantics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Subnormalized state `Ψ̃_j` of the ancilla-data system entering check `j` of Algorithm 1
(`alg: FPS`) conditional on checks `0, ..., j - 1` all yielding ancilla outcome `|0_a⟩`.
Its squared norm `‖Ψ̃_j‖²` is the exact survival probability before check `j`. -/
noncomputable def algoUnconvergedState (P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (x₀ : ι) (S : Finset ι) : ℕ → EuclideanSpace ℂ (Bool × ι)
  | 0 => prodState (ket false) (P (ket x₀))
  | j + 1 =>
    let amplified := (dataLift (groverOp P x₀ S))^[groverCount j] (algoUnconvergedState P x₀ S j)
    ancillaProj false (fixedPointOp P x₀ S amplified)

/-- Initial state entering check `0` is `|0_a⟩ ⊗ P̂|x₀⟩`. -/
@[simp] theorem algoUnconvergedState_zero (P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (x₀ : ι) (S : Finset ι) :
    algoUnconvergedState P x₀ S 0 = prodState (ket false) (P (ket x₀)) := by
  rfl

/-- State immediately before applying `F̂` at check `j`, after `g_j` Grover iterations. -/
noncomputable def algoBeforeCheckState (P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (x₀ : ι) (S : Finset ι) (j : ℕ) : EuclideanSpace ℂ (Bool × ι) :=
  (dataLift (groverOp P x₀ S))^[groverCount j] (algoUnconvergedState P x₀ S j)

/-- Characterization of `algoBeforeCheckState` via iterated Grover amplification. -/
theorem algoBeforeCheckState_eq_iterate (P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (x₀ : ι) (S : Finset ι) (j : ℕ) :
    algoBeforeCheckState P x₀ S j =
      (dataLift (groverOp P x₀ S))^[groverCount j] (algoUnconvergedState P x₀ S j) := by
  rfl

/-- State immediately after applying `F̂` at check `j`, before measuring ancilla `a`. -/
noncomputable def algoPostFixedPointState (P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (x₀ : ι) (S : Finset ι) (j : ℕ) : EuclideanSpace ℂ (Bool × ι) :=
  fixedPointOp P x₀ S (algoBeforeCheckState P x₀ S j)

/-- Characterization of `algoPostFixedPointState`. -/
theorem algoPostFixedPointState_eq_apply (P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (x₀ : ι) (S : Finset ι) (j : ℕ) :
    algoPostFixedPointState P x₀ S j = fixedPointOp P x₀ S (algoBeforeCheckState P x₀ S j) := by
  rfl

/-- Subnormalized success branch `Π₁ F̂ (I_a ⊗ Ĝ)^{g_j} Ψ̃_j` corresponding to measuring `|1_a⟩`
at check `j`. -/
noncomputable def algoSuccessBranch (P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (x₀ : ι) (S : Finset ι) (j : ℕ) : EuclideanSpace ℂ (Bool × ι) :=
  ancillaProj true (algoPostFixedPointState P x₀ S j)

/-- Characterization of `algoSuccessBranch`. -/
theorem algoSuccessBranch_eq_proj (P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (x₀ : ι) (S : Finset ι) (j : ℕ) :
    algoSuccessBranch P x₀ S j = ancillaProj true (algoPostFixedPointState P x₀ S j) := by
  rfl

/-- Unconverged state recurrence in terms of `algoPostFixedPointState`. -/
theorem algoUnconvergedState_succ (P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (x₀ : ι) (S : Finset ι) (j : ℕ) :
    algoUnconvergedState P x₀ S (j + 1) =
      ancillaProj false (algoPostFixedPointState P x₀ S j) := by
  rfl

/-- Exact quantum probability of first converging at check `j` in Algorithm 1. -/
noncomputable def algoFirstSuccessProb (P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (x₀ : ι) (S : Finset ι) (j : ℕ) : ℝ :=
  ‖algoSuccessBranch P x₀ S j‖ ^ 2

/-- Characterization of `algoFirstSuccessProb` as squared branch norm. -/
theorem algoFirstSuccessProb_eq_norm_sq (P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (x₀ : ι) (S : Finset ι) (j : ℕ) :
    algoFirstSuccessProb P x₀ S j = ‖algoSuccessBranch P x₀ S j‖ ^ 2 := by
  rfl

/-- Exact quantum cumulative probability of converging by check `j` in Algorithm 1. -/
noncomputable def algoCumSuccessProb (P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (x₀ : ι) (S : Finset ι) (j : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (j + 1), algoFirstSuccessProb P x₀ S l

/-- Sum characterization of `algoCumSuccessProb`. -/
theorem algoCumSuccessProb_eq_sum (P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (x₀ : ι) (S : Finset ι) (j : ℕ) :
    algoCumSuccessProb P x₀ S j = ∑ l ∈ Finset.range (j + 1), algoFirstSuccessProb P x₀ S l := by
  rfl

/-- Exact quantum expected number of oracle calls executed by Algorithm 1 through check `j`. -/
noncomputable def algoExpectedQueries (P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (x₀ : ι) (S : Finset ι) (j : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (j + 1), (cumOracleCost l : ℝ) * algoFirstSuccessProb P x₀ S l +
    (cumOracleCost j : ℝ) * ‖algoUnconvergedState P x₀ S (j + 1)‖ ^ 2

/-- Sum characterization of `algoExpectedQueries`. -/
theorem algoExpectedQueries_eq_sum (P : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (x₀ : ι) (S : Finset ι) (j : ℕ) :
    algoExpectedQueries P x₀ S j =
      ∑ l ∈ Finset.range (j + 1), (cumOracleCost l : ℝ) * algoFirstSuccessProb P x₀ S l +
        (cumOracleCost j : ℝ) * ‖algoUnconvergedState P x₀ S (j + 1)‖ ^ 2 := by
  rfl

end AlgorithmSemantics

end Papers.arxiv_2608_29839
