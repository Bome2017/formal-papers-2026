module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzam Nosrati, Nicolás Borrajo, Antonio
   Fernández Anta, Vincenzo Mancuso, "Variational Approach for Uniform Quantum Permutation
   Generators", arXiv:2606.10230, https://arxiv.org/abs/2606.10230. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_10230/README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2606_10230.Defs
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PCS Quantum Circuit Unitary, Channel Bridge, and Cost Functions (`arXiv:2606.10230`)

Formalizes the quantum-circuit unitary semantics and variational cost functions of Section 4
of Nosrati, Borrajo, Fernández Anta, and Mancuso,
*"Variational Approach for Uniform Quantum Permutation Generators"* (`arXiv:2606.10230`):

- Control-register preparation `controlPrepMatrix θ = ⨂_k \hat{R}_y(θ_k)` and controlled-SWAP
  circuit unitary `pcsCircuitUnitary gates θ` (`main.tex:167-188`).
- Induced quantum channel `pcsChannel gates θ ρ = Tr_a(𝒰_Θ (ρ ⊗ |0⟩⟨0|_a) 𝒰_Θ†)` and exact
  random-unitary decomposition `pcsChannel_eq_sum_permMatrix` (`main.tex:134-138, 205`).
- Bridge theorems `generatesUniformPermSuperposition_of_uniform` and
  `orthonormal_fiberAncilla_of_uniform` linking exact uniformity of `pcsPermProb` to
  Definition 1 with orthonormal ancillary states and exact
  equality `ℰ_Θ = ℳ`.
- Trace-distance channel cost `channelCost` (`\label{eq:costfunction}`, `main.tex:206-217`)
  and Frobenius projection loss `projLoss` (`main.tex:219-225`), together with exact-zero
  and strict-positivity characterizations (`channelCost_eq_zero_iff`, `projLoss_eq_zero_iff`,
  `projLoss_regularRep_eq`, `channelCost_pos_of_not_uniform`).

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_10230

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder

/-! ### Control register preparation and PCS circuit unitary -/

/-- Product amplitude `∏ k, (if b k then sin(θ_k / 2) else cos(θ_k / 2))` of control basis
state `|b⟩` after preparing `m` ancilla qubits with `\hat{R}_y(θ_k)|0⟩` (`main.tex:167-173`). -/
noncomputable def controlAmp {m : ℕ} (θ : Fin m → ℝ) (b : Fin m → Bool) : ℂ :=
  ∏ k : Fin m, if b k then (Real.sin (θ k / 2) : ℂ) else (Real.cos (θ k / 2) : ℂ)

/-- Ancillary control state `⨂_k \hat{R}_y(θ_k)|0⟩` on `m` qubits. -/
noncomputable def preparedControlState {m : ℕ} (θ : Fin m → ℝ) :
    EuclideanSpace ℂ (Fin m → Bool) :=
  WithLp.toLp 2 (controlAmp θ)

/-- Squared modulus of `controlAmp θ b` equals the product of Bernoulli swap probabilities. -/
theorem norm_sq_controlAmp {m : ℕ} (θ : Fin m → ℝ) (b : Fin m → Bool) :
    ‖controlAmp θ b‖ ^ 2 =
      ∏ k : Fin m, if b k then swapProbOfAngle (θ k) else 1 - swapProbOfAngle (θ k) := by
  unfold controlAmp
  rw [norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun k _ => ?_
  cases b k
  · simp only [Bool.false_eq_true, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      one_sub_swapProbOfAngle]
  · simp only [↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs, swapProbOfAngle_eq]

/-- `preparedControlState θ` is a unit vector. -/
theorem norm_preparedControlState {m : ℕ} (θ : Fin m → ℝ) :
    ‖preparedControlState θ‖ = 1 := by
  have hsq : ‖preparedControlState θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ b, ‖(preparedControlState θ).ofLp b‖ ^ 2 =
        ∏ k : Fin m, if b k then swapProbOfAngle (θ k) else 1 - swapProbOfAngle (θ k) :=
      fun b => norm_sq_controlAmp θ b
    simp_rw [hcoord]
    rw [← Fintype.prod_sum (fun k (b : Bool) =>
      if b then swapProbOfAngle (θ k) else 1 - swapProbOfAngle (θ k))]
    exact Finset.prod_eq_one fun k _ => by simp
  nlinarith [norm_nonneg (preparedControlState θ)]

/-- The `m`-qubit tensor product unitary `⨂_k \hat{R}_y(θ_k)` on `Fin m → Bool`. -/
noncomputable def controlPrepMatrix {m : ℕ} (θ : Fin m → ℝ) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  Matrix.of fun b c => ∏ k : Fin m, rotationY (θ k) (b k) (c k)

/-- `controlPrepMatrix θ` is unitary. -/
theorem controlPrepMatrix_mem_unitaryGroup {m : ℕ} (θ : Fin m → ℝ) :
    controlPrepMatrix θ ∈ unitaryGroup (Fin m → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext b c
  simp only [Matrix.mul_apply, controlPrepMatrix, Matrix.of_apply, conjTranspose_apply,
    Matrix.one_apply]
  have hprod : ∀ d : Fin m → Bool,
      (∏ k : Fin m, rotationY (θ k) (b k) (d k)) *
        star (∏ k : Fin m, rotationY (θ k) (c k) (d k)) =
      ∏ k : Fin m, rotationY (θ k) (b k) (d k) * star (rotationY (θ k) (c k) (d k)) := by
    intro d
    rw [star_prod, ← Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun k d =>
    rotationY (θ k) (b k) d * star (rotationY (θ k) (c k) d))]
  have hentry : ∀ k : Fin m,
      (∑ d : Bool, rotationY (θ k) (b k) d * star (rotationY (θ k) (c k) d)) =
        if b k = c k then 1 else 0 := by
    intro k
    have hu := Matrix.mem_unitaryGroup_iff.mp (rotationY_mem_unitaryGroup (θ k))
    rw [Matrix.star_eq_conjTranspose] at hu
    have hbc := congrFun (congrFun hu (b k)) (c k)
    simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using hbc
  simp_rw [hentry]
  by_cases h : b = c
  · subst h; simp
  · rw [ite_eq_right (fun h' => absurd h' h)]
    obtain ⟨k, hk⟩ : ∃ k, b k ≠ c k := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right (fun h' => absurd h' hk))

/-- `controlPrepMatrix θ` maps `|0⟩_a` to `preparedControlState θ`. -/
theorem controlPrepMatrix_mulVec_ket_zero {m : ℕ} (θ : Fin m → ℝ) :
    controlPrepMatrix θ *ᵥ (ket (fun _ : Fin m => false)).ofLp =
      (preparedControlState θ).ofLp := by
  ext b
  simp only [mulVec, dotProduct, controlPrepMatrix, Matrix.of_apply, ket_apply,
    preparedControlState, controlAmp]
  rw [Finset.sum_eq_single (fun _ : Fin m => false)]
  · simp only [↓reduceIte, mul_one]
    refine Finset.prod_congr rfl fun k _ => ?_
    cases b k <;> simp [rotationY_apply]
  · intro c _ hc
    simp [hc]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Controlled-permutation unitary on `(Fin n → ι) × (Fin m → Bool)` applying
`evalGateList gates b` conditioned on the control basis string `b` (`main.tex:167-188`). -/
noncomputable def controlledGateListMatrix {n : ℕ} {ι : Type*} [DecidableEq ι]
    (gates : List (Fin n × Fin n)) :
    Matrix ((Fin n → ι) × (Fin gates.length → Bool))
      ((Fin n → ι) × (Fin gates.length → Bool)) ℂ :=
  Matrix.of fun p q =>
    if p.2 = q.2 then permMatrix (evalGateList gates p.2) p.1 q.1 else 0

/-- `controlledGateListMatrix` is unitary. -/
theorem controlledGateListMatrix_mem_unitaryGroup {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (gates : List (Fin n × Fin n)) :
    controlledGateListMatrix (ι := ι) gates ∈
      unitaryGroup ((Fin n → ι) × (Fin gates.length → Bool)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext ⟨x, b⟩ ⟨y, c⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, controlledGateListMatrix, Matrix.of_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  by_cases hbc : b = c
  · subst hbc
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single b]
    · simp only [↓reduceIte]
      have hu := Matrix.mem_unitaryGroup_iff.mp
        (permMatrix_mem_unitaryGroup (ι := ι) (evalGateList gates b))
      rw [Matrix.star_eq_conjTranspose] at hu
      have hxy := congrFun (congrFun hu x) y
      simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
        and_true] using hxy
    · intro d _ hd
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [ite_eq_right (fun h => absurd h.symm hd), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right (fun h => absurd (congrArg Prod.snd h) hbc)]
    refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun d _ => ?_
    by_cases hbd : b = d
    · subst hbd
      simp only [↓reduceIte]
      rw [ite_eq_right (fun h => absurd h.symm hbc), star_zero, mul_zero]
    · rw [ite_eq_right (fun h => absurd h hbd), zero_mul]

/-- Full PCS quantum circuit unitary
`\hat{𝒰}_Θ = C_{\mathrm{gates}} (I ⊗ \bigotimes_k \hat{R}_y(θ_k))`
acting on `(Fin n → ι) × (Fin gates.length → Bool)` (`main.tex:167-188`). -/
noncomputable def pcsCircuitUnitary {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (gates : List (Fin n × Fin n)) (θ : Fin gates.length → ℝ) :
    Matrix ((Fin n → ι) × (Fin gates.length → Bool))
      ((Fin n → ι) × (Fin gates.length → Bool)) ℂ :=
  controlledGateListMatrix (ι := ι) gates *
    ((1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) ⊗ₖ controlPrepMatrix θ)

/-- `pcsCircuitUnitary` is unitary. -/
theorem pcsCircuitUnitary_mem_unitaryGroup {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (gates : List (Fin n × Fin n)) (θ : Fin gates.length → ℝ) :
    pcsCircuitUnitary (ι := ι) gates θ ∈
      unitaryGroup ((Fin n → ι) × (Fin gates.length → Bool)) ℂ := by
  have hprep : ((1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) ⊗ₖ controlPrepMatrix θ) ∈
      unitaryGroup ((Fin n → ι) × (Fin gates.length → Bool)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have hc := Matrix.mem_unitaryGroup_iff.mp (controlPrepMatrix_mem_unitaryGroup θ)
    rw [Matrix.star_eq_conjTranspose] at hc
    rw [hc, Matrix.one_kronecker_one]
  exact Submonoid.mul_mem _ (controlledGateListMatrix_mem_unitaryGroup gates) hprep

/-- The quantum channel `ℰ_Θ(ρ) = Tr_a(𝒰_Θ (ρ ⊗ |0⟩⟨0|_a) 𝒰_Θ†)` induced by a PCS circuit
(`main.tex:205-206`). -/
noncomputable def pcsChannel {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (gates : List (Fin n × Fin n)) (θ : Fin gates.length → ℝ)
    (ρ : Matrix (Fin n → ι) (Fin n → ι) ℂ) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  partialTraceRight
    (pcsCircuitUnitary gates θ *
      (ρ ⊗ₖ pureState (ket (fun _ : Fin gates.length => false))) *
      (pcsCircuitUnitary gates θ)ᴴ)

/-- Exact decomposition of the PCS quantum channel as a random-unitary mixture weighted by
`pcsPermProb` (`main.tex:134-138, 205`). -/
theorem pcsChannel_eq_sum_permMatrix {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (gates : List (Fin n × Fin n)) (θ : Fin gates.length → ℝ)
    (ρ : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    pcsChannel gates θ ρ =
      ∑ π : Equiv.Perm (Fin n),
        (pcsPermProb gates (fun k => swapProbOfAngle (θ k)) π : ℂ) •
          (permMatrix π * ρ * (permMatrix π)ᴴ) := by
  unfold pcsChannel pcsCircuitUnitary
  have hprep : ((1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) ⊗ₖ controlPrepMatrix θ) *
      (ρ ⊗ₖ pureState (ket (fun _ : Fin gates.length => false))) *
      ((1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) ⊗ₖ controlPrepMatrix θ)ᴴ =
      ρ ⊗ₖ pureState (preparedControlState θ) := by
    rw [Matrix.conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      conj_pureState_eq_pureState_mulVec, controlPrepMatrix_mulVec_ket_zero]
  have hconj : controlledGateListMatrix (ι := ι) gates *
      ((1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) ⊗ₖ controlPrepMatrix θ) *
      (ρ ⊗ₖ pureState (ket (fun _ : Fin gates.length => false))) *
      (controlledGateListMatrix (ι := ι) gates *
        ((1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) ⊗ₖ controlPrepMatrix θ))ᴴ =
      controlledGateListMatrix (ι := ι) gates *
        (ρ ⊗ₖ pureState (preparedControlState θ)) *
        (controlledGateListMatrix (ι := ι) gates)ᴴ := by
    rw [Matrix.conjTranspose_mul]
    calc
      _ = controlledGateListMatrix (ι := ι) gates *
            (((1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) ⊗ₖ controlPrepMatrix θ) *
              (ρ ⊗ₖ pureState (ket (fun _ : Fin gates.length => false))) *
              ((1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) ⊗ₖ controlPrepMatrix θ)ᴴ) *
            (controlledGateListMatrix (ι := ι) gates)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hprep]
  rw [hconj]
  ext x y
  simp only [partialTraceRight_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    controlledGateListMatrix, Matrix.of_apply, kroneckerMap_apply, conjTranspose_apply,
    pureState_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hstep : ∀ b : Fin gates.length → Bool,
      (∑ z : Fin n → ι, ∑ c : Fin gates.length → Bool,
        (∑ w : Fin n → ι, ∑ d : Fin gates.length → Bool,
          (if b = d then permMatrix (evalGateList gates b) x w else 0) *
            (ρ w z * ((preparedControlState θ).ofLp d *
              star ((preparedControlState θ).ofLp c)))) *
          star (if b = c then permMatrix (evalGateList gates b) y z else 0)) =
      (‖controlAmp θ b‖ ^ 2 : ℂ) *
        (permMatrix (ι := ι) (evalGateList gates b) * ρ *
          (permMatrix (ι := ι) (evalGateList gates b))ᴴ) x y := by
    intro b
    have hinner : ∀ z : Fin n → ι,
        (∑ c : Fin gates.length → Bool,
          (∑ w : Fin n → ι, ∑ d : Fin gates.length → Bool,
            (if b = d then permMatrix (evalGateList gates b) x w else 0) *
              (ρ w z * ((preparedControlState θ).ofLp d *
                star ((preparedControlState θ).ofLp c)))) *
            star (if b = c then permMatrix (evalGateList gates b) y z else 0)) =
        (∑ w : Fin n → ι, permMatrix (evalGateList gates b) x w *
          (ρ w z * (controlAmp θ b * star (controlAmp θ b)))) *
          star (permMatrix (evalGateList gates b) y z) := by
      intro z
      rw [Finset.sum_eq_single b]
      · simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_eq_single b]
        · simp [preparedControlState]
        · intro d _ hd; rw [ite_eq_right (fun h => absurd h.symm hd), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro c _ hc; rw [ite_eq_right (fun h => absurd h.symm hc), star_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    have hamp : controlAmp θ b * star (controlAmp θ b) = (‖controlAmp θ b‖ ^ 2 : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      norm_cast
    simp_rw [hamp, Matrix.mul_apply, conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  simp_rw [hstep]
  rw [← Finset.sum_fiberwise_of_maps_to (g := evalGateList gates) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [pcsPermProb_eq, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hev : evalGateList gates b = π := (Finset.mem_filter.mp hb).2
  rw [hev]
  have h1 : (‖controlAmp θ b‖ ^ 2 : ℂ) =
      ((∏ k : Fin gates.length,
        if b k then swapProbOfAngle (θ k) else 1 - swapProbOfAngle (θ k) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, norm_sq_controlAmp]
  rw [h1]
  simp only [Matrix.mul_apply, conjTranspose_apply]

/-- `pcsChannel` maps density matrices to density matrices. -/
theorem isDensityMatrix_pcsChannel {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (gates : List (Fin n × Fin n)) (θ : Fin gates.length → ℝ)
    {ρ : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (pcsChannel gates θ ρ) := by
  have h0 : IsDensityMatrix (pureState (ket (fun _ : Fin gates.length => false))) :=
    isDensityMatrix_pureState (norm_ket _)
  have hk : IsDensityMatrix (ρ ⊗ₖ pureState (ket (fun _ : Fin gates.length => false))) :=
    ⟨hρ.posSemidef.kronecker h0.posSemidef, by
      rw [trace_kronecker, hρ.trace_eq_one, h0.trace_eq_one, mul_one]⟩
  exact (hk.conj_unitary (pcsCircuitUnitary_mem_unitaryGroup gates θ)).partialTraceRight

/-- Action of `pcsCircuitUnitary` on `|ψ⟩ ⊗ |0⟩_a`: decomposes over permutation fibers with
pairwise orthogonal ancillary states `φ_π` (`main.tex:120-130`). -/
theorem pcsCircuitUnitary_mulVec_prodState {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (gates : List (Fin n × Fin n)) (θ : Fin gates.length → ℝ)
    (ψ : Fin n → EuclideanSpace ℂ ι) :
    pcsCircuitUnitary gates θ *ᵥ
        (prodState (tensorProductState ψ) (ket (fun _ : Fin gates.length => false))).ofLp =
      (∑ π : Equiv.Perm (Fin n),
        prodState (tensorProductState (fun i => ψ (π⁻¹ i)))
          (WithLp.toLp 2 fun b =>
            if evalGateList gates b = π then controlAmp θ b else 0)).ofLp := by
  unfold pcsCircuitUnitary
  rw [← Matrix.mulVec_mulVec, kronecker_mulVec_prodState, Matrix.one_mulVec,
    controlPrepMatrix_mulVec_ket_zero]
  ext ⟨x, b⟩
  simp only [mulVec, dotProduct, controlledGateListMatrix, Matrix.of_apply, Fintype.sum_prod_type,
    WithLp.ofLp_sum, Finset.sum_apply, prodState_apply]
  have hlhs : ∑ y : Fin n → ι, ∑ c : Fin gates.length → Bool,
      (if b = c then permMatrix (evalGateList gates b) x y else 0) *
        ((tensorProductState ψ).ofLp y * (preparedControlState θ).ofLp c) =
      (permMatrix (evalGateList gates b) *ᵥ (tensorProductState ψ).ofLp) x *
        controlAmp θ b := by
    have h1 : ∀ y : Fin n → ι,
        ∑ c : Fin gates.length → Bool,
          (if b = c then permMatrix (evalGateList gates b) x y else 0) *
            ((tensorProductState ψ).ofLp y * (preparedControlState θ).ofLp c) =
        permMatrix (evalGateList gates b) x y *
          ((tensorProductState ψ).ofLp y * controlAmp θ b) := by
      intro y
      rw [Finset.sum_eq_single b]
      · simp [preparedControlState]
      · intro c _ hc; rw [ite_eq_right (fun h => absurd h.symm hc), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [h1, mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hlhs, permMatrix_mulVec_tensorProductState]
  rw [Finset.sum_eq_single (evalGateList gates b)]
  · simp
  · intro π _ hπ; rw [ite_eq_right (fun h => absurd h.symm hπ), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The ancillary fiber states associated with a uniform PCS circuit are orthonormal. -/
theorem orthonormal_fiberAncilla_of_uniform {n : ℕ}
    (gates : List (Fin n × Fin n)) (θ : Fin gates.length → ℝ)
    (hunif : ∀ π : Equiv.Perm (Fin n),
      pcsPermProb gates (fun k => swapProbOfAngle (θ k)) π = (Nat.factorial n : ℝ)⁻¹) :
    Orthonormal ℂ (fun π : Equiv.Perm (Fin n) =>
      ((Real.sqrt (Nat.factorial n : ℝ) : ℂ)) •
        WithLp.toLp 2 fun b : Fin gates.length → Bool =>
          if evalGateList gates b = π then controlAmp θ b else 0) := by
  rw [orthonormal_iff_ite]
  intro π σ
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Pi.star_apply, star_mul']
  have hs : star (Real.sqrt (Nat.factorial n : ℝ) : ℂ) *
      (Real.sqrt (Nat.factorial n : ℝ) : ℂ) = (Nat.factorial n : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  by_cases h : π = σ
  · subst h
    have hsum : ∑ b : Fin gates.length → Bool,
        ((Real.sqrt (Nat.factorial n : ℝ) : ℂ) *
            if evalGateList gates b = π then controlAmp θ b else 0) *
          (star (Real.sqrt (Nat.factorial n : ℝ) : ℂ) *
            star (if evalGateList gates b = π then controlAmp θ b else 0)) =
        (Nat.factorial n : ℂ) *
          ∑ b ∈ Finset.univ.filter (fun b => evalGateList gates b = π),
            ((‖controlAmp θ b‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : evalGateList gates b = π
      · simp only [hb, ↓reduceIte]
        have hamp : controlAmp θ b * star (controlAmp θ b) = ((‖controlAmp θ b‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        calc
          ((Real.sqrt (Nat.factorial n : ℝ) : ℂ) * controlAmp θ b) *
              (star (Real.sqrt (Nat.factorial n : ℝ) : ℂ) * star (controlAmp θ b))
            = (star (Real.sqrt (Nat.factorial n : ℝ) : ℂ) *
                (Real.sqrt (Nat.factorial n : ℝ) : ℂ)) *
                (controlAmp θ b * star (controlAmp θ b)) := by ring
          _ = (Nat.factorial n : ℂ) * ((‖controlAmp θ b‖ ^ 2 : ℝ) : ℂ) := by rw [hs, hamp]
      · simp [hb]
    simp only [↓reduceIte]
    rw [hsum]
    have hprob : (∑ b ∈ Finset.univ.filter (fun b => evalGateList gates b = π),
        ((‖controlAmp θ b‖ ^ 2 : ℝ) : ℂ)) = (Nat.factorial n : ℂ)⁻¹ := by
      have hp := hunif π
      rw [pcsPermProb_eq] at hp
      have hcast : (∑ b ∈ Finset.univ.filter (fun b => evalGateList gates b = π),
          ‖controlAmp θ b‖ ^ 2) = (Nat.factorial n : ℝ)⁻¹ := by
        simpa only [norm_sq_controlAmp] using hp
      rw [← Complex.ofReal_sum, hcast, Complex.ofReal_inv, Complex.ofReal_natCast]
    rw [hprob, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  · rw [ite_eq_right (fun h' => absurd h' h)]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : evalGateList gates b = π
    · simp only [hb, h, ↓reduceIte, mul_zero, zero_mul]
    · simp only [hb, ↓reduceIte, star_zero, mul_zero]

/-- **Bridge Theorem**: whenever a PCS circuit induces the exact uniform distribution on `S_n`,
its circuit unitary satisfies **Definition 1** (`GeneratesUniformPermSuperposition`) with
explicitly orthonormal ancillary states `φ_π` (`main.tex:120-138, 217`). -/
theorem generatesUniformPermSuperposition_of_uniform {n : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (gates : List (Fin n × Fin n)) (θ : Fin gates.length → ℝ)
    (hunif : ∀ π : Equiv.Perm (Fin n),
      pcsPermProb gates (fun k => swapProbOfAngle (θ k)) π = (Nat.factorial n : ℝ)⁻¹)
    (ψ : Fin n → EuclideanSpace ℂ ι) :
    GeneratesUniformPermSuperposition (pcsCircuitUnitary gates θ)
      (ket (fun _ : Fin gates.length => false)) ψ := by
  rw [generatesUniformPermSuperposition_iff]
  refine ⟨pcsCircuitUnitary_mem_unitaryGroup gates θ, ?_⟩
  let s : ℂ := (Real.sqrt (Nat.factorial n : ℝ) : ℂ)
  let φ : Equiv.Perm (Fin n) → EuclideanSpace ℂ (Fin gates.length → Bool) := fun π =>
    s • WithLp.toLp 2 fun b => if evalGateList gates b = π then controlAmp θ b else 0
  refine ⟨φ, orthonormal_fiberAncilla_of_uniform gates θ hunif, ?_⟩
  rw [pcsCircuitUnitary_mulVec_prodState]
  have hs_ne : s ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))))
  ext ⟨x, b⟩
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply,
    prodState_apply, smul_eq_mul, φ]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  change _ = s⁻¹ * (_ * (s * _))
  rw [← mul_assoc, mul_comm s⁻¹, mul_assoc, ← mul_assoc s⁻¹, inv_mul_cancel₀ hs_ne, one_mul]

/-- Exact equality `ℰ_Θ = ℳ` when `pcsPermProb` is uniform (`main.tex:217`). -/
theorem pcsChannel_eq_uniformPermChannel_of_uniform {n : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (gates : List (Fin n × Fin n)) (θ : Fin gates.length → ℝ)
    (hunif : ∀ π : Equiv.Perm (Fin n),
      pcsPermProb gates (fun k => swapProbOfAngle (θ k)) π = (Nat.factorial n : ℝ)⁻¹)
    (ρ : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    pcsChannel gates θ ρ = uniformPermChannel ρ := by
  rw [pcsChannel_eq_sum_permMatrix, uniformPermChannel_eq]
  simp_rw [hunif, Complex.ofReal_inv, Complex.ofReal_natCast, ← Finset.smul_sum]

/-! ### Section 4(iii): Channel cost function `ℒ(Θ)` and Frobenius projection loss `ℒ_proj(Θ)` -/

/-- Worst-case trace-distance channel cost function
`ℒ(Θ) = (1/2) sup_{ρ₀} ‖ℰ_Θ(ρ₀) - ℳ(ρ₀)‖₁` (`\label{eq:costfunction}`, `main.tex:206-217`),
using `Cslib.Quantum.traceDistance` (which carries the `1/2` factor). -/
noncomputable def channelCost {n : ℕ} (ι : Type*) [Fintype ι] [DecidableEq ι]
    (gates : List (Fin n × Fin n)) (θ : Fin gates.length → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ ρ : Matrix (Fin n → ι) (Fin n → ι) ℂ,
    IsDensityMatrix ρ ∧ r = traceDistance (pcsChannel gates θ ρ) (uniformPermChannel ρ) }

/-- The set of trace distances over density matrices is bounded above by `1`. -/
theorem bddAbove_channelCostSet {n : ℕ} (ι : Type*) [Fintype ι] [DecidableEq ι]
    (gates : List (Fin n × Fin n)) (θ : Fin gates.length → ℝ) :
    BddAbove { r : ℝ | ∃ ρ : Matrix (Fin n → ι) (Fin n → ι) ℂ,
      IsDensityMatrix ρ ∧ r = traceDistance (pcsChannel gates θ ρ) (uniformPermChannel ρ) } := by
  refine ⟨1, ?_⟩
  rintro r ⟨ρ, hρ, rfl⟩
  exact traceDistance_le_one (isDensityMatrix_pcsChannel gates θ hρ)
    (isDensityMatrix_uniformPermChannel hρ)

/-- Nonnegativity of `channelCost`. -/
theorem channelCost_nonneg {n : ℕ} (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (gates : List (Fin n × Fin n)) (θ : Fin gates.length → ℝ) :
    0 ≤ channelCost ι gates θ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let ρ₀ := pureState (ket (fun _ : Fin n => i₀))
  have hρ₀ : IsDensityMatrix ρ₀ := isDensityMatrix_pureState (norm_ket _)
  exact (traceDistance_nonneg _ _).trans
    (le_csSup (bddAbove_channelCostSet ι gates θ) ⟨ρ₀, hρ₀, rfl⟩)

/-- `channelCost = 0` iff `ℰ_Θ(ρ) = ℳ(ρ)` for all density matrices `ρ` (`main.tex:217`). -/
theorem channelCost_eq_zero_iff {n : ℕ} (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (gates : List (Fin n × Fin n)) (θ : Fin gates.length → ℝ) :
    channelCost ι gates θ = 0 ↔
      ∀ ρ : Matrix (Fin n → ι) (Fin n → ι) ℂ,
        IsDensityMatrix ρ → pcsChannel gates θ ρ = uniformPermChannel ρ := by
  constructor
  · intro hzero ρ hρ
    have hle : traceDistance (pcsChannel gates θ ρ) (uniformPermChannel ρ) ≤ 0 := by
      rw [← hzero]
      exact le_csSup (bddAbove_channelCostSet ι gates θ) ⟨ρ, hρ, rfl⟩
    have heq : traceDistance (pcsChannel gates θ ρ) (uniformPermChannel ρ) = 0 :=
      le_antisymm hle (traceDistance_nonneg _ _)
    exact (traceDistance_eq_zero_iff _ _).mp heq
  · intro hall
    refine le_antisymm ?_ (channelCost_nonneg ι gates θ)
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hne : { r : ℝ | ∃ ρ : Matrix (Fin n → ι) (Fin n → ι) ℂ,
        IsDensityMatrix ρ ∧
          r = traceDistance (pcsChannel gates θ ρ) (uniformPermChannel ρ) }.Nonempty :=
      ⟨_, pureState (ket (fun _ : Fin n => i₀)), isDensityMatrix_pureState (norm_ket _), rfl⟩
    refine csSup_le hne ?_
    rintro r ⟨ρ, hρ, rfl⟩
    rw [hall ρ hρ, traceDistance_self]

/-- When `pcsPermProb` is uniform, `channelCost = 0` (`main.tex:217`). -/
theorem channelCost_eq_zero_of_uniform {n : ℕ} (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (gates : List (Fin n × Fin n)) (θ : Fin gates.length → ℝ)
    (hunif : ∀ π : Equiv.Perm (Fin n),
      pcsPermProb gates (fun k => swapProbOfAngle (θ k)) π = (Nat.factorial n : ℝ)⁻¹) :
    channelCost ι gates θ = 0 :=
  (channelCost_eq_zero_iff ι gates θ).mpr fun ρ _ =>
    pcsChannel_eq_uniformPermChannel_of_uniform gates θ hunif ρ

/-- Symmetric projector `Π_sym = (1 / n!) ∑_{π ∈ S_n} U_π` in an arbitrary matrix representation
`U : Equiv.Perm (Fin n) → Matrix α α ℂ` (`main.tex:219`). -/
noncomputable def symProjector {n : ℕ} {α : Type*}
    (U : Equiv.Perm (Fin n) → Matrix α α ℂ) : Matrix α α ℂ :=
  ((Nat.factorial n : ℂ)⁻¹) • ∑ π : Equiv.Perm (Fin n), U π

/-- PCS-induced operator `P(Θ) = ∑_{π ∈ S_n} Pr_Θ[π] U_π` (`main.tex:219`). -/
noncomputable def pcsOperator {n : ℕ} {α : Type*}
    (U : Equiv.Perm (Fin n) → Matrix α α ℂ)
    (gates : List (Fin n × Fin n)) (θ : Fin gates.length → ℝ) : Matrix α α ℂ :=
  ∑ π : Equiv.Perm (Fin n), (pcsPermProb gates (fun k => swapProbOfAngle (θ k)) π : ℂ) • U π

/-- Squared Frobenius projection loss `ℒ_proj(Θ) = ‖Π_sym - P(Θ)‖_F²` (`main.tex:221-225`),
using Mathlib's `Matrix.Norms.Frobenius` norm. -/
noncomputable def projLoss {n : ℕ} {α : Type*} [Fintype α]
    (U : Equiv.Perm (Fin n) → Matrix α α ℂ)
    (gates : List (Fin n × Fin n)) (θ : Fin gates.length → ℝ) : ℝ :=
  let := Matrix.frobeniusSeminormedAddCommGroup (m := α) (n := α) (α := ℂ)
  ‖symProjector U - pcsOperator U gates θ‖ ^ 2

/-- `projLoss` is nonnegative. -/
theorem projLoss_nonneg {n : ℕ} {α : Type*} [Fintype α]
    (U : Equiv.Perm (Fin n) → Matrix α α ℂ)
    (gates : List (Fin n × Fin n)) (θ : Fin gates.length → ℝ) :
    0 ≤ projLoss U gates θ :=
  sq_nonneg _

/-- Exact characterization `ℒ_proj(Θ) = 0 ↔ P(Θ) = Π_sym` (`main.tex:225`). -/
theorem projLoss_eq_zero_iff {n : ℕ} {α : Type*} [Fintype α]
    (U : Equiv.Perm (Fin n) → Matrix α α ℂ)
    (gates : List (Fin n × Fin n)) (θ : Fin gates.length → ℝ) :
    projLoss U gates θ = 0 ↔ pcsOperator U gates θ = symProjector U := by
  let := Matrix.frobeniusNormedAddCommGroup (m := α) (n := α) (α := ℂ)
  change ‖symProjector U - pcsOperator U gates θ‖ ^ 2 = 0 ↔ _
  rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, eq_comm]

/-- When `pcsPermProb` is uniform, `projLoss U gates θ = 0` in every matrix representation `U`
(`main.tex:219-225`). -/
theorem projLoss_eq_zero_of_uniform {n : ℕ} {α : Type*} [Fintype α]
    (U : Equiv.Perm (Fin n) → Matrix α α ℂ)
    (gates : List (Fin n × Fin n)) (θ : Fin gates.length → ℝ)
    (hunif : ∀ π : Equiv.Perm (Fin n),
      pcsPermProb gates (fun k => swapProbOfAngle (θ k)) π = (Nat.factorial n : ℝ)⁻¹) :
    projLoss U gates θ = 0 := by
  rw [projLoss_eq_zero_iff]
  unfold pcsOperator symProjector
  simp_rw [hunif, Complex.ofReal_inv, Complex.ofReal_natCast, ← Finset.smul_sum]

/-- Left regular representation of `S_n` as permutation matrices on `ℂ^{S_n}`. -/
noncomputable def regularRepMatrix (n : ℕ) (π : Equiv.Perm (Fin n)) :
    Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) ℂ :=
  Matrix.of fun σ τ => if σ = π * τ then 1 else 0

/-- Exact formula for `projLoss` in the regular representation:
`ℒ_proj(Θ) = n! · ∑_{π ∈ S_n} (Pr_Θ[π] - 1 / n!)²` (`main.tex:219-225`). -/
theorem projLoss_regularRep_eq {n : ℕ}
    (gates : List (Fin n × Fin n)) (θ : Fin gates.length → ℝ) :
    projLoss (regularRepMatrix n) gates θ =
      (Nat.factorial n : ℝ) *
        ∑ π : Equiv.Perm (Fin n),
          ((Nat.factorial n : ℝ)⁻¹ -
            pcsPermProb gates (fun k => swapProbOfAngle (θ k)) π) ^ 2 := by
  let := Matrix.frobeniusSeminormedAddCommGroup
    (m := Equiv.Perm (Fin n)) (n := Equiv.Perm (Fin n)) (α := ℂ)
  change ‖symProjector (regularRepMatrix n) - pcsOperator (regularRepMatrix n) gates θ‖ ^ 2 = _
  rw [Matrix.frobenius_norm_def]
  have hsum_nn : 0 ≤ ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
      ‖(symProjector (regularRepMatrix n) - pcsOperator (regularRepMatrix n) gates θ) σ τ‖ ^
        (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hsum_nn]
  norm_num
  have hentry : ∀ σ τ : Equiv.Perm (Fin n),
      ‖symProjector (regularRepMatrix n) σ τ - pcsOperator (regularRepMatrix n) gates θ σ τ‖ ^ 2 =
        ((Nat.factorial n : ℝ)⁻¹ -
          pcsPermProb gates (fun k => swapProbOfAngle (θ k)) (σ * τ⁻¹)) ^ 2 := by
    intro σ τ
    have hval :
        symProjector (regularRepMatrix n) σ τ - pcsOperator (regularRepMatrix n) gates θ σ τ =
          (((Nat.factorial n : ℝ)⁻¹ -
            pcsPermProb gates (fun k => swapProbOfAngle (θ k)) (σ * τ⁻¹) : ℝ) : ℂ) := by
      simp only [symProjector, pcsOperator, Matrix.smul_apply, Matrix.sum_apply,
        regularRepMatrix, Matrix.of_apply, smul_eq_mul]
      have h1 : ∑ π : Equiv.Perm (Fin n), (if σ = π * τ then (1 : ℂ) else 0) = 1 := by
        rw [Finset.sum_eq_single (σ * τ⁻¹)]
        · simp
        · intro π _ hπ
          have hne : σ ≠ π * τ := fun heq => hπ (by rw [heq, mul_inv_cancel_right])
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : ∑ π : Equiv.Perm (Fin n),
          (pcsPermProb gates (fun k => swapProbOfAngle (θ k)) π : ℂ) *
            (if σ = π * τ then (1 : ℂ) else 0) =
          (pcsPermProb gates (fun k => swapProbOfAngle (θ k)) (σ * τ⁻¹) : ℂ) := by
        rw [Finset.sum_eq_single (σ * τ⁻¹)]
        · simp
        · intro π _ hπ
          have hne : σ ≠ π * τ := fun heq => hπ (by rw [heq, mul_inv_cancel_right])
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, mul_one, h2]
      push_cast
      rfl
    rw [hval, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsum_eq :
      (∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        ‖symProjector (regularRepMatrix n) σ τ -
          pcsOperator (regularRepMatrix n) gates θ σ τ‖ ^ 2) =
      ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        ((Nat.factorial n : ℝ)⁻¹ -
          pcsPermProb gates (fun k => swapProbOfAngle (θ k)) (σ * τ⁻¹)) ^ 2 :=
    Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => hentry σ τ
  rw [hsum_eq, Finset.sum_comm]
  have hreidx : ∀ τ : Equiv.Perm (Fin n),
      ∑ σ : Equiv.Perm (Fin n),
        ((Nat.factorial n : ℝ)⁻¹ -
          pcsPermProb gates (fun k => swapProbOfAngle (θ k)) (σ * τ⁻¹)) ^ 2 =
      ∑ π : Equiv.Perm (Fin n),
        ((Nat.factorial n : ℝ)⁻¹ -
          pcsPermProb gates (fun k => swapProbOfAngle (θ k)) π) ^ 2 := by
    intro τ
    exact Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ (fun _ => rfl)
  simp_rw [hreidx, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

/-- In the regular representation, `ℒ_proj(Θ) = 0` iff the induced distribution over `S_n` is
exactly uniform (`main.tex:225`). -/
theorem projLoss_regularRep_eq_zero_iff {n : ℕ}
    (gates : List (Fin n × Fin n)) (θ : Fin gates.length → ℝ) :
    projLoss (regularRepMatrix n) gates θ = 0 ↔
      ∀ π : Equiv.Perm (Fin n),
        pcsPermProb gates (fun k => swapProbOfAngle (θ k)) π = (Nat.factorial n : ℝ)⁻¹ := by
  rw [projLoss_regularRep_eq]
  have hfac : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [mul_eq_zero, or_iff_right hfac,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  constructor
  · intro h π
    have h0 := sq_eq_zero_iff.mp (h π (Finset.mem_univ π))
    linarith
  · intro h π _
    rw [h π, sub_self, zero_pow two_ne_zero]

/-- On `ℋ^{⊗ n}` with `n ≤ |ι|`, the permutation matrices `{ U_π }` are distinguishable on a
product state of distinct basis states, so `channelCost > 0` whenever `pcsPermProb` is not
uniform (`main.tex:217`). -/
theorem channelCost_pos_of_not_uniform {n : ℕ} (ι : Type*) [Fintype ι] [DecidableEq ι]
    (e : Fin n ↪ ι)
    (gates : List (Fin n × Fin n)) (θ : Fin gates.length → ℝ)
    (hnu : ¬ ∀ π : Equiv.Perm (Fin n),
      pcsPermProb gates (fun k => swapProbOfAngle (θ k)) π = (Nat.factorial n : ℝ)⁻¹) :
    0 < channelCost ι gates θ := by
  have : Nonempty ι := by
    by_cases hn : n = 0
    · exfalso
      apply hnu
      intro π
      have h1 := sum_pcsPermProb gates (fun k => swapProbOfAngle (θ k))
      have huniq : ∀ σ : Equiv.Perm (Fin n), σ = π := fun σ => by
        ext i; exact Fin.elim0 (hn ▸ i)
      rw [Finset.sum_eq_single π (fun σ _ hσ => absurd (huniq σ) hσ)
        (fun h => absurd (Finset.mem_univ _) h)] at h1
      subst hn
      simpa using h1
    · exact ⟨e ⟨0, Nat.pos_of_ne_zero hn⟩⟩
  refine lt_of_le_of_ne (channelCost_nonneg ι gates θ) ?_
  intro hzero
  have hall := (channelCost_eq_zero_iff ι gates θ).mp hzero.symm
  let ψ : Fin n → EuclideanSpace ℂ ι := fun i => ket (e i)
  have hψ : ‖tensorProductState ψ‖ = 1 :=
    norm_tensorProductState ψ (fun i => norm_ket (e i))
  have heq := hall (pureState (tensorProductState ψ)) (isDensityMatrix_pureState hψ)
  rw [pcsChannel_eq_sum_permMatrix, uniformPermChannel_eq] at heq
  apply hnu
  intro π₀
  let idx : Fin n → ι := fun i => e (π₀⁻¹ i)
  have hdiag := congrFun (congrFun heq idx) idx
  have hperm_diag : ∀ π : Equiv.Perm (Fin n),
      (permMatrix (ι := ι) π * pureState (tensorProductState ψ) *
        (permMatrix (ι := ι) π)ᴴ) idx idx =
        if π = π₀ then 1 else 0 := by
    intro π
    rw [conj_pureState_eq_pureState_mulVec, permMatrix_mulVec_tensorProductState, pureState_apply,
      tensorProductState_apply]
    by_cases hπ : π = π₀
    · subst hπ
      simp only [↓reduceIte]
      have h1 : ∏ i : Fin n, (ψ (π⁻¹ i)).ofLp (idx i) = 1 :=
        Finset.prod_eq_one fun i _ => by simp [ψ, idx, ket_apply]
      rw [h1, star_one, mul_one]
    · rw [ite_eq_right (fun h => absurd h hπ)]
      obtain ⟨i, hi⟩ : ∃ i, π⁻¹ i ≠ π₀⁻¹ i := by
        by_contra h
        push Not at h
        exact hπ (inv_injective (Equiv.ext h))
      have hne : (Equiv.symm π₀) i ≠ (Equiv.symm π) i := hi.symm
      have h0 : ∏ j : Fin n, (ψ (π⁻¹ j)).ofLp (idx j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i)
          (by simp [ψ, idx, ket_apply, e.injective.eq_iff, hne])
      rw [h0, zero_mul]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hdiag
  simp_rw [hperm_diag] at hdiag
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hdiag
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv] at hdiag
  exact Complex.ofReal_injective hdiag

end Papers.arxiv_2606_10230
