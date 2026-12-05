module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar, Yusuf Tahir, "Dealing with
   locality in QAOA", arXiv:2606.14447, https://arxiv.org/abs/2606.14447. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
public import Papers.arxiv_2606_14447.LocalAlgebra
public import Papers.arxiv_2606_14447.QAOA

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

/-!
# Circuit Synthesis and Commutation Identities for `XX` and `XX+YY` Mixers

This module formalizes the single- and two-qubit gate synthesis identities, raising/lowering
representation, and adjacent-edge commutator formula of Section 3.1 of Mithilesh Kumar and
Yusuf Tahir, *"Dealing with locality in QAOA"* (`arXiv:2606.14447`, `main.tex:379-541`).

## Main definitions

* `sigmaPlusAt`, `sigmaMinusAt`: single-qubit raising and lowering operators `σ^± = (X ± iY)/2`.
* `phaseSMatrix`, `hadamardAt`, `phaseSAt`, `matchgateKMatrix`, `matchgateKAt`, `cnotAt`:
  single-qubit and two-qubit Clifford synthesis gates built on
  `Cslib.Quantum.Gate.{hadamardMatrix, cnotMatrix}`.
* `rxAt`, `ryAt`, `rzAt`, `rXX`, `rYY`, `rZZ`, `rXY`: single- and two-qubit Pauli rotations.

## Main results

* `xx_plus_yy_eq_raising_lowering`: `X_i X_j + Y_i Y_j = 2(σ_i^+ σ_j^- + σ_i^- σ_j^+)`.
* `rXX_eq_hadamard_conj_rZZ`, `rZZ_eq_cnot_rz_cnot`, `rXX_eq_two_cnot_decomp`,
  `rYY_eq_phase_hadamard_conj_rZZ`, `rYY_eq_two_cnot_decomp`, `rXY_eq_rXX_mul_rYY`.
* `two_cnot_ry_ry_ne_rXY` and `rXY_eq_two_cnot_rx_rz`: explicit counterexample to the literal
  `R_y ⊗ R_y` two-CNOT display (`main.tex:506-523`) and its exact `R_x ⊗ R_z` repair.
* `commutator_xy_adjacent_edges`: `[X_a X_b + Y_a Y_b, X_b X_c + Y_b Y_c] =
  2i(X_a Z_b Y_c - Y_a Z_b X_c)` (`main.tex:535-539`).
-/

public section

noncomputable section

open Complex Finset Matrix NormedSpace
open scoped BigOperators

namespace Papers.arxiv_2606_14447

section CnotBitAction

variable {V : Type*} [DecidableEq V]

/-- Classical bitstring action of `CNOT_{ij}`: flips bit `j` conditioned on bit `i`. -/
def cnotFlip (i j : V) (σ : V → Bool) : V → Bool :=
  Function.update σ j (σ j ^^ σ i)

/-- `cnotFlip i j` is an involution whenever `i ≠ j`. -/
theorem cnotFlip_involutive {i j : V} (hij : i ≠ j) (σ : V → Bool) :
    cnotFlip i j (cnotFlip i j σ) = σ := by
  ext w
  rcases eq_or_ne w j with rfl | hwj
  · simp [cnotFlip, hij]
  · simp [cnotFlip, hwj]

end CnotBitAction

section CircuitSynthesis

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Single-qubit raising operator `σ^+ = (1/2) (X + i Y)`. -/
def sigmaPlusAt (v : V) : QubitOp V :=
  (2 : ℂ)⁻¹ • (pauliXAt v + Complex.I • pauliYAt v)

/-- Single-qubit lowering operator `σ^- = (1/2) (X - i Y)`. -/
def sigmaMinusAt (v : V) : QubitOp V :=
  (2 : ℂ)⁻¹ • (pauliXAt v - Complex.I • pauliYAt v)

/-- Excitation-hopping identity `X_i X_j + Y_i Y_j = 2(σ_i^+ σ_j^- + σ_i^- σ_j^+)`
(`main.tex:163-165, 728-730`). -/
theorem xx_plus_yy_eq_raising_lowering (i j : V) :
    pauliXX i j + pauliYY i j =
      (2 : ℂ) • (sigmaPlusAt i * sigmaMinusAt j + sigmaMinusAt i * sigmaPlusAt j) := by
  rw [pauliXX_eq, pauliYY_eq]
  dsimp [sigmaPlusAt, sigmaMinusAt]
  simp only [add_mul, sub_mul, mul_add, mul_sub, mul_smul_comm, smul_mul_assoc, smul_smul]
  ext σ τ
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Single-qubit phase gate `S = diag(1, i)` (`main.tex:464, 523`). -/
def phaseSMatrix : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b ↦ if b then Complex.I else 1

/-- `phaseSMatrix` is unitary. -/
theorem phaseSMatrix_mem_unitaryGroup : phaseSMatrix ∈ unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext b c
  cases b <;> cases c <;> simp [phaseSMatrix, Matrix.mul_apply, star_eq_conjTranspose]

/-- Single-qubit Hadamard gate at site `v`, built on `Cslib.Quantum.Gate.hadamardMatrix`. -/
def hadamardAt (v : V) : QubitOp V :=
  siteOp v Cslib.Quantum.Gate.hadamardMatrix

/-- Single-qubit phase gate `S_v` at site `v`. -/
def phaseSAt (v : V) : QubitOp V :=
  siteOp v phaseSMatrix

/-- `H * H = 1` for `Cslib.Quantum.Gate.hadamardMatrix`. -/
theorem hadamardMatrix_mul_self :
    Cslib.Quantum.Gate.hadamardMatrix * Cslib.Quantum.Gate.hadamardMatrix = 1 := by
  have h := (Matrix.mem_unitaryGroup_iff).1 Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup
  rwa [Cslib.Quantum.Gate.star_hadamardMatrix] at h

/-- `H Z H = X` on a single qubit. -/
theorem hadamard_conj_pauliZ :
    Cslib.Quantum.Gate.hadamardMatrix * Cslib.Quantum.pauliZ *
      Cslib.Quantum.Gate.hadamardMatrix = Cslib.Quantum.pauliX := by
  have h2 : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  ext b c
  cases b <;> cases c <;>
    simp [Cslib.Quantum.Gate.hadamardMatrix, Matrix.mul_apply] <;>
    linear_combination (2 : ℂ) * h2

/-- `Y = S H Z H S†` (`main.tex:466`). -/
theorem pauliY_eq_phase_hadamard_conj_pauliZ :
    Cslib.Quantum.pauliY =
      phaseSMatrix * Cslib.Quantum.Gate.hadamardMatrix * Cslib.Quantum.pauliZ *
        Cslib.Quantum.Gate.hadamardMatrix * phaseSMatrixᴴ := by
  have h1 : phaseSMatrix * Cslib.Quantum.pauliX * phaseSMatrixᴴ = Cslib.Quantum.pauliY := by
    ext b c
    cases b <;> cases c <;> simp [phaseSMatrix, Matrix.mul_apply]
  calc
    Cslib.Quantum.pauliY = phaseSMatrix * Cslib.Quantum.pauliX * phaseSMatrixᴴ := h1.symm
    _ = phaseSMatrix * (Cslib.Quantum.Gate.hadamardMatrix * Cslib.Quantum.pauliZ *
          Cslib.Quantum.Gate.hadamardMatrix) * phaseSMatrixᴴ := by rw [hadamard_conj_pauliZ]
    _ = phaseSMatrix * Cslib.Quantum.Gate.hadamardMatrix * Cslib.Quantum.pauliZ *
          Cslib.Quantum.Gate.hadamardMatrix * phaseSMatrixᴴ := by simp only [Matrix.mul_assoc]

/-- Single-qubit rotation `R_x(φ) = exp(-i (φ/2) X_v)`. -/
def rxAt (v : V) (φ : ℝ) : QubitOp V :=
  exp ((-Complex.I * ((φ / 2 : ℝ) : ℂ)) • pauliXAt v)

/-- Single-qubit rotation `R_y(φ) = exp(-i (φ/2) Y_v)`. -/
def ryAt (v : V) (φ : ℝ) : QubitOp V :=
  exp ((-Complex.I * ((φ / 2 : ℝ) : ℂ)) • pauliYAt v)

/-- Single-qubit rotation `R_z(φ) = exp(-i (φ/2) Z_v)` (`main.tex:402`). -/
def rzAt (v : V) (φ : ℝ) : QubitOp V :=
  exp ((-Complex.I * ((φ / 2 : ℝ) : ℂ)) • pauliZAt v)

/-- Two-qubit rotation `R_{XX}^{ij}(θ) = exp(-i θ X_i X_j)` (`main.tex:424`). -/
def rXX (i j : V) (θ : ℝ) : QubitOp V :=
  exp ((-Complex.I * (θ : ℂ)) • pauliXX i j)

/-- Two-qubit rotation `R_{YY}^{ij}(θ) = exp(-i θ Y_i Y_j)` (`main.tex:425`). -/
def rYY (i j : V) (θ : ℝ) : QubitOp V :=
  exp ((-Complex.I * (θ : ℂ)) • pauliYY i j)

/-- Two-qubit rotation `R_{ZZ}^{ij}(θ) = exp(-i θ Z_i Z_j)` (`main.tex:426`). -/
def rZZ (i j : V) (θ : ℝ) : QubitOp V :=
  exp ((-Complex.I * (θ : ℂ)) • pauliZZ i j)

/-- Combined `XX+YY` rotation `R_{XY}^{ij}(θ_x, θ_y) = exp(-i (θ_x X_i X_j + θ_y Y_i Y_j))`
(`main.tex:493-496`). -/
def rXY (i j : V) (θx θy : ℝ) : QubitOp V :=
  exp ((-Complex.I) • ((θx : ℂ) • pauliXX i j + (θy : ℂ) • pauliYY i j))

/-- Two-qubit `CNOT_{ij}` gate with control `i` and target `j`, built on
`Cslib.Quantum.Gate.cnotMatrix`. -/
def cnotAt (i j : V) : QubitOp V :=
  Matrix.of fun σ τ ↦
    if ∀ w, w ≠ i → w ≠ j → σ w = τ w then
      Cslib.Quantum.Gate.cnotMatrix (σ i, σ j) (τ i, τ j)
    else 0

/-- Explicit entrywise formula for `cnotAt i j` when `i ≠ j`. -/
theorem cnotAt_apply {i j : V} (hij : i ≠ j) (σ τ : V → Bool) :
    cnotAt i j σ τ = if σ = cnotFlip i j τ then 1 else 0 := by
  unfold cnotAt
  rw [Matrix.of_apply]
  by_cases hcond : ∀ w, w ≠ i → w ≠ j → σ w = τ w
  · simp only [eq_true hcond, ↓reduceIte, Cslib.Quantum.Gate.cnotMatrix_apply]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨h1, h2⟩
      ext w
      rcases eq_or_ne w j with rfl | hwj
      · simp [cnotFlip, h2]
      · rcases eq_or_ne w i with rfl | hwi
        · simp [cnotFlip, hwj, h1]
        · simp [cnotFlip, hwj, hcond w hwi hwj]
    · intro h
      refine ⟨?_, ?_⟩
      · simpa [cnotFlip, hij] using congrFun h i
      · simpa [cnotFlip] using congrFun h j
  · simp only [eq_false hcond, ↓reduceIte]
    symm
    refine ite_eq_right_iff.2 fun h ↦ ?_
    exfalso
    apply hcond
    intro w _ hwj
    simpa [cnotFlip, hwj] using congrFun h w

/-- `cnotAt i j` is an involution (`CNOT^2 = I`) when `i ≠ j`. -/
theorem cnotAt_mul_self {i j : V} (hij : i ≠ j) : cnotAt i j * cnotAt i j = 1 := by
  ext σ τ
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (cnotFlip i j τ)]
  · rw [cnotAt_apply hij, cnotAt_apply hij, cnotFlip_involutive hij]
    simp
  · intro ρ _ hne
    rw [cnotAt_apply hij ρ τ]
    simp [hne]
  · simp

/-- `cnotAt i j` is Hermitian when `i ≠ j`. -/
theorem cnotAt_isHermitian {i j : V} (hij : i ≠ j) : (cnotAt i j).IsHermitian := by
  ext σ τ
  rw [Matrix.conjTranspose_apply, cnotAt_apply hij, cnotAt_apply hij]
  have hiff : τ = cnotFlip i j σ ↔ σ = cnotFlip i j τ := by
    constructor <;> intro h
    · rw [h, cnotFlip_involutive hij]
    · rw [h, cnotFlip_involutive hij]
  by_cases h1 : τ = cnotFlip i j σ
  · have h2 : σ = cnotFlip i j τ := hiff.1 h1
    simp only [eq_true h1, eq_true h2, ↓reduceIte, star_one]
  · have h2 : σ ≠ cnotFlip i j τ := fun h ↦ h1 (hiff.2 h)
    simp only [eq_false h1, eq_false h2, ↓reduceIte, star_zero]

/-- `cnotAt i j` is unitary when `i ≠ j`. -/
theorem cnotAt_mem_unitaryGroup {i j : V} (hij : i ≠ j) :
    cnotAt i j ∈ unitaryGroup (V → Bool) ℂ :=
  (cnotAt_isHermitian hij).mem_unitaryGroup_of_mul_self (cnotAt_mul_self hij)

/-- Conjugation by `CNOT_{ij}` acts entrywise by permuting indices via `cnotFlip i j`. -/
private theorem cnotAt_conj_apply {i j : V} (hij : i ≠ j) (A : QubitOp V) (σ τ : V → Bool) :
    (cnotAt i j * A * cnotAt i j) σ τ = A (cnotFlip i j σ) (cnotFlip i j τ) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (cnotFlip i j τ)]
  · rw [cnotAt_apply hij (cnotFlip i j τ) τ]
    simp only [↓reduceIte, mul_one, Matrix.mul_apply]
    rw [Finset.sum_eq_single (cnotFlip i j σ)]
    · rw [cnotAt_apply hij, cnotFlip_involutive hij]
      simp
    · intro ρ _ hne
      rw [cnotAt_apply hij σ ρ]
      have hnot : σ ≠ cnotFlip i j ρ := by
        intro h
        apply hne
        rw [h, cnotFlip_involutive hij]
      simp [hnot]
    · simp
  · intro ρ _ hne
    rw [cnotAt_apply hij ρ τ]
    simp [hne]
  · simp

/-- Conjugation by a unitary matrix commutes with `exp`:
`U * exp A * Uᴴ = exp (U * A * Uᴴ)`. -/
theorem unitary_conj_exp {U : QubitOp V} (hU : U ∈ unitaryGroup (V → Bool) ℂ) (A : QubitOp V) :
    U * exp A * Uᴴ = exp (U * A * Uᴴ) := by
  have hu : IsUnit U := by
    refine ⟨⟨U, Uᴴ, (Matrix.mem_unitaryGroup_iff).1 hU, (Matrix.mem_unitaryGroup_iff').1 hU⟩, rfl⟩
  have hinv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv ((Matrix.mem_unitaryGroup_iff).1 hU)
  rw [← hinv]
  exact (Matrix.exp_conj U A hu).symm

/-- Hadamard conjugation of `R_{ZZ}` produces `R_{XX}` (`main.tex:386-391, 431-436`). -/
theorem rXX_eq_hadamard_conj_rZZ {i j : V} (hij : i ≠ j) (θ : ℝ) :
    rXX i j θ = (hadamardAt i * hadamardAt j) * rZZ i j θ * (hadamardAt i * hadamardAt j) := by
  let U : QubitOp V := hadamardAt i * hadamardAt j
  have hU_unit : U ∈ unitaryGroup (V → Bool) ℂ :=
    Submonoid.mul_mem _
      (mem_unitaryGroup_siteOp Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup)
      (mem_unitaryGroup_siteOp Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup)
  have hH_star : ∀ v : V, (hadamardAt v)ᴴ = hadamardAt v := fun v ↦ by
    rw [hadamardAt, ← star_eq_conjTranspose, ← map_star, Cslib.Quantum.Gate.star_hadamardMatrix]
  have hU_star : Uᴴ = U := by
    dsimp [U]
    rw [Matrix.conjTranspose_mul, hH_star i, hH_star j]
    exact (commute_of_supportedOn_singleton_ne hij.symm
      (supportedOn_siteOp j _) (supportedOn_siteOp i _)).eq
  change rXX i j θ = U * rZZ i j θ * U
  calc
    rXX i j θ = exp (U * ((-Complex.I * (θ : ℂ)) • pauliZZ i j) * Uᴴ) := by
        rw [rXX, mul_smul_comm, smul_mul_assoc, hU_star]
        congr 2
        have hcomm_HjZi : Commute (hadamardAt j) (pauliZAt i) :=
          commute_of_supportedOn_singleton_ne hij.symm
            (supportedOn_siteOp j _) (supportedOn_pauliZAt i)
        have hcomm_HiZj : Commute (hadamardAt i) (pauliZAt j) :=
          commute_of_supportedOn_singleton_ne hij
            (supportedOn_siteOp i _) (supportedOn_pauliZAt j)
        have hcomm_HiHj : Commute (hadamardAt i) (hadamardAt j) :=
          commute_of_supportedOn_singleton_ne hij
            (supportedOn_siteOp i _) (supportedOn_siteOp j _)
        have hconj : ∀ v : V, hadamardAt v * pauliZAt v * hadamardAt v = pauliXAt v := fun v ↦ by
          rw [hadamardAt, pauliZAt_eq_siteOp, pauliXAt_eq_siteOp, ← map_mul, ← map_mul,
            hadamard_conj_pauliZ]
        dsimp [U]
        rw [pauliXX_eq, pauliZZ_eq]
        calc
          pauliXAt i * pauliXAt j
            = (hadamardAt i * pauliZAt i * hadamardAt i) *
                (hadamardAt j * pauliZAt j * hadamardAt j) := by rw [hconj i, hconj j]
          _ = hadamardAt i * pauliZAt i * (hadamardAt i * hadamardAt j) *
                (pauliZAt j * hadamardAt j) := by simp only [Matrix.mul_assoc]
          _ = hadamardAt i * pauliZAt i * (hadamardAt j * hadamardAt i) *
                (pauliZAt j * hadamardAt j) := by rw [hcomm_HiHj.eq]
          _ = (hadamardAt i * (pauliZAt i * hadamardAt j)) *
                ((hadamardAt i * pauliZAt j) * hadamardAt j) := by simp only [Matrix.mul_assoc]
          _ = (hadamardAt i * (hadamardAt j * pauliZAt i)) *
                ((pauliZAt j * hadamardAt i) * hadamardAt j) := by
                rw [hcomm_HjZi.symm.eq, hcomm_HiZj.eq]
          _ = hadamardAt i * hadamardAt j * (pauliZAt i * pauliZAt j) *
                (hadamardAt i * hadamardAt j) := by simp only [Matrix.mul_assoc]
    _ = U * rZZ i j θ * Uᴴ := (unitary_conj_exp hU_unit _).symm
    _ = U * rZZ i j θ * U := by rw [hU_star]

/-- `CNOT_{ij} Z_j CNOT_{ij} = Z_i Z_j`. -/
theorem cnotAt_conj_pauliZ_target {i j : V} (hij : i ≠ j) :
    cnotAt i j * pauliZAt j * cnotAt i j = pauliZZ i j := by
  ext σ τ
  rw [cnotAt_conj_apply hij, pauliZAt_apply]
  have hcond : (∀ w ≠ j, cnotFlip i j σ w = cnotFlip i j τ w) ↔ (∀ w ≠ j, σ w = τ w) := by
    refine ⟨fun h w hwj ↦ by simpa [cnotFlip, hwj] using h w hwj,
      fun h w hwj ↦ by simp [cnotFlip, hwj, h w hwj]⟩
  have heq_iff :
      ((∀ w ≠ j, σ w = τ w) ∧ cnotFlip i j σ j = cnotFlip i j τ j) ↔ σ = τ := by
    constructor
    · rintro ⟨hw, hj⟩
      have hi : σ i = τ i := hw i hij
      simp only [cnotFlip, Function.update_self, hi] at hj
      ext w
      rcases eq_or_ne w j with rfl | hwj
      · cases hσj : σ w <;> cases hτj : τ w <;> cases hτi : τ i <;> simp_all
      · exact hw w hwj
    · rintro rfl; exact ⟨fun _ _ ↦ rfl, rfl⟩
  have hRHS : pauliZZ i j σ τ = if σ = τ then
      (if σ i then -1 else 1) * (if σ j then -1 else 1) else 0 := by
    rw [pauliZZ_eq, Matrix.mul_apply]
    by_cases hστ : σ = τ
    · subst hστ
      rw [Finset.sum_eq_single σ]
      · simp [pauliZAt_apply]
      · intro ρ _ hne
        rw [pauliZAt_apply]
        split_ifs with h
        · have hne_i : σ i ≠ ρ i := fun heq ↦ hne (funext fun w ↦
            if hw : w = i then hw ▸ heq.symm else (h w hw).symm)
          simp [hne_i]
        · simp
      · simp
    · simp only [eq_false hστ, ↓reduceIte]
      refine Finset.sum_eq_zero fun ρ _ ↦ ?_
      by_cases hρσ : σ = ρ
      · subst hρσ
        rw [pauliZAt_apply j]
        split_ifs with h
        · have hne_j : σ j ≠ τ j := fun heq ↦ hστ (funext fun w ↦
            if hw : w = j then hw ▸ heq else h w hw)
          simp [hne_j]
        · simp
      · rw [pauliZAt_apply i]
        split_ifs with h
        · have hne_i : σ i ≠ ρ i := fun heq ↦ hρσ (funext fun w ↦
            if hw : w = i then hw ▸ heq else h w hw)
          simp [hne_i]
        · simp
  rw [hRHS, Cslib.Quantum.pauliZ_apply, ← ite_and]
  have hLHS :
      (if (∀ w ≠ j, cnotFlip i j σ w = cnotFlip i j τ w) ∧
          cnotFlip i j σ j = cnotFlip i j τ j
       then if cnotFlip i j σ j then (-1 : ℂ) else 1 else 0) =
      if σ = τ then (if σ i then -1 else 1) * (if σ j then -1 else 1) else 0 := by
    by_cases hστ : σ = τ
    · subst hστ
      simp only [↓reduceIte, cnotFlip, Function.update_self]
      cases σ i <;> cases σ j <;> simp
    · have hnot : ¬ ((∀ w ≠ j, cnotFlip i j σ w = cnotFlip i j τ w) ∧
          cnotFlip i j σ j = cnotFlip i j τ j) := fun h ↦
        hστ (heq_iff.1 ⟨hcond.1 h.1, h.2⟩)
      simp [hnot, hστ]
  exact hLHS

/-- `CNOT_{ij} X_i CNOT_{ij} = X_i X_j`. -/
theorem cnotAt_conj_pauliX_control {i j : V} (hij : i ≠ j) :
    cnotAt i j * pauliXAt i * cnotAt i j = pauliXX i j := by
  ext σ τ
  rw [cnotAt_conj_apply hij, pauliXAt_apply, Cslib.Quantum.pauliX_apply, ← ite_and]
  have hcond :
      ((∀ w ≠ i, cnotFlip i j σ w = cnotFlip i j τ w) ∧
        cnotFlip i j σ i = !cnotFlip i j τ i) ↔
      (∀ w, w ≠ i → w ≠ j → σ w = τ w) ∧ σ i = !τ i ∧ σ j = !τ j := by
    constructor
    · rintro ⟨hall, hi⟩
      have hi' : σ i = !τ i := by simpa [cnotFlip, hij] using hi
      refine ⟨fun w hwi hwj ↦ ?_, hi', ?_⟩
      · simpa [cnotFlip, hwj] using hall w hwi
      · have hj := hall j hij.symm
        simp only [cnotFlip, Function.update_self, hi'] at hj
        cases hσj : σ j <;> cases hτj : τ j <;> cases hτi : τ i <;> simp_all
    · rintro ⟨hall, hi, hj⟩
      refine ⟨fun w hwi ↦ ?_, by simpa [cnotFlip, hij] using hi⟩
      rcases eq_or_ne w j with rfl | hwj
      · simp only [cnotFlip, Function.update_self, hi, hj]
        cases τ w <;> cases τ i <;> rfl
      · simp [cnotFlip, hwj, hall w hwi hwj]
  rw [if_congr hcond rfl rfl]
  symm
  rw [pauliXX_eq, Matrix.mul_apply]
  let mid : V → Bool := Function.update σ i (!σ i)
  rw [Finset.sum_eq_single mid]
  · rw [pauliXAt_apply, pauliXAt_apply]
    have hm1 : ∀ w ≠ i, σ w = mid w := fun w hwi ↦ by simp [mid, hwi]
    have hm1i : σ i = !mid i := by simp [mid]
    simp only [eq_true hm1, ↓reduceIte, Cslib.Quantum.pauliX_apply, eq_true hm1i, one_mul]
    rw [← ite_and]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨hall, hj⟩
      refine ⟨fun w hwi hwj ↦ ?_, ?_, ?_⟩
      · simpa [mid, hwi] using hall w hwj
      · have := hall i hij
        simp only [mid, Function.update_self] at this
        rw [← this]; cases σ i <;> decide
      · simpa [mid, hij.symm] using hj
    · rintro ⟨hall, hi, hj⟩
      refine ⟨fun w hwj ↦ ?_, by simpa [mid, hij.symm] using hj⟩
      rcases eq_or_ne w i with rfl | hwi
      · simp [mid, hi]
      · simp [mid, hwi, hall w hwi hwj]
  · intro ρ _ hne
    rw [pauliXAt_apply]
    split_ifs with h
    · rw [Cslib.Quantum.pauliX_apply]
      have hnot : ¬ (σ i = !ρ i) := by
        intro heq
        apply hne
        ext w
        rcases eq_or_ne w i with rfl | hwi
        · simp [mid, heq]
        · simp [mid, hwi, (h w hwi).symm]
      simp [hnot]
    · simp
  · simp

/-- `CNOT_{ij} Z_i CNOT_{ij} = Z_i`. -/
theorem cnotAt_conj_pauliZ_control {i j : V} (hij : i ≠ j) :
    cnotAt i j * pauliZAt i * cnotAt i j = pauliZAt i := by
  ext σ τ
  rw [cnotAt_conj_apply hij, pauliZAt_apply, pauliZAt_apply]
  have hcond :
      ((∀ w ≠ i, cnotFlip i j σ w = cnotFlip i j τ w) ∧ cnotFlip i j σ i = cnotFlip i j τ i) ↔
      (∀ w ≠ i, σ w = τ w) ∧ σ i = τ i := by
    constructor
    · rintro ⟨hw, hi⟩
      have hi' : σ i = τ i := by simpa [cnotFlip, hij] using hi
      refine ⟨fun w hwi ↦ ?_, hi'⟩
      rcases eq_or_ne w j with rfl | hwj
      · have hj := hw w hij.symm
        simp only [cnotFlip, Function.update_self, hi'] at hj
        cases hσw : σ w <;> cases hτw : τ w <;> cases hτi : τ i <;> simp_all
      · simpa [cnotFlip, hwj] using hw w hwi
    · rintro ⟨hw, hi⟩
      refine ⟨fun w hwi ↦ ?_, by simpa [cnotFlip, hij] using hi⟩
      rcases eq_or_ne w j with rfl | hwj
      · simp [cnotFlip, hi, hw w hij.symm]
      · simp [cnotFlip, hwj, hw w hwi]
  rw [Cslib.Quantum.pauliZ_apply, Cslib.Quantum.pauliZ_apply, ← ite_and, ← ite_and]
  refine if_congr hcond ?_ rfl
  simp [cnotFlip, hij]

/-- Standard two-CNOT decomposition of `R_{ZZ}^{ij}(β)` (`main.tex:396-401`):
`exp(-i β Z_i Z_j) = CNOT_{ij} R_z(2β)_j CNOT_{ij}`. -/
theorem rZZ_eq_cnot_rz_cnot {i j : V} (hij : i ≠ j) (β : ℝ) :
    rZZ i j β = cnotAt i j * rzAt j (2 * β) * cnotAt i j := by
  have hstar : (cnotAt i j)ᴴ = cnotAt i j := (cnotAt_isHermitian hij).eq
  calc
    rZZ i j β = exp (cnotAt i j * ((-Complex.I * ((2 * β / 2 : ℝ) : ℂ)) • pauliZAt j) *
        (cnotAt i j)ᴴ) := by
      rw [rZZ, mul_smul_comm, smul_mul_assoc, hstar, cnotAt_conj_pauliZ_target hij]
      congr 2; push_cast; ring
    _ = cnotAt i j * rzAt j (2 * β) * (cnotAt i j)ᴴ :=
      (unitary_conj_exp (cnotAt_mem_unitaryGroup hij) _).symm
    _ = cnotAt i j * rzAt j (2 * β) * cnotAt i j := by rw [hstar]

/-- Two-CNOT decomposition of `R_{XX}^{ij}(β)` (`main.tex:408-418`). -/
theorem rXX_eq_two_cnot_decomp {i j : V} (hij : i ≠ j) (β : ℝ) :
    rXX i j β =
      (hadamardAt i * hadamardAt j) *
        (cnotAt i j * rzAt j (2 * β) * cnotAt i j) *
        (hadamardAt i * hadamardAt j) := by
  rw [rXX_eq_hadamard_conj_rZZ hij β, rZZ_eq_cnot_rz_cnot hij β]

/-- Phase-Hadamard conjugation of `R_{ZZ}` yields `R_{YY}` (`main.tex:470-475`). -/
theorem rYY_eq_phase_hadamard_conj_rZZ {i j : V} (hij : i ≠ j) (θ : ℝ) :
    rYY i j θ =
      (phaseSAt i * hadamardAt i * (phaseSAt j * hadamardAt j)) *
        rZZ i j θ *
        (hadamardAt i * (phaseSAt i)ᴴ * (hadamardAt j * (phaseSAt j)ᴴ)) := by
  let U : QubitOp V := (phaseSAt i * hadamardAt i) * (phaseSAt j * hadamardAt j)
  have hS_unit : ∀ v : V, phaseSAt v ∈ unitaryGroup (V → Bool) ℂ := fun v ↦
    mem_unitaryGroup_siteOp phaseSMatrix_mem_unitaryGroup
  have hH_unit : ∀ v : V, hadamardAt v ∈ unitaryGroup (V → Bool) ℂ := fun v ↦
    mem_unitaryGroup_siteOp Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup
  have hU_unit : U ∈ unitaryGroup (V → Bool) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (hS_unit i) (hH_unit i))
      (Submonoid.mul_mem _ (hS_unit j) (hH_unit j))
  have hH_star : ∀ v : V, (hadamardAt v)ᴴ = hadamardAt v := fun v ↦ by
    rw [hadamardAt, ← star_eq_conjTranspose, ← map_star, Cslib.Quantum.Gate.star_hadamardMatrix]
  have hU_star : Uᴴ =
      (hadamardAt i * (phaseSAt i)ᴴ) * (hadamardAt j * (phaseSAt j)ᴴ) := by
    dsimp [U]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hH_star i, hH_star j]
    exact (commute_of_supportedOn_singleton_ne hij.symm
      ((supportedOn_siteOp j _).mul (supportedOn_siteOp j _).conjTranspose)
      ((supportedOn_siteOp i _).mul (supportedOn_siteOp i _).conjTranspose)).eq
  change rYY i j θ = U * rZZ i j θ *
    ((hadamardAt i * (phaseSAt i)ᴴ) * (hadamardAt j * (phaseSAt j)ᴴ))
  rw [← hU_star, rZZ, unitary_conj_exp hU_unit, mul_smul_comm, smul_mul_assoc, rYY]
  congr 2
  rw [hU_star]
  have hA_j : SupportedOn {j} (phaseSAt j * hadamardAt j) :=
    (supportedOn_siteOp j _).mul (supportedOn_siteOp j _)
  have hB_i : SupportedOn {i} (hadamardAt i * (phaseSAt i)ᴴ) :=
    (supportedOn_siteOp i _).mul (supportedOn_siteOp i _).conjTranspose
  have hconj : ∀ v : V,
      (phaseSAt v * hadamardAt v) * pauliZAt v * (hadamardAt v * (phaseSAt v)ᴴ) = pauliYAt v := by
    intro v
    rw [phaseSAt, hadamardAt, pauliZAt_eq_siteOp, pauliYAt_eq_siteOp]
    rw [← star_eq_conjTranspose, ← map_star, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
    rw [pauliY_eq_phase_hadamard_conj_pauliZ]
    simp only [Matrix.mul_assoc, star_eq_conjTranspose]
  dsimp [U]
  rw [pauliYY_eq, pauliZZ_eq]
  have hc1 : (phaseSAt j * hadamardAt j) * pauliZAt i = pauliZAt i * (phaseSAt j * hadamardAt j) :=
    (commute_of_supportedOn_singleton_ne hij.symm hA_j (supportedOn_pauliZAt i)).eq
  have hc2 : (phaseSAt j * hadamardAt j) * (hadamardAt i * (phaseSAt i)ᴴ) =
      (hadamardAt i * (phaseSAt i)ᴴ) * (phaseSAt j * hadamardAt j) :=
    (commute_of_supportedOn_singleton_ne hij.symm hA_j hB_i).eq
  have hc3 : pauliZAt j * (hadamardAt i * (phaseSAt i)ᴴ) =
      (hadamardAt i * (phaseSAt i)ᴴ) * pauliZAt j :=
    (commute_of_supportedOn_singleton_ne hij.symm (supportedOn_pauliZAt j) hB_i).eq
  calc
    pauliYAt i * pauliYAt j
      = ((phaseSAt i * hadamardAt i) * pauliZAt i * (hadamardAt i * (phaseSAt i)ᴴ)) *
          ((phaseSAt j * hadamardAt j) * pauliZAt j * (hadamardAt j * (phaseSAt j)ᴴ)) := by
          rw [hconj i, hconj j]
    _ = (phaseSAt i * hadamardAt i) * pauliZAt i *
          ((hadamardAt i * (phaseSAt i)ᴴ) * (phaseSAt j * hadamardAt j)) *
          pauliZAt j * (hadamardAt j * (phaseSAt j)ᴴ) := by simp only [Matrix.mul_assoc]
    _ = (phaseSAt i * hadamardAt i) * pauliZAt i *
          ((phaseSAt j * hadamardAt j) * (hadamardAt i * (phaseSAt i)ᴴ)) *
          pauliZAt j * (hadamardAt j * (phaseSAt j)ᴴ) := by rw [← hc2]
    _ = (phaseSAt i * hadamardAt i) * (pauliZAt i * (phaseSAt j * hadamardAt j)) *
          ((hadamardAt i * (phaseSAt i)ᴴ) * pauliZAt j) * (hadamardAt j * (phaseSAt j)ᴴ) := by
          simp only [Matrix.mul_assoc]
    _ = (phaseSAt i * hadamardAt i) * ((phaseSAt j * hadamardAt j) * pauliZAt i) *
          (pauliZAt j * (hadamardAt i * (phaseSAt i)ᴴ)) * (hadamardAt j * (phaseSAt j)ᴴ) := by
          rw [← hc1, ← hc3]
    _ = (phaseSAt i * hadamardAt i) * (phaseSAt j * hadamardAt j) * (pauliZAt i * pauliZAt j) *
          ((hadamardAt i * (phaseSAt i)ᴴ) * (hadamardAt j * (phaseSAt j)ᴴ)) := by
          simp only [Matrix.mul_assoc]

/-- Two-CNOT decomposition of `R_{YY}^{ij}(θ)` (`main.tex:479-489`). -/
theorem rYY_eq_two_cnot_decomp {i j : V} (hij : i ≠ j) (θ : ℝ) :
    rYY i j θ =
      (phaseSAt i * hadamardAt i * (phaseSAt j * hadamardAt j)) *
        (cnotAt i j * rzAt j (2 * θ) * cnotAt i j) *
        (hadamardAt i * (phaseSAt i)ᴴ * (hadamardAt j * (phaseSAt j)ᴴ)) := by
  rw [rYY_eq_phase_hadamard_conj_rZZ hij θ, rZZ_eq_cnot_rz_cnot hij θ]

/-- Factorization `R_{XY}^{ij}(θ_x, θ_y) = R_{XX}^{ij}(θ_x) R_{YY}^{ij}(θ_y)`
(`main.tex:499-502`). -/
theorem rXY_eq_rXX_mul_rYY {i j : V} (hij : i ≠ j) (θx θy : ℝ) :
    rXY i j θx θy = rXX i j θx * rYY i j θy := by
  unfold rXY rXX rYY
  rw [smul_add, smul_smul, smul_smul]
  exact Matrix.exp_add_of_commute _ _
    (((commute_pauliXX_pauliYY hij).smul_left _).smul_right _)

/-- The single-qubit basis-change matrix `K = H S†` used in the two-CNOT matchgate synthesis
(`main.tex:519`). -/
def matchgateKMatrix : Matrix Bool Bool ℂ :=
  Cslib.Quantum.Gate.hadamardMatrix * phaseSMatrixᴴ

/-- `K = H S†` embedded at site `v`. -/
def matchgateKAt (v : V) : QubitOp V :=
  siteOp v matchgateKMatrix

/-- `matchgateKMatrix` is unitary. -/
theorem matchgateKMatrix_mem_unitaryGroup : matchgateKMatrix ∈ unitaryGroup Bool ℂ := by
  have hS_star : phaseSMatrixᴴ ∈ unitaryGroup Bool ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simpa [star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff').1 phaseSMatrix_mem_unitaryGroup
  exact Submonoid.mul_mem _ Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup hS_star

/-- `K Z K† = X` for `K = H S†`. -/
theorem matchgateK_conj_pauliZ :
    matchgateKMatrix * Cslib.Quantum.pauliZ * matchgateKMatrixᴴ = Cslib.Quantum.pauliX := by
  have hSZ : phaseSMatrixᴴ * Cslib.Quantum.pauliZ * phaseSMatrix = Cslib.Quantum.pauliZ := by
    ext b c; cases b <;> cases c <;> simp [phaseSMatrix, Matrix.mul_apply]
  have hH_star : Cslib.Quantum.Gate.hadamardMatrixᴴ = Cslib.Quantum.Gate.hadamardMatrix :=
    Cslib.Quantum.Gate.star_hadamardMatrix
  dsimp [matchgateKMatrix]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH_star]
  calc
    Cslib.Quantum.Gate.hadamardMatrix * phaseSMatrixᴴ * Cslib.Quantum.pauliZ *
        (phaseSMatrix * Cslib.Quantum.Gate.hadamardMatrix)
      = Cslib.Quantum.Gate.hadamardMatrix *
          (phaseSMatrixᴴ * Cslib.Quantum.pauliZ * phaseSMatrix) *
          Cslib.Quantum.Gate.hadamardMatrix := by simp only [Matrix.mul_assoc]
    _ = Cslib.Quantum.Gate.hadamardMatrix * Cslib.Quantum.pauliZ *
          Cslib.Quantum.Gate.hadamardMatrix := by rw [hSZ]
    _ = Cslib.Quantum.pauliX := hadamard_conj_pauliZ

/-- `K X K† = Y` for `K = H S†`. -/
theorem matchgateK_conj_pauliX :
    matchgateKMatrix * Cslib.Quantum.pauliX * matchgateKMatrixᴴ = Cslib.Quantum.pauliY := by
  have h2 : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 = 1 / 2 := by
    rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hH_star : Cslib.Quantum.Gate.hadamardMatrixᴴ = Cslib.Quantum.Gate.hadamardMatrix :=
    Cslib.Quantum.Gate.star_hadamardMatrix
  dsimp [matchgateKMatrix]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH_star]
  ext b c
  cases b <;> cases c <;>
    simp [Cslib.Quantum.Gate.hadamardMatrix, phaseSMatrix, Matrix.mul_apply]
  · ring
  · ring_nf; rw [h2]; ring
  · ring_nf; rw [h2]; ring
  · ring

/-- `K Y K† = Z` for `K = H S†`. -/
theorem matchgateK_conj_pauliY :
    matchgateKMatrix * Cslib.Quantum.pauliY * matchgateKMatrixᴴ = Cslib.Quantum.pauliZ := by
  have h2 : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 = 1 / 2 := by
    rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hH_star : Cslib.Quantum.Gate.hadamardMatrixᴴ = Cslib.Quantum.Gate.hadamardMatrix :=
    Cslib.Quantum.Gate.star_hadamardMatrix
  dsimp [matchgateKMatrix]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH_star]
  ext b c
  cases b <;> cases c <;>
    simp [Cslib.Quantum.Gate.hadamardMatrix, phaseSMatrix, Matrix.mul_apply]
  · ring_nf; rw [Complex.I_sq, h2]; ring
  · ring
  · ring
  · ring_nf; rw [Complex.I_sq, h2]; ring

private theorem matchgateK_conj_pair {i j : V} (hij : i ≠ j) (A B : Matrix Bool Bool ℂ) :
    (matchgateKAt i * matchgateKAt j) * (siteOp i A * siteOp j B) *
        ((matchgateKAt i)ᴴ * (matchgateKAt j)ᴴ) =
      siteOp i (matchgateKMatrix * A * matchgateKMatrixᴴ) *
        siteOp j (matchgateKMatrix * B * matchgateKMatrixᴴ) := by
  have h1 : matchgateKAt j * siteOp i A = siteOp i A * matchgateKAt j :=
    (commute_of_supportedOn_singleton_ne hij.symm
      (supportedOn_siteOp j _) (supportedOn_siteOp i _)).eq
  have h2 : siteOp j B * (matchgateKAt i)ᴴ = (matchgateKAt i)ᴴ * siteOp j B :=
    (commute_of_supportedOn_singleton_ne hij.symm
      (supportedOn_siteOp j _) (supportedOn_siteOp i _).conjTranspose).eq
  have h3 : matchgateKAt j * (matchgateKAt i)ᴴ = (matchgateKAt i)ᴴ * matchgateKAt j :=
    (commute_of_supportedOn_singleton_ne hij.symm
      (supportedOn_siteOp j _) (supportedOn_siteOp i _).conjTranspose).eq
  have hsite : ∀ (v : V) (M : Matrix Bool Bool ℂ),
      matchgateKAt v * siteOp v M * (matchgateKAt v)ᴴ =
        siteOp v (matchgateKMatrix * M * matchgateKMatrixᴴ) := fun v M ↦ by
    rw [matchgateKAt, ← star_eq_conjTranspose, ← map_star, ← map_mul, ← map_mul,
      star_eq_conjTranspose]
  calc
    matchgateKAt i * matchgateKAt j * (siteOp i A * siteOp j B) *
        ((matchgateKAt i)ᴴ * (matchgateKAt j)ᴴ)
      = matchgateKAt i * (matchgateKAt j * siteOp i A) *
          (siteOp j B * (matchgateKAt i)ᴴ) * (matchgateKAt j)ᴴ := by simp only [Matrix.mul_assoc]
    _ = matchgateKAt i * (siteOp i A * matchgateKAt j) *
          ((matchgateKAt i)ᴴ * siteOp j B) * (matchgateKAt j)ᴴ := by rw [h1, h2]
    _ = matchgateKAt i * siteOp i A * (matchgateKAt j * (matchgateKAt i)ᴴ) *
          siteOp j B * (matchgateKAt j)ᴴ := by simp only [Matrix.mul_assoc]
    _ = matchgateKAt i * siteOp i A * ((matchgateKAt i)ᴴ * matchgateKAt j) *
          siteOp j B * (matchgateKAt j)ᴴ := by rw [h3]
    _ = (matchgateKAt i * siteOp i A * (matchgateKAt i)ᴴ) *
          (matchgateKAt j * siteOp j B * (matchgateKAt j)ᴴ) := by simp only [Matrix.mul_assoc]
    _ = siteOp i (matchgateKMatrix * A * matchgateKMatrixᴴ) *
          siteOp j (matchgateKMatrix * B * matchgateKMatrixᴴ) := by rw [hsite i A, hsite j B]

/-- Exact sharp repair of the two-CNOT synthesis of `R_{XY}^{ij}(θ_x, θ_y)` (`main.tex:506-523`):
with `K = H S†`, the middle single-qubit rotations are `R_x(2 θ_y)_i ⊗ R_z(2 θ_x)_j`:
`exp(-i (θ_x X_i X_j + θ_y Y_i Y_j)) =
  (K_i K_j) CNOT_{ij} (R_x(2 θ_y)_i R_z(2 θ_x)_j) CNOT_{ij} (K_i† K_j†)`. -/
theorem rXY_eq_two_cnot_rx_rz {i j : V} (hij : i ≠ j) (θx θy : ℝ) :
    rXY i j θx θy =
      (matchgateKAt i * matchgateKAt j) *
        (cnotAt i j * (rxAt i (2 * θy) * rzAt j (2 * θx)) * cnotAt i j) *
        ((matchgateKAt i)ᴴ * (matchgateKAt j)ᴴ) := by
  let K : QubitOp V := matchgateKAt i * matchgateKAt j
  have hK_unit : K ∈ unitaryGroup (V → Bool) ℂ :=
    Submonoid.mul_mem _ (mem_unitaryGroup_siteOp matchgateKMatrix_mem_unitaryGroup)
      (mem_unitaryGroup_siteOp matchgateKMatrix_mem_unitaryGroup)
  have hK_star : Kᴴ = (matchgateKAt i)ᴴ * (matchgateKAt j)ᴴ := by
    dsimp [K]
    rw [Matrix.conjTranspose_mul]
    exact (commute_of_supportedOn_singleton_ne hij.symm
      (supportedOn_siteOp j _).conjTranspose
      (supportedOn_siteOp i _).conjTranspose).eq
  have hC_star : (cnotAt i j)ᴴ = cnotAt i j := (cnotAt_isHermitian hij).eq
  have hinner : rxAt i (2 * θy) * rzAt j (2 * θx) =
      exp ((-Complex.I * (θy : ℂ)) • pauliXAt i + (-Complex.I * (θx : ℂ)) • pauliZAt j) := by
    unfold rxAt rzAt
    have hcomm : Commute ((-Complex.I * ((2 * θy / 2 : ℝ) : ℂ)) • pauliXAt i)
        ((-Complex.I * ((2 * θx / 2 : ℝ) : ℂ)) • pauliZAt j) :=
      ((commute_of_supportedOn_singleton_ne hij
        (supportedOn_pauliXAt i) (supportedOn_pauliZAt j)).smul_left _).smul_right _
    rw [← Matrix.exp_add_of_commute _ _ hcomm]
    congr 1; congr 1 <;> congr 1 <;> push_cast <;> ring
  have hstep1 : cnotAt i j * (rxAt i (2 * θy) * rzAt j (2 * θx)) * cnotAt i j =
      exp ((-Complex.I * (θy : ℂ)) • pauliXX i j + (-Complex.I * (θx : ℂ)) • pauliZZ i j) := by
    calc
      cnotAt i j * (rxAt i (2 * θy) * rzAt j (2 * θx)) * cnotAt i j
        = cnotAt i j * exp ((-Complex.I * (θy : ℂ)) • pauliXAt i +
            (-Complex.I * (θx : ℂ)) • pauliZAt j) * (cnotAt i j)ᴴ := by rw [hinner, hC_star]
      _ = exp (cnotAt i j * ((-Complex.I * (θy : ℂ)) • pauliXAt i +
            (-Complex.I * (θx : ℂ)) • pauliZAt j) * (cnotAt i j)ᴴ) :=
          unitary_conj_exp (cnotAt_mem_unitaryGroup hij) _
      _ = exp ((-Complex.I * (θy : ℂ)) • pauliXX i j + (-Complex.I * (θx : ℂ)) • pauliZZ i j) := by
          congr 1
          rw [hC_star, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
            smul_mul_assoc, cnotAt_conj_pauliX_control hij, cnotAt_conj_pauliZ_target hij]
  have hXX : K * pauliXX i j * Kᴴ = pauliYY i j := by
    rw [hK_star, pauliXX_eq, pauliYY_eq, pauliXAt_eq_siteOp, pauliXAt_eq_siteOp,
      pauliYAt_eq_siteOp, pauliYAt_eq_siteOp]
    simpa only [matchgateK_conj_pauliX] using
      matchgateK_conj_pair hij Cslib.Quantum.pauliX Cslib.Quantum.pauliX
  have hZZ : K * pauliZZ i j * Kᴴ = pauliXX i j := by
    rw [hK_star, pauliZZ_eq, pauliXX_eq, pauliZAt_eq_siteOp, pauliZAt_eq_siteOp,
      pauliXAt_eq_siteOp, pauliXAt_eq_siteOp]
    simpa only [matchgateK_conj_pauliZ] using
      matchgateK_conj_pair hij Cslib.Quantum.pauliZ Cslib.Quantum.pauliZ
  change rXY i j θx θy = K * (cnotAt i j * (rxAt i (2 * θy) * rzAt j (2 * θx)) * cnotAt i j) *
    ((matchgateKAt i)ᴴ * (matchgateKAt j)ᴴ)
  rw [hstep1, ← hK_star, unitary_conj_exp hK_unit, rXY]
  congr 1
  rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    hXX, hZZ, smul_add, smul_smul, smul_smul, add_comm]

/-- Counterexample refuting the literal `R_y(2 θ_x)_i ⊗ R_y(2 θ_y)_j` two-CNOT display in
Section 3.1 (`main.tex:506-523`): on `V = Fin 2`, `i = 0`, `j = 1`, `θ_x = π / 4`, `θ_y = 0`,
`(K_0 K_1) CNOT_{01} (R_y(2 θ_x)_0 R_y(2 θ_y)_1) CNOT_{01} (K_0† K_1†) ≠ R_{XY}^{01}(θ_x, θ_y)`. -/
theorem two_cnot_ry_ry_ne_rXY :
    let i : Fin 2 := 0
    let j : Fin 2 := 1
    let θx : ℝ := Real.pi / 4
    let θy : ℝ := 0
    (matchgateKAt i * matchgateKAt j) *
      (cnotAt i j * (ryAt i (2 * θx) * ryAt j (2 * θy)) * cnotAt i j) *
      ((matchgateKAt i)ᴴ * (matchgateKAt j)ᴴ) ≠ rXY i j θx θy := by
  intro i j θx θy heq
  have hij : i ≠ j := by decide
  have hry0 : ryAt j (2 * θy) = 1 := by simp [ryAt, θy]
  rw [hry0, Matrix.mul_one] at heq
  let K : QubitOp (Fin 2) := matchgateKAt i * matchgateKAt j
  have hK_unit : K ∈ unitaryGroup (Fin 2 → Bool) ℂ :=
    Submonoid.mul_mem _ (mem_unitaryGroup_siteOp matchgateKMatrix_mem_unitaryGroup)
      (mem_unitaryGroup_siteOp matchgateKMatrix_mem_unitaryGroup)
  have hK_star : Kᴴ = (matchgateKAt i)ᴴ * (matchgateKAt j)ᴴ := by
    dsimp [K]
    rw [Matrix.conjTranspose_mul]
    exact (commute_of_supportedOn_singleton_ne hij.symm
      (supportedOn_siteOp j _).conjTranspose
      (supportedOn_siteOp i _).conjTranspose).eq
  have hC_star : (cnotAt i j)ᴴ = cnotAt i j := (cnotAt_isHermitian hij).eq
  have hcnot_Y0 : cnotAt i j * pauliYAt i * cnotAt i j = pauliYAt i * pauliXAt j := by
    have hY : pauliYAt i = (-Complex.I) • (pauliZAt i * pauliXAt i) := by
      rw [pauliZAt_mul_pauliXAt, smul_smul]; simp
    calc
      cnotAt i j * pauliYAt i * cnotAt i j
        = (-Complex.I) • (cnotAt i j * (pauliZAt i * pauliXAt i) * cnotAt i j) := by
            rw [hY, mul_smul_comm, smul_mul_assoc]
      _ = (-Complex.I) • ((cnotAt i j * pauliZAt i * cnotAt i j) *
            (cnotAt i j * pauliXAt i * cnotAt i j)) := by
            congr 1
            calc
              cnotAt i j * (pauliZAt i * pauliXAt i) * cnotAt i j
                = cnotAt i j * pauliZAt i * (cnotAt i j * cnotAt i j) *
                    pauliXAt i * cnotAt i j := by
                    rw [cnotAt_mul_self hij]; simp only [Matrix.mul_one, Matrix.mul_assoc]
              _ = (cnotAt i j * pauliZAt i * cnotAt i j) *
                    (cnotAt i j * pauliXAt i * cnotAt i j) := by simp only [Matrix.mul_assoc]
      _ = (-Complex.I) • (pauliZAt i * (pauliXAt i * pauliXAt j)) := by
            rw [cnotAt_conj_pauliZ_control hij, cnotAt_conj_pauliX_control hij, pauliXX_eq]
      _ = ((-Complex.I) • (pauliZAt i * pauliXAt i)) * pauliXAt j := by
            rw [← Matrix.mul_assoc, smul_mul_assoc]
      _ = pauliYAt i * pauliXAt j := by rw [← hY]
  have hK_YX : K * (pauliYAt i * pauliXAt j) * Kᴴ = pauliZAt i * pauliYAt j := by
    rw [hK_star, pauliYAt_eq_siteOp, pauliXAt_eq_siteOp, pauliZAt_eq_siteOp, pauliYAt_eq_siteOp]
    simpa only [matchgateK_conj_pauliY, matchgateK_conj_pauliX] using
      matchgateK_conj_pair hij Cslib.Quantum.pauliY Cslib.Quantum.pauliX
  have hLHS : K * (cnotAt i j * ryAt i (2 * θx) * cnotAt i j) * Kᴴ =
      exp ((-Complex.I * (θx : ℂ)) • (pauliZAt i * pauliYAt j)) := by
    calc
      K * (cnotAt i j * ryAt i (2 * θx) * cnotAt i j) * Kᴴ
        = K * (cnotAt i j * exp ((-Complex.I * ((2 * θx / 2 : ℝ) : ℂ)) • pauliYAt i) *
            (cnotAt i j)ᴴ) * Kᴴ := by rw [ryAt, hC_star]
      _ = K * exp (cnotAt i j * ((-Complex.I * ((2 * θx / 2 : ℝ) : ℂ)) • pauliYAt i) *
            (cnotAt i j)ᴴ) * Kᴴ := by rw [unitary_conj_exp (cnotAt_mem_unitaryGroup hij)]
      _ = exp (K * (cnotAt i j * ((-Complex.I * ((2 * θx / 2 : ℝ) : ℂ)) • pauliYAt i) *
            (cnotAt i j)ᴴ) * Kᴴ) := unitary_conj_exp hK_unit _
      _ = exp ((-Complex.I * (θx : ℂ)) • (pauliZAt i * pauliYAt j)) := by
            congr 1
            rw [hC_star, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
              hcnot_Y0, hK_YX]
            congr 1; push_cast; ring
  have hRHS : rXY i j θx θy = exp ((-Complex.I * (θx : ℂ)) • pauliXX i j) := by
    simp only [rXY, θy, Complex.ofReal_zero, zero_smul, add_zero, smul_smul]
  rw [← hK_star] at heq
  change K * (cnotAt i j * ryAt i (2 * θx) * cnotAt i j) * Kᴴ = rXY i j θx θy at heq
  rw [hLHS, hRHS] at heq
  have hZY_sq : (pauliZAt i * pauliYAt j) * (pauliZAt i * pauliYAt j) = 1 := by
    calc
      pauliZAt i * pauliYAt j * (pauliZAt i * pauliYAt j)
        = pauliZAt i * (pauliYAt j * pauliZAt i) * pauliYAt j := by simp only [Matrix.mul_assoc]
      _ = pauliZAt i * (pauliZAt i * pauliYAt j) * pauliYAt j := by
            rw [(commute_of_supportedOn_singleton_ne hij.symm
              (supportedOn_pauliYAt j) (supportedOn_pauliZAt i)).eq]
      _ = (pauliZAt i * pauliZAt i) * (pauliYAt j * pauliYAt j) := by simp only [Matrix.mul_assoc]
      _ = 1 := by simp
  rw [exp_neg_I_mul_of_mul_self_eq_one hZY_sq,
    exp_neg_I_mul_of_mul_self_eq_one (pauliXX_mul_self i j)] at heq
  let σ₀ : Fin 2 → Bool := fun _ ↦ false
  let τ₀ : Fin 2 → Bool := fun k ↦ k == j
  have hentry := congrFun (congrFun heq σ₀) τ₀
  have hne : σ₀ ≠ τ₀ := by
    intro h; have := congrFun h j; simp [σ₀, τ₀, j] at this
  have hZY_val : (pauliZAt i * pauliYAt j) σ₀ τ₀ = -Complex.I := by
    rw [Matrix.mul_apply, Finset.sum_eq_single σ₀]
    · simp [pauliZAt_apply, pauliYAt_apply, σ₀, τ₀, i, j]
    · intro ρ _ hρne
      rw [pauliZAt_apply]
      split_ifs with h
      · have : σ₀ i ≠ ρ i := fun heq ↦ hρne (funext fun w ↦
          if hw : w = i then hw ▸ heq.symm else (h w hw).symm)
        simp [this]
      · simp
    · simp
  have hXX_val : pauliXX i j σ₀ τ₀ = 0 := by
    rw [pauliXX_eq, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun ρ _ ↦ ?_
    by_cases hρi : ρ i = true
    · rw [pauliXAt_apply j]
      split_ifs with h
      · have h1 := h i hij
        simp [τ₀, i, j, hρi] at h1
      · simp
    · rw [pauliXAt_apply i]
      split_ifs with h
      · have hfalse : ρ i = false := by cases h' : ρ i <;> simp_all
        simp [σ₀, hfalse]
      · simp
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, eq_false hne, ↓reduceIte,
    smul_eq_mul, mul_zero, zero_sub, hZY_val, hXX_val, neg_zero] at hentry
  have hsin : Complex.sin (θx : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sin]
    exact Complex.ofReal_ne_zero.2 (by
      rw [show θx = Real.pi / 4 from rfl, Real.sin_pi_div_four]
      positivity)
  have hsimp : -(Complex.I * Complex.sin (θx : ℂ) * -Complex.I) = -Complex.sin (θx : ℂ) := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [hsimp, neg_eq_zero] at hentry
  exact hsin hentry

/-- Non-commutativity of adjacent `XX+YY` transport edge generators (`main.tex:535-539`):
for distinct vertices `a, b, c`,
`[X_a X_b + Y_a Y_b, X_b X_c + Y_b Y_c] = 2i (X_a Z_b Y_c - Y_a Z_b X_c)`. -/
theorem commutator_xy_adjacent_edges {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    commutator (pauliXX a b + pauliYY a b) (pauliXX b c + pauliYY b c) =
      (2 * Complex.I) • (pauliXAt a * pauliZAt b * pauliYAt c -
        pauliYAt a * pauliZAt b * pauliXAt c) := by
  rw [commutator_add_left, commutator_add_right, commutator_add_right]
  have hXX_XX : commutator (pauliXX a b) (pauliXX b c) = 0 :=
    commutator_eq_zero_iff.2 (commute_pauliXX_pauliXX a b b c)
  have hYY_YY : commutator (pauliYY a b) (pauliYY b c) = 0 := by
    rw [commutator_eq_zero_iff, pauliYY_eq, pauliYY_eq]
    exact ((commute_pauliYAt a b).mul_right (commute_pauliYAt a c)).mul_left
      ((commute_pauliYAt b b).mul_right (commute_pauliYAt b c))
  have hXX_YY : commutator (pauliXX a b) (pauliYY b c) =
      (2 * Complex.I) • (pauliXAt a * pauliZAt b * pauliYAt c) := by
    rw [commutator_eq, pauliXX_eq, pauliYY_eq]
    have hc1 : Commute (pauliXAt a) (pauliYAt b) :=
      commute_of_supportedOn_singleton_ne hab (supportedOn_pauliXAt a) (supportedOn_pauliYAt b)
    have hc2 : Commute (pauliXAt a) (pauliYAt c) :=
      commute_of_supportedOn_singleton_ne hac (supportedOn_pauliXAt a) (supportedOn_pauliYAt c)
    have hc3 : Commute (pauliXAt b) (pauliYAt c) :=
      commute_of_supportedOn_singleton_ne hbc (supportedOn_pauliXAt b) (supportedOn_pauliYAt c)
    have hL : pauliXAt a * pauliXAt b * (pauliYAt b * pauliYAt c) =
        Complex.I • (pauliXAt a * pauliZAt b * pauliYAt c) := by
      calc
        pauliXAt a * pauliXAt b * (pauliYAt b * pauliYAt c)
          = pauliXAt a * (pauliXAt b * pauliYAt b) * pauliYAt c := by simp only [Matrix.mul_assoc]
        _ = pauliXAt a * (Complex.I • pauliZAt b) * pauliYAt c := by rw [pauliXAt_mul_pauliYAt]
        _ = Complex.I • (pauliXAt a * pauliZAt b * pauliYAt c) := by
            simp only [mul_smul_comm, smul_mul_assoc]
    have hR : pauliYAt b * pauliYAt c * (pauliXAt a * pauliXAt b) =
        (-Complex.I) • (pauliXAt a * pauliZAt b * pauliYAt c) := by
      calc
        pauliYAt b * pauliYAt c * (pauliXAt a * pauliXAt b)
          = pauliYAt b * (pauliYAt c * pauliXAt a) * pauliXAt b := by simp only [Matrix.mul_assoc]
        _ = pauliYAt b * (pauliXAt a * pauliYAt c) * pauliXAt b := by rw [hc2.symm.eq]
        _ = (pauliYAt b * pauliXAt a) * (pauliYAt c * pauliXAt b) := by simp only [Matrix.mul_assoc]
        _ = (pauliXAt a * pauliYAt b) * (pauliXAt b * pauliYAt c) := by
            rw [hc1.symm.eq, hc3.symm.eq]
        _ = pauliXAt a * (pauliYAt b * pauliXAt b) * pauliYAt c := by simp only [Matrix.mul_assoc]
        _ = pauliXAt a * ((-Complex.I) • pauliZAt b) * pauliYAt c := by rw [pauliYAt_mul_pauliXAt]
        _ = (-Complex.I) • (pauliXAt a * pauliZAt b * pauliYAt c) := by
            simp only [mul_smul_comm, smul_mul_assoc]
    rw [hL, hR, neg_smul, sub_neg_eq_add, ← add_smul, two_mul]
  have hYY_XX : commutator (pauliYY a b) (pauliXX b c) =
      -(2 * Complex.I) • (pauliYAt a * pauliZAt b * pauliXAt c) := by
    rw [commutator_eq, pauliXX_eq, pauliYY_eq]
    have hc1 : Commute (pauliYAt a) (pauliXAt b) :=
      commute_of_supportedOn_singleton_ne hab (supportedOn_pauliYAt a) (supportedOn_pauliXAt b)
    have hc2 : Commute (pauliYAt a) (pauliXAt c) :=
      commute_of_supportedOn_singleton_ne hac (supportedOn_pauliYAt a) (supportedOn_pauliXAt c)
    have hc3 : Commute (pauliYAt b) (pauliXAt c) :=
      commute_of_supportedOn_singleton_ne hbc (supportedOn_pauliYAt b) (supportedOn_pauliXAt c)
    have hL : pauliYAt a * pauliYAt b * (pauliXAt b * pauliXAt c) =
        (-Complex.I) • (pauliYAt a * pauliZAt b * pauliXAt c) := by
      calc
        pauliYAt a * pauliYAt b * (pauliXAt b * pauliXAt c)
          = pauliYAt a * (pauliYAt b * pauliXAt b) * pauliXAt c := by simp only [Matrix.mul_assoc]
        _ = pauliYAt a * ((-Complex.I) • pauliZAt b) * pauliXAt c := by rw [pauliYAt_mul_pauliXAt]
        _ = (-Complex.I) • (pauliYAt a * pauliZAt b * pauliXAt c) := by
            simp only [mul_smul_comm, smul_mul_assoc]
    have hR : pauliXAt b * pauliXAt c * (pauliYAt a * pauliYAt b) =
        Complex.I • (pauliYAt a * pauliZAt b * pauliXAt c) := by
      calc
        pauliXAt b * pauliXAt c * (pauliYAt a * pauliYAt b)
          = pauliXAt b * (pauliXAt c * pauliYAt a) * pauliYAt b := by simp only [Matrix.mul_assoc]
        _ = pauliXAt b * (pauliYAt a * pauliXAt c) * pauliYAt b := by rw [hc2.symm.eq]
        _ = (pauliXAt b * pauliYAt a) * (pauliXAt c * pauliYAt b) := by simp only [Matrix.mul_assoc]
        _ = (pauliYAt a * pauliXAt b) * (pauliYAt b * pauliXAt c) := by
            rw [hc1.symm.eq, hc3.symm.eq]
        _ = pauliYAt a * (pauliXAt b * pauliYAt b) * pauliXAt c := by simp only [Matrix.mul_assoc]
        _ = pauliYAt a * (Complex.I • pauliZAt b) * pauliXAt c := by rw [pauliXAt_mul_pauliYAt]
        _ = Complex.I • (pauliYAt a * pauliZAt b * pauliXAt c) := by
            simp only [mul_smul_comm, smul_mul_assoc]
    rw [hL, hR]
    ext σ τ
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hXX_XX, hYY_YY, hXX_YY, hYY_XX, zero_add, add_zero, smul_sub, neg_smul, sub_eq_add_neg]

end CircuitSynthesis

end Papers.arxiv_2606_14447
