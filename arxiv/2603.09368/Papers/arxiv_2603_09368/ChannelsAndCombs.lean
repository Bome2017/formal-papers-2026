module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Wiesner, Anna Pappa, "Verified
   delegated quantum computation requires techniques beyond cut-and-choose", arXiv:2603.09368,
   https://arxiv.org/abs/2603.09368. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09368.QuantumFoundations
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-!
# CPTP Quantum Channels, Diamond Distance, and Quantum `n`-Combs

This module formalizes finite-dimensional completely positive trace-preserving (CPTP) quantum
channels, the diamond distance `(1/2) |||Φ - Ψ|||_1`, and quantum `n`-combs (channel networks)
needed for the general-tests results in Appendix A of `arXiv:2603.09368`.

All results are proved unconditionally under standard Lean axioms, building on
`Cslib.Quantum.traceDistance_kraus_le`, `Cslib.Quantum.traceDistance_densityConj`,
`Cslib.Quantum.traceDistance_sum_smul_le`, and `Matrix.IsHermitian.spectral_theorem`:

* `QuantumChannel`: a finite-Kraus CPTP map `ρ ↦ ∑ a, K a * ρ * (K a)ᴴ` with
  `∑ a, (K a)ᴴ * K a = 1`, together with identity, unitary conjugation, sequential composition,
  and ancilla tensoring `Φ ⊗ id_γ`.
* `exists_pureState_convex_comb`: spectral decomposition of any density matrix into a convex
  combination of pure states.
* `traceDistance_tensorId_pureState_eq_canon`: purification reduction showing that for any finite
  ancilla `δ` and unit vector `u ∈ ℂ^{ι × δ}`, the trace distance
  `D((Φ ⊗ id_δ)(|u⟩⟨u|), (Ψ ⊗ id_δ)(|u⟩⟨u|))` is achieved by a pure state on `ℂ^{ι × ι}`
  (Watrous 2018, Theorem 3.51).
* `diamondDistance`: `sup_{‖ψ‖ = 1} D((Φ ⊗ id_ι)(|ψ⟩⟨ψ|), (Ψ ⊗ id_ι)(|ψ⟩⟨ψ|))`, proving
  domination of arbitrary-ancilla trace distance (Watrous 2018, Theorem 3.46), unitary invariance
  (Watrous 2018, Proposition 3.48 / Theorem 3.49), and exact evaluation
  `diamondDistance (unitary T) (unitary T^α) ≤ |sin (α / 2)|` for the last-qubit phase-gate attack.
* `QuantumComb`: an inductive `n`-comb intertwining `n` hole channels on `ℂ^ι` with `n + 1` CPTP
  teeth connected by arbitrary finite-dimensional memory registers, together with the comb
  diamond-distance contraction bound `D(((B.eval E) ⊗ id_γ)(ρ), ((B.eval F) ⊗ id_γ)(ρ)) ≤
  ∑ i, diamondDistance (E i) (F i)`.
-/

public section

namespace Papers.arxiv_2603_09368

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder ComplexOrder Kronecker BigOperators

/-! ### CPTP quantum channels via Kraus operators -/

section Channels

/-- A completely positive trace-preserving (CPTP) quantum channel `ℂ^ι → ℂ^κ` given by a finite
Kraus decomposition `ρ ↦ ∑ a, K_a ρ K_a†` with `∑ a, K_a† K_a = 1`. -/
structure QuantumChannel (ι κ : Type*) [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] where
  /-- Number of Kraus operators. -/
  krausNum : ℕ
  /-- The Kraus operators `K_a : Matrix κ ι ℂ`. -/
  kraus : Fin krausNum → Matrix κ ι ℂ
  /-- Trace-preserving completeness relation `∑ a, K_aᴴ * K_a = 1`. -/
  complete : ∑ a : Fin krausNum, (kraus a)ᴴ * kraus a = 1

namespace QuantumChannel

variable {ι κ μ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

/-- Action of a CPTP channel on an operator `ρ : Matrix ι ι ℂ`. -/
@[expose] def apply (Φ : QuantumChannel ι κ) (ρ : Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  ∑ a : Fin Φ.krausNum, Φ.kraus a * ρ * (Φ.kraus a)ᴴ

/-- Channel action is additive. -/
theorem apply_add (Φ : QuantumChannel ι κ) (ρ σ : Matrix ι ι ℂ) :
    Φ.apply (ρ + σ) = Φ.apply ρ + Φ.apply σ := by
  simp only [apply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

/-- Channel action commutes with scalar multiplication. -/
theorem apply_smul (Φ : QuantumChannel ι κ) (c : ℂ) (ρ : Matrix ι ι ℂ) :
    Φ.apply (c • ρ) = c • Φ.apply ρ := by
  simp only [apply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- Channel action commutes with finite sums. -/
theorem apply_sum {α : Type*} (Φ : QuantumChannel ι κ) (s : Finset α)
    (ρ : α → Matrix ι ι ℂ) :
    Φ.apply (∑ x ∈ s, ρ x) = ∑ x ∈ s, Φ.apply (ρ x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [apply]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, apply_add, ih]

/-- CPTP channels preserve positive semidefiniteness. -/
theorem apply_posSemidef (Φ : QuantumChannel ι κ) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (Φ.apply ρ).PosSemidef := by
  unfold apply
  classical
  induction (Finset.univ : Finset (Fin Φ.krausNum)) using Finset.induction_on with
  | empty => simpa using PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hρ.mul_mul_conjTranspose_same (Φ.kraus a)).add ih

/-- CPTP channels preserve trace. -/
theorem trace_apply (Φ : QuantumChannel ι κ) (ρ : Matrix ι ι ℂ) :
    (Φ.apply ρ).trace = ρ.trace := by
  unfold apply
  rw [Matrix.trace_sum]
  have hterm (a : Fin Φ.krausNum) :
      (Φ.kraus a * ρ * (Φ.kraus a)ᴴ).trace = ((Φ.kraus a)ᴴ * Φ.kraus a * ρ).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  simp_rw [hterm]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, Φ.complete, Matrix.one_mul]

/-- CPTP channels map density matrices to density matrices. -/
theorem apply_isDensityMatrix (Φ : QuantumChannel ι κ) {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) : IsDensityMatrix (Φ.apply ρ) where
  posSemidef := Φ.apply_posSemidef hρ.posSemidef
  trace_eq_one := by rw [Φ.trace_apply, hρ.trace_eq_one]

/-- Data-processing inequality for trace norm under a CPTP channel. -/
theorem traceNorm_apply_le (Φ : QuantumChannel ι κ) (Δ : Matrix ι ι ℂ) :
    (Φ.apply Δ).traceNorm ≤ Δ.traceNorm :=
  Cslib.Quantum.traceNorm_kraus_le Finset.univ Φ.kraus Φ.complete Δ

/-- Data-processing inequality for trace distance under a CPTP channel. -/
theorem traceDistance_apply_le (Φ : QuantumChannel ι κ) (ρ σ : Matrix ι ι ℂ) :
    traceDistance (Φ.apply ρ) (Φ.apply σ) ≤ traceDistance ρ σ :=
  Cslib.Quantum.traceDistance_kraus_le Finset.univ Φ.kraus Φ.complete ρ σ

/-- The unitary channel `ρ ↦ U * ρ * Uᴴ`. -/
def unitary (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) : QuantumChannel ι ι where
  krausNum := 1
  kraus := fun _ => U
  complete := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    exact (Matrix.mem_unitaryGroup_iff').mp hU

/-- Applying a unitary channel conjugates by `U`. -/
theorem unitary_apply (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (ρ : Matrix ι ι ℂ) :
    (unitary U hU).apply ρ = U * ρ * Uᴴ := by
  change ∑ _ : Fin 1, U * ρ * Uᴴ = U * ρ * Uᴴ
  simp

/-- The identity channel on `ℂ^α`. -/
def id (α : Type*) [Fintype α] [DecidableEq α] : QuantumChannel α α :=
  unitary 1 (one_mem _)

/-- The unitary channel for `1` equals `QuantumChannel.id`. -/
theorem unitary_one_eq_id : unitary (1 : Matrix ι ι ℂ) (one_mem _) = QuantumChannel.id ι := by rfl

/-- Applying the identity channel fixes every operator. -/
theorem id_apply (ρ : Matrix ι ι ℂ) : (QuantumChannel.id ι).apply ρ = ρ := by
  simp [QuantumChannel.id, unitary_apply]

/-- Sequential composition `Ψ ∘ Φ` of two CPTP channels. -/
def comp (Ψ : QuantumChannel κ μ) (Φ : QuantumChannel ι κ) : QuantumChannel ι μ where
  krausNum := Ψ.krausNum * Φ.krausNum
  kraus := fun idx =>
    let p := finProdFinEquiv.symm idx
    Ψ.kraus p.1 * Φ.kraus p.2
  complete := by
    have hsum :
        ∑ idx : Fin (Ψ.krausNum * Φ.krausNum),
            (Ψ.kraus (finProdFinEquiv.symm idx).1 * Φ.kraus (finProdFinEquiv.symm idx).2)ᴴ *
              (Ψ.kraus (finProdFinEquiv.symm idx).1 * Φ.kraus (finProdFinEquiv.symm idx).2) =
          ∑ p : Fin Ψ.krausNum × Fin Φ.krausNum,
            (Ψ.kraus p.1 * Φ.kraus p.2)ᴴ * (Ψ.kraus p.1 * Φ.kraus p.2) :=
      Equiv.sum_comp finProdFinEquiv.symm
        (fun p : Fin Ψ.krausNum × Fin Φ.krausNum =>
          (Ψ.kraus p.1 * Φ.kraus p.2)ᴴ * (Ψ.kraus p.1 * Φ.kraus p.2))
    rw [hsum, Fintype.sum_prod_type, Finset.sum_comm]
    have hinner (b : Fin Φ.krausNum) :
        ∑ a : Fin Ψ.krausNum, (Ψ.kraus a * Φ.kraus b)ᴴ * (Ψ.kraus a * Φ.kraus b) =
          (Φ.kraus b)ᴴ * Φ.kraus b := by
      have hterm (a : Fin Ψ.krausNum) :
          (Ψ.kraus a * Φ.kraus b)ᴴ * (Ψ.kraus a * Φ.kraus b) =
            (Φ.kraus b)ᴴ * ((Ψ.kraus a)ᴴ * Ψ.kraus a) * Φ.kraus b := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
      simp_rw [hterm]
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, Ψ.complete, Matrix.mul_one]
    simp_rw [hinner]
    exact Φ.complete

/-- Composition evaluates as sequential application. -/
theorem comp_apply (Ψ : QuantumChannel κ μ) (Φ : QuantumChannel ι κ) (ρ : Matrix ι ι ℂ) :
    (Ψ.comp Φ).apply ρ = Ψ.apply (Φ.apply ρ) := by
  unfold apply comp
  dsimp only
  have hsum :
      ∑ idx : Fin (Ψ.krausNum * Φ.krausNum),
          Ψ.kraus (finProdFinEquiv.symm idx).1 * Φ.kraus (finProdFinEquiv.symm idx).2 * ρ *
            (Ψ.kraus (finProdFinEquiv.symm idx).1 * Φ.kraus (finProdFinEquiv.symm idx).2)ᴴ =
        ∑ p : Fin Ψ.krausNum × Fin Φ.krausNum,
          Ψ.kraus p.1 * Φ.kraus p.2 * ρ * (Ψ.kraus p.1 * Φ.kraus p.2)ᴴ :=
    Equiv.sum_comp finProdFinEquiv.symm
      (fun p : Fin Ψ.krausNum × Fin Φ.krausNum =>
        Ψ.kraus p.1 * Φ.kraus p.2 * ρ * (Ψ.kraus p.1 * Φ.kraus p.2)ᴴ)
  rw [hsum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Tensoring a channel `Φ` with the identity channel on an ancilla `γ`: `Φ ⊗ id_γ`. -/
@[expose] def tensorId (Φ : QuantumChannel ι κ) (γ : Type*) [Fintype γ] [DecidableEq γ] :
    QuantumChannel (ι × γ) (κ × γ) where
  krausNum := Φ.krausNum
  kraus := fun a => Φ.kraus a ⊗ₖ (1 : Matrix γ γ ℂ)
  complete := by
    have hterm (a : Fin Φ.krausNum) :
        (Φ.kraus a ⊗ₖ (1 : Matrix γ γ ℂ))ᴴ * (Φ.kraus a ⊗ₖ (1 : Matrix γ γ ℂ)) =
          ((Φ.kraus a)ᴴ * Φ.kraus a) ⊗ₖ (1 : Matrix γ γ ℂ) := by
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
    simp_rw [hterm]
    have hsum :
        ∑ a : Fin Φ.krausNum, ((Φ.kraus a)ᴴ * Φ.kraus a) ⊗ₖ (1 : Matrix γ γ ℂ) =
          (∑ a : Fin Φ.krausNum, (Φ.kraus a)ᴴ * Φ.kraus a) ⊗ₖ (1 : Matrix γ γ ℂ) := by
      ext ⟨i₁, g₁⟩ ⟨i₂, g₂⟩
      simp [Matrix.sum_apply, Finset.sum_mul]
    rw [hsum, Φ.complete, one_kronecker_one]

/-- `tensorId` respects channel composition. -/
theorem tensorId_comp_apply (Ψ : QuantumChannel κ μ) (Φ : QuantumChannel ι κ)
    (γ : Type*) [Fintype γ] [DecidableEq γ] (ρ : Matrix (ι × γ) (ι × γ) ℂ) :
    ((Ψ.comp Φ).tensorId γ).apply ρ = (Ψ.tensorId γ).apply ((Φ.tensorId γ).apply ρ) := by
  rw [← comp_apply]
  unfold apply tensorId comp
  dsimp only
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [← mul_kronecker_mul, Matrix.mul_one]

/-- `tensorId` of a unitary channel conjugates by `U ⊗ₖ 1`. -/
theorem tensorId_unitary_apply (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (γ : Type*) [Fintype γ] [DecidableEq γ] (ρ : Matrix (ι × γ) (ι × γ) ℂ) :
    ((unitary U hU).tensorId γ).apply ρ =
      (U ⊗ₖ (1 : Matrix γ γ ℂ)) * ρ * (U ⊗ₖ (1 : Matrix γ γ ℂ))ᴴ := by
  change ∑ _ : Fin 1, (U ⊗ₖ (1 : Matrix γ γ ℂ)) * ρ * (U ⊗ₖ (1 : Matrix γ γ ℂ))ᴴ = _
  simp

/-- `tensorId` of the identity channel fixes every operator. -/
theorem tensorId_id_apply (γ : Type*) [Fintype γ] [DecidableEq γ]
    (ρ : Matrix (ι × γ) (ι × γ) ℂ) :
    ((QuantumChannel.id ι).tensorId γ).apply ρ = ρ := by
  rw [QuantumChannel.id, tensorId_unitary_apply, one_kronecker_one, conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one]

/-- `Φ ⊗ id` commutes with ancilla-only conjugation `densityConj (1 ⊗ₖ V)`. -/
theorem tensorId_apply_densityConj_one_kronecker {γ γ' : Type*}
    [Fintype γ] [DecidableEq γ] [Fintype γ'] [DecidableEq γ'] (Φ : QuantumChannel ι κ)
    (V : Matrix γ' γ ℂ) (ρ : Matrix (ι × γ) (ι × γ) ℂ) :
    (Φ.tensorId γ').apply (densityConj ((1 : Matrix ι ι ℂ) ⊗ₖ V) ρ) =
      densityConj ((1 : Matrix κ κ ℂ) ⊗ₖ V) ((Φ.tensorId γ).apply ρ) := by
  unfold apply tensorId
  dsimp only
  rw [densityConj_apply, densityConj_apply, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hcomm :
      (Φ.kraus a ⊗ₖ (1 : Matrix γ' γ' ℂ)) * ((1 : Matrix ι ι ℂ) ⊗ₖ V) =
        ((1 : Matrix κ κ ℂ) ⊗ₖ V) * (Φ.kraus a ⊗ₖ (1 : Matrix γ γ ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one]
  have hcommH :
      ((1 : Matrix ι ι ℂ) ⊗ₖ V)ᴴ * (Φ.kraus a ⊗ₖ (1 : Matrix γ' γ' ℂ))ᴴ =
        (Φ.kraus a ⊗ₖ (1 : Matrix γ γ ℂ))ᴴ * ((1 : Matrix κ κ ℂ) ⊗ₖ V)ᴴ := by
    rw [← conjTranspose_mul, ← conjTranspose_mul, hcomm]
  calc
    (Φ.kraus a ⊗ₖ (1 : Matrix γ' γ' ℂ)) *
          (((1 : Matrix ι ι ℂ) ⊗ₖ V) * ρ * ((1 : Matrix ι ι ℂ) ⊗ₖ V)ᴴ) *
          (Φ.kraus a ⊗ₖ (1 : Matrix γ' γ' ℂ))ᴴ
        = ((Φ.kraus a ⊗ₖ (1 : Matrix γ' γ' ℂ)) * ((1 : Matrix ι ι ℂ) ⊗ₖ V)) * ρ *
            (((1 : Matrix ι ι ℂ) ⊗ₖ V)ᴴ * (Φ.kraus a ⊗ₖ (1 : Matrix γ' γ' ℂ))ᴴ) := by
          simp only [Matrix.mul_assoc]
    _ = (((1 : Matrix κ κ ℂ) ⊗ₖ V) * (Φ.kraus a ⊗ₖ (1 : Matrix γ γ ℂ))) * ρ *
            ((Φ.kraus a ⊗ₖ (1 : Matrix γ γ ℂ))ᴴ * ((1 : Matrix κ κ ℂ) ⊗ₖ V)ᴴ) := by
          rw [hcomm, hcommH]
    _ = ((1 : Matrix κ κ ℂ) ⊗ₖ V) *
          ((Φ.kraus a ⊗ₖ (1 : Matrix γ γ ℂ)) * ρ * (Φ.kraus a ⊗ₖ (1 : Matrix γ γ ℂ))ᴴ) *
          ((1 : Matrix κ κ ℂ) ⊗ₖ V)ᴴ := by
          simp only [Matrix.mul_assoc]

/-- Reassociating `(ι × μ) × γ ≃ ι × (μ × γ)` intertwines `(Φ.tensorId μ).tensorId γ` with
`Φ.tensorId (μ × γ)`. -/
theorem reindex_tensorId_tensorId_apply {γ : Type*} [Fintype γ] [DecidableEq γ]
    (Φ : QuantumChannel ι κ)
    (ρ : Matrix ((ι × μ) × γ) ((ι × μ) × γ) ℂ) :
    Matrix.reindex (Equiv.prodAssoc κ μ γ) (Equiv.prodAssoc κ μ γ)
        (((Φ.tensorId μ).tensorId γ).apply ρ) =
      (Φ.tensorId (μ × γ)).apply
        (Matrix.reindex (Equiv.prodAssoc ι μ γ) (Equiv.prodAssoc ι μ γ) ρ) := by
  unfold apply tensorId
  dsimp only
  let eκ := Equiv.prodAssoc κ μ γ
  let eι := Equiv.prodAssoc ι μ γ
  have hterm (a : Fin Φ.krausNum) :
      Matrix.reindex eκ eκ
          (((Φ.kraus a ⊗ₖ (1 : Matrix μ μ ℂ)) ⊗ₖ (1 : Matrix γ γ ℂ)) * ρ *
            ((Φ.kraus a ⊗ₖ (1 : Matrix μ μ ℂ)) ⊗ₖ (1 : Matrix γ γ ℂ))ᴴ) =
        (Φ.kraus a ⊗ₖ (1 : Matrix (μ × γ) (μ × γ) ℂ)) * Matrix.reindex eι eι ρ *
          (Φ.kraus a ⊗ₖ (1 : Matrix (μ × γ) (μ × γ) ℂ))ᴴ := by
    have hK : Matrix.reindex eκ eι ((Φ.kraus a ⊗ₖ (1 : Matrix μ μ ℂ)) ⊗ₖ (1 : Matrix γ γ ℂ)) =
        Φ.kraus a ⊗ₖ (1 : Matrix (μ × γ) (μ × γ) ℂ) := by
      ext ⟨k, m, g⟩ ⟨i, m', g'⟩
      by_cases hm : m = m' <;> by_cases hg : g = g' <;>
        simp [eκ, eι, Matrix.reindex_apply, hm, hg]
    have hKH : Matrix.reindex eι eκ (((Φ.kraus a ⊗ₖ (1 : Matrix μ μ ℂ)) ⊗ₖ (1 : Matrix γ γ ℂ))ᴴ) =
        (Φ.kraus a ⊗ₖ (1 : Matrix (μ × γ) (μ × γ) ℂ))ᴴ := by
      rw [← hK]
      ext x y
      simp [Matrix.reindex_apply, conjTranspose_apply]
    conv_rhs => rw [← hKH, ← hK]
    simp only [Matrix.reindex_apply]
    rw [← Matrix.submatrix_mul_equiv _ _ _ eι.symm, ← Matrix.submatrix_mul_equiv _ _ _ eι.symm]
  ext x y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := congrFun (congrFun (hterm a) x) y
  simpa [eκ, eι, Matrix.reindex_apply] using h

end QuantumChannel

end Channels

/-! ### Spectral convex decomposition and purification reduction for diamond distance -/

section DiamondDistance

variable {ι κ δ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype δ] [DecidableEq δ]

omit [DecidableEq ι] in
/-- Spectral decomposition of a density matrix into a convex combination of pure states. -/
theorem exists_pureState_convex_comb {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    ∃ (w : ι → ℝ) (u : ι → EuclideanSpace ℂ ι),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, ‖u i‖ = 1) ∧
      ρ = ∑ i : ι, (w i : ℂ) • pureState (u i) := by
  classical
  let hH : ρ.IsHermitian := hρ.posSemidef.isHermitian
  refine ⟨hH.eigenvalues, fun i => hH.eigenvectorBasis i,
    fun i => hρ.posSemidef.eigenvalues_nonneg i, ?_,
    fun i => hH.eigenvectorBasis.orthonormal.1 i, ?_⟩
  · have htr := hH.trace_eq_sum_eigenvalues
    rw [hρ.trace_eq_one] at htr
    have hre := congrArg Complex.re htr
    simp only [Complex.one_re, Complex.re_sum] at hre
    exact hre.symm
  · have hspec : ρ = (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
        diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
        (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
      simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hH.spectral_theorem
    conv_lhs => rw [hspec]
    ext x y
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, conjTranspose_apply, Matrix.sum_apply,
      Matrix.smul_apply, pureState_apply, Matrix.IsHermitian.eigenvectorUnitary_apply,
      Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => by ring

/-- Unitary matrices preserve Euclidean norm under `Matrix.toEuclideanLin`. -/
theorem norm_toEuclideanLin_of_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (ψ : EuclideanSpace ℂ n) :
    ‖U.toEuclideanLin ψ‖ = ‖ψ‖ := by
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  have htr : (pureState (U.toEuclideanLin ψ)).trace = (pureState ψ).trace := by
    rw [← densityConj_pureState, densityConj_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      hUU, Matrix.one_mul]
  rw [trace_pureState, trace_pureState] at htr
  have hsq : ‖U.toEuclideanLin ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    have hre := congrArg Complex.re htr
    rw [Complex.ofReal_re, Complex.ofReal_re] at hre
    exact hre
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Purification ancilla reduction** (Watrous 2018, Theorem 3.51): for any finite ancilla `δ` and
any unit vector `u ∈ ℂ^{ι × δ}`, there exists a unit vector `v ∈ ℂ^{ι × ι}` giving the exact same
trace distance under `Φ ⊗ id` vs `Ψ ⊗ id`. -/
theorem traceDistance_tensorId_pureState_eq_canon (Φ Ψ : QuantumChannel ι κ)
    (u : EuclideanSpace ℂ (ι × δ)) (hu : ‖u‖ = 1) :
    ∃ v : EuclideanSpace ℂ (ι × ι), ‖v‖ = 1 ∧
      traceDistance ((Φ.tensorId δ).apply (pureState u)) ((Ψ.tensorId δ).apply (pureState u)) =
        traceDistance ((Φ.tensorId ι).apply (pureState v)) ((Ψ.tensorId ι).apply (pureState v))
          := by
  classical
  let M : Matrix ι δ ℂ := coefficients u
  let H : Matrix ι ι ℂ := M * Mᴴ
  have hH_psd : H.PosSemidef := posSemidef_self_mul_conjTranspose M
  have hH : H.IsHermitian := hH_psd.isHermitian
  let e : ι → EuclideanSpace ℂ ι := fun j => hH.eigenvectorBasis j
  let μ : ι → ℝ := hH.eigenvalues
  let S := { j : ι // 0 < μ j }
  have hμ_nn : ∀ j, 0 ≤ μ j := fun j => hH_psd.eigenvalues_nonneg j
  have hdot_M (x y : ι → ℂ) :
      star (Mᴴ *ᵥ x) ⬝ᵥ (Mᴴ *ᵥ y) = star x ⬝ᵥ (H *ᵥ y) := by
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, conjTranspose_conjTranspose,
      ← dotProduct_mulVec]
  have hM_mulVec_zero : ∀ j, μ j = 0 → Mᴴ *ᵥ (e j).ofLp = 0 := by
    intro j hj
    have hdot : star (Mᴴ *ᵥ (e j).ofLp) ⬝ᵥ (Mᴴ *ᵥ (e j).ofLp) = 0 := by
      rw [hdot_M, hH.mulVec_eigenvectorBasis j]
      simp [μ, hj]
    have hnorm : ‖(WithLp.toLp 2 (Mᴴ *ᵥ (e j).ofLp) : EuclideanSpace ℂ δ)‖ ^ 2 = 0 := by
      have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
        (WithLp.toLp 2 (Mᴴ *ᵥ (e j).ofLp) : EuclideanSpace ℂ δ)
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h2
      have hre := congrArg Complex.re h2
      rw [hdot, Complex.zero_re] at hre
      simpa [← Complex.ofReal_pow, Complex.ofReal_re] using hre.symm
    have hv0 : (WithLp.toLp 2 (Mᴴ *ᵥ (e j).ofLp) : EuclideanSpace ℂ δ) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    exact congrArg WithLp.ofLp hv0
  let v₀ : EuclideanSpace ℂ (ι × S) :=
    WithLp.toLp 2 fun p => ((Real.sqrt (μ p.2.1) : ℝ) : ℂ) * (e p.2.1).ofLp p.1
  let V₀ : Matrix δ S ℂ :=
    Matrix.of fun d j =>
      (((Real.sqrt (μ j.1))⁻¹ : ℝ) : ℂ) * star ((Mᴴ *ᵥ (e j.1).ofLp) d)
  let J : Matrix ι S ℂ := Matrix.of fun i j => if i = j.1 then 1 else 0
  have hV₀_iso : V₀ᴴ * V₀ = 1 := by
    ext j₁ j₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hdot_eq :
        star (star (e j₁.1).ofLp ⬝ᵥ (H *ᵥ (e j₂.1).ofLp)) =
          ∑ d : δ, (Mᴴ *ᵥ (e j₁.1).ofLp) d * star ((Mᴴ *ᵥ (e j₂.1).ofLp) d) := by
      rw [← hdot_M, dotProduct, star_sum]
      refine Finset.sum_congr rfl fun d _ => by simp [star_mul']
    have hsum :
        ∑ d : δ, V₀ᴴ j₁ d * V₀ d j₂ =
          (((Real.sqrt (μ j₁.1))⁻¹ * (Real.sqrt (μ j₂.1))⁻¹ : ℝ) : ℂ) *
            star (star (e j₁.1).ofLp ⬝ᵥ (H *ᵥ (e j₂.1).ofLp)) := by
      rw [hdot_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [V₀, conjTranspose_apply, Matrix.of_apply, star_mul', star_star,
        Complex.ofReal_mul]
      rw [Complex.star_def, Complex.conj_ofReal]
      ring
    rw [hsum, hH.mulVec_eigenvectorBasis j₂.1]
    have hinner :
        star (e j₁.1).ofLp ⬝ᵥ ((μ j₂.1 : ℝ) • (e j₂.1).ofLp) =
          (μ j₂.1 : ℂ) * inner ℂ (e j₁.1) (e j₂.1) := by
      rw [dotProduct_smul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm,
        Complex.real_smul]
    rw [hinner]
    by_cases hij : j₁ = j₂
    · subst hij
      have he1 : inner ℂ (e j₁.1) (e j₁.1) = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hH.eigenvectorBasis.orthonormal.1 j₁.1]
        norm_num
      rw [he1, mul_one, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        ← mul_inv, Real.mul_self_sqrt j₁.2.le, inv_mul_cancel₀ j₁.2.ne', Complex.ofReal_one]
      simp
    · have hne : j₁.1 ≠ j₂.1 := fun h => hij (Subtype.ext h)
      have he0 : inner ℂ (e j₁.1) (e j₂.1) = 0 := hH.eigenvectorBasis.orthonormal.2 hne
      simp [he0, hij]
  have hJ_iso : Jᴴ * J = 1 := by
    ext j₁ j₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [J, conjTranspose_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single j₁.1]
    · by_cases hij : j₁ = j₂
      · subst hij; simp
      · have hne : j₁.1 ≠ j₂.1 := fun h => hij (Subtype.ext h)
        simp [hij, hne]
    · intro i _ hi
      simp [hi]
    · intro h; exact absurd (Finset.mem_univ j₁.1) h
  have hV₀_v₀ : ((1 : Matrix ι ι ℂ) ⊗ₖ V₀) *ᵥ v₀.ofLp = u.ofLp := by
    ext ⟨i, d⟩
    rw [one_kronecker_mulVec_apply, mulVec, dotProduct]
    have hterm (j : S) :
        V₀ d j * v₀.ofLp (i, j) = star ((Mᴴ *ᵥ (e j.1).ofLp) d) * (e j.1).ofLp i := by
      simp only [V₀, v₀, Matrix.of_apply]
      have hcancel :
          (((Real.sqrt (μ j.1))⁻¹ : ℝ) : ℂ) * ((Real.sqrt (μ j.1) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr j.2).ne', Complex.ofReal_one]
      calc
        (((Real.sqrt (μ j.1))⁻¹ : ℝ) : ℂ) * star ((Mᴴ *ᵥ (e j.1).ofLp) d) *
            (((Real.sqrt (μ j.1) : ℝ) : ℂ) * (e j.1).ofLp i)
            = ((((Real.sqrt (μ j.1))⁻¹ : ℝ) : ℂ) * ((Real.sqrt (μ j.1) : ℝ) : ℂ)) *
                (star ((Mᴴ *ᵥ (e j.1).ofLp) d) * (e j.1).ofLp i) := by ring
        _ = star ((Mᴴ *ᵥ (e j.1).ofLp) d) * (e j.1).ofLp i := by rw [hcancel, one_mul]
    simp_rw [hterm]
    have hsum_all :
        ∑ j : S, star ((Mᴴ *ᵥ (e j.1).ofLp) d) * (e j.1).ofLp i =
          ∑ j : ι, star ((Mᴴ *ᵥ (e j).ofLp) d) * (e j).ofLp i := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun j : ι => 0 < μ j)
        (fun x => by simp) (fun j => star ((Mᴴ *ᵥ (e j).ofLp) d) * (e j).ofLp i)]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
      have hle0 : μ j ≤ 0 := not_lt.mp (by simpa using hj)
      have h0 : μ j = 0 := le_antisymm hle0 (hμ_nn j)
      rw [hM_mulVec_zero j h0, Pi.zero_apply, star_zero, zero_mul]
    rw [hsum_all]
    have hexpand :
        ∑ j : ι, star ((Mᴴ *ᵥ (e j).ofLp) d) * (e j).ofLp i =
          ∑ i' : ι, ((hH.eigenvectorUnitary : Matrix ι ι ℂ) *
            (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ) i i' * M i' d := by
      have hterm' (j : ι) :
          star ((Mᴴ *ᵥ (e j).ofLp) d) * (e j).ofLp i =
            ∑ i' : ι, (e j).ofLp i * star ((e j).ofLp i') * M i' d := by
        simp only [mulVec, dotProduct, conjTranspose_apply, star_sum, star_mul', star_star,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun i' _ => by ring
      simp_rw [hterm']
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [conjTranspose_apply, Matrix.IsHermitian.eigenvectorUnitary_apply, e]
    have hUU : (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
        (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ = 1 :=
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
    rw [hexpand, hUU]
    simp [Matrix.one_apply, M, coefficients]
  have h1V₀_iso :
      ((1 : Matrix ι ι ℂ) ⊗ₖ V₀)ᴴ * ((1 : Matrix ι ι ℂ) ⊗ₖ V₀) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, hV₀_iso,
      one_kronecker_one]
  have h1J_iso :
      ((1 : Matrix ι ι ℂ) ⊗ₖ J)ᴴ * ((1 : Matrix ι ι ℂ) ⊗ₖ J) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, hJ_iso,
      one_kronecker_one]
  have h1V₀_iso_κ :
      ((1 : Matrix κ κ ℂ) ⊗ₖ V₀)ᴴ * ((1 : Matrix κ κ ℂ) ⊗ₖ V₀) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, hV₀_iso,
      one_kronecker_one]
  have h1J_iso_κ :
      ((1 : Matrix κ κ ℂ) ⊗ₖ J)ᴴ * ((1 : Matrix κ κ ℂ) ⊗ₖ J) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, hJ_iso,
      one_kronecker_one]
  let v : EuclideanSpace ℂ (ι × ι) := ((1 : Matrix ι ι ℂ) ⊗ₖ J).toEuclideanLin v₀
  have hu_pure : pureState u = densityConj ((1 : Matrix ι ι ℂ) ⊗ₖ V₀) (pureState v₀) := by
    rw [densityConj_pureState]
    congr 1
    ext p
    exact (congrFun hV₀_v₀ p).symm
  have hv_pure : pureState v = densityConj ((1 : Matrix ι ι ℂ) ⊗ₖ J) (pureState v₀) :=
    (densityConj_pureState ((1 : Matrix ι ι ℂ) ⊗ₖ J) v₀).symm
  have hv₀_norm : ‖v₀‖ = 1 := by
    have htr : (pureState u).trace = (pureState v₀).trace := by
      rw [hu_pure, densityConj_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1V₀_iso,
        Matrix.one_mul]
    rw [trace_pureState, trace_pureState, hu, one_pow] at htr
    have hsq : ‖v₀‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re htr
      rw [Complex.ofReal_re, Complex.ofReal_re] at hre
      exact hre.symm
    nlinarith [norm_nonneg v₀]
  have hv_norm : ‖v‖ = 1 := by
    have htr : (pureState v).trace = (pureState v₀).trace := by
      rw [hv_pure, densityConj_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1J_iso,
        Matrix.one_mul]
    rw [trace_pureState, trace_pureState, hv₀_norm, one_pow] at htr
    have hsq : ‖v‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re htr
      rw [Complex.ofReal_re, Complex.ofReal_re] at hre
      exact hre
    nlinarith [norm_nonneg v]
  refine ⟨v, hv_norm, ?_⟩
  rw [hu_pure, hv_pure,
    Φ.tensorId_apply_densityConj_one_kronecker V₀,
    Ψ.tensorId_apply_densityConj_one_kronecker V₀,
    Φ.tensorId_apply_densityConj_one_kronecker J,
    Ψ.tensorId_apply_densityConj_one_kronecker J,
    traceDistance_densityConj h1V₀_iso_κ,
    traceDistance_densityConj h1J_iso_κ]

/-- The **diamond distance** `(1/2) |||Φ - Ψ|||_1` between two CPTP channels `Φ, Ψ : ℂ^ι → ℂ^κ`,
defined as the supremum of `traceDistance ((Φ ⊗ id_ι)(|ψ⟩⟨ψ|)) ((Ψ ⊗ id_ι)(|ψ⟩⟨ψ|))` over all
unit vectors `ψ ∈ ℂ^{ι × ι}` (Watrous 2018, Theorem 3.51). -/
noncomputable def diamondDistance (Φ Ψ : QuantumChannel ι κ) : ℝ :=
  sSup { r : ℝ | ∃ ψ : EuclideanSpace ℂ (ι × ι), ‖ψ‖ = 1 ∧
    r = traceDistance ((Φ.tensorId ι).apply (pureState ψ))
      ((Ψ.tensorId ι).apply (pureState ψ)) }

/-- The set of pure-state trace distances defining `diamondDistance` is bounded above by `1`. -/
theorem diamondDistance_bddAbove (Φ Ψ : QuantumChannel ι κ) :
    BddAbove { r : ℝ | ∃ ψ : EuclideanSpace ℂ (ι × ι), ‖ψ‖ = 1 ∧
      r = traceDistance ((Φ.tensorId ι).apply (pureState ψ))
        ((Ψ.tensorId ι).apply (pureState ψ)) } := by
  refine ⟨1, ?_⟩
  rintro r ⟨ψ, hψ, rfl⟩
  exact traceDistance_le_one
    ((Φ.tensorId ι).apply_isDensityMatrix (isDensityMatrix_pureState hψ))
    ((Ψ.tensorId ι).apply_isDensityMatrix (isDensityMatrix_pureState hψ))

/-- For any finite ancilla `δ` and any density matrix `ρ` on `ι × δ`, the trace distance
`D((Φ ⊗ id_δ)(ρ), (Ψ ⊗ id_δ)(ρ))` is bounded above by `diamondDistance Φ Ψ`
(Watrous 2018, Theorem 3.46 & Theorem 3.51). -/
theorem traceDistance_tensorId_le_diamondDistance (Φ Ψ : QuantumChannel ι κ)
    {ρ : Matrix (ι × δ) (ι × δ) ℂ} (hρ : IsDensityMatrix ρ) :
    traceDistance ((Φ.tensorId δ).apply ρ) ((Ψ.tensorId δ).apply ρ) ≤ diamondDistance Φ Ψ := by
  obtain ⟨w, u, hw_nn, hw_sum, hu_norm, hdecomp⟩ := exists_pureState_convex_comb hρ
  rw [hdecomp, (Φ.tensorId δ).apply_sum, (Ψ.tensorId δ).apply_sum]
  have hsmulΦ :
      (∑ i : ι × δ, (Φ.tensorId δ).apply ((w i : ℂ) • pureState (u i))) =
        ∑ i : ι × δ, (w i : ℂ) • (Φ.tensorId δ).apply (pureState (u i)) :=
    Finset.sum_congr rfl fun i _ => (Φ.tensorId δ).apply_smul _ _
  have hsmulΨ :
      (∑ i : ι × δ, (Ψ.tensorId δ).apply ((w i : ℂ) • pureState (u i))) =
        ∑ i : ι × δ, (w i : ℂ) • (Ψ.tensorId δ).apply (pureState (u i)) :=
    Finset.sum_congr rfl fun i _ => (Ψ.tensorId δ).apply_smul _ _
  rw [hsmulΦ, hsmulΨ]
  have hconv := traceDistance_sum_smul_le Finset.univ w (fun i _ => hw_nn i)
    (fun i => (Φ.tensorId δ).apply (pureState (u i)))
    (fun i => (Ψ.tensorId δ).apply (pureState (u i)))
  have hterm (i : ι × δ) :
      traceDistance ((Φ.tensorId δ).apply (pureState (u i)))
        ((Ψ.tensorId δ).apply (pureState (u i))) ≤ diamondDistance Φ Ψ := by
    obtain ⟨v, hv_norm, heq⟩ := traceDistance_tensorId_pureState_eq_canon Φ Ψ (u i) (hu_norm i)
    rw [heq]
    exact le_csSup (diamondDistance_bddAbove Φ Ψ) ⟨v, hv_norm, rfl⟩
  calc
    traceDistance (∑ i : ι × δ, (w i : ℂ) • (Φ.tensorId δ).apply (pureState (u i)))
        (∑ i : ι × δ, (w i : ℂ) • (Ψ.tensorId δ).apply (pureState (u i)))
        ≤ ∑ i : ι × δ, w i * traceDistance ((Φ.tensorId δ).apply (pureState (u i)))
            ((Ψ.tensorId δ).apply (pureState (u i))) := hconv
    _ ≤ ∑ i : ι × δ, w i * diamondDistance Φ Ψ :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hterm i) (hw_nn i)
    _ = (∑ i : ι × δ, w i) * diamondDistance Φ Ψ := (Finset.sum_mul _ _ _).symm
    _ = diamondDistance Φ Ψ := by rw [hw_sum, one_mul]

/-- Exact diamond distance for the single-qubit phase gate (`arXiv:2603.09368`, lines 527–538):
`diamondDistance (id Bool) (unitary (phaseGate α)) = |sin (α / 2)|`. -/
theorem diamondDistance_id_phaseGate (α : ℝ) :
    diamondDistance (QuantumChannel.id Bool)
      (QuantumChannel.unitary (phaseGate α) (phaseGate_mem_unitaryGroup α)) =
      |Real.sin (α / 2)| := by
  have hset_nonempty : { r : ℝ | ∃ ψ : EuclideanSpace ℂ (Bool × Bool), ‖ψ‖ = 1 ∧
      r = traceDistance (((QuantumChannel.id Bool).tensorId Bool).apply (pureState ψ))
        (((QuantumChannel.unitary (phaseGate α)
          (phaseGate_mem_unitaryGroup α)).tensorId Bool).apply (pureState ψ)) }.Nonempty :=
    ⟨_, prodState plusState plusState, by rw [norm_prodState, norm_plusState, mul_one], rfl⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le hset_nonempty ?_
    rintro r ⟨ψ, hψ, rfl⟩
    rw [QuantumChannel.id, QuantumChannel.tensorId_unitary_apply,
      QuantumChannel.tensorId_unitary_apply]
    let W := phaseGate α ⊗ₖ (1 : Matrix Bool Bool ℂ)
    have h1 : ((1 : Matrix Bool Bool ℂ) ⊗ₖ (1 : Matrix Bool Bool ℂ)) * pureState ψ *
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ (1 : Matrix Bool Bool ℂ))ᴴ = pureState ψ := by
      rw [one_kronecker_one, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    have h2 : W * pureState ψ * Wᴴ = pureState (W.toEuclideanLin ψ) := by
      simpa only [densityConj_apply] using densityConj_pureState W ψ
    have hW_mem : W ∈ Matrix.unitaryGroup (Bool × Bool) ℂ :=
      Matrix.kronecker_mem_unitary (phaseGate_mem_unitaryGroup α) (one_mem _)
    have hnorm2 : ‖W.toEuclideanLin ψ‖ = 1 :=
      (norm_toEuclideanLin_of_mem_unitaryGroup hW_mem ψ).trans hψ
    rw [h1, h2, traceDistance_pureState hψ hnorm2]
    have hdiag : W =
        Matrix.diagonal (fun p : Bool × Bool => if p.1 then Complex.exp (Complex.I * α) else 1)
          := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;>
        simp [W, phaseGate_apply, ha, hb]
    have hW_vec : W.toEuclideanLin ψ =
        WithLp.toLp 2 ((Matrix.diagonal fun p : Bool × Bool =>
          if p.1 = true then Complex.exp (Complex.I * α) else 1) *ᵥ ψ.ofLp) := by
      rw [hdiag]; rfl
    rw [hW_vec]
    have hge := norm_inner_diagPhase_sq_ge_cos_sq (fun p : Bool × Bool => p.1 = true) α ψ hψ
    have hsub : 1 - ‖inner ℂ ψ (WithLp.toLp 2
        ((Matrix.diagonal fun p : Bool × Bool =>
          if p.1 = true then Complex.exp (Complex.I * α) else 1) *ᵥ ψ.ofLp))‖ ^ 2 ≤
        Real.sin (α / 2) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (α / 2)]
    calc
      Real.sqrt (1 - ‖inner ℂ ψ (WithLp.toLp 2
          ((Matrix.diagonal fun p : Bool × Bool =>
            if p.1 = true then Complex.exp (Complex.I * α) else 1) *ᵥ ψ.ofLp))‖ ^ 2)
          ≤ Real.sqrt (Real.sin (α / 2) ^ 2) := Real.sqrt_le_sqrt hsub
      _ = |Real.sin (α / 2)| := Real.sqrt_sq_eq_abs _
  · let ψ : EuclideanSpace ℂ (Bool × Bool) := prodState plusState plusState
    have hψ : ‖ψ‖ = 1 := by rw [norm_prodState, norm_plusState, mul_one]
    have hmem : traceDistance (((QuantumChannel.id Bool).tensorId Bool).apply (pureState ψ))
        (((QuantumChannel.unitary (phaseGate α)
          (phaseGate_mem_unitaryGroup α)).tensorId Bool).apply (pureState ψ)) ≤
        diamondDistance (QuantumChannel.id Bool)
          (QuantumChannel.unitary (phaseGate α) (phaseGate_mem_unitaryGroup α)) :=
      le_csSup (diamondDistance_bddAbove _ _) ⟨ψ, hψ, rfl⟩
    have hval : traceDistance (((QuantumChannel.id Bool).tensorId Bool).apply (pureState ψ))
        (((QuantumChannel.unitary (phaseGate α)
          (phaseGate_mem_unitaryGroup α)).tensorId Bool).apply (pureState ψ)) =
        |Real.sin (α / 2)| := by
      rw [QuantumChannel.id, QuantumChannel.tensorId_unitary_apply,
        QuantumChannel.tensorId_unitary_apply, one_kronecker_one, conjTranspose_one,
        Matrix.one_mul, Matrix.mul_one]
      have h2 : (phaseGate α ⊗ₖ (1 : Matrix Bool Bool ℂ)) * pureState ψ *
          (phaseGate α ⊗ₖ (1 : Matrix Bool Bool ℂ))ᴴ =
          pureState (prodState (plusPhaseState α) plusState) := by
        simpa only [densityConj_apply, phaseGate_mulVec_plusState] using
          densityConj_kronecker_pureState (phaseGate α) plusState plusState
      have hpp : inner ℂ plusState plusState = 1 := by
        rw [inner_self_eq_norm_sq_to_K, norm_plusState]
        norm_num
      rw [h2, traceDistance_pureState hψ
        (by rw [norm_prodState, norm_plusPhaseState, norm_plusState, mul_one]),
        inner_prodState, hpp, mul_one, norm_inner_plusState_plusPhaseState_sq,
        ← Real.sin_sq, Real.sqrt_sq_eq_abs]
    linarith

/-- Diamond distance between any `k`-qubit unitary `T` and its last-qubit phase-rotated attack
`T^α` (applied either before or after `T`) is at most `|sin (α / 2)|`
(`arXiv:2603.09368`, lines 519–538). -/
theorem diamondDistance_unitary_lastQubitPhase_le {k : ℕ} (hk : 0 < k) (α : ℝ)
    (T : Matrix (QubitBasis k) (QubitBasis k) ℂ)
    (hT : T ∈ Matrix.unitaryGroup (QubitBasis k) ℂ) (after : Bool) :
    let D := lastQubitPhaseGate k hk α
    let Tα := if after then D * T else T * D
    have hTα : Tα ∈ Matrix.unitaryGroup (QubitBasis k) ℂ := by
      cases after
      · exact mul_mem hT (lastQubitPhaseGate_mem_unitaryGroup k hk α)
      · exact mul_mem (lastQubitPhaseGate_mem_unitaryGroup k hk α) hT
    diamondDistance (QuantumChannel.unitary T hT) (QuantumChannel.unitary Tα hTα) ≤
      |Real.sin (α / 2)| := by
  intro D Tα hTα
  have hset_ne : { r : ℝ | ∃ ψ : EuclideanSpace ℂ (QubitBasis k × QubitBasis k), ‖ψ‖ = 1 ∧
      r = traceDistance (((QuantumChannel.unitary T hT).tensorId (QubitBasis k)).apply
            (pureState ψ))
          (((QuantumChannel.unitary Tα hTα).tensorId (QubitBasis k)).apply
            (pureState ψ)) }.Nonempty :=
    ⟨_, prodState (plusTensor k) (plusTensor k),
      by rw [norm_prodState, norm_plusTensor, mul_one], rfl⟩
  refine csSup_le hset_ne ?_
  rintro r ⟨ψ, hψ, rfl⟩
  rw [QuantumChannel.tensorId_unitary_apply, QuantumChannel.tensorId_unitary_apply]
  let U1 : Matrix (QubitBasis k × QubitBasis k) (QubitBasis k × QubitBasis k) ℂ :=
    T ⊗ₖ (1 : Matrix (QubitBasis k) (QubitBasis k) ℂ)
  let U2 : Matrix (QubitBasis k × QubitBasis k) (QubitBasis k × QubitBasis k) ℂ :=
    Tα ⊗ₖ (1 : Matrix (QubitBasis k) (QubitBasis k) ℂ)
  have hU1_mem : U1 ∈ Matrix.unitaryGroup (QubitBasis k × QubitBasis k) ℂ :=
    Matrix.kronecker_mem_unitary hT (one_mem _)
  have hU2_mem : U2 ∈ Matrix.unitaryGroup (QubitBasis k × QubitBasis k) ℂ :=
    Matrix.kronecker_mem_unitary hTα (one_mem _)
  have hp1 : U1 * pureState ψ * U1ᴴ = pureState (U1.toEuclideanLin ψ) := by
    simpa only [densityConj_apply] using densityConj_pureState U1 ψ
  have hp2 : U2 * pureState ψ * U2ᴴ = pureState (U2.toEuclideanLin ψ) := by
    simpa only [densityConj_apply] using densityConj_pureState U2 ψ
  have hn1 : ‖U1.toEuclideanLin ψ‖ = 1 :=
    (norm_toEuclideanLin_of_mem_unitaryGroup hU1_mem ψ).trans hψ
  have hn2 : ‖U2.toEuclideanLin ψ‖ = 1 :=
    (norm_toEuclideanLin_of_mem_unitaryGroup hU2_mem ψ).trans hψ
  change traceDistance (U1 * pureState ψ * U1ᴴ) (U2 * pureState ψ * U2ᴴ) ≤ |Real.sin (α / 2)|
  rw [hp1, hp2, traceDistance_pureState hn1 hn2]
  have hD_diag : D ⊗ₖ (1 : Matrix (QubitBasis k) (QubitBasis k) ℂ) =
      Matrix.diagonal (fun p : QubitBasis k × QubitBasis k =>
        if p.1 ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ then Complex.exp (Complex.I * α) else 1) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;>
      simp [D, lastQubitPhaseGate_apply, ha, hb]
  have hge : Real.cos (α / 2) ^ 2 ≤
      ‖inner ℂ (U1.toEuclideanLin ψ) (U2.toEuclideanLin ψ)‖ ^ 2 := by
    cases after
    · have hU12 : U1ᴴ * U2 = D ⊗ₖ (1 : Matrix (QubitBasis k) (QubitBasis k) ℂ) := by
        have hTT : Tᴴ * T = 1 := (Matrix.mem_unitaryGroup_iff').mp hT
        dsimp only [U1, U2, Tα]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
          ← Matrix.mul_assoc, hTT, Matrix.one_mul]
      have hin_eq :
          inner ℂ (U1.toEuclideanLin ψ) (U2.toEuclideanLin ψ) =
            inner ℂ ψ (WithLp.toLp 2
              ((D ⊗ₖ (1 : Matrix (QubitBasis k) (QubitBasis k) ℂ)) *ᵥ ψ.ofLp)) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct_comm, dotProduct_comm _ (star ψ.ofLp)]
        change star (U1 *ᵥ ψ.ofLp) ⬝ᵥ (U2 *ᵥ ψ.ofLp) =
          star ψ.ofLp ⬝ᵥ ((D ⊗ₖ (1 : Matrix (QubitBasis k) (QubitBasis k) ℂ)) *ᵥ ψ.ofLp)
        rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← hU12, ← dotProduct_mulVec]
      rw [hin_eq, hD_diag]
      exact norm_inner_diagPhase_sq_ge_cos_sq
        (fun p : QubitBasis k × QubitBasis k => p.1 ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = true)
        α ψ hψ
    · have hU2_eq : U2 = (D ⊗ₖ (1 : Matrix (QubitBasis k) (QubitBasis k) ℂ)) * U1 := by
        dsimp only [U1, U2, Tα]
        simp only [↓reduceIte]
        rw [← mul_kronecker_mul, Matrix.one_mul]
      have hin_eq :
          inner ℂ (U1.toEuclideanLin ψ) (U2.toEuclideanLin ψ) =
            inner ℂ (U1.toEuclideanLin ψ)
              (WithLp.toLp 2 ((D ⊗ₖ (1 : Matrix (QubitBasis k) (QubitBasis k) ℂ)) *ᵥ
                (U1.toEuclideanLin ψ).ofLp)) := by
        congr 1
        ext p
        change (U2 *ᵥ ψ.ofLp) p = ((D ⊗ₖ (1 : Matrix (QubitBasis k) (QubitBasis k) ℂ)) *ᵥ
          (U1 *ᵥ ψ.ofLp)) p
        rw [hU2_eq, mulVec_mulVec]
      rw [hin_eq, hD_diag]
      exact norm_inner_diagPhase_sq_ge_cos_sq
        (fun p : QubitBasis k × QubitBasis k => p.1 ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = true)
        α (U1.toEuclideanLin ψ) hn1
  have hsub : 1 - ‖inner ℂ (U1.toEuclideanLin ψ) (U2.toEuclideanLin ψ)‖ ^ 2 ≤
      Real.sin (α / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (α / 2)]
  calc
    Real.sqrt (1 - ‖inner ℂ (U1.toEuclideanLin ψ) (U2.toEuclideanLin ψ)‖ ^ 2)
        ≤ Real.sqrt (Real.sin (α / 2) ^ 2) := Real.sqrt_le_sqrt hsub
    _ = |Real.sin (α / 2)| := Real.sqrt_sq_eq_abs _

end DiamondDistance

/-! ### Quantum `n`-combs and comb contraction in diamond distance -/

section QuantumCombs

/-- A **quantum `n`-comb** (channel network, `arXiv:2603.09368`, Appendix A) with `n` holes of
dimension `ℂ^ι`, taking an input register `ℂ^α` to an output register `ℂ^ω` by intertwining `n`
hole channels with `n + 1` CPTP teeth connected by arbitrary finite-dimensional memory registers
`ℂ^{memDim}`. -/
inductive QuantumComb (ι : Type) [Fintype ι] [DecidableEq ι] :
    ℕ → (α ω : Type) → [Fintype α] → [DecidableEq α] → [Fintype ω] → [DecidableEq ω] → Type 1
  | zero {α ω : Type} [Fintype α] [DecidableEq α] [Fintype ω] [DecidableEq ω]
      (tooth : QuantumChannel α ω) : QuantumComb ι 0 α ω
  | succ {n : ℕ} {α ω : Type} [Fintype α] [DecidableEq α] [Fintype ω] [DecidableEq ω]
      (memDim : ℕ)
      (firstTooth : QuantumChannel α (ι × Fin memDim))
      (rest : QuantumComb ι n (ι × Fin memDim) ω) :
      QuantumComb ι (n + 1) α ω

namespace QuantumComb

/-- Plugging a sequence of `n` CPTP channels `E : Fin n → QuantumChannel ι ι` into the `n` holes
of an `n`-comb `B` produces a CPTP channel `α → ω`. -/
@[expose] def eval {ι : Type} [Fintype ι] [DecidableEq ι] :
    ∀ {n : ℕ} {α ω : Type} [Fintype α] [DecidableEq α] [Fintype ω] [DecidableEq ω],
      QuantumComb ι n α ω → (Fin n → QuantumChannel ι ι) → QuantumChannel α ω
  | 0, _, _, _, _, _, _, QuantumComb.zero tooth, _ => tooth
  | _ + 1, _, _, _, _, _, _, QuantumComb.succ memDim firstTooth rest, E =>
      (rest.eval (fun j => E j.succ)).comp (((E 0).tensorId (Fin memDim)).comp firstTooth)

/-- **Comb contraction bound** (`arXiv:2603.09368`, Lemma 1 / Watrous 2018 / Broadbent–Popa 2023):
for any `n`-comb `B`, any ancilla `γ`, any density matrix `ρ` on `α × γ`, and any two sequences
`E, F` of `n` hole channels on `ℂ^ι`,
`traceDistance ((B.eval E ⊗ id_γ)(ρ)) ((B.eval F ⊗ id_γ)(ρ)) ≤ ∑ i, diamondDistance (E i) (F i)`. -/
theorem traceDistance_eval_tensorId_le {ι : Type} [Fintype ι] [DecidableEq ι] :
    ∀ {n : ℕ} {α ω γ : Type} [Fintype α] [DecidableEq α] [Fintype ω] [DecidableEq ω]
      [Fintype γ] [DecidableEq γ]
      (B : QuantumComb ι n α ω) (E F : Fin n → QuantumChannel ι ι)
      {ρ : Matrix (α × γ) (α × γ) ℂ}, IsDensityMatrix ρ →
      traceDistance (((B.eval E).tensorId γ).apply ρ) (((B.eval F).tensorId γ).apply ρ) ≤
        ∑ i : Fin n, diamondDistance (E i) (F i)
  | 0, _, _, _, _, _, _, _, _, _, QuantumComb.zero tooth, _, _, ρ, _ => by
      simp [eval, traceDistance_self]
  | n + 1, α, ω, γ, _, _, _, _, _, _, QuantumComb.succ memDim firstTooth rest, E, F, ρ, hρ => by
      simp only [eval]
      rw [QuantumChannel.tensorId_comp_apply, QuantumChannel.tensorId_comp_apply,
        QuantumChannel.tensorId_comp_apply, QuantumChannel.tensorId_comp_apply]
      let σ₀ := (firstTooth.tensorId γ).apply ρ
      have hσ₀ : IsDensityMatrix σ₀ := (firstTooth.tensorId γ).apply_isDensityMatrix hρ
      let σE := (((E 0).tensorId (Fin memDim)).tensorId γ).apply σ₀
      let σF := (((F 0).tensorId (Fin memDim)).tensorId γ).apply σ₀
      have hσF : IsDensityMatrix σF :=
        (((F 0).tensorId (Fin memDim)).tensorId γ).apply_isDensityMatrix hσ₀
      let mid := ((rest.eval (fun j => E j.succ)).tensorId γ).apply σF
      have htri := traceDistance_triangle
        (((rest.eval (fun j => E j.succ)).tensorId γ).apply σE) mid
        (((rest.eval (fun j => F j.succ)).tensorId γ).apply σF)
      have h1 : traceDistance (((rest.eval (fun j => E j.succ)).tensorId γ).apply σE) mid ≤
          diamondDistance (E 0) (F 0) := by
        have hdp := ((rest.eval (fun j => E j.succ)).tensorId γ).traceDistance_apply_le σE σF
        have hreidx : traceDistance σE σF =
            traceDistance (((E 0).tensorId (Fin memDim × γ)).apply
                (Matrix.reindex (Equiv.prodAssoc ι (Fin memDim) γ)
                  (Equiv.prodAssoc ι (Fin memDim) γ) σ₀))
              (((F 0).tensorId (Fin memDim × γ)).apply
                (Matrix.reindex (Equiv.prodAssoc ι (Fin memDim) γ)
                  (Equiv.prodAssoc ι (Fin memDim) γ) σ₀)) := by
          rw [← traceDistance_reindex (Equiv.prodAssoc ι (Fin memDim) γ)]
          simp only [σE, σF, QuantumChannel.reindex_tensorId_tensorId_apply]
        have hσ₀_reidx : IsDensityMatrix
            (Matrix.reindex (Equiv.prodAssoc ι (Fin memDim) γ)
              (Equiv.prodAssoc ι (Fin memDim) γ) σ₀) :=
          ⟨hσ₀.posSemidef.submatrix (Equiv.prodAssoc ι (Fin memDim) γ).symm, by
            rw [Matrix.trace]
            have hsum := Equiv.sum_comp (Equiv.prodAssoc ι (Fin memDim) γ).symm
              (fun p => σ₀ p p)
            simpa [Matrix.reindex_apply, Matrix.trace] using hsum.trans hσ₀.trace_eq_one⟩
        exact hdp.trans (hreidx ▸ traceDistance_tensorId_le_diamondDistance (E 0) (F 0) hσ₀_reidx)
      have h2 := traceDistance_eval_tensorId_le rest (fun j => E j.succ) (fun j => F j.succ) hσF
      rw [Fin.sum_univ_succ]
      exact htri.trans (add_le_add h1 h2)

end QuantumComb

end QuantumCombs

end Papers.arxiv_2603_09368
