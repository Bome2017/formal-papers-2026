module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duaa Abdullah, "Quantum Fractional Revival
   and Entanglement Entropy in Unitary Cayley Graphs", arXiv:2605.13645,
   https://arxiv.org/abs/2605.13645. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.QuantumStateTransfer
public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
public import PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Analysis.Matrix.Entropy

import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Matrix.Normed

/-!
# Definitions and Spectral Theory of Unitary Cayley Graphs for Fractional Revival

This module sets up the core definitions and spectral machinery for continuous-time quantum
walks, quantum fractional revival (QFR), entanglement entropy, transfer fidelity, and the Fourier
diagonalization of unitary Cayley graphs `X_n` on `ZMod n`:

1. **Hamiltonian evolution and QFR**: `hamiltonianEvolution` (`U_H(t) = exp(-i t H)`),
   `HasFractionalRevivalAt`, `HasProperFractionalRevivalAt`, unitarity and column-amplitude
   characterizations for Hermitian Hamiltonians, and equivalences with
   `SimpleGraph.HasPerfectStateTransferAt` and `SimpleGraph.IsPeriodicAt`.
2. **Entanglement entropy and transfer fidelity**: `entanglementEntropy` in bits (bridged to
   `Real.binEntropy` and `Matrix.vonNeumannEntropy`) and `transferFidelity`.
3. **Fourier diagonalization and spectral projections of `unitaryCayleyGraph n`**:
   eigenvector identities via Ramanujan sums (`ZMod.ramanujanSum` / `ZMod.intRamanujanSum`) and
   Hölder's formula, entrywise Fourier expansion of `U_A(t)`, translation invariance, and exact
   Fourier formulas for the orthogonal spectral projections `(unitaryCayleyGraph n).spectralProj`.

## Main declarations

* `Papers.arxiv_2605_13645.hamiltonianEvolution`,
  `Papers.arxiv_2605_13645.HasFractionalRevivalAt`,
  `Papers.arxiv_2605_13645.HasProperFractionalRevivalAt`: time-evolution operator `U_H(t)` and
  quantum fractional revival predicates.
* `Papers.arxiv_2605_13645.hasFractionalRevivalAt_iff_of_isHermitian`,
  `Papers.arxiv_2605_13645.hasFractionalRevivalAt_iff_hasPerfectStateTransferAt_of_diag_eq_zero`,
  `Papers.arxiv_2605_13645.isPeriodicAt_iff_hamiltonianEvolution`: Hermitian QFR criterion and
  links to PST and periodicity.
* `Papers.arxiv_2605_13645.entanglementEntropy`,
  `Papers.arxiv_2605_13645.entanglementEntropy_eq_binEntropy`,
  `Papers.arxiv_2605_13645.entanglementEntropy_eq_vonNeumannEntropy`,
  `Papers.arxiv_2605_13645.transferFidelity`: two-qubit entanglement entropy in bits and
  channel transfer fidelity.
* `Papers.arxiv_2605_13645.fourierVec`, `Papers.arxiv_2605_13645.eigenvalue`,
  `Papers.arxiv_2605_13645.adjMatrix_mulVec_fourierVec`,
  `Papers.arxiv_2605_13645.hamiltonianEvolution_adjMatrix_unitaryCayleyGraph_apply`,
  `Papers.arxiv_2605_13645.spectralProj_unitaryCayleyGraph_mulVec_single`: Fourier
  diagonalization, time-evolution entries, and spectral projections of `unitaryCayleyGraph n`.

## Source correspondence

`Art05.tex` (`arXiv:2605.13645v1`):
* `\label{eq:evolution}`, `\label{def:qfr}`: `hamiltonianEvolution`, `HasFractionalRevivalAt`,
  `HasProperFractionalRevivalAt`.
* `\label{eq:eigenvalues}`, `\label{eqq02evolutionadj}`:
  `eigenvalue`, `eigenvalue_eq_holder`, `adjMatrix_mulVec_fourierVec`,
  `hamiltonianEvolution_adjMatrix_unitaryCayleyGraph_apply`.
* `\label{eqq01entropy}`, `\label{eqq01fidelity}`: `entanglementEntropy`,
  `entanglementEntropy_eq_binEntropy`, `entanglementEntropy_eq_vonNeumannEntropy`,
  `transferFidelity`.

## Formalization Notes

* Equation `\label{eqq01evolutionadj}` and `\label{eqq02evolutionadj}` omit the minus sign in the
  exponent from `\label{eq:evolution}` (`U_H(t) = exp(-i H t)`). Here `hamiltonianEvolution` and
  `hamiltonianEvolution_adjMatrix_unitaryCayleyGraph_apply` follow `\label{eq:evolution}` with
  `exp(-i λ_κ t)`.
-/

@[expose] public section

open scoped Matrix Topology

namespace Papers.arxiv_2605_13645

/-! ### 1. Hamiltonian Time Evolution and Quantum Fractional Revival -/

section EvolutionAndQFR

private lemma adjMatrix_complex_isHermitian {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℂ).IsHermitian := by
  ext i j
  by_cases h : G.Adj i j
  · simp [SimpleGraph.adjMatrix_apply, h, h.symm]
  · have hji : ¬ G.Adj j i := fun h' ↦ h h'.symm
    simp [SimpleGraph.adjMatrix_apply, h, hji]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Continuous-time quantum walk evolution operator `U_H(t) = exp(-i t H)` generated by a
complex matrix Hamiltonian `H` at real time `t`. -/
noncomputable def hamiltonianEvolution (H : Matrix V V ℂ) (t : ℝ) : Matrix V V ℂ :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)

/-- Definitional expansion of `hamiltonianEvolution`. -/
theorem hamiltonianEvolution_def (H : Matrix V V ℂ) (t : ℝ) :
    hamiltonianEvolution H t = NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) :=
  rfl

/-- At `t = 0`, the time-evolution operator `hamiltonianEvolution H 0` is the identity matrix. -/
@[simp, grind =]
theorem hamiltonianEvolution_zero (H : Matrix V V ℂ) : hamiltonianEvolution H 0 = 1 := by
  simp [hamiltonianEvolution_def, NormedSpace.exp_zero]

/-- One-parameter group law for `hamiltonianEvolution`: `U_H(s + t) = U_H(s) * U_H(t)`. -/
theorem hamiltonianEvolution_add (H : Matrix V V ℂ) (s t : ℝ) :
    hamiltonianEvolution H (s + t) = hamiltonianEvolution H s * hamiltonianEvolution H t := by
  rw [hamiltonianEvolution_def, hamiltonianEvolution_def, hamiltonianEvolution_def,
    ← Matrix.exp_add_of_commute]
  · congr 1
    push_cast
    rw [mul_add, add_smul]
  · exact ((Commute.refl H).smul_left _).smul_right _

/-- Conjugate transpose of `hamiltonianEvolution H t` for a Hermitian Hamiltonian `H`:
`U_H(t)ᴴ = U_H(-t)`. -/
@[simp, grind =]
theorem hamiltonianEvolution_conjTranspose {H : Matrix V V ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (hamiltonianEvolution H t)ᴴ = hamiltonianEvolution H (-t) := by
  rw [hamiltonianEvolution_def, hamiltonianEvolution_def, ← Matrix.exp_conjTranspose,
    Matrix.conjTranspose_smul, hH.eq]
  congr 1
  simp

/-- Right unitarity `U_H(t) * U_H(t)ᴴ = 1` for a Hermitian Hamiltonian `H`. -/
theorem hamiltonianEvolution_mul_conjTranspose {H : Matrix V V ℂ} (hH : H.IsHermitian) (t : ℝ) :
    hamiltonianEvolution H t * (hamiltonianEvolution H t)ᴴ = 1 := by
  rw [hamiltonianEvolution_conjTranspose hH, ← hamiltonianEvolution_add, add_neg_cancel,
    hamiltonianEvolution_zero]

/-- Left unitarity `U_H(t)ᴴ * U_H(t) = 1` for a Hermitian Hamiltonian `H`. -/
theorem hamiltonianEvolution_conjTranspose_mul {H : Matrix V V ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (hamiltonianEvolution H t)ᴴ * hamiltonianEvolution H t = 1 := by
  rw [hamiltonianEvolution_conjTranspose hH, ← hamiltonianEvolution_add, neg_add_cancel,
    hamiltonianEvolution_zero]

/-- Column-norm conservation `∑ w, ‖U_H(t) w u‖ ^ 2 = 1` for a Hermitian Hamiltonian `H`. -/
theorem sum_norm_sq_hamiltonianEvolution_eq_one {H : Matrix V V ℂ} (hH : H.IsHermitian)
    (t : ℝ) (u : V) :
    ∑ w : V, ‖hamiltonianEvolution H t w u‖ ^ 2 = 1 := by
  have h := congrArg (fun M : Matrix V V ℂ ↦ (M u u).re)
    (hamiltonianEvolution_conjTranspose_mul hH t)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re,
    Complex.re_sum] at h
  rw [← h]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Every entry of `hamiltonianEvolution H t` has modulus at most `1` when `H` is Hermitian. -/
theorem norm_hamiltonianEvolution_apply_le_one {H : Matrix V V ℂ} (hH : H.IsHermitian)
    (t : ℝ) (v u : V) :
    ‖hamiltonianEvolution H t v u‖ ≤ 1 := by
  have hsq : ‖hamiltonianEvolution H t v u‖ ^ 2 ≤ 1 := by
    rw [← sum_norm_sq_hamiltonianEvolution_eq_one hH t u]
    exact Finset.single_le_sum (f := fun w ↦ ‖hamiltonianEvolution H t w u‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ v)
  nlinarith [norm_nonneg (hamiltonianEvolution H t v u)]

/-- For a simple graph `G`, `hamiltonianEvolution (G.adjMatrix ℂ) t` equals
`G.quantumWalk (-t)`. -/
theorem hamiltonianEvolution_adjMatrix_eq_quantumWalk_neg (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℝ) :
    hamiltonianEvolution (G.adjMatrix ℂ) t = G.quantumWalk (-t) := by
  rw [hamiltonianEvolution_def, SimpleGraph.quantumWalk_def]
  congr 1
  push_cast
  ring_nf

/-- Entrywise conjugation identifies `hamiltonianEvolution (G.adjMatrix ℂ) t` with
`G.quantumWalk t`. -/
theorem map_star_hamiltonianEvolution_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℝ) :
    (hamiltonianEvolution (G.adjMatrix ℂ) t).map star = G.quantumWalk t := by
  rw [hamiltonianEvolution_adjMatrix_eq_quantumWalk_neg, ← G.quantumWalk_conjTranspose]
  ext u v
  rw [Matrix.map_apply, Matrix.conjTranspose_apply, G.quantumWalk_apply_comm t v u]
  simp

/-- Entrywise relation `hamiltonianEvolution (G.adjMatrix ℂ) t v u = star (G.quantumWalk t v u)`. -/
theorem hamiltonianEvolution_adjMatrix_apply_eq_star_quantumWalk (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℝ) (v u : V) :
    hamiltonianEvolution (G.adjMatrix ℂ) t v u = star (G.quantumWalk t v u) := by
  have h := congrArg (fun M : Matrix V V ℂ ↦ star (M v u))
    (map_star_hamiltonianEvolution_adjMatrix G t)
  simpa using h

/-- Quantum fractional revival (QFR) between distinct vertices `u` and `v` at time `t > 0` under
Hamiltonian `H`: `U_H(t) e_u = α e_u + β e_v` with `‖α‖ ^ 2 + ‖β‖ ^ 2 = 1` and `β ≠ 0`. -/
def HasFractionalRevivalAt (H : Matrix V V ℂ) (u v : V) (t : ℝ) : Prop :=
  u ≠ v ∧ 0 < t ∧ ∃ α β : ℂ,
    ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 ∧ β ≠ 0 ∧
    hamiltonianEvolution H t *ᵥ Pi.single u 1 = α • Pi.single u 1 + β • Pi.single v 1

/-- Definitional expansion of `HasFractionalRevivalAt`. -/
theorem hasFractionalRevivalAt_def (H : Matrix V V ℂ) (u v : V) (t : ℝ) :
    HasFractionalRevivalAt H u v t ↔
      u ≠ v ∧ 0 < t ∧ ∃ α β : ℂ,
        ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 ∧ β ≠ 0 ∧
        hamiltonianEvolution H t *ᵥ Pi.single u 1 = α • Pi.single u 1 + β • Pi.single v 1 :=
  Iff.rfl

/-- Proper quantum fractional revival between distinct vertices `u` and `v` at time `t > 0`, where
both revival amplitudes `α` and `β` are nonzero. -/
def HasProperFractionalRevivalAt (H : Matrix V V ℂ) (u v : V) (t : ℝ) : Prop :=
  u ≠ v ∧ 0 < t ∧ ∃ α β : ℂ,
    ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 ∧ α ≠ 0 ∧ β ≠ 0 ∧
    hamiltonianEvolution H t *ᵥ Pi.single u 1 = α • Pi.single u 1 + β • Pi.single v 1

/-- Definitional expansion of `HasProperFractionalRevivalAt`. -/
theorem hasProperFractionalRevivalAt_def (H : Matrix V V ℂ) (u v : V) (t : ℝ) :
    HasProperFractionalRevivalAt H u v t ↔
      u ≠ v ∧ 0 < t ∧ ∃ α β : ℂ,
        ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 ∧ α ≠ 0 ∧ β ≠ 0 ∧
        hamiltonianEvolution H t *ᵥ Pi.single u 1 = α • Pi.single u 1 + β • Pi.single v 1 :=
  Iff.rfl

/-- Column criterion for a two-vertex superposition `U_H(t) e_u = α e_u + β e_v` (`u ≠ v`) when
`H` is Hermitian. -/
theorem hamiltonianEvolution_mulVec_single_eq_add_iff {H : Matrix V V ℂ} (hH : H.IsHermitian)
    (t : ℝ) {u v : V} (huv : u ≠ v) (α β : ℂ) :
    hamiltonianEvolution H t *ᵥ Pi.single u 1 = α • Pi.single u 1 + β • Pi.single v 1 ↔
      hamiltonianEvolution H t u u = α ∧ hamiltonianEvolution H t v u = β ∧
        ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 := by
  constructor
  · intro h
    have hu : hamiltonianEvolution H t u u = α := by
      simpa [huv.symm] using congrFun h u
    have hv : hamiltonianEvolution H t v u = β := by
      simpa [huv] using congrFun h v
    refine ⟨hu, hv, ?_⟩
    have hsum := sum_norm_sq_hamiltonianEvolution_eq_one hH t u
    have hcoord (w : V) :
        hamiltonianEvolution H t w u =
          ((α • Pi.single u (1 : ℂ) + β • Pi.single v (1 : ℂ)) : V → ℂ) w := by
      simpa using congrFun h w
    simp_rw [hcoord] at hsum
    have hpair : ∑ w ∈ ({u, v} : Finset V),
        ‖((α • Pi.single u (1 : ℂ) + β • Pi.single v (1 : ℂ)) : V → ℂ) w‖ ^ 2 =
          ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
      rw [Finset.sum_pair huv]
      simp [huv, huv.symm]
    have hzero : ∑ w ∈ Finset.univ \ ({u, v} : Finset V),
        ‖((α • Pi.single u (1 : ℂ) + β • Pi.single v (1 : ℂ)) : V → ℂ) w‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      simp [hw.2.1, hw.2.2]
    have huniv : Finset.univ = ({u, v} : Finset V) ∪ (Finset.univ \ ({u, v} : Finset V)) := by
      ext w
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_sdiff, true_and, true_iff]
      tauto
    rw [huniv, Finset.sum_union disjoint_sdiff_self_right, hpair, hzero, add_zero] at hsum
    exact hsum
  · rintro ⟨rfl, rfl, hnorm⟩
    funext w
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
    by_cases hwu : w = u
    · subst hwu; simp [huv.symm]
    · by_cases hwv : w = v
      · subst hwv; simp [huv]
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hwu, Pi.single_eq_of_ne hwv,
          smul_zero, add_zero]
        have hsum := sum_norm_sq_hamiltonianEvolution_eq_one hH t u
        have hpair : ∑ x ∈ ({u, v} : Finset V), ‖hamiltonianEvolution H t x u‖ ^ 2 = 1 := by
          rw [Finset.sum_pair huv]
          exact hnorm
        have hrest : ∑ x ∈ Finset.univ \ ({u, v} : Finset V),
            ‖hamiltonianEvolution H t x u‖ ^ 2 = 0 := by
          have huniv : Finset.univ = ({u, v} : Finset V) ∪ (Finset.univ \ ({u, v} : Finset V)) := by
            ext x
            simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_sdiff, true_and, true_iff]
            tauto
          rw [huniv, Finset.sum_union disjoint_sdiff_self_right, hpair] at hsum
          linarith
        have hwmem : w ∈ Finset.univ \ ({u, v} : Finset V) := by
          simp [hwu, hwv]
        have hwsq : ‖hamiltonianEvolution H t w u‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hrest w hwmem
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hwsq)

/-- Entrywise criterion for quantum fractional revival under a Hermitian Hamiltonian `H`:
`u ≠ v`, `0 < t`, `‖U_H(t)_{u,u}‖ ^ 2 + ‖U_H(t)_{v,u}‖ ^ 2 = 1`, and `U_H(t)_{v,u} ≠ 0`. -/
theorem hasFractionalRevivalAt_iff_of_isHermitian {H : Matrix V V ℂ} (hH : H.IsHermitian)
    (u v : V) (t : ℝ) :
    HasFractionalRevivalAt H u v t ↔
      u ≠ v ∧ 0 < t ∧
      ‖hamiltonianEvolution H t u u‖ ^ 2 + ‖hamiltonianEvolution H t v u‖ ^ 2 = 1 ∧
      hamiltonianEvolution H t v u ≠ 0 := by
  rw [hasFractionalRevivalAt_def]
  refine and_congr_right fun huv ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨α, β, _, hβ, hmul⟩
    obtain ⟨rfl, rfl, hnorm⟩ :=
      (hamiltonianEvolution_mulVec_single_eq_add_iff hH t huv α β).mp hmul
    exact ⟨hnorm, hβ⟩
  · rintro ⟨hnorm, hβ⟩
    exact ⟨hamiltonianEvolution H t u u, hamiltonianEvolution H t v u, hnorm, hβ,
      (hamiltonianEvolution_mulVec_single_eq_add_iff hH t huv _ _).mpr ⟨rfl, rfl, hnorm⟩⟩

/-- Entrywise criterion for proper quantum fractional revival under a Hermitian Hamiltonian `H`. -/
theorem hasProperFractionalRevivalAt_iff_of_isHermitian {H : Matrix V V ℂ} (hH : H.IsHermitian)
    (u v : V) (t : ℝ) :
    HasProperFractionalRevivalAt H u v t ↔
      u ≠ v ∧ 0 < t ∧
      ‖hamiltonianEvolution H t u u‖ ^ 2 + ‖hamiltonianEvolution H t v u‖ ^ 2 = 1 ∧
      hamiltonianEvolution H t u u ≠ 0 ∧ hamiltonianEvolution H t v u ≠ 0 := by
  rw [hasProperFractionalRevivalAt_def]
  refine and_congr_right fun huv ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨α, β, _, hα, hβ, hmul⟩
    obtain ⟨rfl, rfl, hnorm⟩ :=
      (hamiltonianEvolution_mulVec_single_eq_add_iff hH t huv α β).mp hmul
    exact ⟨hnorm, hα, hβ⟩
  · rintro ⟨hnorm, hα, hβ⟩
    exact ⟨hamiltonianEvolution H t u u, hamiltonianEvolution H t v u, hnorm, hα, hβ,
      (hamiltonianEvolution_mulVec_single_eq_add_iff hH t huv _ _).mpr ⟨rfl, rfl, hnorm⟩⟩

/-- Proper QFR is equivalent to QFR together with nonvanishing stay-at-home amplitude `α ≠ 0`. -/
theorem hasProperFractionalRevivalAt_iff_and_diag_ne_zero {H : Matrix V V ℂ} (hH : H.IsHermitian)
    (u v : V) (t : ℝ) :
    HasProperFractionalRevivalAt H u v t ↔
      HasFractionalRevivalAt H u v t ∧ hamiltonianEvolution H t u u ≠ 0 := by
  rw [hasProperFractionalRevivalAt_iff_of_isHermitian hH,
    hasFractionalRevivalAt_iff_of_isHermitian hH]
  tauto

/-- Perfect state transfer in `G` at time `t` is the degenerate `α = 0` case of adjacency QFR. -/
theorem hasFractionalRevivalAt_iff_hasPerfectStateTransferAt_of_diag_eq_zero
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (t : ℝ) :
    (HasFractionalRevivalAt (G.adjMatrix ℂ) u v t ∧
      hamiltonianEvolution (G.adjMatrix ℂ) t u u = 0) ↔
      G.HasPerfectStateTransferAt u v t := by
  have hH : (G.adjMatrix ℂ).IsHermitian := adjMatrix_complex_isHermitian G
  rw [hasFractionalRevivalAt_iff_of_isHermitian hH, G.hasPerfectStateTransferAt_iff_norm_eq_one,
    hamiltonianEvolution_adjMatrix_apply_eq_star_quantumWalk,
    hamiltonianEvolution_adjMatrix_apply_eq_star_quantumWalk, G.quantumWalk_apply_comm t v u]
  constructor
  · rintro ⟨⟨huv, ht, hnorm, _⟩, hdiag⟩
    refine ⟨huv, ht, ?_⟩
    rw [hdiag, norm_zero, sq, mul_zero, zero_add, norm_star] at hnorm
    nlinarith [norm_nonneg (G.quantumWalk t u v)]
  · rintro ⟨huv, ht, hnorm⟩
    have hnorm_star : ‖star (G.quantumWalk t u v)‖ = 1 := by simpa using hnorm
    have hne : star (G.quantumWalk t u v) ≠ 0 := fun h0 ↦ by simp [h0] at hnorm_star
    have hdiag : star (G.quantumWalk t u u) = 0 := by
      have hsum := sum_norm_sq_hamiltonianEvolution_eq_one hH t u
      have hpair : ∑ w ∈ ({u, v} : Finset V), ‖hamiltonianEvolution (G.adjMatrix ℂ) t w u‖ ^ 2 =
          ‖star (G.quantumWalk t u u)‖ ^ 2 + 1 := by
        rw [Finset.sum_pair huv, hamiltonianEvolution_adjMatrix_apply_eq_star_quantumWalk,
          hamiltonianEvolution_adjMatrix_apply_eq_star_quantumWalk, G.quantumWalk_apply_comm t v u,
          hnorm_star, one_pow]
      have hle : ∑ w ∈ ({u, v} : Finset V),
          ‖hamiltonianEvolution (G.adjMatrix ℂ) t w u‖ ^ 2 ≤ 1 := by
        rw [← hsum]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ ↦ sq_nonneg _)
      have hsq : ‖star (G.quantumWalk t u u)‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖star (G.quantumWalk t u u)‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    refine ⟨⟨huv, ht, ?_, hne⟩, hdiag⟩
    rw [hdiag, norm_zero, sq, mul_zero, zero_add, hnorm_star, one_pow]

/-- Adjacency QFR decomposes into PST (`α = 0`) and proper QFR (`α ≠ 0`). -/
theorem hasFractionalRevivalAt_iff_hasPerfectStateTransferAt_or_proper
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (t : ℝ) :
    HasFractionalRevivalAt (G.adjMatrix ℂ) u v t ↔
      G.HasPerfectStateTransferAt u v t ∨ HasProperFractionalRevivalAt (G.adjMatrix ℂ) u v t := by
  have hH : (G.adjMatrix ℂ).IsHermitian := adjMatrix_complex_isHermitian G
  rw [← hasFractionalRevivalAt_iff_hasPerfectStateTransferAt_of_diag_eq_zero,
    hasProperFractionalRevivalAt_iff_and_diag_ne_zero hH]
  tauto

/-- Periodicity of `G` at `u` with period `τ > 0` expressed via `hamiltonianEvolution`. -/
theorem isPeriodicAt_iff_hamiltonianEvolution (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) (τ : ℝ) :
    G.IsPeriodicAt u τ ↔
      0 < τ ∧ ∃ γ : ℂ, ‖γ‖ = 1 ∧
        hamiltonianEvolution (G.adjMatrix ℂ) τ *ᵥ Pi.single u 1 = γ • Pi.single u 1 := by
  have hH : (G.adjMatrix ℂ).IsHermitian := adjMatrix_complex_isHermitian G
  rw [G.isPeriodicAt_iff_norm_eq_one]
  refine and_congr_right fun _ ↦ ⟨fun hnorm ↦ ?_, fun ⟨γ, hγ, hmul⟩ ↦ ?_⟩
  · have hstar : ‖star (G.quantumWalk τ u u)‖ = 1 := by simpa using hnorm
    refine ⟨star (G.quantumWalk τ u u), hstar, funext fun w ↦ ?_⟩
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
    by_cases hwu : w = u
    · subst hwu
      simp [hamiltonianEvolution_adjMatrix_apply_eq_star_quantumWalk]
    · simp only [Pi.smul_apply, Pi.single_eq_of_ne hwu, smul_zero]
      have hsum := sum_norm_sq_hamiltonianEvolution_eq_one hH τ u
      have hsub : ({u} : Finset V) ⊆ Finset.univ :=
        Finset.singleton_subset_iff.mpr (Finset.mem_univ u)
      have hadd := Finset.sum_sdiff hsub
        (f := fun x ↦ ‖hamiltonianEvolution (G.adjMatrix ℂ) τ x u‖ ^ 2)
      rw [hsum, Finset.sum_singleton, hamiltonianEvolution_adjMatrix_apply_eq_star_quantumWalk,
        hstar, one_pow] at hadd
      have hzero : ∑ x ∈ Finset.univ \ {u},
          ‖hamiltonianEvolution (G.adjMatrix ℂ) τ x u‖ ^ 2 = 0 := by linarith
      have hwsq : ‖hamiltonianEvolution (G.adjMatrix ℂ) τ w u‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hzero w (by simp [hwu])
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hwsq)
  · have hu : star (G.quantumWalk τ u u) = γ := by
      rw [← hamiltonianEvolution_adjMatrix_apply_eq_star_quantumWalk]
      simpa using congrFun hmul u
    rw [← norm_star, hu, hγ]

end EvolutionAndQFR

/-! ### 2. Two-Level Entanglement Entropy and Transfer Fidelity -/

section EntropyAndFidelity

/-- Binary von Neumann entanglement entropy in bits of a two-vertex superposition `α |u⟩ + β |v⟩`,
defined as `S(α, β) = -‖α‖^2 log₂(‖α‖^2) - ‖β‖^2 log₂(‖β‖^2)` with `0 log₂ 0 = 0`. -/
noncomputable def entanglementEntropy (α β : ℂ) : ℝ :=
  -(‖α‖ ^ 2 * Real.logb 2 (‖α‖ ^ 2)) - ‖β‖ ^ 2 * Real.logb 2 (‖β‖ ^ 2)

/-- Definitional expansion of `entanglementEntropy`. -/
theorem entanglementEntropy_def (α β : ℂ) :
    entanglementEntropy α β =
      -(‖α‖ ^ 2 * Real.logb 2 (‖α‖ ^ 2)) - ‖β‖ ^ 2 * Real.logb 2 (‖β‖ ^ 2) :=
  rfl

/-- Bridge between `entanglementEntropy` (in bits) and Mathlib's natural-log `Real.binEntropy` when
`‖α‖ ^ 2 + ‖β‖ ^ 2 = 1`. -/
theorem entanglementEntropy_eq_binEntropy {α β : ℂ} (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    entanglementEntropy α β = Real.binEntropy (‖β‖ ^ 2) / Real.log 2 := by
  have hα : ‖α‖ ^ 2 = 1 - ‖β‖ ^ 2 := eq_sub_of_add_eq hnorm
  rw [entanglementEntropy_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← hα,
    Real.logb, Real.logb, Real.negMulLog, Real.negMulLog]
  ring

/-- Symmetric form of `entanglementEntropy_eq_binEntropy` in terms of `‖α‖ ^ 2`. -/
theorem entanglementEntropy_eq_binEntropy_left {α β : ℂ} (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    entanglementEntropy α β = Real.binEntropy (‖α‖ ^ 2) / Real.log 2 := by
  have hcomm : entanglementEntropy α β = entanglementEntropy β α := by
    simp only [entanglementEntropy_def]
    ring
  rw [hcomm, entanglementEntropy_eq_binEntropy (by linarith)]

/-- Two-level diagonal density matrix `diag(‖α‖ ^ 2, ‖β‖ ^ 2)` associated with revival amplitudes
`α` and `β`. -/
noncomputable def twoLevelDensityMatrix (α β : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i : Fin 2 ↦ ((if i = 0 then ‖α‖ ^ 2 else ‖β‖ ^ 2 : ℝ) : ℂ)

/-- Definitional expansion of `twoLevelDensityMatrix`. -/
theorem twoLevelDensityMatrix_def (α β : ℂ) :
    twoLevelDensityMatrix α β =
      Matrix.diagonal fun i : Fin 2 ↦ ((if i = 0 then ‖α‖ ^ 2 else ‖β‖ ^ 2 : ℝ) : ℂ) :=
  rfl

/-- Entrywise evaluation of `twoLevelDensityMatrix`. -/
@[simp]
theorem twoLevelDensityMatrix_apply (α β : ℂ) (i j : Fin 2) :
    twoLevelDensityMatrix α β i j =
      if i = j then ((if i = 0 then ‖α‖ ^ 2 else ‖β‖ ^ 2 : ℝ) : ℂ) else 0 := by
  simp [twoLevelDensityMatrix_def, Matrix.diagonal_apply]

/-- `twoLevelDensityMatrix α β` is Hermitian. -/
theorem twoLevelDensityMatrix_isHermitian (α β : ℂ) :
    (twoLevelDensityMatrix α β).IsHermitian := by
  rw [twoLevelDensityMatrix, Matrix.isHermitian_diagonal_iff]
  intro i
  exact Complex.conj_ofReal _

open scoped ComplexOrder in
/-- `twoLevelDensityMatrix α β` is positive semidefinite. -/
theorem twoLevelDensityMatrix_posSemidef (α β : ℂ) :
    (twoLevelDensityMatrix α β).PosSemidef := by
  rw [twoLevelDensityMatrix, Matrix.posSemidef_diagonal_iff]
  intro i
  fin_cases i
  · exact Complex.zero_le_real.mpr (sq_nonneg _)
  · exact Complex.zero_le_real.mpr (sq_nonneg _)

/-- Bridge between `entanglementEntropy` (in bits) and `TauCeti`'s `Matrix.vonNeumannEntropy` of
`twoLevelDensityMatrix α β`. -/
theorem entanglementEntropy_eq_vonNeumannEntropy (α β : ℂ) :
    (twoLevelDensityMatrix α β).vonNeumannEntropy / Real.log 2 = entanglementEntropy α β := by
  have hHerm : (twoLevelDensityMatrix α β).IsHermitian := twoLevelDensityMatrix_isHermitian α β
  have heig0 :
      Matrix.toEuclideanLin (twoLevelDensityMatrix α β) (PiLp.single 2 0 (1 : ℂ)) =
        ((‖α‖ ^ 2 : ℝ) : ℂ) • PiLp.single 2 0 (1 : ℂ) := by
    ext j
    fin_cases j <;> simp [Matrix.toLpLin_apply, twoLevelDensityMatrix, mul_comm]
  have heig1 :
      Matrix.toEuclideanLin (twoLevelDensityMatrix α β) (PiLp.single 2 1 (1 : ℂ)) =
        ((‖β‖ ^ 2 : ℝ) : ℂ) • PiLp.single 2 1 (1 : ℂ) := by
    ext j
    fin_cases j <;> simp [Matrix.toLpLin_apply, twoLevelDensityMatrix, mul_comm]
  have hcfc0 :
      (cfc Real.negMulLog (twoLevelDensityMatrix α β)) 0 0 =
        (Real.negMulLog (‖α‖ ^ 2) : ℂ) := by
    have hact := hHerm.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.negMulLog heig0
    have hi := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hact
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.single_apply, Fin.isValue,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      PiLp.smul_apply, smul_eq_mul] at hi
    exact hi
  have hcfc1 :
      (cfc Real.negMulLog (twoLevelDensityMatrix α β)) 1 1 =
        (Real.negMulLog (‖β‖ ^ 2) : ℂ) := by
    have hact := hHerm.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.negMulLog heig1
    have hi := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hact
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.single_apply, Fin.isValue,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      PiLp.smul_apply, smul_eq_mul] at hi
    exact hi
  have hvn : (twoLevelDensityMatrix α β).vonNeumannEntropy =
      Real.negMulLog (‖α‖ ^ 2) + Real.negMulLog (‖β‖ ^ 2) := by
    rw [Matrix.vonNeumannEntropy_def, Matrix.trace, Fin.sum_univ_two]
    simp [Matrix.diag_apply, hcfc0, hcfc1]
  rw [hvn]
  simp only [entanglementEntropy_def, Real.logb, Real.negMulLog]
  ring

/-- `entanglementEntropy α β` is nonnegative when `‖α‖ ^ 2 + ‖β‖ ^ 2 = 1`. -/
theorem entanglementEntropy_nonneg {α β : ℂ} (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    0 ≤ entanglementEntropy α β := by
  rw [entanglementEntropy_eq_binEntropy hnorm]
  have hle : ‖β‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖α‖]
  exact div_nonneg (Real.binEntropy_nonneg (sq_nonneg _) hle) (Real.log_nonneg one_le_two)

/-- `entanglementEntropy α β` is at most `1` bit when `‖α‖ ^ 2 + ‖β‖ ^ 2 = 1`. -/
theorem entanglementEntropy_le_one {α β : ℂ} (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    entanglementEntropy α β ≤ 1 := by
  rw [entanglementEntropy_eq_binEntropy hnorm]
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact (div_le_one hlog).mpr Real.binEntropy_le_log_two

/-- `entanglementEntropy α β = 0` iff `α = 0 ∨ β = 0` (under normalization
`‖α‖ ^ 2 + ‖β‖ ^ 2 = 1`). -/
theorem entanglementEntropy_eq_zero_iff {α β : ℂ} (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    entanglementEntropy α β = 0 ↔ α = 0 ∨ β = 0 := by
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
  rw [entanglementEntropy_eq_binEntropy hnorm, div_eq_zero_iff, or_iff_left hlog,
    Real.binEntropy_eq_zero]
  have hα : ‖α‖ ^ 2 = 1 - ‖β‖ ^ 2 := eq_sub_of_add_eq hnorm
  constructor
  · rintro (h | h)
    · right; exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
    · left; exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  · rintro (rfl | rfl)
    · right; simp at hα; linarith
    · left; simp

/-- `entanglementEntropy α β = 1` iff `‖α‖ = ‖β‖` (balanced QFR) under normalization
`‖α‖ ^ 2 + ‖β‖ ^ 2 = 1`. -/
theorem entanglementEntropy_eq_one_iff {α β : ℂ} (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    entanglementEntropy α β = 1 ↔ ‖α‖ = ‖β‖ := by
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
  rw [entanglementEntropy_eq_binEntropy hnorm, div_eq_one_iff_eq hlog]
  have hhalf : Real.binEntropy (‖β‖ ^ 2) = Real.log 2 ↔ ‖β‖ ^ 2 = 2⁻¹ := by
    constructor
    · intro h
      by_contra hne
      exact absurd h (Real.binEntropy_lt_log_two.mpr hne).ne
    · intro h
      rw [h, Real.binEntropy_two_inv]
  rw [hhalf]
  constructor
  · intro hβ
    have hα : ‖α‖ ^ 2 = 2⁻¹ := by linarith
    nlinarith [norm_nonneg α, norm_nonneg β]
  · intro heq
    have hsq : ‖α‖ ^ 2 = ‖β‖ ^ 2 := by rw [heq]
    linarith

/-- Quantum state transfer fidelity `F = ‖⟨v | U_H(t) | u⟩‖ ^ 2 = ‖U_H(t)_{v,u}‖ ^ 2`. -/
noncomputable def transferFidelity {V : Type*} [Fintype V] [DecidableEq V]
    (H : Matrix V V ℂ) (u v : V) (t : ℝ) : ℝ :=
  ‖hamiltonianEvolution H t v u‖ ^ 2

/-- Definitional expansion of `transferFidelity`. -/
theorem transferFidelity_def {V : Type*} [Fintype V] [DecidableEq V]
    (H : Matrix V V ℂ) (u v : V) (t : ℝ) :
    transferFidelity H u v t = ‖hamiltonianEvolution H t v u‖ ^ 2 :=
  rfl

end EntropyAndFidelity

/-! ### 3. Fourier Diagonalization and Spectral Projections of Unitary Cayley Graphs -/

section UnitaryCayleySpectrum

private lemma star_stdAddChar {n : ℕ} [NeZero n] (a : ZMod n) :
    star (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  have h1 : ZMod.stdAddChar a * ZMod.stdAddChar (-a) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have h2 : star (ZMod.stdAddChar a) * ZMod.stdAddChar a = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, ZMod.stdAddChar_apply]
    simp [Complex.normSq_eq_norm_sq]
  linear_combination ZMod.stdAddChar (-a) * h2 - star (ZMod.stdAddChar a) * h1

/-- Unnormalized `κ`-th Fourier eigenvector `j ↦ exp(2π i κ j / n)` on `ZMod n`. -/
noncomputable def fourierVec (n : ℕ) [NeZero n] (κ : ZMod n) (j : ZMod n) : ℂ :=
  ZMod.stdAddChar (κ * j)

/-- Definitional evaluation of `fourierVec`. -/
theorem fourierVec_apply (n : ℕ) [NeZero n] (κ j : ZMod n) :
    fourierVec n κ j = ZMod.stdAddChar (κ * j) :=
  rfl

/-- `κ`-th integer adjacency eigenvalue `λ_κ = c_n(κ)` of the unitary Cayley graph `X_n`. -/
def eigenvalue (n : ℕ) (κ : ZMod n) : ℤ :=
  ZMod.intRamanujanSum n κ.val

/-- Definitional expansion of `eigenvalue`. -/
theorem eigenvalue_def (n : ℕ) (κ : ZMod n) :
    eigenvalue n κ = ZMod.intRamanujanSum n κ.val :=
  rfl

/-- Complex cast of `eigenvalue n κ` equals `ZMod.ramanujanSum n κ`. -/
theorem eigenvalue_cast_eq_ramanujanSum {n : ℕ} [NeZero n] (κ : ZMod n) :
    (eigenvalue n κ : ℂ) = ZMod.ramanujanSum n κ := by
  rw [eigenvalue_def, ← ZMod.ramanujanSum_eq_intRamanujanSum_val]

/-- Hölder's closed-form formula for `eigenvalue n κ`:
`λ_κ = μ(n / gcd(κ, n)) * (φ(n) / φ(n / gcd(κ, n)))`. -/
theorem eigenvalue_eq_holder {n : ℕ} [NeZero n] (κ : ZMod n) :
    eigenvalue n κ =
      ArithmeticFunction.moebius (n / Nat.gcd κ.val n) *
        ((n.totient / (n / Nat.gcd κ.val n).totient : ℕ) : ℤ) := by
  rw [eigenvalue_def, ZMod.intRamanujanSum_eq_holder, Int.gcd_natCast_natCast]

/-- Symmetry `λ_{-κ} = λ_κ` of unitary Cayley graph eigenvalues. -/
theorem eigenvalue_neg {n : ℕ} [NeZero n] (κ : ZMod n) :
    eigenvalue n (-κ) = eigenvalue n κ := by
  apply Int.cast_injective (α := ℂ)
  rw [eigenvalue_cast_eq_ramanujanSum, eigenvalue_cast_eq_ramanujanSum, ZMod.ramanujanSum_neg]

private lemma fourier_orthogonality {n : ℕ} [NeZero n] (x : ZMod n) :
    ∑ κ : ZMod n, ZMod.stdAddChar (κ * x) = if x = 0 then (n : ℂ) else 0 := by
  simpa [ZMod.card] using AddChar.sum_mulShift x (ZMod.isPrimitive_stdAddChar n)

/-- Fourier eigenvector identity: for `2 ≤ n`, `fourierVec n κ` is a `(eigenvalue n κ)`-eigenvector
of `(unitaryCayleyGraph n).adjMatrix ℂ`. -/
theorem adjMatrix_mulVec_fourierVec {n : ℕ} (hn : 2 ≤ n) [NeZero n] (κ : ZMod n) :
    (SimpleGraph.unitaryCayleyGraph n).adjMatrix ℂ *ᵥ fourierVec n κ =
      (eigenvalue n κ : ℂ) • fourierVec n κ := by
  have hn1 : n ≠ 1 := by omega
  ext x
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply,
    SimpleGraph.unitaryCayleyGraph_adj_of_ne_one hn1, fourierVec_apply, Pi.smul_apply, smul_eq_mul]
  have hbij : ∑ y : ZMod n,
      (if IsUnit (x - y) then (1 : ℂ) else 0) * ZMod.stdAddChar (κ * y) =
      ∑ y : ZMod n, ZMod.stdAddChar (κ * x) *
        (if IsUnit y then ZMod.stdAddChar (κ * y) else 0) := by
    refine Finset.sum_bij (fun y _ ↦ y - x)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun y₁ _ y₂ _ h ↦ sub_left_inj.mp h)
      (fun z _ ↦ ⟨x + z, Finset.mem_univ _, add_sub_cancel_left x z⟩)
      (fun y _ ↦ ?_)
    have hxy : IsUnit (x - y) ↔ IsUnit (y - x) := by
      rw [← neg_sub x y, IsUnit.neg_iff]
    have hchar : ZMod.stdAddChar (κ * y) =
        ZMod.stdAddChar (κ * x) * ZMod.stdAddChar (κ * (y - x)) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    by_cases hy : IsUnit (y - x)
    · simp [hxy.mpr hy, hy, hchar]
    · simp [mt hxy.mp hy, hy]
  rw [hbij, ← Finset.mul_sum, ← ZMod.ramanujanSum_eq_sum_ite_isUnit,
    ← eigenvalue_cast_eq_ramanujanSum, mul_comm]

private lemma smul_adjMatrix_pow_mulVec_fourierVec {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    (c : ℂ) (κ : ZMod n) (m : ℕ) :
    ((c • (SimpleGraph.unitaryCayleyGraph n).adjMatrix ℂ) ^ m) *ᵥ fourierVec n κ =
      ((c * (eigenvalue n κ : ℂ)) ^ m) • fourierVec n κ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
      Matrix.smul_mulVec, adjMatrix_mulVec_fourierVec hn κ, smul_smul, smul_smul]
    congr 1
    ring

open scoped Matrix.Norms.Operator in
private lemma hamiltonianEvolution_adjMatrix_mulVec_fourierVec {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    (t : ℝ) (κ : ZMod n) :
    hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph n).adjMatrix ℂ) t *ᵥ fourierVec n κ =
      Complex.exp (-Complex.I * (t : ℂ) * (eigenvalue n κ : ℂ)) • fourierVec n κ := by
  let A := (SimpleGraph.unitaryCayleyGraph n).adjMatrix ℂ
  let L : Matrix (ZMod n) (ZMod n) ℂ →L[ℂ] (ZMod n → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M *ᵥ fourierVec n κ
        map_add' := fun M N ↦ Matrix.add_mulVec M N (fourierVec n κ)
        map_smul' := fun r M ↦ Matrix.smul_mulVec r M (fourierVec n κ) }
  change L (hamiltonianEvolution A t) = _
  have hsum := L.map_tsum (NormedSpace.expSeries_summable (𝕂 := ℂ) ((-Complex.I * (t : ℂ)) • A))
  simp_rw [NormedSpace.expSeries_apply_eq] at hsum
  rw [hamiltonianEvolution_def, NormedSpace.exp_eq_tsum ℂ]
  dsimp only
  rw [hsum]
  have hterm (m : ℕ) :
      L ((m.factorial : ℂ)⁻¹ • ((-Complex.I * (t : ℂ)) • A) ^ m) =
        ((m.factorial : ℂ)⁻¹ • (-Complex.I * (t : ℂ) * (eigenvalue n κ : ℂ)) ^ m) •
          fourierVec n κ := by
    simp only [L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.smul_mulVec]
    rw [smul_adjMatrix_pow_mulVec_fourierVec hn, smul_smul, smul_eq_mul]
  simp_rw [hterm]
  have hexp : HasSum
      (fun m : ℕ ↦ (m.factorial : ℂ)⁻¹ • (-Complex.I * (t : ℂ) * (eigenvalue n κ : ℂ)) ^ m)
      (Complex.exp (-Complex.I * (t : ℂ) * (eigenvalue n κ : ℂ))) := by
    simpa [Complex.exp_eq_exp_ℂ, smul_eq_mul, div_eq_inv_mul] using
      NormedSpace.expSeries_div_hasSum_exp (-Complex.I * (t : ℂ) * (eigenvalue n κ : ℂ))
  exact (hexp.smul_const (fourierVec n κ)).tsum_eq

private lemma pi_single_eq_fourier_sum {n : ℕ} [NeZero n] (u : ZMod n) :
    (Pi.single u (1 : ℂ) : ZMod n → ℂ) =
      (1 / (n : ℂ)) • ∑ κ : ZMod n, ZMod.stdAddChar (-κ * u) • fourierVec n κ := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  ext x
  simp only [Pi.smul_apply, Finset.sum_apply, fourierVec_apply, smul_eq_mul]
  have hterm (κ : ZMod n) :
      ZMod.stdAddChar (-κ * u) * ZMod.stdAddChar (κ * x) = ZMod.stdAddChar (κ * (x - u)) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [hterm, fourier_orthogonality (x - u)]
  by_cases hxu : x = u
  · subst hxu
    simp [hn0]
  · have hsub : x - u ≠ 0 := sub_ne_zero.mpr hxu
    simp [hxu, hsub]

/-- Exact Fourier series formula for entries of the adjacency time-evolution matrix of
`unitaryCayleyGraph n` (`2 ≤ n`):
`U_A(t)_{v, u} = (1 / n) ∑ κ, exp(-i t λ_κ) exp(2π i κ (v - u) / n)`. -/
theorem hamiltonianEvolution_adjMatrix_unitaryCayleyGraph_apply {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    (t : ℝ) (v u : ZMod n) :
    hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph n).adjMatrix ℂ) t v u =
      (1 / (n : ℂ)) * ∑ κ : ZMod n,
        Complex.exp (-Complex.I * (t : ℂ) * (eigenvalue n κ : ℂ)) *
          ZMod.stdAddChar (κ * (v - u)) := by
  have hcol : hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph n).adjMatrix ℂ) t *ᵥ
      Pi.single u 1 =
      (1 / (n : ℂ)) • ∑ κ : ZMod n,
        (Complex.exp (-Complex.I * (t : ℂ) * (eigenvalue n κ : ℂ)) *
          ZMod.stdAddChar (-κ * u)) • fourierVec n κ := by
    rw [pi_single_eq_fourier_sum u, Matrix.mulVec_smul, Matrix.mulVec_sum]
    congr 1
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [Matrix.mulVec_smul, hamiltonianEvolution_adjMatrix_mulVec_fourierVec hn t κ, smul_smul,
      mul_comm]
  have hv := congrFun hcol v
  rw [Matrix.mulVec_single_one, Matrix.col_apply] at hv
  rw [hv]
  simp only [Pi.smul_apply, Finset.sum_apply, fourierVec_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [mul_assoc, ← AddChar.map_add_eq_mul]
  congr 2
  ring

/-- Translation invariance of the adjacency evolution matrix of `unitaryCayleyGraph n`:
`U_A(t)_{v + w, u + w} = U_A(t)_{v, u}`. -/
theorem hamiltonianEvolution_adjMatrix_unitaryCayleyGraph_translate {n : ℕ} (hn : 2 ≤ n)
    [NeZero n] (t : ℝ) (v u w : ZMod n) :
    hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph n).adjMatrix ℂ) t (v + w) (u + w) =
      hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph n).adjMatrix ℂ) t v u := by
  rw [hamiltonianEvolution_adjMatrix_unitaryCayleyGraph_apply hn,
    hamiltonianEvolution_adjMatrix_unitaryCayleyGraph_apply hn, add_sub_add_right_eq_sub]

private noncomputable def eigFilter (n : ℕ) [NeZero n] (θ : ℝ) : Finset (ZMod n) :=
  Finset.univ.filter fun κ : ZMod n ↦ (eigenvalue n κ : ℝ) = θ

private noncomputable def specProjVecC (n : ℕ) [NeZero n] (θ : ℝ) (u y : ZMod n) : ℂ :=
  (1 / (n : ℂ)) * ∑ κ ∈ eigFilter n θ, ZMod.stdAddChar (κ * (y - u))

private lemma specProjVecC_conj {n : ℕ} [NeZero n] (θ : ℝ) (u y : ZMod n) :
    star (specProjVecC n θ u y) = specProjVecC n θ u y := by
  simp only [specProjVecC, star_mul', star_div₀, star_one, star_sum, star_stdAddChar]
  congr 1
  · simp
  · refine Finset.sum_bij (fun κ _ ↦ -κ)
      (fun κ hκ ↦ by
        simp only [eigFilter, Finset.mem_filter, Finset.mem_univ, true_and] at hκ ⊢
        rw [eigenvalue_neg, hκ])
      (fun _ _ _ _ h ↦ neg_inj.mp h)
      (fun κ hκ ↦ ⟨-κ, by
        simp only [eigFilter, Finset.mem_filter, Finset.mem_univ, true_and] at hκ ⊢
        rw [eigenvalue_neg, hκ], neg_neg κ⟩)
      (fun κ _ ↦ by congr 1; ring)

private noncomputable def specProjVecR (n : ℕ) [NeZero n] (θ : ℝ) (u y : ZMod n) : ℝ :=
  (specProjVecC n θ u y).re

private lemma specProjVecR_cast {n : ℕ} [NeZero n] (θ : ℝ) (u y : ZMod n) :
    (specProjVecR n θ u y : ℂ) = specProjVecC n θ u y := by
  have him : (specProjVecC n θ u y).im = 0 := by
    have h := congrArg Complex.im (specProjVecC_conj θ u y)
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  exact Complex.ext rfl him.symm

private lemma specProjVecC_eq_smul {n : ℕ} [NeZero n] (θ : ℝ) (u : ZMod n) :
    specProjVecC n θ u =
      (1 / (n : ℂ)) • ∑ κ ∈ eigFilter n θ, ZMod.stdAddChar (-κ * u) • fourierVec n κ := by
  ext y
  simp only [specProjVecC, Pi.smul_apply, Finset.sum_apply, fourierVec_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [← AddChar.map_add_eq_mul]
  congr 1
  ring

private lemma specProjVecR_eig {n : ℕ} (hn : 2 ≤ n) [NeZero n] (θ : ℝ) (u : ZMod n) :
    (SimpleGraph.unitaryCayleyGraph n).adjMatrix ℝ *ᵥ specProjVecR n θ u =
      θ • specProjVecR n θ u := by
  funext y
  apply Complex.ofReal_inj.mp
  have hmap : (((SimpleGraph.unitaryCayleyGraph n).adjMatrix ℝ *ᵥ specProjVecR n θ u) y : ℂ) =
      ((SimpleGraph.unitaryCayleyGraph n).adjMatrix ℂ *ᵥ specProjVecC n θ u) y := by
    simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul,
      specProjVecR_cast, SimpleGraph.adjMatrix_apply]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    split_ifs <;> simp
  rw [hmap, specProjVecC_eq_smul, Matrix.mulVec_smul, Matrix.mulVec_sum]
  simp only [Pi.smul_apply, Finset.sum_apply, Complex.ofReal_mul, specProjVecR_cast, smul_eq_mul]
  have hrhs : (θ : ℂ) * specProjVecC n θ u y =
      ∑ κ ∈ eigFilter n θ, (θ : ℂ) * ((1 / (n : ℂ)) * ZMod.stdAddChar (κ * (y - u))) := by
    rw [specProjVecC, Finset.mul_sum, Finset.mul_sum]
  rw [hrhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ hκ ↦ ?_
  have hθκ : (eigenvalue n κ : ℂ) = (θ : ℂ) := by
    rw [← Complex.ofReal_intCast, (Finset.mem_filter.mp hκ).2]
  rw [Matrix.mulVec_smul, adjMatrix_mulVec_fourierVec hn κ, hθκ]
  simp only [Pi.smul_apply, smul_eq_mul, fourierVec_apply]
  rw [mul_left_comm (ZMod.stdAddChar (-κ * u)) (θ : ℂ), ← AddChar.map_add_eq_mul,
    show -κ * u + κ * y = κ * (y - u) by ring]
  ring

private lemma adjMatrix_mulVec_star_fourierVec {n : ℕ} (hn : 2 ≤ n) [NeZero n] (κ : ZMod n) :
    (SimpleGraph.unitaryCayleyGraph n).adjMatrix ℂ *ᵥ
      (fun y : ZMod n ↦ star (fourierVec n κ y)) =
      (eigenvalue n κ : ℂ) • (fun y : ZMod n ↦ star (fourierVec n κ y)) := by
  have hstar : (fun y : ZMod n ↦ star (fourierVec n κ y)) = fourierVec n (-κ) := by
    ext y
    simp only [fourierVec_apply, star_stdAddChar, neg_mul]
  rw [hstar, adjMatrix_mulVec_fourierVec hn (-κ), eigenvalue_neg]

private lemma fourierVec_dotProduct_eigenvector {n : ℕ} (hn : 2 ≤ n) [NeZero n] {θ : ℝ}
    {z : ZMod n → ℝ} (hz : (SimpleGraph.unitaryCayleyGraph n).adjMatrix ℝ *ᵥ z = θ • z)
    {κ : ZMod n} (hκ : κ ∉ eigFilter n θ) :
    (fun y : ZMod n ↦ star (fourierVec n κ y)) ⬝ᵥ (fun y : ZMod n ↦ (z y : ℂ)) = 0 := by
  let zC : ZMod n → ℂ := fun y ↦ (z y : ℂ)
  have hzC : (SimpleGraph.unitaryCayleyGraph n).adjMatrix ℂ *ᵥ zC = (θ : ℂ) • zC := by
    ext y
    have hy := congrArg (fun r : ℝ ↦ (r : ℂ)) (congrFun hz y)
    simp only [zC, Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul,
      SimpleGraph.adjMatrix_apply, Pi.smul_apply, smul_eq_mul] at hy ⊢
    rw [← hy]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  have hne : (eigenvalue n κ : ℂ) ≠ (θ : ℂ) := fun heq ↦
    hκ (Finset.mem_filter.mpr ⟨Finset.mem_univ κ, Complex.ofReal_inj.mp heq⟩)
  have h1 : (θ : ℂ) * ((fun y ↦ star (fourierVec n κ y)) ⬝ᵥ zC) =
      (fun y ↦ star (fourierVec n κ y)) ⬝ᵥ
        ((SimpleGraph.unitaryCayleyGraph n).adjMatrix ℂ *ᵥ zC) := by
    rw [hzC, dotProduct_smul, smul_eq_mul]
  have hadj_symm : ((SimpleGraph.unitaryCayleyGraph n).adjMatrix ℂ)ᵀ =
      (SimpleGraph.unitaryCayleyGraph n).adjMatrix ℂ :=
    (SimpleGraph.unitaryCayleyGraph n).transpose_adjMatrix
  have h2 : (fun y ↦ star (fourierVec n κ y)) ⬝ᵥ
      ((SimpleGraph.unitaryCayleyGraph n).adjMatrix ℂ *ᵥ zC) =
      (eigenvalue n κ : ℂ) * ((fun y ↦ star (fourierVec n κ y)) ⬝ᵥ zC) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hadj_symm,
      adjMatrix_mulVec_star_fourierVec hn κ, smul_dotProduct, smul_eq_mul]
  rw [← h1] at h2
  have hdiff : ((eigenvalue n κ : ℂ) - (θ : ℂ)) *
      ((fun y ↦ star (fourierVec n κ y)) ⬝ᵥ zC) = 0 := by
    linear_combination -h2
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)

/-- Exact Fourier sum formula for the orthogonal spectral projection `E_θ e_u` of
`unitaryCayleyGraph n` (`2 ≤ n`). -/
theorem spectralProj_unitaryCayleyGraph_mulVec_single {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    (θ : ℝ) (u x : ZMod n) :
    (((SimpleGraph.unitaryCayleyGraph n).spectralProj θ *ᵥ Pi.single u 1) x : ℂ) =
      (1 / (n : ℂ)) *
        ∑ κ ∈ Finset.univ.filter (fun κ : ZMod n ↦ (eigenvalue n κ : ℝ) = θ),
          ZMod.stdAddChar (κ * (x - u)) := by
  let G := SimpleGraph.unitaryCayleyGraph n
  have horth : ∀ z : ZMod n → ℝ, G.adjMatrix ℝ *ᵥ z = θ • z →
      (Pi.single u (1 : ℝ) - specProjVecR n θ u) ⬝ᵥ z = 0 := by
    intro z hz
    apply Complex.ofReal_inj.mp
    rw [Complex.ofReal_zero]
    have hsingle_apply (y : ZMod n) :
        ((Pi.single u (1 : ℝ) : ZMod n → ℝ) y : ℂ) = (Pi.single u (1 : ℂ) : ZMod n → ℂ) y := by
      by_cases hy : y = u <;> simp [hy]
    have hdiff :
        (fun y : ZMod n ↦ (((Pi.single u (1 : ℝ) : ZMod n → ℝ) - specProjVecR n θ u) y : ℂ)) =
          (1 / (n : ℂ)) • ∑ κ ∈ Finset.univ \ eigFilter n θ,
            ZMod.stdAddChar (-κ * u) • fourierVec n κ := by
      ext y
      simp only [Pi.sub_apply, Complex.ofReal_sub, specProjVecR_cast, hsingle_apply]
      rw [pi_single_eq_fourier_sum u, specProjVecC_eq_smul]
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← mul_sub]
      congr 1
      rw [← Finset.sum_sdiff (Finset.subset_univ (eigFilter n θ))]
      ring
    have hdot_cast : ((((Pi.single u (1 : ℝ) : ZMod n → ℝ) - specProjVecR n θ u) ⬝ᵥ z : ℝ) : ℂ) =
        (fun y : ZMod n ↦ (((Pi.single u (1 : ℝ) : ZMod n → ℝ) - specProjVecR n θ u) y : ℂ)) ⬝ᵥ
          (fun y : ZMod n ↦ (z y : ℂ)) := by
      simp [dotProduct]
    rw [hdot_cast, hdiff, smul_dotProduct, sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul]
    rw [Finset.sum_eq_zero]
    · simp
    · intro κ hκ
      have hstar_eq : fourierVec n κ = fun y ↦ star (fourierVec n (-κ) y) := by
        ext y
        simp only [fourierVec_apply, star_stdAddChar]
        congr 1
        ring
      have hneg_notMem : -κ ∉ eigFilter n θ := by
        intro hmem
        have hmem' : κ ∈ eigFilter n θ := by
          simp only [eigFilter, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
          rwa [← eigenvalue_neg κ]
        exact (Finset.mem_sdiff.mp hκ).2 hmem'
      rw [hstar_eq, fourierVec_dotProduct_eigenvector hn hz hneg_notMem, mul_zero]
  have hproj := G.spectralProj_mulVec_eq_of_eigenvector (specProjVecR_eig hn θ u) horth
  have hx := congrArg (fun r : ℝ ↦ (r : ℂ)) (congrFun hproj x)
  rw [hx, specProjVecR_cast]
  rfl

end UnitaryCayleySpectrum

end Papers.arxiv_2605_13645
