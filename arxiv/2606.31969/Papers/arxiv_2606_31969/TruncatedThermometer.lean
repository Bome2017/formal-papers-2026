module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Joye, Marco Merkli, "The contact
   temperature of arbitrary quantum states", arXiv:2606.31969 (v1),
   https://arxiv.org/abs/2606.31969. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.UnitaryDesign.HaarSecondMoment
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2606_31969.TruncatedGibbs
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Instances.Matrix

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Joint Truncated Thermometer Space, Shell Decomposition, and Thermal Processes

This module formalizes the joint system-thermometer tensor space, total-energy shell decomposition,
uniform and Haar-random thermal processes `(G)` and `(R)`, and the finite-level truncated heat flow
from Joye and Merkli, *The contact temperature of arbitrary quantum states* (`arXiv:2606.31969v1`).

## Main declarations

- `truncatedJointBasis`, `truncatedJointHamiltonian`, `TruncatedShellIdx`,
  `truncatedShellDegeneracy`, `truncatedActiveShellFinset`, `TruncatedActiveShell`: joint
  system-thermometer tensor space and total-energy shell decomposition.
- `IsUniformTruncatedThermalProcess`, `uniformTruncatedThermalProcess_of_equal_shell_probs`,
  `blockShellMatrix`, `blockShellUnitary`, `exists_uniformTruncatedThermalProcess`,
  `haarShellMeasure`, `truncatedHeatFlow`, `truncatedHeatFlow_eq_sum_of_commute`: uniform and
  Haar-random thermal processes and finite-level heat flow expansion.

## Source correspondence

Corresponds to Subsection 3.2 and Appendix A.2 of `arXiv:2606.31969v1`.

## Formalization Notes

None in this module (see `Papers.arxiv-2606.31969.TruncatedTransition` and
`Papers.arxiv-2606.31969.Errata` for the $\beta = 0$ plateau count in Appendix A.2).
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix TensorProduct Topology
open Filter MeasureTheory

namespace Papers.arxiv_2606_31969

section ThermalProcesses

/-- Product orthonormal basis on the joint system-thermometer space
$\mathbb{C}^d \otimes \mathbb{C}^{K+1}$. -/
def truncatedJointBasis {d : ℕ}
    (ψA : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) (K : ℕ) :
    OrthonormalBasis (Fin d × Fin (K + 1)) ℂ
      (EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin (K + 1))) :=
  ψA.tensorProduct (EuclideanSpace.basisFun (Fin (K + 1)) ℂ)

/-- Definitional expansion of `truncatedJointBasis`. -/
theorem truncatedJointBasis_def {d : ℕ}
    (ψA : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) (K : ℕ) :
    truncatedJointBasis ψA K = ψA.tensorProduct (EuclideanSpace.basisFun (Fin (K + 1)) ℂ) := by rfl

/-- Evaluation of `truncatedJointBasis` on product indices `(j, k)`. -/
@[simp, grind =]
theorem truncatedJointBasis_apply {d : ℕ}
    (ψA : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) (K : ℕ)
    (j : Fin d) (k : Fin (K + 1)) :
    truncatedJointBasis ψA K (j, k) =
      ψA j ⊗ₜ[ℂ] EuclideanSpace.basisFun (Fin (K + 1)) ℂ k := by
  rw [truncatedJointBasis_def, OrthonormalBasis.tensorProduct_apply]

/-- Uncoupled joint Hamiltonian $H_{\mathrm{A}} \otimes I + I \otimes H_{\mathrm{B}, K}$ on
$\mathbb{C}^d \otimes \mathbb{C}^{K+1}$. -/
def truncatedJointHamiltonian {d : ℕ}
    (ψA : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) (ε : Fin d → ℝ) (N K : ℕ) :
    (EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin (K + 1))) →L[ℂ]
      (EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin (K + 1))) :=
  (TensorProduct.map (truncatedSystemHamiltonian ψA ε).toLinearMap LinearMap.id +
    TensorProduct.map LinearMap.id (truncatedBathHamiltonian N K).toLinearMap).toContinuousLinearMap

/-- Definitional expansion of `truncatedJointHamiltonian`. -/
theorem truncatedJointHamiltonian_def {d : ℕ}
    (ψA : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) (ε : Fin d → ℝ) (N K : ℕ) :
    truncatedJointHamiltonian ψA ε N K =
      (TensorProduct.map (truncatedSystemHamiltonian ψA ε).toLinearMap LinearMap.id +
        TensorProduct.map LinearMap.id
          (truncatedBathHamiltonian N K).toLinearMap).toContinuousLinearMap := by rfl

/-- Eigenvalue action of `truncatedJointHamiltonian` on product eigenstates. -/
theorem truncatedJointHamiltonian_tmul {d : ℕ}
    (ψA : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)))
    (ε : Fin d → ℝ) (N K : ℕ) (j : Fin d) (k : Fin (K + 1)) :
    truncatedJointHamiltonian ψA ε N K
        (ψA j ⊗ₜ[ℂ] EuclideanSpace.basisFun (Fin (K + 1)) ℂ k) =
      ((ε j + truncatedBathEnergy N k : ℝ) : ℂ) •
        (ψA j ⊗ₜ[ℂ] EuclideanSpace.basisFun (Fin (K + 1)) ℂ k) := by
  rw [truncatedJointHamiltonian_def, LinearMap.coe_toContinuousLinearMap', LinearMap.add_apply,
    TensorProduct.map_tmul, TensorProduct.map_tmul, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.coe_coe, LinearMap.id_apply, LinearMap.id_apply,
    truncatedSystemHamiltonian_apply, truncatedBathHamiltonian_apply, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, ← add_smul, Complex.ofReal_add, TensorProduct.smul_tmul']

/-- Index type of product eigenstates `(j, k) : Fin d × Fin (K + 1)` in total-energy shell
$E_\ell = \varepsilon_0 + \ell / N$, i.e., $l_j + k = \ell$. -/
abbrev TruncatedShellIdx {d : ℕ} (l : Fin d → ℕ) (K ℓ : ℕ) : Type :=
  {p : Fin d × Fin (K + 1) // l p.1 + p.2.1 = ℓ}

/-- Degeneracy $g_\ell = \dim \mathcal{H}_{\mathrm{AB}}^{(\ell)}$ of total-energy shell $\ell$. -/
def truncatedShellDegeneracy {d : ℕ} (l : Fin d → ℕ) (K ℓ : ℕ) : ℕ :=
  Fintype.card (TruncatedShellIdx l K ℓ)

/-- Definitional expansion of `truncatedShellDegeneracy`. -/
theorem truncatedShellDegeneracy_def {d : ℕ} (l : Fin d → ℕ) (K ℓ : ℕ) :
    truncatedShellDegeneracy l K ℓ = Fintype.card (TruncatedShellIdx l K ℓ) := by rfl

/-- Finset of active total-energy shell labels $\ell = l_j + k$. -/
def truncatedActiveShellFinset {d : ℕ} (l : Fin d → ℕ) (K : ℕ) : Finset ℕ :=
  (Finset.univ : Finset (Fin d × Fin (K + 1))).image fun p ↦ l p.1 + p.2.1

/-- Definitional expansion of `truncatedActiveShellFinset`. -/
theorem truncatedActiveShellFinset_def {d : ℕ} (l : Fin d → ℕ) (K : ℕ) :
    truncatedActiveShellFinset l K =
      (Finset.univ : Finset (Fin d × Fin (K + 1))).image fun p ↦ l p.1 + p.2.1 := by rfl

/-- Characterization of membership in `truncatedActiveShellFinset`. -/
@[simp, grind =]
theorem mem_truncatedActiveShellFinset_iff {d : ℕ} {l : Fin d → ℕ} {K ℓ : ℕ} :
    ℓ ∈ truncatedActiveShellFinset l K ↔ ∃ p : Fin d × Fin (K + 1), l p.1 + p.2.1 = ℓ := by
  simp [truncatedActiveShellFinset_def]

/-- Every product index `p` determines an active shell `l p.1 + p.2.1`. -/
theorem mem_truncatedActiveShellFinset_self {d : ℕ} (l : Fin d → ℕ) (K : ℕ)
    (p : Fin d × Fin (K + 1)) :
    l p.1 + p.2.1 ∈ truncatedActiveShellFinset l K :=
  mem_truncatedActiveShellFinset_iff.mpr ⟨p, rfl⟩

/-- Subtype of active total-energy shells $\ell$. -/
abbrev TruncatedActiveShell {d : ℕ} (l : Fin d → ℕ) (K : ℕ) : Type :=
  {ℓ : ℕ // ℓ ∈ truncatedActiveShellFinset l K}

/-- Nonemptiness of active energy shells when `d ≠ 0`. -/
theorem truncatedActiveShell_nonempty {d : ℕ} [NeZero d] (l : Fin d → ℕ) (K : ℕ) :
    Nonempty (TruncatedActiveShell l K) :=
  ⟨⟨l 0 + 0, mem_truncatedActiveShellFinset_self l K (0, 0)⟩⟩

/-- Every active shell contains at least one product eigenstate. -/
theorem truncatedShellIdx_nonempty {d : ℕ} (l : Fin d → ℕ) (K : ℕ)
    (ℓ : TruncatedActiveShell l K) : Nonempty (TruncatedShellIdx l K ℓ.1) := by
  have hmem := mem_truncatedActiveShellFinset_iff.mp ℓ.2
  exact ⟨⟨hmem.choose, hmem.choose_spec⟩⟩

/-- Uniformity assumption `(G)`: a unitary thermal process `U` commutes with
`truncatedJointHamiltonian` and induces equal transition probabilities $1 / g_\ell$ between all
eigenstates in each total-energy shell $\ell$. -/
def IsUniformTruncatedThermalProcess {d : ℕ}
    (ψA : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)))
    (ε : Fin d → ℝ) (l : Fin d → ℕ) (N K : ℕ)
    (U : (EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin (K + 1))) ≃ₗᵢ[ℂ]
      (EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin (K + 1)))) : Prop :=
  (∀ x, U (truncatedJointHamiltonian ψA ε N K x) = truncatedJointHamiltonian ψA ε N K (U x)) ∧
    ∀ ℓ : ℕ, ∀ p q : TruncatedShellIdx l K ℓ,
      ‖⟪truncatedJointBasis ψA K p.1, U (truncatedJointBasis ψA K q.1)⟫_ℂ‖ ^ 2 =
        (truncatedShellDegeneracy l K ℓ : ℝ)⁻¹

/-- Definitional expansion of `IsUniformTruncatedThermalProcess`. -/
theorem isUniformTruncatedThermalProcess_def {d : ℕ}
    (ψA : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)))
    (ε : Fin d → ℝ) (l : Fin d → ℕ) (N K : ℕ)
    (U : (EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin (K + 1))) ≃ₗᵢ[ℂ]
      (EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin (K + 1)))) :
    IsUniformTruncatedThermalProcess ψA ε l N K U =
      ((∀ x, U (truncatedJointHamiltonian ψA ε N K x) =
          truncatedJointHamiltonian ψA ε N K (U x)) ∧
        ∀ ℓ : ℕ, ∀ p q : TruncatedShellIdx l K ℓ,
          ‖⟪truncatedJointBasis ψA K p.1, U (truncatedJointBasis ψA K q.1)⟫_ℂ‖ ^ 2 =
            (truncatedShellDegeneracy l K ℓ : ℝ)⁻¹) := by rfl

/-- Logical characterization of `IsUniformTruncatedThermalProcess`. -/
@[simp, grind =]
theorem isUniformTruncatedThermalProcess_iff {d : ℕ}
    {ψA : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))}
    {ε : Fin d → ℝ} {l : Fin d → ℕ} {N K : ℕ}
    {U : (EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin (K + 1))) ≃ₗᵢ[ℂ]
      (EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin (K + 1)))} :
    IsUniformTruncatedThermalProcess ψA ε l N K U ↔
      (∀ x, U (truncatedJointHamiltonian ψA ε N K x) =
          truncatedJointHamiltonian ψA ε N K (U x)) ∧
        ∀ ℓ : ℕ, ∀ p q : TruncatedShellIdx l K ℓ,
          ‖⟪truncatedJointBasis ψA K p.1, U (truncatedJointBasis ψA K q.1)⟫_ℂ‖ ^ 2 =
            (truncatedShellDegeneracy l K ℓ : ℝ)⁻¹ := by rfl

private lemma truncatedJointHamiltonian_apply_basis {d : ℕ}
    (ψA : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)))
    (ε : Fin d → ℝ) (N K : ℕ) (r : Fin d × Fin (K + 1)) :
    truncatedJointHamiltonian ψA ε N K (truncatedJointBasis ψA K r) =
      ((ε r.1 + truncatedBathEnergy N r.2.1 : ℝ) : ℂ) • truncatedJointBasis ψA K r := by
  rcases r with ⟨j, k⟩
  rw [truncatedJointBasis_apply, truncatedJointHamiltonian_tmul]

/-- Energy-conserving unitaries have vanishing matrix elements between distinct total-energy
shells. -/
theorem inner_truncatedJointBasis_U_eq_zero_of_ne {d : ℕ} [NeZero d]
    (ψA : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)))
    (ε : Fin d → ℝ) (l : Fin d → ℕ) {N : ℕ} (hN : 0 < N)
    (hcomm : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / (N : ℝ)) (K : ℕ)
    (U : (EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin (K + 1))) ≃ₗᵢ[ℂ]
      (EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin (K + 1))))
    (hU : ∀ x, U (truncatedJointHamiltonian ψA ε N K x) =
      truncatedJointHamiltonian ψA ε N K (U x))
    {p q : Fin d × Fin (K + 1)} (hpq : l p.1 + p.2.1 ≠ l q.1 + q.2.1) :
    ⟪truncatedJointBasis ψA K p, U (truncatedJointBasis ψA K q)⟫_ℂ = 0 := by
  set b := truncatedJointBasis ψA K
  have hHb := truncatedJointHamiltonian_apply_basis ψA ε N K
  have hsymm : ∀ x y, ⟪truncatedJointHamiltonian ψA ε N K x, y⟫_ℂ =
      ⟪x, truncatedJointHamiltonian ψA ε N K y⟫_ℂ := fun x y ↦ by
    conv_lhs => rw [← b.sum_repr' x, ← b.sum_repr' y]
    conv_rhs => rw [← b.sum_repr' x, ← b.sum_repr' y]
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    refine Finset.sum_congr rfl fun r _ ↦ congrArg _ (Finset.sum_congr rfl fun s _ ↦ ?_)
    congr 1
    rw [hHb r, hHb s, inner_smul_left, inner_smul_right, OrthonormalBasis.inner_eq_ite]
    by_cases hrs : s = r
    · subst hrs; simp
    · simp [hrs]
  have hEig : ((ε q.1 + truncatedBathEnergy N q.2.1 : ℝ) : ℂ) * ⟪b p, U (b q)⟫_ℂ =
      ((ε p.1 + truncatedBathEnergy N p.2.1 : ℝ) : ℂ) * ⟪b p, U (b q)⟫_ℂ := by
    calc ((ε q.1 + truncatedBathEnergy N q.2.1 : ℝ) : ℂ) * ⟪b p, U (b q)⟫_ℂ
        = ⟪b p, U (truncatedJointHamiltonian ψA ε N K (b q))⟫_ℂ := by
            rw [← inner_smul_right, ← map_smul, ← hHb q]
      _ = ⟪truncatedJointHamiltonian ψA ε N K (b p), U (b q)⟫_ℂ := by rw [hU (b q), hsymm]
      _ = ((ε p.1 + truncatedBathEnergy N p.2.1 : ℝ) : ℂ) * ⟪b p, U (b q)⟫_ℂ := by
            rw [hHb p, inner_smul_left, Complex.conj_ofReal]
  have hne : ((ε q.1 + truncatedBathEnergy N q.2.1 : ℝ) : ℂ) ≠
      ((ε p.1 + truncatedBathEnergy N p.2.1 : ℝ) : ℂ) := fun heq ↦ by
    have hreal := Complex.ofReal_injective heq
    rw [hcomm q.1, hcomm p.1, truncatedBathEnergy_apply, truncatedBathEnergy_apply] at hreal
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hdiv : ((l q.1 + q.2.1 : ℕ) : ℝ) / (N : ℝ) = ((l p.1 + p.2.1 : ℕ) : ℝ) / (N : ℝ) := by
      push_cast; rw [add_div, add_div]; linarith
    exact hpq (Nat.cast_injective ((div_left_inj₀ hN0).mp hdiv)).symm
  exact mul_left_injective₀ (sub_ne_zero.mpr hne) (by linear_combination hEig)

/-- Unitarity together with equal transition probabilities across every equal-energy shell forces
each transition probability in shell $\ell$ to equal $1 / g_\ell$. -/
theorem uniformTruncatedThermalProcess_of_equal_shell_probs {d : ℕ} [NeZero d]
    (ψA : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)))
    (ε : Fin d → ℝ) (l : Fin d → ℕ) {N : ℕ} (hN : 0 < N)
    (hcomm : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / (N : ℝ)) (K : ℕ)
    (U : (EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin (K + 1))) ≃ₗᵢ[ℂ]
      (EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin (K + 1))))
    (hU : ∀ x, U (truncatedJointHamiltonian ψA ε N K x) =
      truncatedJointHamiltonian ψA ε N K (U x))
    (heq : ∀ ℓ : ℕ, ∀ p₁ q₁ p₂ q₂ : TruncatedShellIdx l K ℓ,
      ‖⟪truncatedJointBasis ψA K p₁.1, U (truncatedJointBasis ψA K q₁.1)⟫_ℂ‖ ^ 2 =
        ‖⟪truncatedJointBasis ψA K p₂.1, U (truncatedJointBasis ψA K q₂.1)⟫_ℂ‖ ^ 2) :
    IsUniformTruncatedThermalProcess ψA ε l N K U := by
  refine ⟨hU, fun ℓ p q ↦ ?_⟩
  set b := truncatedJointBasis ψA K
  have hnorm : ∑ r : Fin d × Fin (K + 1), ‖⟪b r, U (b q.1)⟫_ℂ‖ ^ 2 = 1 := by
    have hparseval := b.sum_sq_norm_inner_right (U (b q.1))
    rwa [U.norm_map, b.norm_eq_one, one_pow] at hparseval
  have hsplit : ∑ r : Fin d × Fin (K + 1), ‖⟪b r, U (b q.1)⟫_ℂ‖ ^ 2 =
      ∑ r : TruncatedShellIdx l K ℓ, ‖⟪b r.1, U (b q.1)⟫_ℂ‖ ^ 2 := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun r : Fin d × Fin (K + 1) ↦ l r.1 + r.2.1 = ℓ)
      (fun r ↦ by simp) (fun r ↦ ‖⟪b r, U (b q.1)⟫_ℂ‖ ^ 2)]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr ↦ ?_
    have hne : l r.1 + r.2.1 ≠ l q.1.1 + q.1.2.1 := by rw [q.2]; simpa using hr
    rw [inner_truncatedJointBasis_U_eq_zero_of_ne ψA ε l hN hcomm K U hU hne]; simp
  rw [hsplit] at hnorm
  have hconst : ∑ r : TruncatedShellIdx l K ℓ, ‖⟪b r.1, U (b q.1)⟫_ℂ‖ ^ 2 =
      (truncatedShellDegeneracy l K ℓ : ℝ) * ‖⟪b p.1, U (b q.1)⟫_ℂ‖ ^ 2 := by
    rw [truncatedShellDegeneracy_def, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun r _ ↦ heq ℓ r q p q
  rw [hconst] at hnorm
  exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hnorm)

/-- Block-diagonal matrix on `Fin d × Fin (K + 1)` assembled from shell unitaries `V`. -/
def blockShellMatrix {d : ℕ} (l : Fin d → ℕ) (K : ℕ)
    (V : ∀ ℓ : TruncatedActiveShell l K, Matrix.unitaryGroup (TruncatedShellIdx l K ℓ.1) ℂ) :
    Matrix (Fin d × Fin (K + 1)) (Fin d × Fin (K + 1)) ℂ :=
  Matrix.of fun p q ↦
    if h : l p.1 + p.2.1 = l q.1 + q.2.1 then
      let ℓ : TruncatedActiveShell l K := ⟨l p.1 + p.2.1, mem_truncatedActiveShellFinset_self l K p⟩
      (V ℓ : Matrix (TruncatedShellIdx l K ℓ.1) (TruncatedShellIdx l K ℓ.1) ℂ) ⟨p, rfl⟩ ⟨q, h.symm⟩
    else 0

/-- Evaluation of `blockShellMatrix` on indices belonging to the same active energy shell `ℓ`. -/
theorem blockShellMatrix_apply_eq {d : ℕ} (l : Fin d → ℕ) (K : ℕ)
    (V : ∀ ℓ : TruncatedActiveShell l K, Matrix.unitaryGroup (TruncatedShellIdx l K ℓ.1) ℂ)
    (ℓ : TruncatedActiveShell l K) (p q : TruncatedShellIdx l K ℓ.1) :
    blockShellMatrix l K V p.1 q.1 =
      (V ℓ : Matrix (TruncatedShellIdx l K ℓ.1) (TruncatedShellIdx l K ℓ.1) ℂ) p q := by
  rcases ℓ with ⟨m, hm⟩; rcases p with ⟨p, hp⟩; rcases q with ⟨q, hq⟩
  dsimp at hp hq; subst hp
  simp only [blockShellMatrix, Matrix.of_apply, hq.symm, ↓reduceDIte]

/-- `blockShellMatrix` vanishes between distinct total-energy shells. -/
@[simp, grind =]
theorem blockShellMatrix_apply_of_ne {d : ℕ} (l : Fin d → ℕ) (K : ℕ)
    (V : ∀ ℓ : TruncatedActiveShell l K, Matrix.unitaryGroup (TruncatedShellIdx l K ℓ.1) ℂ)
    {p q : Fin d × Fin (K + 1)} (hpq : l p.1 + p.2.1 ≠ l q.1 + q.2.1) :
    blockShellMatrix l K V p q = 0 := by
  simp [blockShellMatrix, hpq]

/-- `blockShellMatrix l K V` belongs to the joint unitary group. -/
theorem blockShellMatrix_mem_unitaryGroup {d : ℕ} (l : Fin d → ℕ) (K : ℕ)
    (V : ∀ ℓ : TruncatedActiveShell l K, Matrix.unitaryGroup (TruncatedShellIdx l K ℓ.1) ℂ) :
    blockShellMatrix l K V ∈ Matrix.unitaryGroup (Fin d × Fin (K + 1)) ℂ := by
  classical
  rw [Matrix.mem_unitaryGroup_iff']
  ext p q
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hpq : l p.1 + p.2.1 = l q.1 + q.2.1
  · let ℓ : TruncatedActiveShell l K := ⟨l p.1 + p.2.1, mem_truncatedActiveShellFinset_self l K p⟩
    have hsub : ∑ r : Fin d × Fin (K + 1),
        (blockShellMatrix l K V)ᴴ p r * blockShellMatrix l K V r q =
        ∑ r : TruncatedShellIdx l K ℓ.1,
          (V ℓ : Matrix (TruncatedShellIdx l K ℓ.1) (TruncatedShellIdx l K ℓ.1) ℂ)ᴴ ⟨p, rfl⟩ r *
            (V ℓ : Matrix (TruncatedShellIdx l K ℓ.1) (TruncatedShellIdx l K ℓ.1) ℂ) r
              ⟨q, hpq.symm⟩ := by
      have hsub1 : ∑ r : Fin d × Fin (K + 1),
          (blockShellMatrix l K V)ᴴ p r * blockShellMatrix l K V r q =
          ∑ r ∈ Finset.univ.filter (fun r : Fin d × Fin (K + 1) ↦ l r.1 + r.2.1 = ℓ.1),
            (blockShellMatrix l K V)ᴴ p r * blockShellMatrix l K V r q := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr ↦ ?_
        have hrne : l r.1 + r.2.1 ≠ l p.1 + p.2.1 := by simpa [ℓ] using hr
        simp [Matrix.conjTranspose_apply, blockShellMatrix_apply_of_ne l K V hrne]
      rw [hsub1]
      refine Finset.sum_bij
        (fun r hr ↦ (⟨r, (Finset.mem_filter.mp hr).2⟩ : TruncatedShellIdx l K ℓ.1))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun r _ ↦ ⟨r.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, Subtype.ext rfl⟩)
        (fun r hr ↦ ?_)
      let r' : TruncatedShellIdx l K ℓ.1 := ⟨r, (Finset.mem_filter.mp hr).2⟩
      simp only [Matrix.conjTranspose_apply]
      rw [blockShellMatrix_apply_eq l K V ℓ r' ⟨p, rfl⟩,
        blockShellMatrix_apply_eq l K V ℓ r' ⟨q, hpq.symm⟩]
    change ∑ r : Fin d × Fin (K + 1),
      (blockShellMatrix l K V)ᴴ p r * blockShellMatrix l K V r q = _
    rw [hsub, ← Matrix.mul_apply, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff'.mp (V ℓ).2, Matrix.one_apply]
    by_cases hpq' : p = q
    · subst hpq'; simp
    · have hne : (⟨p, rfl⟩ : TruncatedShellIdx l K ℓ.1) ≠ ⟨q, hpq.symm⟩ := fun h ↦
        hpq' (congrArg Subtype.val h)
      simp [hpq', hne]
  · change ∑ r : Fin d × Fin (K + 1),
      (blockShellMatrix l K V)ᴴ p r * blockShellMatrix l K V r q = _
    have hzero : ∀ r : Fin d × Fin (K + 1),
        (blockShellMatrix l K V)ᴴ p r * blockShellMatrix l K V r q = 0 := fun r ↦ by
      by_cases hpr : l r.1 + r.2.1 = l p.1 + p.2.1
      · simp [blockShellMatrix_apply_of_ne l K V (fun h ↦ hpq (hpr.symm.trans h))]
      · simp [Matrix.conjTranspose_apply, blockShellMatrix_apply_of_ne l K V hpr]
    have hpq' : p ≠ q := fun h ↦ hpq (by rw [h])
    rw [Finset.sum_eq_zero fun r _ ↦ hzero r]; simp [hpq']

/-- Unitary thermal process on $\mathbb{C}^d \otimes \mathbb{C}^{K+1}$ built from shell unitaries
`V`. -/
def blockShellUnitary {d : ℕ}
    (ψA : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) (l : Fin d → ℕ) (K : ℕ)
    (V : ∀ ℓ : TruncatedActiveShell l K, Matrix.unitaryGroup (TruncatedShellIdx l K ℓ.1) ℂ) :
    (EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin (K + 1))) ≃ₗᵢ[ℂ]
      (EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin (K + 1))) :=
  (truncatedJointBasis ψA K).repr.trans
    ((Matrix.UnitaryGroup.toLinearIsometryEquiv
      ⟨blockShellMatrix l K V, blockShellMatrix_mem_unitaryGroup l K V⟩).trans
      (truncatedJointBasis ψA K).repr.symm)

/-- Definitional expansion of `blockShellUnitary`. -/
theorem blockShellUnitary_def {d : ℕ}
    (ψA : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) (l : Fin d → ℕ) (K : ℕ)
    (V : ∀ ℓ : TruncatedActiveShell l K, Matrix.unitaryGroup (TruncatedShellIdx l K ℓ.1) ℂ) :
    blockShellUnitary ψA l K V =
      (truncatedJointBasis ψA K).repr.trans
        ((Matrix.UnitaryGroup.toLinearIsometryEquiv
          ⟨blockShellMatrix l K V, blockShellMatrix_mem_unitaryGroup l K V⟩).trans
          (truncatedJointBasis ψA K).repr.symm) := by rfl

/-- Matrix elements of `blockShellUnitary` in `truncatedJointBasis ψA K`. -/
@[simp, grind =]
theorem inner_truncatedJointBasis_blockShellUnitary {d : ℕ}
    (ψA : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) (l : Fin d → ℕ) (K : ℕ)
    (V : ∀ ℓ : TruncatedActiveShell l K, Matrix.unitaryGroup (TruncatedShellIdx l K ℓ.1) ℂ)
    (p q : Fin d × Fin (K + 1)) :
    ⟪truncatedJointBasis ψA K p, blockShellUnitary ψA l K V (truncatedJointBasis ψA K q)⟫_ℂ =
      blockShellMatrix l K V p q := by
  rw [blockShellUnitary_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    ← (truncatedJointBasis ψA K).repr.inner_map_map,
    (truncatedJointBasis ψA K).repr.apply_symm_apply,
    (truncatedJointBasis ψA K).repr_self, (truncatedJointBasis ψA K).repr_self,
    Matrix.UnitaryGroup.toLinearIsometryEquiv_single, EuclideanSpace.inner_single_left]
  simp

/-- Every block-shell unitary commutes with `truncatedJointHamiltonian`. -/
theorem blockShellUnitary_commute_truncatedJointHamiltonian {d : ℕ} [NeZero d]
    (ψA : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)))
    (ε : Fin d → ℝ) (l : Fin d → ℕ) {N : ℕ}
    (hcomm : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / (N : ℝ)) (K : ℕ)
    (V : ∀ ℓ : TruncatedActiveShell l K, Matrix.unitaryGroup (TruncatedShellIdx l K ℓ.1) ℂ)
    (x : EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin (K + 1))) :
    blockShellUnitary ψA l K V (truncatedJointHamiltonian ψA ε N K x) =
      truncatedJointHamiltonian ψA ε N K (blockShellUnitary ψA l K V x) := by
  set b := truncatedJointBasis ψA K
  set U := blockShellUnitary ψA l K V
  have hHb := truncatedJointHamiltonian_apply_basis ψA ε N K
  have hbasis : ∀ q : Fin d × Fin (K + 1),
      U (truncatedJointHamiltonian ψA ε N K (b q)) =
        truncatedJointHamiltonian ψA ε N K (U (b q)) := fun q ↦ by
    apply ext_inner_left ℂ; intro p
    conv_lhs => rw [← b.sum_repr' p]
    conv_rhs => rw [← b.sum_repr' p]
    simp only [sum_inner, inner_smul_left]
    refine Finset.sum_congr rfl fun r _ ↦ congrArg _ ?_
    have hsymm : ⟪b r, truncatedJointHamiltonian ψA ε N K (U (b q))⟫_ℂ =
        ⟪truncatedJointHamiltonian ψA ε N K (b r), U (b q)⟫_ℂ := by
      conv_lhs => rw [← b.sum_repr' (U (b q))]
      conv_rhs => rw [← b.sum_repr' (U (b q))]
      simp only [map_sum, map_smul, inner_sum, inner_smul_right]
      refine Finset.sum_congr rfl fun s _ ↦ congrArg _ ?_
      rw [hHb s, hHb r, inner_smul_right, inner_smul_left, OrthonormalBasis.inner_eq_ite]
      by_cases hrs : r = s
      · subst hrs; simp
      · simp [hrs]
    rw [hHb q, map_smul, inner_smul_right, hsymm, hHb r, inner_smul_left, Complex.conj_ofReal]
    by_cases hrq : l r.1 + r.2.1 = l q.1 + q.2.1
    · have hE : ε r.1 + truncatedBathEnergy N r.2.1 = ε q.1 + truncatedBathEnergy N q.2.1 := by
        rw [hcomm r.1, hcomm q.1, truncatedBathEnergy_apply, truncatedBathEnergy_apply]
        have hnat : ((l r.1 + r.2.1 : ℕ) : ℝ) = ((l q.1 + q.2.1 : ℕ) : ℝ) := by exact_mod_cast hrq
        push_cast at hnat
        have hdiv : ((l r.1 : ℝ) + (r.2.1 : ℝ)) / (N : ℝ) =
            ((l q.1 : ℝ) + (q.2.1 : ℝ)) / (N : ℝ) := by rw [hnat]
        rw [add_div, add_div] at hdiv; linarith
      rw [hE]
    · rw [inner_truncatedJointBasis_blockShellUnitary, blockShellMatrix_apply_of_ne l K V hrq,
        mul_zero, mul_zero]
  rw [← b.sum_repr' x]
  simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [hbasis q]

private def dftShellUnitary (α : Type*) [Fintype α] [DecidableEq α] (hne : Nonempty α) :
    Matrix.unitaryGroup α ℂ :=
  let n : ℕ := Fintype.card α
  let e : α ≃ Fin n := Fintype.equivFin α
  let M : Matrix α α ℂ := Matrix.of fun a b ↦
    ((Real.sqrt (n : ℝ))⁻¹ : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((e a : ℕ) : ℂ) * ((e b : ℕ) : ℂ) / (n : ℂ))
  ⟨M, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext a c
    change ∑ b : α, Mᴴ a b * M b c = (1 : Matrix α α ℂ) a c
    rw [Matrix.one_apply]
    have hn_pos : 0 < n := @Fintype.card_pos α _ hne
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hsqrt_sq : ((Real.sqrt (n : ℝ) : ℂ) * (Real.sqrt (n : ℝ) : ℂ)) = (n : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]
    have hterm : ∀ b : α, Mᴴ a b * M b c = (n : ℂ)⁻¹ *
        (Complex.exp (2 * Real.pi * Complex.I *
          (((e c : ℕ) : ℂ) - ((e a : ℕ) : ℂ)) / (n : ℂ))) ^ (e b : ℕ) := fun b ↦ by
      simp only [Matrix.conjTranspose_apply, M, Matrix.of_apply, star_mul', RCLike.star_def,
        map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj]
      have hconj : starRingEnd ℂ
          (2 * Real.pi * Complex.I * ((e b : ℕ) : ℂ) * ((e a : ℕ) : ℂ) / (n : ℂ)) =
          -(2 * Real.pi * Complex.I * ((e b : ℕ) : ℂ) * ((e a : ℕ) : ℂ) / (n : ℂ)) := by
        simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
        ring
      have hmul_inv : ((Real.sqrt (n : ℝ))⁻¹ : ℂ) * ((Real.sqrt (n : ℝ))⁻¹ : ℂ) = (n : ℂ)⁻¹ := by
        rw [← mul_inv, hsqrt_sq]
      rw [hconj, ← Complex.exp_nat_mul]
      calc ((Real.sqrt (n : ℝ))⁻¹ : ℂ) *
            Complex.exp (-(2 * Real.pi * Complex.I * ((e b : ℕ) : ℂ) * ((e a : ℕ) : ℂ) / (n : ℂ))) *
            (((Real.sqrt (n : ℝ))⁻¹ : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((e b : ℕ) : ℂ) * ((e c : ℕ) : ℂ) / (n : ℂ)))
          = (((Real.sqrt (n : ℝ))⁻¹ : ℂ) * ((Real.sqrt (n : ℝ))⁻¹ : ℂ)) *
              (Complex.exp (-(2 * Real.pi * Complex.I * ((e b : ℕ) : ℂ) * ((e a : ℕ) : ℂ) /
                (n : ℂ))) * Complex.exp (2 * Real.pi * Complex.I * ((e b : ℕ) : ℂ) *
                ((e c : ℕ) : ℂ) / (n : ℂ))) := by ring
        _ = (n : ℂ)⁻¹ * Complex.exp (((e b : ℕ) : ℂ) *
              (2 * Real.pi * Complex.I * (((e c : ℕ) : ℂ) - ((e a : ℕ) : ℂ)) / (n : ℂ))) := by
            rw [hmul_inv, ← Complex.exp_add]; congr 2; ring
    simp_rw [hterm, ← Finset.mul_sum]
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I *
      (((e c : ℕ) : ℂ) - ((e a : ℕ) : ℂ)) / (n : ℂ))
    have hsum_range : ∑ b : α, ζ ^ (e b : ℕ) = ∑ k ∈ Finset.range n, ζ ^ k := by
      rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ζ ^ k)]
      exact Fintype.sum_equiv e (fun b ↦ ζ ^ (e b : ℕ)) (fun k ↦ ζ ^ (k : ℕ)) fun _ ↦ rfl
    rw [hsum_range]
    by_cases hac : a = c
    · subst hac; simp [ζ, inv_mul_cancel₀ hn_ne]
    · have hne_idx : (e a : ℕ) ≠ (e c : ℕ) := fun h ↦ hac (e.injective (Fin.ext h))
      have hζ_ne : ζ ≠ 1 := fun hζ1 ↦ by
        obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hζ1
        have h1 := congrArg (· * (n : ℂ)) hm
        rw [div_mul_cancel₀ _ hn_ne] at h1
        have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hdiff_c : (((e c : ℕ) : ℂ) - ((e a : ℕ) : ℂ)) = ((m * (n : ℤ) : ℤ) : ℂ) := by
          push_cast; exact mul_left_injective₀ hpi (by linear_combination h1)
        have hdiff_z : ((e c : ℕ) : ℤ) - ((e a : ℕ) : ℤ) = m * (n : ℤ) := by exact_mod_cast hdiff_c
        have hlt1 : (((e c : ℕ) : ℤ) - ((e a : ℕ) : ℤ)) < (n : ℤ) := by
          have := (e c).isLt; omega
        have hlt2 : -(n : ℤ) < (((e c : ℕ) : ℤ) - ((e a : ℕ) : ℤ)) := by
          have := (e a).isLt; omega
        rw [hdiff_z] at hlt1 hlt2
        have hm0 : m = 0 := by nlinarith
        rw [hm0, zero_mul, sub_eq_zero] at hdiff_z
        exact hne_idx (Int.ofNat.inj hdiff_z).symm
      rw [geom_sum_eq hζ_ne n, ← Complex.exp_nat_mul]
      have hpow : (n : ℂ) * (2 * Real.pi * Complex.I *
          (((e c : ℕ) : ℂ) - ((e a : ℕ) : ℂ)) / (n : ℂ)) =
          (((e c : ℕ) : ℤ) - ((e a : ℕ) : ℤ) : ℤ) * (2 * Real.pi * Complex.I) := by
        rw [mul_div_cancel₀ _ hn_ne]; push_cast; ring
      rw [hpow, Complex.exp_int_mul_two_pi_mul_I]; simp [hac]⟩

/-- Existence of a unitary thermal process satisfying `(G)` for every system and truncated
thermometer size $K$. -/
theorem exists_uniformTruncatedThermalProcess {d : ℕ} [NeZero d]
    (ψA : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)))
    (ε : Fin d → ℝ) (l : Fin d → ℕ) {N : ℕ}
    (hcomm : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / (N : ℝ)) (K : ℕ) :
    ∃ U : (EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin (K + 1))) ≃ₗᵢ[ℂ]
      (EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin (K + 1))),
      IsUniformTruncatedThermalProcess ψA ε l N K U := by
  let V : ∀ ℓ : TruncatedActiveShell l K, Matrix.unitaryGroup (TruncatedShellIdx l K ℓ.1) ℂ :=
    fun ℓ ↦ dftShellUnitary (TruncatedShellIdx l K ℓ.1) (truncatedShellIdx_nonempty l K ℓ)
  refine ⟨blockShellUnitary ψA l K V,
    blockShellUnitary_commute_truncatedJointHamiltonian ψA ε l hcomm K V, fun ℓ p q ↦ ?_⟩
  let ℓ' : TruncatedActiveShell l K :=
    ⟨ℓ, by rw [← p.2]; exact mem_truncatedActiveShellFinset_self l K p.1⟩
  rw [inner_truncatedJointBasis_blockShellUnitary, blockShellMatrix_apply_eq l K V ℓ' p q,
    truncatedShellDegeneracy_def]
  change ‖(V ℓ' : Matrix (TruncatedShellIdx l K ℓ'.1) (TruncatedShellIdx l K ℓ'.1) ℂ) p q‖ ^ 2 =
    ((Fintype.card (TruncatedShellIdx l K ℓ'.1) : ℝ))⁻¹
  simp only [V, dftShellUnitary, Matrix.of_apply, norm_mul, norm_inv, Complex.norm_real]
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hexp_norm : ‖Complex.exp (2 * Real.pi * Complex.I *
      (((Fintype.equivFin (TruncatedShellIdx l K ℓ'.1) p : ℕ) : ℂ)) *
      (((Fintype.equivFin (TruncatedShellIdx l K ℓ'.1) q : ℕ) : ℂ)) /
        (Fintype.card (TruncatedShellIdx l K ℓ'.1) : ℂ))‖ = 1 := by
    have harg : 2 * Real.pi * Complex.I *
        (((Fintype.equivFin (TruncatedShellIdx l K ℓ'.1) p : ℕ) : ℂ)) *
        (((Fintype.equivFin (TruncatedShellIdx l K ℓ'.1) q : ℕ) : ℂ)) /
          (Fintype.card (TruncatedShellIdx l K ℓ'.1) : ℂ) =
        ((2 * Real.pi * ((Fintype.equivFin (TruncatedShellIdx l K ℓ'.1) p : ℕ) : ℝ) *
          ((Fintype.equivFin (TruncatedShellIdx l K ℓ'.1) q : ℕ) : ℝ) /
            (Fintype.card (TruncatedShellIdx l K ℓ'.1) : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [hexp_norm, mul_one, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Product Haar probability measure on independent shell unitaries for assumption `(R)`. -/
def haarShellMeasure {d : ℕ} (l : Fin d → ℕ) (K : ℕ) :
    Measure (∀ ℓ : TruncatedActiveShell l K, Matrix.unitaryGroup (TruncatedShellIdx l K ℓ.1) ℂ) :=
  Measure.pi fun ℓ : TruncatedActiveShell l K ↦
    TauCeti.haarProb (Matrix.unitaryGroup (TruncatedShellIdx l K ℓ.1) ℂ)

/-- Definitional expansion of `haarShellMeasure`. -/
theorem haarShellMeasure_def {d : ℕ} (l : Fin d → ℕ) (K : ℕ) :
    haarShellMeasure l K =
      Measure.pi fun ℓ : TruncatedActiveShell l K ↦
        TauCeti.haarProb (Matrix.unitaryGroup (TruncatedShellIdx l K ℓ.1) ℂ) := by rfl

/-- `haarShellMeasure` is a probability measure. -/
instance isProbabilityMeasure_haarShellMeasure {d : ℕ} (l : Fin d → ℕ) (K : ℕ) :
    IsProbabilityMeasure (haarShellMeasure l K) := by
  rw [haarShellMeasure_def]; infer_instance

/-- Finite-level truncated heat flow
$Q_{\mathrm{A}, K}(\beta) = \mathrm{Tr}(U (\rho \otimes \tau_{\beta, K}) U^* H_{\mathrm{A}}) -
\mathrm{Tr}(\rho H_{\mathrm{A}})$. -/
def truncatedHeatFlow {d : ℕ}
    (ψA : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) (ε : Fin d → ℝ) (N K : ℕ)
    (U : (EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin (K + 1))) ≃ₗᵢ[ℂ]
      (EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin (K + 1))))
    (ρ : Matrix (Fin d) (Fin d) ℂ) (β : ℝ) : ℝ :=
  RCLike.re (LinearMap.trace ℂ
    (EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin (K + 1)))
    ((U.toContinuousLinearMap ∘L
      (TensorProduct.map (matrixToCLM ψA ρ).toLinearMap
        (truncatedBathGibbsOp N K β).toLinearMap).toContinuousLinearMap ∘L
      U.symm.toContinuousLinearMap ∘L
      (TensorProduct.map (truncatedSystemHamiltonian ψA ε).toLinearMap
        LinearMap.id).toContinuousLinearMap).toLinearMap)) -
    RCLike.re (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin d))
      ((matrixToCLM ψA ρ).toLinearMap ∘ₗ (truncatedSystemHamiltonian ψA ε).toLinearMap))

/-- Definitional expansion of `truncatedHeatFlow`. -/
theorem truncatedHeatFlow_def {d : ℕ}
    (ψA : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) (ε : Fin d → ℝ) (N K : ℕ)
    (U : (EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin (K + 1))) ≃ₗᵢ[ℂ]
      (EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin (K + 1))))
    (ρ : Matrix (Fin d) (Fin d) ℂ) (β : ℝ) :
    truncatedHeatFlow ψA ε N K U ρ β =
      RCLike.re (LinearMap.trace ℂ
        (EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin (K + 1)))
        ((U.toContinuousLinearMap ∘L
          (TensorProduct.map (matrixToCLM ψA ρ).toLinearMap
            (truncatedBathGibbsOp N K β).toLinearMap).toContinuousLinearMap ∘L
          U.symm.toContinuousLinearMap ∘L
          (TensorProduct.map (truncatedSystemHamiltonian ψA ε).toLinearMap
            LinearMap.id).toContinuousLinearMap).toLinearMap)) -
        RCLike.re (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin d))
          ((matrixToCLM ψA ρ).toLinearMap ∘ₗ (truncatedSystemHamiltonian ψA ε).toLinearMap)) := by
  rfl

/-- Expansion of `truncatedHeatFlow` into transition probabilities for any energy-conserving
unitary thermal process `U`. -/
theorem truncatedHeatFlow_eq_sum_of_commute {d : ℕ} [NeZero d]
    (ψA : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)))
    {ε : Fin d → ℝ} (hε : StrictMono ε) (l : Fin d → ℕ) {N : ℕ} (hN : 0 < N)
    (hcomm : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / (N : ℝ)) (K : ℕ)
    (U : (EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin (K + 1))) ≃ₗᵢ[ℂ]
      (EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin (K + 1))))
    (hU : ∀ x, U (truncatedJointHamiltonian ψA ε N K x) =
      truncatedJointHamiltonian ψA ε N K (U x))
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsDensityMatrix) (β : ℝ) :
    truncatedHeatFlow ψA ε N K U ρ β =
      ∑ j : Fin d, ∑ j' : Fin d,
        ε j * (∑ k : Fin (K + 1), ∑ k' : Fin (K + 1),
          (Real.exp (-β * (k' : ℝ) / (N : ℝ)) / truncatedPartition N K β) *
            ‖⟪truncatedJointBasis ψA K (j, k), U (truncatedJointBasis ψA K (j', k'))⟫_ℂ‖ ^ 2) *
          RCLike.re (ρ j' j') -
        ∑ j : Fin d, ε j * RCLike.re (ρ j j) := by
  set ψB := EuclideanSpace.basisFun (Fin (K + 1)) ℂ
  set b := truncatedJointBasis ψA K
  let U_mat : Matrix (Fin d × Fin (K + 1)) (Fin d × Fin (K + 1)) ℂ :=
    Matrix.of fun i j ↦ ⟪b i, U (b j)⟫_ℂ
  obtain ⟨hUM, hUMstar, _⟩ := linearIsometryEquiv_eq_matrixToCLM b U
  have hid : (LinearMap.id : EuclideanSpace ℂ (Fin (K + 1)) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin (K + 1))) = (matrixToCLM ψB 1).toLinearMap := by
    rw [matrixToCLM_one]; rfl
  have htr1 : LinearMap.trace ℂ
      (EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin (K + 1)))
      ((U.toContinuousLinearMap ∘L
        (TensorProduct.map (matrixToCLM ψA ρ).toLinearMap
          (truncatedBathGibbsOp N K β).toLinearMap).toContinuousLinearMap ∘L
        U.symm.toContinuousLinearMap ∘L
        (TensorProduct.map (truncatedSystemHamiltonian ψA ε).toLinearMap
          LinearMap.id).toContinuousLinearMap).toLinearMap) =
      (U_mat * (ρ ⊗ₖ truncatedBathGibbs N K β) * U_matᴴ *
        ((Matrix.diagonal fun j ↦ (ε j : ℂ)) ⊗ₖ
          (1 : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ))).trace := by
    have hUM' : U.toContinuousLinearMap = matrixToCLM (ψA.tensorProduct ψB) U_mat := by
      simpa [b, truncatedJointBasis_def, U_mat] using hUM
    have hUMstar' : U.symm.toContinuousLinearMap = matrixToCLM (ψA.tensorProduct ψB) U_matᴴ := by
      simpa [b, truncatedJointBasis_def, U_mat] using hUMstar
    rw [hUM', hUMstar', truncatedBathGibbsOp_def, truncatedSystemHamiltonian_def, hid,
      tensorProduct_matrixToCLM, tensorProduct_matrixToCLM]
    change LinearMap.trace ℂ _ (matrixToCLM (ψA.tensorProduct ψB) U_mat ∘L
      matrixToCLM (ψA.tensorProduct ψB) (ρ ⊗ₖ truncatedBathGibbs N K β) ∘L
      matrixToCLM (ψA.tensorProduct ψB) U_matᴴ ∘L
      matrixToCLM (ψA.tensorProduct ψB)
        ((Matrix.diagonal fun j ↦ (ε j : ℂ)) ⊗ₖ
          (1 : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ))).toLinearMap = _
    rw [← matrixToCLM_mul, ← matrixToCLM_mul, ← matrixToCLM_mul, trace_matrixToCLM,
      Matrix.mul_assoc, Matrix.mul_assoc]
  have htr2 : LinearMap.trace ℂ (EuclideanSpace ℂ (Fin d))
      ((matrixToCLM ψA ρ).toLinearMap ∘ₗ (truncatedSystemHamiltonian ψA ε).toLinearMap) =
      (ρ * Matrix.diagonal fun j ↦ (ε j : ℂ)).trace := by
    rw [truncatedSystemHamiltonian_def]
    change LinearMap.trace ℂ _
      (matrixToCLM ψA ρ ∘L matrixToCLM ψA (Matrix.diagonal fun j ↦ (ε j : ℂ))).toLinearMap = _
    rw [← matrixToCLM_mul, trace_matrixToCLM]
  have hdiag_re : ∀ j : Fin d, ρ j j = ((RCLike.re (ρ j j) : ℝ) : ℂ) := fun j ↦ by
    have hherm : star (ρ j j) = ρ j j := by
      simpa [Matrix.conjTranspose_apply] using
        congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M j j) hρ.isHermitian.eq
    have him := congrArg Complex.im hherm
    simp only [RCLike.star_def, Complex.conj_im] at him
    exact Complex.ext rfl (by simp only [Complex.ofReal_im]; linarith)
  have htr2_re : RCLike.re (ρ * Matrix.diagonal fun j ↦ (ε j : ℂ)).trace =
      ∑ j : Fin d, ε j * RCLike.re (ρ j j) := by
    change ((ρ * Matrix.diagonal fun j ↦ (ε j : ℂ)).trace).re = _
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single j]
    · simp only [Matrix.diagonal_apply_eq]
      conv_lhs => rw [hdiag_re j, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    · intro k _ hkj; simp [Matrix.diagonal_apply_ne _ hkj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [truncatedHeatFlow_def, htr1, htr2, htr2_re]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  have hterm_entry : ∀ j k,
      (∑ x : Fin d, ∑ y : Fin (K + 1),
        (∑ x₁ : Fin d, ∑ y₁ : Fin (K + 1),
          (∑ x₂ : Fin d, ∑ y₂ : Fin (K + 1),
            U_mat (j, k) (x₂, y₂) * (ρ ⊗ₖ truncatedBathGibbs N K β) (x₂, y₂) (x₁, y₁)) *
            U_matᴴ (x₁, y₁) (x, y)) *
          ((Matrix.diagonal fun s ↦ (ε s : ℂ)) ⊗ₖ
            (1 : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ)) (x, y) (j, k)) =
      (ε j : ℂ) * ∑ j' : Fin d, ∑ k' : Fin (K + 1),
        ((Real.exp (-β * (k' : ℝ) / (N : ℝ)) / truncatedPartition N K β : ℝ) : ℂ) *
          ((‖⟪b (j, k), U (b (j', k'))⟫_ℂ‖ ^ 2 : ℝ) : ℂ) *
          ((RCLike.re (ρ j' j') : ℝ) : ℂ) := fun j k ↦ by
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single k]
      · simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
          mul_one]
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k' _ ↦ ?_
        by_cases hjk' : l j + k.1 = l j' + k'.1
        · rw [Finset.sum_eq_single j']
          · rw [Finset.sum_eq_single k']
            · simp only [truncatedBathGibbs_apply, ↓reduceIte,
                Matrix.conjTranspose_apply, U_mat, Matrix.of_apply]
              have hnormsq : ⟪b (j, k), U (b (j', k'))⟫_ℂ * star ⟪b (j, k), U (b (j', k'))⟫_ℂ =
                  ((‖⟪b (j, k), U (b (j', k'))⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
                rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
              rw [hdiag_re j']
              linear_combination (ε j : ℂ) *
                ((Real.exp (-β * (k' : ℝ) / (N : ℝ)) / truncatedPartition N K β : ℝ) : ℂ) *
                ((RCLike.re (ρ j' j') : ℝ) : ℂ) * hnormsq
            · intro y₂ _ hy₂; simp [truncatedBathGibbs_apply, hy₂]
            · intro hk'; exact (hk' (Finset.mem_univ k')).elim
          · intro x₂ _ hx₂
            refine Finset.sum_eq_zero fun y₂ _ ↦ ?_
            rcases eq_or_ne y₂ k' with rfl | hy₂
            · have hne : l j + k.1 ≠ l x₂ + y₂.1 := fun hjk2 ↦ hx₂ (hε.injective (by
                have hlinj : l x₂ = l j' := by omega
                rw [hcomm x₂, hcomm j', hlinj]))
              rw [show U_mat (j, k) (x₂, y₂) = 0 from
                inner_truncatedJointBasis_U_eq_zero_of_ne ψA ε l hN hcomm K U hU hne, zero_mul]
            · simp [truncatedBathGibbs_apply, hy₂]
          · intro hj'; exact (hj' (Finset.mem_univ j')).elim
        · have h0 : ⟪b (j, k), U (b (j', k'))⟫_ℂ = 0 :=
            inner_truncatedJointBasis_U_eq_zero_of_ne ψA ε l hN hcomm K U hU hjk'
          have h0H : U_matᴴ (j', k') (j, k) = 0 := by simp [Matrix.conjTranspose_apply, U_mat, h0]
          rw [h0, h0H]; simp
      · intro y _ hyk; simp [Matrix.kroneckerMap_apply, hyk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    · intro x _ hxj; refine Finset.sum_eq_zero fun y _ ↦ ?_; simp [Matrix.kroneckerMap_apply, hxj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  simp_rw [hterm_entry]
  change ((∑ j : Fin d, ∑ k : Fin (K + 1), (ε j : ℂ) * ∑ j' : Fin d, ∑ k' : Fin (K + 1),
    ((Real.exp (-β * (k' : ℝ) / (N : ℝ)) / truncatedPartition N K β : ℝ) : ℂ) *
      ((‖⟪b (j, k), U (b (j', k'))⟫_ℂ‖ ^ 2 : ℝ) : ℂ) * ((RCLike.re (ρ j' j') : ℝ) : ℂ))).re = _
  simp only [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hre_inner : ∀ k : Fin (K + 1),
      ((ε j : ℂ) * ∑ j' : Fin d, ∑ k' : Fin (K + 1),
        ((Real.exp (-β * (k' : ℝ) / (N : ℝ)) / truncatedPartition N K β : ℝ) : ℂ) *
          ((‖⟪b (j, k), U (b (j', k'))⟫_ℂ‖ ^ 2 : ℝ) : ℂ) * ((RCLike.re (ρ j' j') : ℝ) : ℂ)).re =
      ∑ j' : Fin d, ∑ k' : Fin (K + 1),
        ε j * ((Real.exp (-β * (k' : ℝ) / (N : ℝ)) / truncatedPartition N K β) *
          ‖⟪b (j, k), U (b (j', k'))⟫_ℂ‖ ^ 2 * RCLike.re (ρ j' j')) := fun k ↦ by
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re, Finset.mul_sum]
  simp_rw [hre_inner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ by ring

end ThermalProcesses

end Papers.arxiv_2606_31969

end
