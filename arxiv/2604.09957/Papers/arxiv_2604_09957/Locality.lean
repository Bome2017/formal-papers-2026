module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prasad Nimantha Madusanka Ukwatta Hewage,
   Midhun Chakkravarthy, Ruvan Kumara Abeysekara, "Mitigating Barren Plateaus in Variational
   Quantum Circuits through PDE-Constrained Loss Functions", arXiv:2604.09957,
   https://arxiv.org/abs/2604.09957. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Papers.arxiv_2604_09957.Ansatz
import Papers.arxiv_2604_09957.AnsatzEvaluation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 1: Locality of Discretized PDE Residuals

This module formalizes Theorem 1 (`thm:locality`, `main.tex:163–175`) of arXiv:2604.09957
together with the discrete PDE residual loss (Eq. `eq:pde_loss`, `eq:discrete_physics`),
finite-difference stencils (centered, forward, and backward of arbitrary order `m ≤ p`),
reduced-density-matrix `k`-locality, instantiations for the heat, Burgers', and
Saint-Venant equations from Section 5.2, and a proof that squared single-qubit Pauli-`Z`
expectations are genuinely nonlinear (not representable as `⟨ψ|O|ψ⟩` for any linear
observable `O`).

## Main definitions

* `Papers.arxiv_2604_09957.gridNeighborhood`: the radius-`p` grid stencil around point `j`
  (cardinality `≤ 2p + 1`).
* `Papers.arxiv_2604_09957.centeredDiff`, `forwardDiff`, `backwardDiff`: `m`-th order
  spatial finite-difference operators on a 1D grid of spacing `Δx`.
* `Papers.arxiv_2604_09957.reducedDensityMatrix`: reduced state `Tr_{Sᶜ}(|ψ⟩⟨ψ|)` on
  qubit subset `S` via `Cslib.Quantum.partialTraceRight` and `Cslib.Quantum.pureState`.
* `Papers.arxiv_2604_09957.IsKLocalCost`: genuine quantum `k`-locality (dependence only on
  the reduced density matrix of a subset `S` of at most `k` qubits).
* `Papers.arxiv_2604_09957.pdeLoss`, `discretePhysicsResidual`, `discretePhysicsLoss`:
  Eq. `eq:pde_loss` and Eq. `eq:discrete_physics`.

## Main results

* `Papers.arxiv_2604_09957.theorem_1_locality_of_pde_residuals`: Theorem 1 (`thm:locality`):
  any PDE residual of spatial derivative order `≤ p` depends on at most `2p + 1` neighboring
  single-qubit Pauli-`Z` expectations, each squared residual term is `(2p + 1)`-local, and
  `pdeLoss` is an average of `(2p + 1)`-local cost functions.
* `Papers.arxiv_2604_09957.discretePhysicsLoss_isLocal`, `heatResidual_isLocal`,
  `burgersResidual_isLocal`, `saintVenantFluxResidual_isLocal`: concrete Section 5 PDEs.
* `Papers.arxiv_2604_09957.pauliZExpect_sq_not_linear_expectation`: `f_k(ψ)^2` is not a
  linear expectation `⟨ψ|O|ψ⟩` for any operator `O`.
* `Papers.arxiv_2604_09957.theorem_1_nonvacuous`: concrete non-degenerate witness on
  `n = 4` qubits.
-/

public section

namespace Papers.arxiv_2604_09957

open Cslib.Quantum Matrix Finset
open scoped ComplexOrder

/-! ### Grid neighborhoods and finite-difference operators -/

/-- The radius-`p` spatial stencil `{k ∈ Fin n | |k - j| ≤ p}` around grid point `j`. -/
def gridNeighborhood (n p : ℕ) (j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun k : Fin n ↦ |(k.1 : ℤ) - (j.1 : ℤ)| ≤ (p : ℤ)

/-- Membership characterization for `gridNeighborhood`. -/
theorem mem_gridNeighborhood_iff {n p : ℕ} {j k : Fin n} :
    k ∈ gridNeighborhood n p j ↔ |(k.1 : ℤ) - (j.1 : ℤ)| ≤ (p : ℤ) := by
  simp [gridNeighborhood]

/-- Every radius-`p` stencil contains at most `2 * p + 1` grid points. -/
theorem card_gridNeighborhood_le (n p : ℕ) (j : Fin n) :
    (gridNeighborhood n p j).card ≤ 2 * p + 1 := by
  have hcard : (gridNeighborhood n p j).card ≤ (Finset.range (2 * p + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun k : Fin n ↦ k.1 + p - j.1) ?_ ?_
    · intro k hk
      rw [Finset.mem_coe, mem_gridNeighborhood_iff] at hk
      rw [Finset.mem_coe, Finset.mem_range]
      dsimp only
      have h1 : (k.1 : ℤ) - (j.1 : ℤ) ≤ (p : ℤ) := (abs_le.mp hk).2
      have h2 : -(p : ℤ) ≤ (k.1 : ℤ) - (j.1 : ℤ) := (abs_le.mp hk).1
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_coe, mem_gridNeighborhood_iff] at hk₁ hk₂
      dsimp only at heq
      have h1 := (abs_le.mp hk₁).1
      have h2 := (abs_le.mp hk₂).1
      exact Fin.ext (by omega)
  simpa using hcard

/-- Standard `m`-th order centered finite difference on a 1D grid with spacing `Δx`:
order `0` is `u j`, order `1` is `(u (j+1) - u (j-1)) / (2 Δx)`, order `2` is
`(u (j+1) - 2 u j + u (j-1)) / Δx^2`, and order `m + 2` applies the second centered
difference to order `m`. -/
noncomputable def centeredDiff : ℕ → ℝ → (ℤ → ℝ) → ℤ → ℝ
  | 0, _, u, j => u j
  | 1, Δx, u, j => (u (j + 1) - u (j - 1)) / (2 * Δx)
  | m + 2, Δx, u, j =>
      (centeredDiff m Δx u (j + 1) - 2 * centeredDiff m Δx u j + centeredDiff m Δx u (j - 1)) /
        Δx ^ 2

@[simp]
theorem centeredDiff_zero (Δx : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    centeredDiff 0 Δx u j = u j := by
  rfl

@[simp]
theorem centeredDiff_one (Δx : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    centeredDiff 1 Δx u j = (u (j + 1) - u (j - 1)) / (2 * Δx) := by
  rfl

@[simp]
theorem centeredDiff_two (Δx : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    centeredDiff 2 Δx u j = (u (j + 1) - 2 * u j + u (j - 1)) / Δx ^ 2 := by
  rfl

/-- `m`-th order centered finite difference depends only on grid points within radius
`(m + 1) / 2` of `j`. -/
theorem centeredDiff_congr (m : ℕ) (Δx : ℝ) {u v : ℤ → ℝ} (j : ℤ)
    (h : ∀ k : ℤ, |k - j| ≤ (((m + 1) / 2 : ℕ) : ℤ) → u k = v k) :
    centeredDiff m Δx u j = centeredDiff m Δx v j := by
  match m with
  | 0 =>
    exact h j (by simp)
  | 1 =>
    simp only [centeredDiff_one]
    have h1 : u (j + 1) = v (j + 1) := h (j + 1) (by norm_num)
    have h2 : u (j - 1) = v (j - 1) := h (j - 1) (by norm_num)
    rw [h1, h2]
  | m + 2 =>
    simp only [centeredDiff]
    have hstep : (((m + 1) / 2 : ℕ) : ℤ) + 1 = (((m + 2 + 1) / 2 : ℕ) : ℤ) := by omega
    have hplus : centeredDiff m Δx u (j + 1) = centeredDiff m Δx v (j + 1) :=
      centeredDiff_congr m Δx (j + 1) fun k hk ↦ h k (by
        have ha := abs_le.mp hk
        rw [abs_le]
        omega)
    have hzero : centeredDiff m Δx u j = centeredDiff m Δx v j :=
      centeredDiff_congr m Δx j fun k hk ↦ h k (by
        have ha := abs_le.mp hk
        rw [abs_le]
        omega)
    have hminus : centeredDiff m Δx u (j - 1) = centeredDiff m Δx v (j - 1) :=
      centeredDiff_congr m Δx (j - 1) fun k hk ↦ h k (by
        have ha := abs_le.mp hk
        rw [abs_le]
        omega)
    rw [hplus, hzero, hminus]

/-- `m`-th order forward finite difference on a 1D grid with spacing `Δx`. -/
noncomputable def forwardDiff : ℕ → ℝ → (ℤ → ℝ) → ℤ → ℝ
  | 0, _, u, j => u j
  | m + 1, Δx, u, j => (forwardDiff m Δx u (j + 1) - forwardDiff m Δx u j) / Δx

/-- `m`-th order forward finite difference depends only on `{j, …, j + m}`. -/
theorem forwardDiff_congr (m : ℕ) (Δx : ℝ) {u v : ℤ → ℝ} (j : ℤ)
    (h : ∀ k : ℤ, j ≤ k → k ≤ j + (m : ℤ) → u k = v k) :
    forwardDiff m Δx u j = forwardDiff m Δx v j := by
  induction m generalizing j with
  | zero => exact h j le_rfl (by simp)
  | succ m ih =>
    simp only [forwardDiff]
    rw [ih (j + 1) (fun k h1 h2 ↦ h k (by omega) (by omega)),
      ih j (fun k h1 h2 ↦ h k h1 (by omega))]

/-- `m`-th order backward finite difference on a 1D grid with spacing `Δx`. -/
noncomputable def backwardDiff : ℕ → ℝ → (ℤ → ℝ) → ℤ → ℝ
  | 0, _, u, j => u j
  | m + 1, Δx, u, j => (backwardDiff m Δx u j - backwardDiff m Δx u (j - 1)) / Δx

/-- `m`-th order backward finite difference depends only on `{j - m, …, j}`. -/
theorem backwardDiff_congr (m : ℕ) (Δx : ℝ) {u v : ℤ → ℝ} (j : ℤ)
    (h : ∀ k : ℤ, j - (m : ℤ) ≤ k → k ≤ j → u k = v k) :
    backwardDiff m Δx u j = backwardDiff m Δx v j := by
  induction m generalizing j with
  | zero => exact h j (by simp) le_rfl
  | succ m ih =>
    simp only [backwardDiff]
    rw [ih j (fun k h1 h2 ↦ h k (by omega) h2),
      ih (j - 1) (fun k h1 h2 ↦ h k (by omega) (by omega))]

/-- Zero-padded extension of a finite grid vector `f : Fin n → ℝ` to `ℤ → ℝ`. -/
def extendGrid {n : ℕ} (f : Fin n → ℝ) (i : ℤ) : ℝ :=
  if h : 0 ≤ i ∧ i < (n : ℤ) then f ⟨i.toNat, by omega⟩ else 0

/-- If `f` and `g` agree on `gridNeighborhood n p j`, their extensions agree on every
integer index within distance `p` of `j`. -/
theorem extendGrid_congr_of_neighborhood {n p : ℕ} {j : Fin n} {f g : Fin n → ℝ}
    (hfg : ∀ k ∈ gridNeighborhood n p j, f k = g k) (i : ℤ)
    (hi : |i - (j.1 : ℤ)| ≤ (p : ℤ)) :
    extendGrid f i = extendGrid g i := by
  simp only [extendGrid]
  split_ifs with hdom
  · refine hfg ⟨i.toNat, by omega⟩ ?_
    rw [mem_gridNeighborhood_iff]
    have hnat : ((i.toNat : ℕ) : ℤ) = i := Int.toNat_of_nonneg hdom.1
    simpa [hnat] using hi
  · rfl

/-- A grid functional `R : (Fin n → ℝ) → ℝ` has stencil support in `S` if its value depends
only on the entries indexed by `S`. -/
def HasStencilSupport {n : ℕ} (S : Finset (Fin n)) (R : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ f g : Fin n → ℝ, (∀ k ∈ S, f k = g k) → R f = R g

/-- Any algebraic/functional combination `F` of centered, forward, and backward finite
differences of orders `0, …, p` evaluated at grid point `j` has stencil support contained
in `gridNeighborhood n p j`. -/
theorem hasStencilSupport_of_finiteDifferences {n p : ℕ} (Δx : ℝ) (j : Fin n)
    (F : (Fin (p + 1) → ℝ) → (Fin (p + 1) → ℝ) → (Fin (p + 1) → ℝ) → ℝ) :
    HasStencilSupport (gridNeighborhood n p j)
      (fun f ↦ F
        (fun m ↦ centeredDiff m.1 Δx (extendGrid f) (j.1 : ℤ))
        (fun m ↦ forwardDiff m.1 Δx (extendGrid f) (j.1 : ℤ))
        (fun m ↦ backwardDiff m.1 Δx (extendGrid f) (j.1 : ℤ))) := by
  intro f g hfg
  have h1 : (fun m : Fin (p + 1) ↦ centeredDiff m.1 Δx (extendGrid f) (j.1 : ℤ)) =
      fun m ↦ centeredDiff m.1 Δx (extendGrid g) (j.1 : ℤ) := by
    funext m
    refine centeredDiff_congr m.1 Δx (j.1 : ℤ) fun k hk ↦
      extendGrid_congr_of_neighborhood hfg k ?_
    have hrad : ((m.1 + 1) / 2 : ℕ) ≤ p := by omega
    exact hk.trans (Int.ofNat_le.mpr hrad)
  have h2 : (fun m : Fin (p + 1) ↦ forwardDiff m.1 Δx (extendGrid f) (j.1 : ℤ)) =
      fun m ↦ forwardDiff m.1 Δx (extendGrid g) (j.1 : ℤ) := by
    funext m
    refine forwardDiff_congr m.1 Δx (j.1 : ℤ) fun k hk1 hk2 ↦
      extendGrid_congr_of_neighborhood hfg k ?_
    rw [abs_le]
    omega
  have h3 : (fun m : Fin (p + 1) ↦ backwardDiff m.1 Δx (extendGrid f) (j.1 : ℤ)) =
      fun m ↦ backwardDiff m.1 Δx (extendGrid g) (j.1 : ℤ) := by
    funext m
    refine backwardDiff_congr m.1 Δx (j.1 : ℤ) fun k hk1 hk2 ↦
      extendGrid_congr_of_neighborhood hfg k ?_
    rw [abs_le]
    omega
  dsimp only
  rw [h1, h2, h3]

/-! ### Reduced density matrix and genuine quantum `k`-locality -/

/-- Canonical splitting of an `n`-bit string into its restriction to qubit subset `S` and its
restriction to the complement `Sᶜ`. -/
def subsetSplitEquiv {n : ℕ} (S : Finset (Fin n)) :
    (Fin n → Bool) ≃ ({k : Fin n // k ∈ S} → Bool) × ({k : Fin n // k ∉ S} → Bool) :=
  Equiv.piEquivPiSubtypeProd (fun k : Fin n ↦ k ∈ S) (fun _ ↦ Bool)

/-- Reduced density matrix `ρ_S = Tr_{Sᶜ}(|ψ⟩⟨ψ|)` of an `n`-qubit state `ψ` on qubit subset
`S`, defined via `Cslib.Quantum.pureState` and `Cslib.Quantum.partialTraceRight`. -/
noncomputable def reducedDensityMatrix {n : ℕ} (S : Finset (Fin n)) (ψ : Qubits n) :
    Matrix ({k : Fin n // k ∈ S} → Bool) ({k : Fin n // k ∈ S} → Bool) ℂ :=
  partialTraceRight
    ((pureState ψ).submatrix (subsetSplitEquiv S).symm (subsetSplitEquiv S).symm)

/-- For any unit state `ψ`, `reducedDensityMatrix S ψ` is a valid quantum density matrix. -/
theorem isDensityMatrix_reducedDensityMatrix {n : ℕ} (S : Finset (Fin n))
    {ψ : Qubits n} (hψ : ‖ψ‖ = 1) :
    IsDensityMatrix (reducedDensityMatrix S ψ) := by
  have hpure : IsDensityMatrix (pureState ψ) := isDensityMatrix_pureState hψ
  have hsub : IsDensityMatrix
      ((pureState ψ).submatrix (subsetSplitEquiv S).symm (subsetSplitEquiv S).symm) := by
    refine ⟨hpure.posSemidef.submatrix _, ?_⟩
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    exact (Fintype.sum_equiv (subsetSplitEquiv S).symm _ _ fun _ ↦ rfl).trans hpure.trace_eq_one
  exact hsub.partialTraceRight

/-- Every single-qubit Pauli-`Z` expectation value `f_k(ψ)` with `k ∈ S` is determined
strictly by the diagonal of the reduced density matrix `reducedDensityMatrix S ψ`. -/
theorem pauliZExpect_eq_reducedDensityMatrix {n : ℕ} {S : Finset (Fin n)} {k : Fin n}
    (hk : k ∈ S) (ψ : Qubits n) :
    pauliZExpect k ψ =
      ∑ b : ({i : Fin n // i ∈ S} → Bool),
        (if b ⟨k, hk⟩ then (-1 : ℝ) else 1) * (reducedDensityMatrix S ψ b b).re := by
  rw [pauliZExpect_eq_sum]
  rw [← Fintype.sum_equiv (subsetSplitEquiv S).symm
    (fun p : ({i : Fin n // i ∈ S} → Bool) × ({i : Fin n // i ∉ S} → Bool) ↦
      (if (subsetSplitEquiv S).symm p k then (-1 : ℝ) else 1) *
        ‖ψ.ofLp ((subsetSplitEquiv S).symm p)‖ ^ 2)
    (fun x ↦ (if x k then (-1 : ℝ) else 1) * ‖ψ.ofLp x‖ ^ 2)
    (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hbit : ∀ r : ({i : Fin n // i ∉ S} → Bool),
      (subsetSplitEquiv S).symm (b, r) k = b ⟨k, hk⟩ := fun r ↦ by
    simp [subsetSplitEquiv, hk]
  have hdiag : (reducedDensityMatrix S ψ b b).re =
      ∑ r : ({i : Fin n // i ∉ S} → Bool),
        ‖ψ.ofLp ((subsetSplitEquiv S).symm (b, r))‖ ^ 2 := by
    simp only [reducedDensityMatrix, partialTraceRight_apply, Matrix.submatrix_apply,
      pureState_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp_rw [hbit, hdiag, Finset.mul_sum]

/-- A cost function `C : Qubits n → ℝ` depends only on qubit subset `S` if any two states with
the same reduced density matrix on `S` have the same cost. -/
def DependsOnlyOnQubits {n : ℕ} (S : Finset (Fin n)) (C : Qubits n → ℝ) : Prop :=
  ∀ ψ₁ ψ₂ : Qubits n, reducedDensityMatrix S ψ₁ = reducedDensityMatrix S ψ₂ → C ψ₁ = C ψ₂

/-- A cost function `C : Qubits n → ℝ` is `k`-local if it depends only on the reduced density
matrix of some subset `S` of at most `k` qubits. -/
def IsKLocalCost {n : ℕ} (k : ℕ) (C : Qubits n → ℝ) : Prop :=
  ∃ S : Finset (Fin n), S.card ≤ k ∧ DependsOnlyOnQubits S C

/-- Any cost function that factors through `pauliZVector` on a stencil `S` depends only on
the reduced density matrix on `S`. -/
theorem dependsOnlyOnQubits_of_stencil {n : ℕ} {S : Finset (Fin n)} {R : (Fin n → ℝ) → ℝ}
    (hR : HasStencilSupport S R) :
    DependsOnlyOnQubits S (fun ψ ↦ R (pauliZVector ψ)) := by
  intro ψ₁ ψ₂ hρ
  refine hR (pauliZVector ψ₁) (pauliZVector ψ₂) fun k hk ↦ ?_
  simp only [pauliZVector_apply]
  rw [pauliZExpect_eq_reducedDensityMatrix hk ψ₁, pauliZExpect_eq_reducedDensityMatrix hk ψ₂, hρ]

/-! ### PDE residual loss (Eq. `eq:pde_loss`) and Theorem 1 (`thm:locality`) -/

/-- General PDE residual loss `L_PDE(ψ) = (1 / N_c) ∑_{j=1}^{N_c} R_j(f(ψ))^2`
(Eq. `eq:pde_loss`, `main.tex:158`). -/
noncomputable def pdeLoss {n N_c : ℕ} (R : Fin N_c → (Fin n → ℝ) → ℝ) (ψ : Qubits n) : ℝ :=
  (N_c : ℝ)⁻¹ * ∑ j : Fin N_c, (R j (pauliZVector ψ)) ^ 2

/-- `pdeLoss` depends on the quantum state solely through its Pauli-`Z` expectation vector. -/
theorem pdeLoss_congr_pauliZVector {n N_c : ℕ} (R : Fin N_c → (Fin n → ℝ) → ℝ)
    {ψ₁ ψ₂ : Qubits n} (h : pauliZVector ψ₁ = pauliZVector ψ₂) :
    pdeLoss R ψ₁ = pdeLoss R ψ₂ := by
  simp only [pdeLoss, h]

/-- **Theorem 1 (Locality of PDE residuals, `thm:locality`, `main.tex:163–175`)**:
For a PDE with at most `p`-th order spatial derivatives discretized on a grid with spacing
`Δx` using finite differences at collocation points `x_j`:
1. Each residual `R_j` depends only on the `≤ 2p + 1` neighboring output values in
   `gridNeighborhood n p (x j)` (Eq. `eq:local_residual`).
2. Each squared residual term `ψ ↦ R_j(f(ψ))^2` is a `(2p + 1)`-local cost function
   (`IsKLocalCost (2 * p + 1)`), depending solely on the reduced density matrix on at most
   `2p + 1` qubits.
3. Consequently, `L_PDE = (1 / N_c) ∑_j R_j(f)^2` is an average of `(2p + 1)`-local cost
   functions. -/
theorem theorem_1_locality_of_pde_residuals {n p N_c : ℕ} (Δx : ℝ)
    (colloc : Fin N_c → Fin n)
    (F : Fin N_c → (Fin (p + 1) → ℝ) → (Fin (p + 1) → ℝ) → (Fin (p + 1) → ℝ) → ℝ) :
    let R : Fin N_c → (Fin n → ℝ) → ℝ := fun j f ↦
      F j
        (fun m ↦ centeredDiff m.1 Δx (extendGrid f) ((colloc j).1 : ℤ))
        (fun m ↦ forwardDiff m.1 Δx (extendGrid f) ((colloc j).1 : ℤ))
        (fun m ↦ backwardDiff m.1 Δx (extendGrid f) ((colloc j).1 : ℤ))
    (∀ j : Fin N_c,
      HasStencilSupport (gridNeighborhood n p (colloc j)) (R j) ∧
        (gridNeighborhood n p (colloc j)).card ≤ 2 * p + 1) ∧
    (∀ j : Fin N_c, IsKLocalCost (2 * p + 1) (fun ψ ↦ (R j (pauliZVector ψ)) ^ 2)) ∧
    (∀ ψ : Qubits n, pdeLoss R ψ = (N_c : ℝ)⁻¹ * ∑ j : Fin N_c, (R j (pauliZVector ψ)) ^ 2) := by
  intro R
  refine ⟨fun j ↦ ⟨hasStencilSupport_of_finiteDifferences Δx (colloc j) (F j),
      card_gridNeighborhood_le n p (colloc j)⟩,
    fun j ↦ ?_, fun _ ↦ rfl⟩
  refine ⟨gridNeighborhood n p (colloc j), card_gridNeighborhood_le n p (colloc j), ?_⟩
  have hsq : HasStencilSupport (gridNeighborhood n p (colloc j)) (fun f ↦ (R j f) ^ 2) := by
    intro f g hfg
    dsimp only [R]
    have heq := hasStencilSupport_of_finiteDifferences Δx (colloc j) (F j) f g hfg
    dsimp only at heq
    rw [heq]
  exact dependsOnlyOnQubits_of_stencil hsq

/-! ### Concrete Section 5 PDE discretizations -/

/-- Interior centered first-difference residual `R_k(f) = (f_{k+2} - f_k) / (2 Δx)` for
`k : Fin (n - 2)` (Eq. `eq:discrete_physics`, `main.tex:262`, indexed over interior grid
points `1, …, n - 2`). -/
noncomputable def discretePhysicsResidual (n : ℕ) (Δx : ℝ) (j : Fin (n - 2))
    (f : Fin n → ℝ) : ℝ :=
  (f ⟨j.1 + 2, by omega⟩ - f ⟨j.1, by omega⟩) / (2 * Δx)

/-- Discrete physics loss `L_phys = (1 / (n - 2)) ∑_{j=0}^{n-3} ((f_{j+2} - f_j)/(2 Δx))^2`
(Eq. `eq:discrete_physics`, `main.tex:262`, on interior collocation points). -/
noncomputable def discretePhysicsLoss (n : ℕ) (Δx : ℝ) (ψ : Qubits n) : ℝ :=
  pdeLoss (discretePhysicsResidual n Δx) ψ

/-- Explicit sum representation of `discretePhysicsLoss` in terms of Pauli-`Z` expectations. -/
theorem discretePhysicsLoss_eq_sum (n : ℕ) (Δx : ℝ) (ψ : Qubits n) :
    discretePhysicsLoss n Δx ψ =
      ((n - 2 : ℕ) : ℝ)⁻¹ *
        ∑ j : Fin (n - 2),
          ((pauliZExpect ⟨j.1 + 2, by omega⟩ ψ - pauliZExpect ⟨j.1, by omega⟩ ψ) /
            (2 * Δx)) ^ 2 := by
  simp only [discretePhysicsLoss, pdeLoss, discretePhysicsResidual, pauliZVector_apply]

/-- Periodic discrete physics residual `R_k(f) = (f_{k+1 mod n} - f_{k-1 mod n}) / (2 Δx)`
(Eq. `eq:discrete_physics`, `main.tex:262`, with periodic wrap-around). -/
noncomputable def discretePhysicsResidualPeriodic {n : ℕ} (hn : 0 < n) (Δx : ℝ) (k : Fin n)
    (f : Fin n → ℝ) : ℝ :=
  let kp : Fin n := ⟨(k.1 + 1) % n, Nat.mod_lt _ hn⟩
  let km : Fin n := ⟨(k.1 + n - 1) % n, Nat.mod_lt _ hn⟩
  (f kp - f km) / (2 * Δx)

/-- Periodic discrete physics loss `L_phys^{per} = (1 / n) ∑_{k=0}^{n-1} R_k^{per}(f)^2`. -/
noncomputable def discretePhysicsLossPeriodic {n : ℕ} (hn : 0 < n) (Δx : ℝ) (ψ : Qubits n) : ℝ :=
  pdeLoss (discretePhysicsResidualPeriodic hn Δx) ψ

/-- Every term of `discretePhysicsLoss` is `3`-local (indeed `2`-local, matching `p = 1`). -/
theorem discretePhysicsLoss_isLocal (n : ℕ) (Δx : ℝ) (j : Fin (n - 2)) :
    IsKLocalCost 3 (fun ψ ↦ (discretePhysicsResidual n Δx j (pauliZVector ψ)) ^ 2) := by
  let S : Finset (Fin n) := {⟨j.1, by omega⟩, ⟨j.1 + 2, by omega⟩}
  refine ⟨S, ?_, ?_⟩
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · refine dependsOnlyOnQubits_of_stencil (S := S)
      (R := fun f ↦ (discretePhysicsResidual n Δx j f) ^ 2) ?_
    intro f g hfg
    simp only [discretePhysicsResidual]
    have h1 : f ⟨j.1, by omega⟩ = g ⟨j.1, by omega⟩ := hfg _ (by simp [S])
    have h2 : f ⟨j.1 + 2, by omega⟩ = g ⟨j.1 + 2, by omega⟩ := hfg _ (by simp [S])
    rw [h1, h2]

/-- Spatial operator of the 1D heat equation `κ ∂²u/∂x²` (Eq. `eq:heat`, `main.tex:278`)
evaluated via centered differences is `5`-local (`p = 2`, in fact `3`-local). -/
theorem heatResidual_isLocal (n : ℕ) (κ Δx : ℝ) (j : Fin n) :
    IsKLocalCost 5
      (fun ψ : Qubits n ↦ (κ * centeredDiff 2 Δx (extendGrid (pauliZVector ψ)) (j.1 : ℤ)) ^ 2) := by
  have h := (theorem_1_locality_of_pde_residuals (n := n) (p := 2) (N_c := 1) Δx (fun _ ↦ j)
    (fun _ c _ _ ↦ κ * c 2)).2.1 0
  simpa using h

/-- Spatial operator of the 1D Burgers' equation `u ∂u/∂x - ν ∂²u/∂x²` (Eq. `eq:burgers`,
`main.tex:284`) evaluated via centered differences is `5`-local (`p = 2`). -/
theorem burgersResidual_isLocal (n : ℕ) (ν Δx : ℝ) (j : Fin n) :
    IsKLocalCost 5 (fun ψ : Qubits n ↦
      (centeredDiff 0 Δx (extendGrid (pauliZVector ψ)) (j.1 : ℤ) *
        centeredDiff 1 Δx (extendGrid (pauliZVector ψ)) (j.1 : ℤ) -
        ν * centeredDiff 2 Δx (extendGrid (pauliZVector ψ)) (j.1 : ℤ)) ^ 2) := by
  have h := (theorem_1_locality_of_pde_residuals (n := n) (p := 2) (N_c := 1) Δx (fun _ ↦ j)
    (fun _ c _ _ ↦ c 0 * c 1 - ν * c 2)).2.1 0
  simpa using h

/-- Spatial flux derivative `∂Q/∂x` of the Saint-Venant equation (Eq. `eq:sv1`, `main.tex:290`)
evaluated via centered differences is `3`-local (`p = 1`). -/
theorem saintVenantFluxResidual_isLocal (n : ℕ) (Δx : ℝ) (j : Fin n) :
    IsKLocalCost 3
      (fun ψ : Qubits n ↦ (centeredDiff 1 Δx (extendGrid (pauliZVector ψ)) (j.1 : ℤ)) ^ 2) := by
  have h := (theorem_1_locality_of_pde_residuals (n := n) (p := 1) (N_c := 1) Δx (fun _ ↦ j)
    (fun _ c _ _ ↦ c 1)).2.1 0
  simpa using h

/-! ### Non-linearity obstruction for squared Pauli-`Z` expectations -/

/-- **Non-linearity of squared Pauli-`Z` expectations**:
even on `n ≥ 1` qubits, the local PDE cost term `ψ ↦ (pauliZExpect k ψ)^2` cannot be written
as a linear observable expectation `ψ ↦ expectationVal O ψ` for any matrix `O`.
Proof: `expectationVal O` satisfies the parallelogram identity
`E(u + v) + E(u - v) = 2 E(u) + 2 E(v)`, whereas for `u = |0…0⟩` and `v = |e_k⟩`,
`f_k(u + v) = f_k(u - v) = 0` while `f_k(u)^2 = f_k(v)^2 = 1`. -/
theorem pauliZExpect_sq_not_linear_expectation {n : ℕ} (k : Fin n) :
    ¬∃ O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
      ∀ ψ : Qubits n, ‖ψ‖ = 1 → expectationVal O ψ = (pauliZExpect k ψ) ^ 2 := by
  rintro ⟨O, hO⟩
  let x₀ : Fin n → Bool := fun _ ↦ false
  let x₁ : Fin n → Bool := Function.update x₀ k true
  have hx₀₁ : x₀ ≠ x₁ := fun h ↦ by
    have := congrFun h k; simp [x₀, x₁] at this
  let u : Qubits n := ket x₀
  let v : Qubits n := ket x₁
  let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  let ψp : Qubits n := c • (u + v)
  let ψm : Qubits n := c • (u - v)
  have hc_sq : ‖c‖ ^ 2 = (1 / 2 : ℝ) := by
    have hpos : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    simp only [c, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg hpos,
      inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hnorm_add : ‖u + v‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ y : Fin n → Bool, ‖(u + v).ofLp y‖ ^ 2 =
        if y = x₀ then 1 else if y = x₁ then 1 else 0 := fun y ↦ by
      simp only [u, v, WithLp.ofLp_add, Pi.add_apply, ket_apply]
      by_cases h0 : y = x₀
      · subst h0; simp [hx₀₁]
      · by_cases h1 : y = x₁
        · subst h1; simp [h0]
        · simp [h0, h1]
    have hsum : (∑ y : Fin n → Bool, ‖(u + v).ofLp y‖ ^ 2) =
        ∑ y : Fin n → Bool, (if y = x₀ then (1 : ℝ) else if y = x₁ then 1 else 0) :=
      Finset.sum_congr rfl fun y _ ↦ hterm y
    calc
      ∑ y : Fin n → Bool, ‖(u + v).ofLp y‖ ^ 2
          = ∑ y : Fin n → Bool, (if y = x₀ then (1 : ℝ) else if y = x₁ then 1 else 0) := hsum
      _ = 1 + 1 := by
            rw [Finset.sum_eq_add x₀ x₁ hx₀₁]
            · simp [hx₀₁.symm]
            · intro y _ hne; simp [hne.1, hne.2]
            · exact fun h ↦ absurd (Finset.mem_univ x₀) h
            · exact fun h ↦ absurd (Finset.mem_univ x₁) h
      _ = 2 := by norm_num
  have hnorm_sub : ‖u - v‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ y : Fin n → Bool, ‖(u - v).ofLp y‖ ^ 2 =
        if y = x₀ then 1 else if y = x₁ then 1 else 0 := fun y ↦ by
      simp only [u, v, WithLp.ofLp_sub, Pi.sub_apply, ket_apply]
      by_cases h0 : y = x₀
      · subst h0; simp [hx₀₁]
      · by_cases h1 : y = x₁
        · subst h1; simp [h0]
        · simp [h0, h1]
    have hsum : (∑ y : Fin n → Bool, ‖(u - v).ofLp y‖ ^ 2) =
        ∑ y : Fin n → Bool, (if y = x₀ then (1 : ℝ) else if y = x₁ then 1 else 0) :=
      Finset.sum_congr rfl fun y _ ↦ hterm y
    calc
      ∑ y : Fin n → Bool, ‖(u - v).ofLp y‖ ^ 2
          = ∑ y : Fin n → Bool, (if y = x₀ then (1 : ℝ) else if y = x₁ then 1 else 0) := hsum
      _ = 1 + 1 := by
            rw [Finset.sum_eq_add x₀ x₁ hx₀₁]
            · simp [hx₀₁.symm]
            · intro y _ hne; simp [hne.1, hne.2]
            · exact fun h ↦ absurd (Finset.mem_univ x₀) h
            · exact fun h ↦ absurd (Finset.mem_univ x₁) h
      _ = 2 := by norm_num
  have hψp_norm : ‖ψp‖ = 1 := by
    have hsq : ‖ψp‖ ^ 2 = 1 := by
      simp only [ψp, norm_smul, mul_pow, hc_sq, hnorm_add]; norm_num
    nlinarith [norm_nonneg ψp]
  have hψm_norm : ‖ψm‖ = 1 := by
    have hsq : ‖ψm‖ ^ 2 = 1 := by
      simp only [ψm, norm_smul, mul_pow, hc_sq, hnorm_sub]; norm_num
    nlinarith [norm_nonneg ψm]
  have hpar : expectationVal O (u + v) + expectationVal O (u - v) =
      2 * expectationVal O u + 2 * expectationVal O v :=
    expectationVal_parallelogram O u v
  have hEp : expectationVal O ψp = (1 / 2 : ℝ) * expectationVal O (u + v) := by
    rw [expectationVal_smul, hc_sq]
  have hEm : expectationVal O ψm = (1 / 2 : ℝ) * expectationVal O (u - v) := by
    rw [expectationVal_smul, hc_sq]
  have hEu : expectationVal O u = 1 := by
    rw [hO u (norm_ket x₀), pauliZExpect_eq_sum]
    have hsum : (∑ x : Fin n → Bool, (if x k then (-1 : ℝ) else 1) * ‖u.ofLp x‖ ^ 2) = 1 := by
      rw [Finset.sum_eq_single x₀]
      · simp [u, ket_apply, x₀]
      · intro x _ hne; simp [u, ket_apply, hne]
      · exact fun h ↦ absurd (Finset.mem_univ x₀) h
    rw [hsum]; norm_num
  have hEv : expectationVal O v = 1 := by
    rw [hO v (norm_ket x₁), pauliZExpect_eq_sum]
    have hsum : (∑ x : Fin n → Bool, (if x k then (-1 : ℝ) else 1) * ‖v.ofLp x‖ ^ 2) = -1 := by
      rw [Finset.sum_eq_single x₁]
      · simp [v, ket_apply, x₁]
      · intro x _ hne; simp [v, ket_apply, hne]
      · exact fun h ↦ absurd (Finset.mem_univ x₁) h
    rw [hsum]; norm_num
  have hf_add : pauliZExpect k (u + v) = 0 := by
    rw [pauliZExpect_eq_sum, Finset.sum_eq_add x₀ x₁ hx₀₁]
    · simp [u, v, ket_apply, x₀, x₁, hx₀₁, hx₀₁.symm]
    · intro x _ hne; simp [u, v, ket_apply, hne.1, hne.2]
    · exact fun h ↦ absurd (Finset.mem_univ x₀) h
    · exact fun h ↦ absurd (Finset.mem_univ x₁) h
  have hf_sub : pauliZExpect k (u - v) = 0 := by
    rw [pauliZExpect_eq_sum, Finset.sum_eq_add x₀ x₁ hx₀₁]
    · simp [u, v, ket_apply, x₀, x₁, hx₀₁, hx₀₁.symm]
    · intro x _ hne; simp [u, v, ket_apply, hne.1, hne.2]
    · exact fun h ↦ absurd (Finset.mem_univ x₀) h
    · exact fun h ↦ absurd (Finset.mem_univ x₁) h
  have hEp0 : expectationVal O ψp = 0 := by
    rw [hO ψp hψp_norm, pauliZExpect_smul, hf_add, mul_zero, zero_pow (by norm_num)]
  have hEm0 : expectationVal O ψm = 0 := by
    rw [hO ψm hψm_norm, pauliZExpect_smul, hf_sub, mul_zero, zero_pow (by norm_num)]
  linarith

/-! ### Non-vacuity witness for Theorem 1 -/

/-- Concrete non-degenerate witness for Theorem 1 on `n = 4` qubits, `L = 1` layer,
grid spacing `Δx = 1 / 4`, and the discrete physics loss (Eq. `eq:discrete_physics`):
every residual term is `3`-local, the loss vanishes on `φ = 0` (`f = (1, 1, 1, 1)`), and
the loss is strictly positive at an explicit nontrivial parameter vector. -/
theorem theorem_1_nonvacuous :
    (∀ j : Fin (4 - 2),
      IsKLocalCost 3 (fun ψ ↦ (discretePhysicsResidual 4 (1 / 4) j (pauliZVector ψ)) ^ 2)) ∧
    discretePhysicsLoss 4 (1 / 4) (pqcState (physAnsatzCircuit 4 1 (fun _ ↦ 0))) = 0 ∧
    0 < discretePhysicsLoss 4 (1 / 4)
      (pqcState (physAnsatzCircuit 4 1
        (Function.update (fun _ ↦ 0) (ryIdx 4 1 0 ⟨2, by omega⟩) (Real.pi / 2)))) := by
  refine ⟨discretePhysicsLoss_isLocal 4 (1 / 4), ?_, ?_⟩
  · simp only [discretePhysicsLoss, pdeLoss, discretePhysicsResidual, pauliZVector_apply,
      pauliZExpect_physAnsatz_depthOne, Real.cos_zero, Finset.prod_const_one, sub_self,
      zero_div, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, mul_zero]
  · let φ₁ : Fin (2 * 4 * 1) → ℝ :=
      Function.update (fun _ ↦ 0) (ryIdx 4 1 0 ⟨2, by omega⟩) (Real.pi / 2)
    have hf0 : pauliZExpect ⟨0, by omega⟩ (pqcState (physAnsatzCircuit 4 1 φ₁)) = 1 := by
      rw [pauliZExpect_physAnsatz_depthOne]
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hle : i.1 ≤ 0 := (Finset.mem_filter.mp hi).2
      have hne : ryIdx 4 1 0 i ≠ ryIdx 4 1 0 ⟨2, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val (ryIdx_eq_iff.mp h).2; dsimp at this; omega
      dsimp only [φ₁]
      rw [Function.update_of_ne hne]
      simp
    have hf2 : pauliZExpect ⟨2, by omega⟩ (pqcState (physAnsatzCircuit 4 1 φ₁)) = 0 := by
      rw [pauliZExpect_physAnsatz_depthOne]
      refine Finset.prod_eq_zero (i := ⟨2, by omega⟩) ?_ ?_
      · simp
      · dsimp only [φ₁]
        rw [Function.update_self, Real.cos_pi_div_two]
    have hterm0 : 0 < (discretePhysicsResidual 4 (1 / 4) (⟨0, by omega⟩ : Fin (4 - 2))
        (pauliZVector (pqcState (physAnsatzCircuit 4 1 φ₁)))) ^ 2 := by
      simp only [discretePhysicsResidual, pauliZVector_apply, hf0, hf2]
      norm_num
    have hnonneg : ∀ j : Fin (4 - 2),
        0 ≤ (discretePhysicsResidual 4 (1 / 4) j
          (pauliZVector (pqcState (physAnsatzCircuit 4 1 φ₁)))) ^ 2 :=
      fun _ ↦ sq_nonneg _
    simp only [discretePhysicsLoss, pdeLoss]
    have hsum_pos : 0 < ∑ j : Fin (4 - 2),
        (discretePhysicsResidual 4 (1 / 4) j
          (pauliZVector (pqcState (physAnsatzCircuit 4 1 φ₁)))) ^ 2 :=
      lt_of_lt_of_le hterm0
        (Finset.single_le_sum (fun j _ ↦ hnonneg j)
          (Finset.mem_univ (⟨0, by omega⟩ : Fin (4 - 2))))
    have hinv_pos : (0 : ℝ) < ((4 - 2 : ℕ) : ℝ)⁻¹ := by norm_num
    exact mul_pos hinv_pos hsum_pos

end Papers.arxiv_2604_09957
