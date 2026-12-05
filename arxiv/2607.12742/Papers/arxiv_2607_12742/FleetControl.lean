module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sai Sandeep Damera, John S. Baras,
   "Stability Buys Time: A Re-Keying Game for Encrypted Multi-Agent Control", arXiv:2607.12742,
   https://arxiv.org/abs/2607.12742. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Agent Fleet Control and Topology Spectral Stability

Formalizes Section 3.1 (`apte:subsec:fleet`) and Section 6.1–6.2 (`apte:subsec:exp_setup`,
`apte:subsec:exp_sigmamax`, Table 1 `apte:tab:sigmamax`) of Damera and Baras,
*Stability Buys Time: A Re-Keying Game for Encrypted Multi-Agent Control* (`arXiv:2607.12742`).

## Main definitions

- `agentDynamicsStep`: linear per-agent discrete-time dynamics (`apte:eq:agent`).
- `consensusMatrix`, `fleetConsensusMatrix`: Laplacian consensus one-step maps
  (`apte:eq:consensus`).
- `formationMatrix`, `fleetFormationMatrix`: formation-control closed-loop maps
  (`apte:subsec:exp_setup`).
- `realSpectralRadius`, `IsSchurStable`: spectral radius and Schur stability of real symmetric
  matrices.
- `ringGraph`, `torusGraph`, `completeGraph` and 9-agent instances `ring9`, `torus9`, `complete9`.

## Main results

- `lapMatrix_eigenvalue_nonneg`, `lapMatrix_eigenvalue_le_two_mul_deg`: universal spectral bounds
  $0 \le \lambda \le 2 d_{\max}$ for graph Laplacians.
- `consensusMatrix_preserves_sum`, `consensusMatrix_pow_disagreement_contraction`: conservation
  of the fleet mean and geometric contraction of disagreement on connected graphs.
- `fleetFormationMatrix_kronecker_eq`: Kronecker factorization of the $Mn$-dimensional loop.
- `ring9_formation_spectralRadius`, `torus9_nominal_formation_spectralRadius`,
  `torus9_stabilized_formation_spectralRadius`, `complete9_formation_spectralRadius`: exact
  verification of all four closed-loop spectral radii in Table 1 (`apte:tab:sigmamax`).
-/

public section

namespace Papers.arxiv_2607_12742

open Matrix SimpleGraph
open scoped Kronecker

section Dynamics

/-- Single-agent linear discrete-time update $x_i(k+1) = A x_i(k) + B u_i(k)$
(`apte:eq:agent`, `main.tex:224`). -/
def agentDynamicsStep {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) : Fin n → ℝ :=
  A *ᵥ x + B *ᵥ u

/-- Scalar consensus closed-loop matrix $I_M - \varepsilon L$ over a communication graph `G`
(`apte:eq:consensus`, `main.tex:232`). -/
def consensusMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) : Matrix V V ℝ :=
  1 - ε • G.lapMatrix ℝ

/-- Collective $Mn$-dimensional consensus closed-loop matrix
$I_{Mn} - \varepsilon (L \otimes I_n)$ (`apte:eq:consensus`, `main.tex:232`). -/
def fleetConsensusMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) (ε : ℝ) :
    Matrix (V × Fin n) (V × Fin n) ℝ :=
  1 - ε • (G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))

/-- Scalar formation closed-loop matrix $(1 - \gamma) I_M - \varepsilon L$ from the formation law
$x^+ = x - \varepsilon (L \otimes I_n) x - \gamma (x - r)$
(`apte:subsec:exp_setup`, `main.tex:472`). -/
def formationMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε γ : ℝ) : Matrix V V ℝ :=
  (1 - γ) • (1 : Matrix V V ℝ) - ε • G.lapMatrix ℝ

/-- Collective $Mn$-dimensional formation closed-loop matrix
$(1 - \gamma) I_{Mn} - \varepsilon (L \otimes I_n)$
(`apte:subsec:exp_setup`, `main.tex:472`). -/
def fleetFormationMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) (ε γ : ℝ) :
    Matrix (V × Fin n) (V × Fin n) ℝ :=
  (1 - γ) • (1 : Matrix (V × Fin n) (V × Fin n) ℝ) -
    ε • (G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))

/-- Formation matrix with zero attraction gain reduces to the consensus matrix. -/
@[simp]
theorem formationMatrix_zero_gamma {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) :
    formationMatrix G ε 0 = consensusMatrix G ε := by
  simp [formationMatrix, consensusMatrix]

/-- Action of the consensus matrix on a state vector:
$(I - \varepsilon L) x = x - \varepsilon L x$. -/
theorem consensusMatrix_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (x : V → ℝ) :
    consensusMatrix G ε *ᵥ x = x - ε • (G.lapMatrix ℝ *ᵥ x) := by
  rw [consensusMatrix, sub_mulVec, one_mulVec, smul_mulVec]

/-- Action of the formation matrix on a state vector:
$((1 - \gamma) I - \varepsilon L) x = (1 - \gamma) x - \varepsilon L x$. -/
theorem formationMatrix_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε γ : ℝ) (x : V → ℝ) :
    formationMatrix G ε γ *ᵥ x = (1 - γ) • x - ε • (G.lapMatrix ℝ *ᵥ x) := by
  rw [formationMatrix, sub_mulVec, smul_mulVec, one_mulVec, smul_mulVec]

/-- Kronecker factorization of the collective consensus matrix. -/
theorem fleetConsensusMatrix_kronecker_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) (ε : ℝ) :
    fleetConsensusMatrix G n ε =
      consensusMatrix G ε ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases hij : i = j <;> by_cases hkl : k = l <;>
    simp [fleetConsensusMatrix, consensusMatrix, hij, hkl]

/-- Kronecker factorization of the collective formation closed-loop matrix. -/
theorem fleetFormationMatrix_kronecker_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) (ε γ : ℝ) :
    fleetFormationMatrix G n ε γ =
      formationMatrix G ε γ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases hij : i = j <;> by_cases hkl : k = l <;>
    simp [fleetFormationMatrix, formationMatrix, hij, hkl]

/-- The consensus matrix is symmetric (`IsHermitian`). -/
theorem isHermitian_consensusMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) :
    (consensusMatrix G ε).IsHermitian := by
  rw [IsHermitian, consensusMatrix, conjTranspose_sub, conjTranspose_one, conjTranspose_smul,
    star_trivial, (G.isHermitian_lapMatrix ℝ).eq]

/-- The formation closed-loop matrix is symmetric (`IsHermitian`). -/
theorem isHermitian_formationMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε γ : ℝ) :
    (formationMatrix G ε γ).IsHermitian := by
  rw [IsHermitian, formationMatrix, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
    conjTranspose_smul, star_trivial, star_trivial, (G.isHermitian_lapMatrix ℝ).eq]

/-- The Kronecker collective formation matrix is symmetric (`IsHermitian`). -/
theorem isHermitian_fleetFormationMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) (ε γ : ℝ) :
    (fleetFormationMatrix G n ε γ).IsHermitian := by
  rw [fleetFormationMatrix_kronecker_eq, IsHermitian, conjTranspose_kronecker,
    (isHermitian_formationMatrix G ε γ).eq, isHermitian_one.eq]

end Dynamics

section SpectralRadius

/-- Spectral radius of a real symmetric (`IsHermitian`) matrix, defined as the supremum of the
absolute values of its real eigenvalues. -/
noncomputable def realSpectralRadius {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (hA : A.IsHermitian) : ℝ :=
  sSup (Set.range (fun i ↦ |hA.eigenvalues i|))

/-- A real symmetric matrix is Schur stable when its spectral radius is strictly less than `1`
(`apte:subsec:standing` (A1), `main.tex:276`). -/
def IsSchurStable {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (hA : A.IsHermitian) : Prop :=
  realSpectralRadius A hA < 1

/-- Every eigenvalue of a real symmetric matrix has absolute value at most its spectral radius. -/
theorem abs_eigenvalue_le_realSpectralRadius {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (i : V) :
    |hA.eigenvalues i| ≤ realSpectralRadius A hA :=
  le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩

/-- The spectral radius of a nonempty real symmetric matrix is bounded by `r` iff every eigenvalue
has absolute value at most `r`. -/
theorem realSpectralRadius_le_iff {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) {r : ℝ} :
    realSpectralRadius A hA ≤ r ↔ ∀ i, |hA.eigenvalues i| ≤ r := by
  constructor
  · intro h i
    exact (abs_eigenvalue_le_realSpectralRadius hA i).trans h
  · intro h
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨i, rfl⟩
    exact h i

/-- Exact spectral radius characterization from an upper bound and an attaining eigenvalue. -/
theorem realSpectralRadius_eq_of_bounds {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) {r : ℝ}
    (hle : ∀ i, |hA.eigenvalues i| ≤ r) (heq : ∃ i, |hA.eigenvalues i| = r) :
    realSpectralRadius A hA = r := by
  apply le_antisymm
  · exact (realSpectralRadius_le_iff hA).mpr hle
  · obtain ⟨i, hi⟩ := heq
    rw [← hi]
    exact abs_eigenvalue_le_realSpectralRadius hA i

/-- Helper: every basis vector of a Hermitian eigenbasis is nonzero as a coordinate function. -/
private theorem eigenvectorBasis_coe_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (i : V) :
    (⇑(hA.eigenvectorBasis i) : V → ℝ) ≠ 0 := by
  intro h0
  have hnorm : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
  have hzero : hA.eigenvectorBasis i = 0 := by
    ext x
    exact congrFun h0 x
  rw [hzero, norm_zero] at hnorm
  norm_num at hnorm

/-- Helper: each eigenpair `(μ, v)` of `formationMatrix G ε γ` (with `ε ≠ 0`) gives a Laplacian
eigenpair `((1 - γ - μ) / ε, v)` of `G.lapMatrix ℝ`. -/
private theorem lapMatrix_mulVec_of_formationMatrix_eig {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε γ : ℝ} (hε : ε ≠ 0) (i : V) :
    let hA := isHermitian_formationMatrix G ε γ
    G.lapMatrix ℝ *ᵥ ⇑(hA.eigenvectorBasis i) =
      ((1 - γ - hA.eigenvalues i) / ε) • ⇑(hA.eigenvectorBasis i) := by
  set hA := isHermitian_formationMatrix G ε γ
  have hv_eig : formationMatrix G ε γ *ᵥ ⇑(hA.eigenvectorBasis i) =
      hA.eigenvalues i • ⇑(hA.eigenvectorBasis i) := hA.mulVec_eigenvectorBasis i
  funext x
  have hx := congrFun hv_eig x
  simp only [formationMatrix, sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul] at hx ⊢
  field_simp [hε]
  linarith

/-- Any scalar `μ` with a nonzero eigenvector `A *ᵥ v = μ • v` belongs to the spectrum (hence
the eigenvalue range) of a real symmetric matrix `A`. -/
theorem mem_range_eigenvalues_of_mulVec_eq {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) {v : V → ℝ} {μ : ℝ}
    (hv : v ≠ 0) (heig : A *ᵥ v = μ • v) :
    μ ∈ Set.range hA.eigenvalues := by
  rw [← hA.spectrum_real_eq_range_eigenvalues, spectrum.mem_iff]
  intro hu
  obtain ⟨B, hB⟩ := hu.exists_left_inv
  have hzero : (algebraMap ℝ (Matrix V V ℝ) μ - A) *ᵥ v = 0 := by
    rw [sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, heig, sub_self]
  have hv0 : v = 0 := by
    calc
      v = (1 : Matrix V V ℝ) *ᵥ v := (one_mulVec v).symm
      _ = (B * (algebraMap ℝ (Matrix V V ℝ) μ - A)) *ᵥ v := by rw [hB]
      _ = B *ᵥ ((algebraMap ℝ (Matrix V V ℝ) μ - A) *ᵥ v) := by rw [mulVec_mulVec]
      _ = B *ᵥ 0 := by rw [hzero]
      _ = 0 := mulVec_zero B
  exact hv hv0

/-- Any eigenvalue `μ` witnessed by a nonzero eigenvector satisfies `|μ| ≤ realSpectralRadius`. -/
theorem abs_le_realSpectralRadius_of_mulVec_eq {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) {v : V → ℝ} {μ : ℝ}
    (hv : v ≠ 0) (heig : A *ᵥ v = μ • v) :
    |μ| ≤ realSpectralRadius A hA := by
  obtain ⟨i, hi⟩ := mem_range_eigenvalues_of_mulVec_eq hA hv heig
  rw [← hi]
  exact abs_eigenvalue_le_realSpectralRadius hA i

/-- Spectral radius of `A ⊗ₖ I_n` equals that of `A` when `n ≥ 1`. -/
theorem realSpectralRadius_kronecker_one {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {n : ℕ} (hn : 0 < n) {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (hK : (A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian) :
    realSpectralRadius (A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) hK = realSpectralRadius A hA := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  apply le_antisymm
  · rw [realSpectralRadius_le_iff]
    intro p
    set μ := hK.eigenvalues p
    set w : V × Fin n → ℝ := ⇑(hK.eigenvectorBasis p)
    have hw_ne : w ≠ 0 := eigenvectorBasis_coe_ne_zero hK p
    have hw_eig : (A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ w = μ • w :=
      hK.mulVec_eigenvectorBasis p
    have hex : ∃ j : Fin n, (fun u : V ↦ w (u, j)) ≠ 0 := by
      by_contra h
      push Not at h
      apply hw_ne
      funext ⟨u, j⟩
      exact congrFun (h j) u
    obtain ⟨j, hj⟩ := hex
    have hv_eig : A *ᵥ (fun u : V ↦ w (u, j)) = μ • (fun u : V ↦ w (u, j)) := by
      funext u
      have hrow := congrFun hw_eig (u, j)
      simp only [mulVec, dotProduct, kronecker_apply, Fintype.sum_prod_type, Pi.smul_apply,
        smul_eq_mul] at hrow ⊢
      have hinner : ∀ x : V,
          ∑ k : Fin n, A u x * (1 : Matrix (Fin n) (Fin n) ℝ) j k * w (x, k) =
            A u x * w (x, j) := by
        intro x
        simp [Matrix.one_apply]
      simpa only [hinner] using hrow
    exact abs_le_realSpectralRadius_of_mulVec_eq hA hj hv_eig
  · rw [realSpectralRadius_le_iff]
    intro i
    set μ := hA.eigenvalues i
    set v : V → ℝ := ⇑(hA.eigenvectorBasis i)
    have hv_ne : v ≠ 0 := eigenvectorBasis_coe_ne_zero hA i
    have hv_eig : A *ᵥ v = μ • v := hA.mulVec_eigenvectorBasis i
    let j0 : Fin n := ⟨0, hn⟩
    let w : V × Fin n → ℝ := fun p ↦ if p.2 = j0 then v p.1 else 0
    have hw_ne : w ≠ 0 := by
      intro h0
      apply hv_ne
      funext u
      have := congrFun h0 (u, j0)
      simpa [w] using this
    have hw_eig : (A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ w = μ • w := by
      funext ⟨u, j⟩
      by_cases hj : j = j0
      · subst hj
        have hrow := congrFun hv_eig u
        simp only [w, ↓reduceIte, mulVec, dotProduct, kronecker_apply, Fintype.sum_prod_type,
          Pi.smul_apply, smul_eq_mul] at hrow ⊢
        have hinner : ∀ x : V,
            ∑ k : Fin n, A u x * (1 : Matrix (Fin n) (Fin n) ℝ) j0 k *
              (if k = j0 then v x else 0) = A u x * v x := by
          intro x
          simp [Matrix.one_apply, eq_comm]
        simpa only [hinner] using hrow
      · simp only [w, hj, ↓reduceIte, mulVec, dotProduct, kronecker_apply, Fintype.sum_prod_type,
          Pi.smul_apply, smul_eq_mul, mul_zero]
        refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hk : k = j0
        · subst hk
          simp [hj]
        · simp [hk]
    exact abs_le_realSpectralRadius_of_mulVec_eq hK hw_ne hw_eig

end SpectralRadius

section LaplacianBounds

/-- Helper: quadratic form of the graph Laplacian equals half the sum of squared edge
differences. -/
private theorem lapMatrix_quadForm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V → ℝ) :
    v ⬝ᵥ (G.lapMatrix ℝ *ᵥ v) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ w : V, if G.Adj u w then (v u - v w) ^ 2 else 0 := by
  have hL : G.lapMatrix ℝ = G.degMatrix ℝ - G.adjMatrix ℝ := rfl
  rw [hL, sub_mulVec, dotProduct_sub]
  have hdeg : v ⬝ᵥ (G.degMatrix ℝ *ᵥ v) = ∑ u : V, (G.degree u : ℝ) * v u ^ 2 := by
    simp only [dotProduct, mulVec, SimpleGraph.degMatrix, Matrix.diagonal_apply, ite_mul,
      zero_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_ite_eq Finset.univ u]
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  have hadj : v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) =
      ∑ u : V, ∑ w : V, if G.Adj u w then v u * v w else 0 := by
    simp only [dotProduct, mulVec, SimpleGraph.adjMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    split_ifs <;> ring
  have hsum_deg : ∑ u : V, (G.degree u : ℝ) * v u ^ 2 =
      ∑ u : V, ∑ w : V, if G.Adj u w then v u ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun w ↦ G.Adj u w)).card = G.degree u := by
      rw [← G.card_neighborFinset_eq_degree]
      congr 1
      ext w
      simp [SimpleGraph.mem_neighborFinset]
    rw [hcard]
  have hsym : ∑ u : V, ∑ w : V, (if G.Adj u w then v w ^ 2 else 0) =
      ∑ u : V, ∑ w : V, if G.Adj u w then v u ^ 2 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    simp [G.adj_comm]
  have hexpand : ∑ u : V, ∑ w : V, (if G.Adj u w then (v u - v w) ^ 2 else 0) =
      (∑ u : V, ∑ w : V, if G.Adj u w then v u ^ 2 else 0) +
      (∑ u : V, ∑ w : V, if G.Adj u w then v w ^ 2 else 0) -
      2 * (∑ u : V, ∑ w : V, if G.Adj u w then v u * v w else 0) := by
    have h1 : ∀ u w : V,
        (if G.Adj u w then (v u - v w) ^ 2 else (0 : ℝ)) =
        (if G.Adj u w then v u ^ 2 else 0) + (if G.Adj u w then v w ^ 2 else 0) -
        2 * (if G.Adj u w then v u * v w else 0) := by
      intro u w
      split_ifs <;> ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hdeg, hadj, hsum_deg, hexpand, hsym]
  ring

/-- Every eigenvalue of a graph Laplacian is nonnegative. -/
theorem lapMatrix_eigenvalue_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V → ℝ} {μ : ℝ}
    (hv : v ≠ 0) (heig : G.lapMatrix ℝ *ᵥ v = μ • v) : 0 ≤ μ := by
  have hpos : 0 < v ⬝ᵥ v := by
    have hex : ∃ u, v u ≠ 0 := Function.ne_iff.mp hv
    obtain ⟨u, hu⟩ := hex
    exact Finset.sum_pos' (fun x _ ↦ mul_self_nonneg (v x))
      ⟨u, Finset.mem_univ u, mul_self_pos.mpr hu⟩
  have hq : 0 ≤ v ⬝ᵥ (G.lapMatrix ℝ *ᵥ v) := by
    rw [lapMatrix_quadForm]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun w _ ↦ ?_)
    split_ifs <;> positivity
  rw [heig, dotProduct_smul, smul_eq_mul] at hq
  nlinarith

/-- Every eigenvalue of a graph Laplacian is bounded above by twice the maximum vertex degree. -/
theorem lapMatrix_eigenvalue_le_two_mul_deg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : ∀ u : V, G.degree u ≤ d)
    {v : V → ℝ} {μ : ℝ} (hv : v ≠ 0) (heig : G.lapMatrix ℝ *ᵥ v = μ • v) :
    μ ≤ 2 * (d : ℝ) := by
  have hpos : 0 < v ⬝ᵥ v := by
    obtain ⟨u, hu⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun x _ ↦ mul_self_nonneg (v x))
      ⟨u, Finset.mem_univ u, mul_self_pos.mpr hu⟩
  have hq_le : v ⬝ᵥ (G.lapMatrix ℝ *ᵥ v) ≤ 2 * (d : ℝ) * (v ⬝ᵥ v) := by
    rw [lapMatrix_quadForm]
    have hstep1 : ∑ u : V, ∑ w : V, (if G.Adj u w then (v u - v w) ^ 2 else (0 : ℝ)) ≤
        ∑ u : V, ∑ w : V, if G.Adj u w then 2 * v u ^ 2 + 2 * v w ^ 2 else 0 := by
      refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun w _ ↦ ?_
      split_ifs
      · nlinarith [sq_nonneg (v u + v w)]
      · exact le_rfl
    have hsym : ∑ u : V, ∑ w : V, (if G.Adj u w then 2 * v w ^ 2 else (0 : ℝ)) =
        ∑ u : V, ∑ w : V, if G.Adj u w then 2 * v u ^ 2 else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
      simp [G.adj_comm]
    have hstep2 : ∑ u : V, ∑ w : V, (if G.Adj u w then 2 * v u ^ 2 + 2 * v w ^ 2 else (0 : ℝ)) =
        4 * ∑ u : V, (G.degree u : ℝ) * v u ^ 2 := by
      have hsplit : ∀ u w : V,
          (if G.Adj u w then 2 * v u ^ 2 + 2 * v w ^ 2 else (0 : ℝ)) =
          (if G.Adj u w then 2 * v u ^ 2 else 0) + (if G.Adj u w then 2 * v w ^ 2 else 0) := by
        intro u w
        split_ifs <;> ring
      simp_rw [hsplit, Finset.sum_add_distrib, hsym]
      have hdeg : ∑ u : V, ∑ w : V, (if G.Adj u w then 2 * v u ^ 2 else (0 : ℝ)) =
          2 * ∑ u : V, (G.degree u : ℝ) * v u ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard : (Finset.univ.filter (fun w ↦ G.Adj u w)).card = G.degree u := by
          rw [← G.card_neighborFinset_eq_degree]
          congr 1
          ext w
          simp [SimpleGraph.mem_neighborFinset]
        rw [hcard]
        ring
      rw [hdeg]
      ring
    have hstep3 : ∑ u : V, (G.degree u : ℝ) * v u ^ 2 ≤ (d : ℝ) * (v ⬝ᵥ v) := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      have hdu : (G.degree u : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (hd u)
      have hsq : 0 ≤ v u ^ 2 := sq_nonneg (v u)
      calc
        (G.degree u : ℝ) * v u ^ 2 ≤ (d : ℝ) * v u ^ 2 := mul_le_mul_of_nonneg_right hdu hsq
        _ = (d : ℝ) * (v u * v u) := by ring
    calc
      (1 / 2 : ℝ) * ∑ u : V, ∑ w : V, (if G.Adj u w then (v u - v w) ^ 2 else 0)
        ≤ (1 / 2 : ℝ) * (4 * ∑ u : V, (G.degree u : ℝ) * v u ^ 2) := by
            nlinarith [hstep1, hstep2]
      _ = 2 * ∑ u : V, (G.degree u : ℝ) * v u ^ 2 := by ring
      _ ≤ 2 * ((d : ℝ) * (v ⬝ᵥ v)) := by linarith [hstep3]
      _ = 2 * (d : ℝ) * (v ⬝ᵥ v) := by ring
  rw [heig, dotProduct_smul, smul_eq_mul] at hq_le
  nlinarith

/-- The all-ones vector lies in the kernel of `G.lapMatrix ℝ`. -/
theorem lapMatrix_mulVec_const_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.lapMatrix ℝ *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  rw [G.lapMatrix_mulVec_eq_zero_iff_forall_adj]
  intro _ _ _
  rfl

/-- `formationMatrix G ε γ` always has `1 - γ` as an eigenvalue on the all-ones vector. -/
theorem formationMatrix_mulVec_const_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε γ : ℝ) :
    formationMatrix G ε γ *ᵥ (fun _ ↦ (1 : ℝ)) = (1 - γ) • (fun _ ↦ (1 : ℝ)) := by
  rw [formationMatrix, sub_mulVec, smul_mulVec, one_mulVec, smul_mulVec,
    lapMatrix_mulVec_const_one, smul_zero, sub_zero]

/-- Laplacian consensus preserves the sum (hence average) of agent states. -/
theorem consensusMatrix_preserves_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (x : V → ℝ) :
    ∑ u : V, (consensusMatrix G ε *ᵥ x) u = ∑ u : V, x u := by
  have hsum_lap : ∑ u : V, (G.lapMatrix ℝ *ᵥ x) u = 0 := by
    have hT : (G.lapMatrix ℝ)ᵀ = G.lapMatrix ℝ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (G.isHermitian_lapMatrix ℝ).eq
    have hdot : (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hT, lapMatrix_mulVec_const_one, zero_dotProduct]
    simpa [dotProduct] using hdot
  rw [consensusMatrix, sub_mulVec, one_mulVec, smul_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hsum_lap, mul_zero, sub_zero]

/-- One-step disagreement contraction under Laplacian consensus (`apte:subsec:fleet`,
`main.tex:234`): if `G` is connected and every nonzero Laplacian eigenvalue `λ` satisfies
`|1 - ε * λ| ≤ ρ`, then every zero-sum disagreement vector contracts in `ℓ²` by `ρ`. -/
theorem consensusMatrix_disagreement_contraction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    {ε ρ : ℝ}
    (hspec : ∀ i : V, (G.isHermitian_lapMatrix ℝ).eigenvalues i ≠ 0 →
      |1 - ε * (G.isHermitian_lapMatrix ℝ).eigenvalues i| ≤ ρ)
    (z : V → ℝ) (hz : ∑ u : V, z u = 0) :
    ∑ u : V, (consensusMatrix G ε *ᵥ z) u ^ 2 ≤ ρ ^ 2 * ∑ u : V, z u ^ 2 := by
  set hL := G.isHermitian_lapMatrix ℝ
  let b := hL.eigenvectorBasis
  let ze : EuclideanSpace ℝ V := WithLp.toLp 2 z
  let w : V → ℝ := consensusMatrix G ε *ᵥ z
  let we : EuclideanSpace ℝ V := WithLp.toLp 2 w
  have hparseval_z : ∑ i : V, (inner ℝ (b i) ze) ^ 2 = ∑ u : V, z u ^ 2 := by
    have h1 := b.sum_sq_norm_inner_right ze
    have h2 : ‖ze‖ ^ 2 = ∑ u : V, z u ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp [ze]
    simpa [Real.norm_eq_abs, sq_abs, h2] using h1
  have hparseval_w : ∑ i : V, (inner ℝ (b i) we) ^ 2 = ∑ u : V, w u ^ 2 := by
    have h1 := b.sum_sq_norm_inner_right we
    have h2 : ‖we‖ ^ 2 = ∑ u : V, w u ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp [we]
    simpa [Real.norm_eq_abs, sq_abs, h2] using h1
  have hinner_w : ∀ i : V,
      inner ℝ (b i) we = (1 - ε * hL.eigenvalues i) * inner ℝ (b i) ze := by
    intro i
    have hdot_eq : ∀ x : V → ℝ, inner ℝ (b i) (WithLp.toLp 2 x) = (⇑(b i)) ⬝ᵥ x := by
      intro x
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hdot_eq w, hdot_eq z]
    have hci : consensusMatrix G ε *ᵥ ⇑(b i) = (1 - ε * hL.eigenvalues i) • ⇑(b i) := by
      funext x
      have heig := congrFun (hL.mulVec_eigenvectorBasis i) x
      have h1 : (consensusMatrix G ε *ᵥ ⇑(b i)) x =
          (b i) x - ε * (G.lapMatrix ℝ *ᵥ ⇑(b i)) x := by
        simp [consensusMatrix, sub_mulVec, smul_mulVec]
      rw [h1, show (G.lapMatrix ℝ *ᵥ ⇑(b i)) x = hL.eigenvalues i * (b i) x by
        simpa [b, Pi.smul_apply, smul_eq_mul] using heig]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have hCT : (consensusMatrix G ε)ᵀ = consensusMatrix G ε := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (isHermitian_consensusMatrix G ε).eq
    calc
      ⇑(b i) ⬝ᵥ (consensusMatrix G ε *ᵥ z)
        = (⇑(b i) ᵥ* consensusMatrix G ε) ⬝ᵥ z := dotProduct_mulVec _ _ _
      _ = ((consensusMatrix G ε)ᵀ *ᵥ ⇑(b i)) ⬝ᵥ z := by rw [← mulVec_transpose]
      _ = (consensusMatrix G ε *ᵥ ⇑(b i)) ⬝ᵥ z := by rw [hCT]
      _ = ((1 - ε * hL.eigenvalues i) • ⇑(b i)) ⬝ᵥ z := by rw [hci]
      _ = (1 - ε * hL.eigenvalues i) * (⇑(b i) ⬝ᵥ z) := smul_dotProduct _ _ _
  have hzero_mode : ∀ i : V, hL.eigenvalues i = 0 → inner ℝ (b i) ze = 0 := by
    intro i hi
    have heig0 : G.lapMatrix ℝ *ᵥ ⇑(b i) = 0 := by
      rw [hL.mulVec_eigenvectorBasis i, hi, zero_smul]
    have hreach := (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable).mp heig0
    have hne : Nonempty V := hconn.nonempty
    obtain ⟨v0⟩ := hne
    have hconst : ∀ u : V, (b i) u = (b i) v0 := fun u ↦ hreach u v0 (hconn u v0)
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
    calc
      ∑ u : V, ze u * (b i) u = ∑ u : V, z u * (b i) v0 :=
        Finset.sum_congr rfl fun u _ ↦ by simp [ze, hconst u]
      _ = (∑ u : V, z u) * (b i) v0 := (Finset.sum_mul _ _ _).symm
      _ = 0 := by rw [hz, zero_mul]
  rw [← hparseval_w, ← hparseval_z, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [hinner_w i, mul_pow]
  by_cases hi : hL.eigenvalues i = 0
  · rw [hzero_mode i hi]
    simp
  · have habs : |1 - ε * hL.eigenvalues i| ≤ ρ := hspec i hi
    have hsq : (1 - ε * hL.eigenvalues i) ^ 2 ≤ ρ ^ 2 := by
      rw [← sq_abs (1 - ε * hL.eigenvalues i)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- Multi-step geometric contraction of disagreement under iterated Laplacian consensus
(`apte:subsec:fleet`, `main.tex:234`). -/
theorem consensusMatrix_pow_disagreement_contraction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    {ε ρ : ℝ} (hρ : 0 ≤ ρ)
    (hspec : ∀ i : V, (G.isHermitian_lapMatrix ℝ).eigenvalues i ≠ 0 →
      |1 - ε * (G.isHermitian_lapMatrix ℝ).eigenvalues i| ≤ ρ)
    (k : ℕ) (z : V → ℝ) (hz : ∑ u : V, z u = 0) :
    ∑ u : V, ((consensusMatrix G ε ^ k) *ᵥ z) u ^ 2 ≤ ρ ^ (2 * k) * ∑ u : V, z u ^ 2 := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have hsum1 : ∑ u : V, (consensusMatrix G ε *ᵥ z) u = 0 := by
      rw [consensusMatrix_preserves_sum, hz]
    have hpow : (consensusMatrix G ε ^ (k + 1)) *ᵥ z =
        (consensusMatrix G ε ^ k) *ᵥ (consensusMatrix G ε *ᵥ z) := by
      rw [pow_succ, mulVec_mulVec]
    rw [hpow]
    have h1 := ih (consensusMatrix G ε *ᵥ z) hsum1
    have h2 := consensusMatrix_disagreement_contraction G hconn hspec z hz
    calc
      ∑ u : V, ((consensusMatrix G ε ^ k) *ᵥ (consensusMatrix G ε *ᵥ z)) u ^ 2
        ≤ ρ ^ (2 * k) * ∑ u : V, (consensusMatrix G ε *ᵥ z) u ^ 2 := h1
      _ ≤ ρ ^ (2 * k) * (ρ ^ 2 * ∑ u : V, z u ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg hρ _)
      _ = ρ ^ (2 * (k + 1)) * ∑ u : V, z u ^ 2 := by
          rw [mul_add, mul_one, pow_add, mul_assoc]

end LaplacianBounds

section Topologies

/-- Ring communication topology $C_M$ on `M` agents (`apte:subsec:fleet`, `main.tex:227`). -/
abbrev ringGraph (M : ℕ) : SimpleGraph (Fin M) :=
  SimpleGraph.cycleGraph M

/-- Two-dimensional torus communication topology $C_k \square C_k$ on $k^2$ agents
(`apte:subsec:fleet`, `main.tex:227`). -/
@[expose]
def torusGraph (k : ℕ) : SimpleGraph (Fin k × Fin k) :=
  SimpleGraph.boxProd (SimpleGraph.cycleGraph k) (SimpleGraph.cycleGraph k)

/-- Computable adjacency decidability for `torusGraph k`. -/
instance instDecidableRelTorusGraphAdj (k : ℕ) : DecidableRel (torusGraph k).Adj :=
  fun x y ↦ decidable_of_iff
    ((SimpleGraph.cycleGraph k).Adj x.1 y.1 ∧ x.2 = y.2 ∨
      (SimpleGraph.cycleGraph k).Adj x.2 y.2 ∧ x.1 = y.1)
    SimpleGraph.boxProd_adj.symm

/-- Complete-graph communication topology $K_M$ on `M` agents
(`apte:subsec:fleet`, `main.tex:227`). -/
abbrev completeGraph (M : ℕ) : SimpleGraph (Fin M) :=
  ⊤

/-- Nine-agent ring $C_9$ (`apte:subsec:exp_setup`, `main.tex:472`). -/
abbrev ring9 : SimpleGraph (Fin 9) := ringGraph 9

/-- Nine-agent $3 \times 3$ torus $C_3 \square C_3$ (`apte:subsec:exp_setup`, `main.tex:472`). -/
abbrev torus9 : SimpleGraph (Fin 3 × Fin 3) := torusGraph 3

/-- Nine-agent complete graph $K_9$ (`apte:subsec:exp_setup`, `main.tex:472`). -/
abbrev complete9 : SimpleGraph (Fin 9) := completeGraph 9

/-- Every eigenvalue of the complete-graph Laplacian $L(K_M)$ is either `0` or `M`. -/
theorem completeGraph_lapMatrix_eigenvalue_mem {M : ℕ} {v : Fin M → ℝ} {μ : ℝ}
    (hv : v ≠ 0) (heig : (completeGraph M).lapMatrix ℝ *ᵥ v = μ • v) :
    μ = 0 ∨ μ = (M : ℝ) := by
  have hrow : ∀ i : Fin M, ((completeGraph M).lapMatrix ℝ *ᵥ v) i =
      (M : ℝ) * v i - ∑ j : Fin M, v j := by
    intro i
    have hsplit : ∑ j : Fin M, v j = v i + ∑ j ∈ Finset.univ.erase i, v j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hadj : ((completeGraph M).adjMatrix ℝ *ᵥ v) i = ∑ j ∈ Finset.univ.erase i, v j := by
      simp only [mulVec, dotProduct, SimpleGraph.adjMatrix_apply, completeGraph, top_adj,
        ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
      congr 1
      ext j
      simp [eq_comm]
    have hM1 : (1 : ℕ) ≤ M := Nat.pos_of_ne_zero (fun h0 ↦ by subst h0; exact Fin.elim0 i)
    have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      rw [Nat.cast_sub hM1, Nat.cast_one]
    have hL : (completeGraph M).lapMatrix ℝ =
        (completeGraph M).degMatrix ℝ - (completeGraph M).adjMatrix ℝ := rfl
    rw [hL, sub_mulVec, Pi.sub_apply, hadj]
    have hdeg_apply : ((completeGraph M).degMatrix ℝ *ᵥ v) i = ((M - 1 : ℕ) : ℝ) * v i := by
      simp [SimpleGraph.degMatrix, mulVec, dotProduct, Matrix.diagonal_apply]
    rw [hdeg_apply, hcast, hsplit]
    ring
  by_cases hsum : ∑ j : Fin M, v j = 0
  · right
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have h1 := congrFun heig i
    rw [hrow i, hsum, sub_zero, Pi.smul_apply, smul_eq_mul] at h1
    exact (mul_right_cancel₀ hi h1).symm
  · left
    have hT : ((completeGraph M).lapMatrix ℝ)ᵀ = (completeGraph M).lapMatrix ℝ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        ((completeGraph M).isHermitian_lapMatrix ℝ).eq
    have hsum_eig : ∑ i : Fin M, ((completeGraph M).lapMatrix ℝ *ᵥ v) i = 0 := by
      have hdot : (fun _ : Fin M ↦ (1 : ℝ)) ⬝ᵥ ((completeGraph M).lapMatrix ℝ *ᵥ v) = 0 := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hT, lapMatrix_mulVec_const_one, zero_dotProduct]
      simpa [dotProduct] using hdot
    have h2 : μ * ∑ i : Fin M, v i = 0 := by
      calc
        μ * ∑ i : Fin M, v i = ∑ i : Fin M, (μ • v) i := by
          simp [Finset.mul_sum]
        _ = ∑ i : Fin M, ((completeGraph M).lapMatrix ℝ *ᵥ v) i := by rw [heig]
        _ = 0 := hsum_eig
    exact (mul_eq_zero.mp h2).resolve_right hsum

/-- Table 1 (`apte:tab:sigmamax`, `main.tex:490`): the 9-agent complete graph at
$\varepsilon = 0.1, \gamma = 0.2$ has exact closed-loop spectral radius $\rho_{\mathrm{cl}} = 0.80$
and is Schur stable. -/
theorem complete9_formation_spectralRadius :
    realSpectralRadius (formationMatrix complete9 (1 / 10) (1 / 5))
      (isHermitian_formationMatrix complete9 (1 / 10) (1 / 5)) = 4 / 5 := by
  set hA := isHermitian_formationMatrix complete9 (1 / 10) (1 / 5)
  refine realSpectralRadius_eq_of_bounds hA ?_ ?_
  · intro i
    have hv_ne := eigenvectorBasis_coe_ne_zero hA i
    have hL_eig := lapMatrix_mulVec_of_formationMatrix_eig complete9 (γ := 1 / 5)
      (by norm_num : (1 / 10 : ℝ) ≠ 0) i
    rcases completeGraph_lapMatrix_eigenvalue_mem hv_ne hL_eig with h0 | h9
    · have hμ : hA.eigenvalues i = 4 / 5 := by linarith
      rw [hμ]; norm_num
    · have hμ : hA.eigenvalues i = -1 / 10 := by norm_num at h9; linarith
      rw [hμ]; norm_num
  · have hconst : (fun _ : Fin 9 ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ by
      have := congrFun h0 0; norm_num at this
    have heig1 := formationMatrix_mulVec_const_one complete9 (1 / 10) (1 / 5)
    rw [show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num] at heig1
    obtain ⟨i, hi⟩ := mem_range_eigenvalues_of_mulVec_eq hA hconst heig1
    exact ⟨i, by rw [hi]; norm_num⟩

/-- Table 1 (`apte:tab:sigmamax`, `main.tex:487`): the 9-agent ring $C_9$ at
$\varepsilon = 0.3, \gamma = 0.2$ has exact closed-loop spectral radius $\rho_{\mathrm{cl}} = 0.80$
and is Schur stable. -/
theorem ring9_formation_spectralRadius :
    realSpectralRadius (formationMatrix ring9 (3 / 10) (1 / 5))
      (isHermitian_formationMatrix ring9 (3 / 10) (1 / 5)) = 4 / 5 := by
  set hA := isHermitian_formationMatrix ring9 (3 / 10) (1 / 5)
  refine realSpectralRadius_eq_of_bounds hA ?_ ?_
  · intro i
    have hv_ne := eigenvectorBasis_coe_ne_zero hA i
    have hL_eig := lapMatrix_mulVec_of_formationMatrix_eig ring9 (γ := 1 / 5)
      (by norm_num : (3 / 10 : ℝ) ≠ 0) i
    have hlo := lapMatrix_eigenvalue_nonneg ring9 hv_ne hL_eig
    have hdeg : ∀ u : Fin 9, ring9.degree u ≤ 2 := fun u ↦
      le_of_eq (SimpleGraph.cycleGraph_degree_three_le (n := 6) (v := u))
    have hhi := lapMatrix_eigenvalue_le_two_mul_deg ring9 hdeg hv_ne hL_eig
    rw [abs_le]
    norm_num at hhi
    constructor <;> linarith
  · have hconst : (fun _ : Fin 9 ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ by
      have := congrFun h0 0; norm_num at this
    have heig1 := formationMatrix_mulVec_const_one ring9 (3 / 10) (1 / 5)
    rw [show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num] at heig1
    obtain ⟨i, hi⟩ := mem_range_eigenvalues_of_mulVec_eq hA hconst heig1
    exact ⟨i, by rw [hi]; norm_num⟩

/-- Helper: action of the $3 \times 3$ torus Laplacian `torus9.lapMatrix ℝ` on a vector `v`. -/
private theorem torus9_lapMatrix_mulVec (v : Fin 3 × Fin 3 → ℝ) (x : Fin 3 × Fin 3) :
    (torus9.lapMatrix ℝ *ᵥ v) x =
      6 * v x - (∑ a : Fin 3, v (a, x.2)) - (∑ b : Fin 3, v (x.1, b)) := by
  have hadj_iff : ∀ y : Fin 3 × Fin 3, torus9.Adj x y ↔
      (x.1 ≠ y.1 ∧ x.2 = y.2) ∨ (x.2 ≠ y.2 ∧ x.1 = y.1) := by
    intro y
    change (SimpleGraph.boxProd (SimpleGraph.cycleGraph 3) (SimpleGraph.cycleGraph 3)).Adj x y ↔ _
    rw [SimpleGraph.boxProd_adj, SimpleGraph.cycleGraph_three_eq_top]
    simp [SimpleGraph.top_adj]
  have hdeg : torus9.degree x = 4 := by
    have hcard : torus9.degree x = (Finset.univ.filter (fun y ↦ torus9.Adj x y)).card := by
      rw [← torus9.card_neighborFinset_eq_degree]
      congr 1
      ext y
      simp [SimpleGraph.mem_neighborFinset]
    rw [hcard]
    have hfilt : (Finset.univ.filter (fun y : Fin 3 × Fin 3 ↦ torus9.Adj x y)) =
        Finset.univ.filter (fun y : Fin 3 × Fin 3 ↦
          (x.1 ≠ y.1 ∧ x.2 = y.2) ∨ (x.2 ≠ y.2 ∧ x.1 = y.1)) := by
      ext y
      simp [hadj_iff]
    rw [hfilt]
    rcases x with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> decide
  have hadj_sum : (torus9.adjMatrix ℝ *ᵥ v) x =
      (∑ a : Fin 3, v (a, x.2)) + (∑ b : Fin 3, v (x.1, b)) - 2 * v x := by
    simp only [mulVec, dotProduct, SimpleGraph.adjMatrix_apply, ite_mul, one_mul, zero_mul,
      Fintype.sum_prod_type]
    have h1 : ∀ a b : Fin 3,
        (if torus9.Adj x (a, b) then v (a, b) else (0 : ℝ)) =
        (if x.2 = b then v (a, b) else 0) + (if x.1 = a then v (a, b) else 0) -
        2 * (if x.1 = a ∧ x.2 = b then v (a, b) else 0) := by
      intro a b
      by_cases ha : x.1 = a <;> by_cases hb : x.2 = b <;> simp [hadj_iff, ha, hb] ; ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hpart1 : ∑ a : Fin 3, ∑ b : Fin 3, (if x.2 = b then v (a, b) else (0 : ℝ)) =
        ∑ a : Fin 3, v (a, x.2) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [eq_comm]
    have hpart2 : ∑ a : Fin 3, ∑ b : Fin 3, (if x.1 = a then v (a, b) else (0 : ℝ)) =
        ∑ b : Fin 3, v (x.1, b) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp [eq_comm]
    have hpart3 : ∑ a : Fin 3, ∑ b : Fin 3,
        (if x.1 = a ∧ x.2 = b then v (a, b) else (0 : ℝ)) = v x := by
      have hsplit : ∀ a b : Fin 3,
          (if x.1 = a ∧ x.2 = b then v (a, b) else (0 : ℝ)) =
          if x.1 = a then (if x.2 = b then v (a, b) else 0) else 0 := by
        intro a b
        by_cases ha : x.1 = a <;> by_cases hb : x.2 = b <;> simp [ha, hb]
      simp_rw [hsplit]
      simp [eq_comm]
    rw [hpart1, hpart2, hpart3]
  have hL : torus9.lapMatrix ℝ = torus9.degMatrix ℝ - torus9.adjMatrix ℝ := rfl
  rw [hL, sub_mulVec, Pi.sub_apply, hadj_sum]
  have hdeg_apply : (torus9.degMatrix ℝ *ᵥ v) x = 4 * v x := by
    simp [SimpleGraph.degMatrix, mulVec, dotProduct, Matrix.diagonal_apply, hdeg]
  rw [hdeg_apply]
  ring

/-- Every eigenvalue of the $3 \times 3$ torus Laplacian `torus9.lapMatrix ℝ` lies in
`{0, 3, 6}`. -/
theorem torus9_lapMatrix_eigenvalue_mem {v : Fin 3 × Fin 3 → ℝ} {μ : ℝ}
    (hv : v ≠ 0) (heig : torus9.lapMatrix ℝ *ᵥ v = μ • v) :
    μ = 0 ∨ μ = 3 ∨ μ = 6 := by
  let R : Fin 3 → ℝ := fun j ↦ ∑ a : Fin 3, v (a, j)
  let C : Fin 3 → ℝ := fun i ↦ ∑ b : Fin 3, v (i, b)
  let S : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, v (i, j)
  have hpoint : ∀ i j : Fin 3, 6 * v (i, j) - R j - C i = μ * v (i, j) := by
    intro i j
    have h := congrFun heig (i, j)
    rw [torus9_lapMatrix_mulVec] at h
    simpa [R, C, Pi.smul_apply, smul_eq_mul] using h
  have hR_eq : ∀ j : Fin 3, 3 * R j - S = μ * R j := by
    intro j
    have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
      (fun i _ ↦ hpoint i j)
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    have hCsum : ∑ i : Fin 3, C i = S := rfl
    rw [hCsum] at hsum
    have hRdef : ∑ i : Fin 3, v (i, j) = R j := rfl
    rw [hRdef] at hsum
    norm_num at hsum
    linarith
  have hC_eq : ∀ i : Fin 3, 3 * C i - S = μ * C i := by
    intro i
    have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
      (fun j _ ↦ hpoint i j)
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    have hRsum : ∑ j : Fin 3, R j = S := by
      dsimp only [R, S]
      rw [Finset.sum_comm]
    rw [hRsum] at hsum
    have hCdef : ∑ j : Fin 3, v (i, j) = C i := rfl
    rw [hCdef] at hsum
    norm_num at hsum
    linarith
  have hS_eq : μ * S = 0 := by
    have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
      (fun j _ ↦ hR_eq j)
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    have hRsum : ∑ j : Fin 3, R j = S := by
      dsimp only [R, S]
      rw [Finset.sum_comm]
    rw [hRsum] at hsum
    have hzero : 3 * S - 3 * S = μ * S := by
      simpa [Nat.cast_ofNat] using hsum
    linarith
  by_cases hS : S ≠ 0
  · left
    exact (mul_eq_zero.mp hS_eq).resolve_right hS
  · push Not at hS
    by_cases hR : ∃ j, R j ≠ 0
    · right; left
      obtain ⟨j, hj⟩ := hR
      have h1 := hR_eq j
      rw [hS, sub_zero] at h1
      exact (mul_right_cancel₀ hj h1).symm
    · push Not at hR
      by_cases hC : ∃ i, C i ≠ 0
      · right; left
        obtain ⟨i, hi⟩ := hC
        have h1 := hC_eq i
        rw [hS, sub_zero] at h1
        exact (mul_right_cancel₀ hi h1).symm
      · push Not at hC
        right; right
        obtain ⟨⟨i, j⟩, hx⟩ := Function.ne_iff.mp hv
        have h1 := hpoint i j
        rw [hR j, hC i, sub_zero, sub_zero] at h1
        exact (mul_right_cancel₀ hx h1).symm

/-- Explicit eigenvector witnessing eigenvalue `6` of `torus9.lapMatrix ℝ`. -/
private def torus9MaxMode : Fin 3 × Fin 3 → ℝ :=
  fun x ↦
    (if x.1 = 0 then (1 : ℝ) else if x.1 = 1 then -1 else 0) *
    (if x.2 = 0 then (1 : ℝ) else if x.2 = 1 then -1 else 0)

private theorem torus9MaxMode_ne_zero : torus9MaxMode ≠ 0 := by
  intro h0
  have h := congrFun h0 (0, 0)
  simp [torus9MaxMode] at h

private theorem torus9_lapMatrix_mulVec_maxMode :
    torus9.lapMatrix ℝ *ᵥ torus9MaxMode = (6 : ℝ) • torus9MaxMode := by
  funext x
  rw [torus9_lapMatrix_mulVec, Pi.smul_apply, smul_eq_mul]
  have hR : ∑ a : Fin 3, torus9MaxMode (a, x.2) = 0 := by
    simp [torus9MaxMode, Fin.sum_univ_three]
  have hC : ∑ b : Fin 3, torus9MaxMode (x.1, b) = 0 := by
    simp [torus9MaxMode, Fin.sum_univ_three]
  rw [hR, hC, sub_zero, sub_zero]

/-- Table 1 (`apte:tab:sigmamax`, `main.tex:477, 488`): at $\varepsilon = 0.3, \gamma = 0.2$,
the 9-agent torus $C_3 \square C_3$ has exact closed-loop spectral radius
$\rho_{\mathrm{cl}} = 1.00$ (marginally stable, not Schur stable). -/
theorem torus9_nominal_formation_spectralRadius :
    realSpectralRadius (formationMatrix torus9 (3 / 10) (1 / 5))
      (isHermitian_formationMatrix torus9 (3 / 10) (1 / 5)) = 1 := by
  set hA := isHermitian_formationMatrix torus9 (3 / 10) (1 / 5)
  refine realSpectralRadius_eq_of_bounds hA ?_ ?_
  · intro i
    have hv_ne := eigenvectorBasis_coe_ne_zero hA i
    have hL_eig := lapMatrix_mulVec_of_formationMatrix_eig torus9 (γ := 1 / 5)
      (by norm_num : (3 / 10 : ℝ) ≠ 0) i
    rcases torus9_lapMatrix_eigenvalue_mem hv_ne hL_eig with h0 | h3 | h6
    · have hμ : hA.eigenvalues i = 4 / 5 := by linarith
      rw [hμ]; norm_num
    · have hμ : hA.eigenvalues i = -1 / 10 := by linarith
      rw [hμ]; norm_num
    · have hμ : hA.eigenvalues i = -1 := by linarith
      rw [hμ]; norm_num
  · have heig_neg1 : formationMatrix torus9 (3 / 10) (1 / 5) *ᵥ torus9MaxMode =
        (-1 : ℝ) • torus9MaxMode := by
      rw [formationMatrix, sub_mulVec, smul_mulVec, one_mulVec, smul_mulVec,
        torus9_lapMatrix_mulVec_maxMode, smul_smul, ← sub_smul]
      norm_num
    obtain ⟨i, hi⟩ := mem_range_eigenvalues_of_mulVec_eq hA torus9MaxMode_ne_zero heig_neg1
    exact ⟨i, by rw [hi]; norm_num⟩

/-- Table 1 (`apte:tab:sigmamax`, `main.tex:477, 488`): at $\varepsilon = 0.3, \gamma = 0.2$,
the 9-agent torus is not Schur stable. -/
theorem torus9_nominal_not_schurStable :
    ¬ IsSchurStable (formationMatrix torus9 (3 / 10) (1 / 5))
      (isHermitian_formationMatrix torus9 (3 / 10) (1 / 5)) := by
  rw [IsSchurStable, torus9_nominal_formation_spectralRadius]
  norm_num

/-- Table 1 (`apte:tab:sigmamax`, `main.tex:477, 489`): reducing step size to $\varepsilon = 0.2$
restores Schur stability of the 9-agent torus with exact closed-loop spectral radius
$\rho_{\mathrm{cl}} = 0.80$. -/
theorem torus9_stabilized_formation_spectralRadius :
    realSpectralRadius (formationMatrix torus9 (1 / 5) (1 / 5))
      (isHermitian_formationMatrix torus9 (1 / 5) (1 / 5)) = 4 / 5 := by
  set hA := isHermitian_formationMatrix torus9 (1 / 5) (1 / 5)
  refine realSpectralRadius_eq_of_bounds hA ?_ ?_
  · intro i
    have hv_ne := eigenvectorBasis_coe_ne_zero hA i
    have hL_eig := lapMatrix_mulVec_of_formationMatrix_eig torus9 (γ := 1 / 5)
      (by norm_num : (1 / 5 : ℝ) ≠ 0) i
    rcases torus9_lapMatrix_eigenvalue_mem hv_ne hL_eig with h0 | h3 | h6
    · have hμ : hA.eigenvalues i = 4 / 5 := by linarith
      rw [hμ]; norm_num
    · have hμ : hA.eigenvalues i = 1 / 5 := by linarith
      rw [hμ]; norm_num
    · have hμ : hA.eigenvalues i = -2 / 5 := by linarith
      rw [hμ]; norm_num
  · have hconst : (fun _ : Fin 3 × Fin 3 ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ by
      have := congrFun h0 (0, 0); norm_num at this
    have heig1 := formationMatrix_mulVec_const_one torus9 (1 / 5) (1 / 5)
    rw [show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num] at heig1
    obtain ⟨i, hi⟩ := mem_range_eigenvalues_of_mulVec_eq hA hconst heig1
    exact ⟨i, by rw [hi]; norm_num⟩

/-- Lifting a scalar formation matrix to the $Mn$-dimensional Kronecker fleet loop preserves the
exact spectral radius when `0 < n`. -/
theorem fleetFormationMatrix_spectralRadius_eq {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (hn : 0 < n) (ε γ : ℝ) :
    realSpectralRadius (fleetFormationMatrix G n ε γ)
      (isHermitian_fleetFormationMatrix G n ε γ) =
    realSpectralRadius (formationMatrix G ε γ)
      (isHermitian_formationMatrix G ε γ) := by
  have heq := fleetFormationMatrix_kronecker_eq G n ε γ
  have hK : (formationMatrix G ε γ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
    rw [← heq]
    exact isHermitian_fleetFormationMatrix G n ε γ
  have hsr : realSpectralRadius (fleetFormationMatrix G n ε γ)
      (isHermitian_fleetFormationMatrix G n ε γ) =
      realSpectralRadius (formationMatrix G ε γ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) hK := by
    congr 1
  rw [hsr]
  exact realSpectralRadius_kronecker_one hn (isHermitian_formationMatrix G ε γ) hK

/-- Joint non-vacuity and Table 1 summary (`apte:tab:sigmamax`, `main.tex:483–492`): ring,
stabilized torus, and complete graph are Schur stable ($\rho_{\mathrm{cl}} = 0.80 < 1$) while the
nominal torus is marginally stable ($\rho_{\mathrm{cl}} = 1.00$), including for the full
$Mn = 36$-dimensional Kronecker fleet loop ($n = 4$). -/
theorem table1_schur_stability_summary :
    IsSchurStable (fleetFormationMatrix ring9 4 (3 / 10) (1 / 5))
      (isHermitian_fleetFormationMatrix ring9 4 (3 / 10) (1 / 5)) ∧
    ¬ IsSchurStable (fleetFormationMatrix torus9 4 (3 / 10) (1 / 5))
      (isHermitian_fleetFormationMatrix torus9 4 (3 / 10) (1 / 5)) ∧
    IsSchurStable (fleetFormationMatrix torus9 4 (1 / 5) (1 / 5))
      (isHermitian_fleetFormationMatrix torus9 4 (1 / 5) (1 / 5)) ∧
    IsSchurStable (fleetFormationMatrix complete9 4 (1 / 10) (1 / 5))
      (isHermitian_fleetFormationMatrix complete9 4 (1 / 10) (1 / 5)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [IsSchurStable, fleetFormationMatrix_spectralRadius_eq ring9 (by norm_num),
      ring9_formation_spectralRadius]
    norm_num
  · rw [IsSchurStable, fleetFormationMatrix_spectralRadius_eq torus9 (by norm_num),
      torus9_nominal_formation_spectralRadius]
    norm_num
  · rw [IsSchurStable, fleetFormationMatrix_spectralRadius_eq torus9 (by norm_num),
      torus9_stabilized_formation_spectralRadius]
    norm_num
  · rw [IsSchurStable, fleetFormationMatrix_spectralRadius_eq complete9 (by norm_num),
      complete9_formation_spectralRadius]
    norm_num

end Topologies

end Papers.arxiv_2607_12742
