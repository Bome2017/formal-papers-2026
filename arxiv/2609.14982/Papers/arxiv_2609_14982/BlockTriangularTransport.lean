module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuwei Huang, Pingchuan Ma, Peng Yu, Takao
   Koyama, Luolei Zhang, Chongjin Zhao, Mingxin Chu, "efficient matrix-free gauss-newton
   traveltime tomography on full-metric deformed grids", arXiv:2609.14982,
   https://arxiv.org/abs/2609.14982v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Components
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Papers.arxiv_2609_14982.DependencyGraph
public import Papers.arxiv_2609_14982.LocalBlockMMatrix

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reusable SCC/BTF Transport, Paired Traversals, and Discretization Diagnostics

Formalization of Section 4.1, Section 4.3, and Section 5.1/5.2 diagnostics of Huang et al.,
*Efficient Matrix-Free Gauss-Newton Traveltime Tomography on Full-Metric Deformed Grids*
(`arXiv:2609.14982v1`):

1. **SCC condensation and exact block triangularization (§4.1, Eq. 18, Prop. 4.1, Cor. 4.3)**:
   `exists_sccTopologicalOrder`, `btfVertexEquiv`, `btfMatrix` ($\widehat{A} = \Pi A \Pi^T$),
   `btfBlock` ($A_{kl}$), `btfBlock_eq_zero_of_lt`, `singleton_btfBlock_eq_one`,
   `btfForwardSolve`, `prop_block_traversal`, and `cor_global_invertibility`.
2. **Global state-dependent setup $\mathcal{S}_\alpha$ and paired traversals $\mathcal{B}_\alpha$,
   $\mathcal{B}_\alpha^T$ (§4.3, Eq. 21b)**:
   `SourceTransportSetup`, `buildSourceTransportSetup`, `applyPrimalTraversal`,
   `applyTransposeTraversal`, `applyPrimalTraversal_eq_inv_mulVec`,
   `applyTransposeTraversal_eq_transpose_inv_mulVec`, and `applyTraversal_adjoint_pairing`.
3. **Convergence and inverse-pair diagnostics (§5.1–§5.2, Eqs. 40–42) and cyclic-SCC witness**:
   `relativeL2Error` ($E_2$), `relativeLInfError` ($E_\infty$), `observedConvergenceOrder`
   ($p(h_c, h_f)$), `inversePairError` ($e_{\mathrm{inv}}$) with
   `inversePairError_traversal_eq_zero`, and `exists_endToEnd_cyclic_scc_transport_witness`.

## Main declarations

* `Papers.arxiv_2609_14982.exists_sccTopologicalOrder`,
  `Papers.arxiv_2609_14982.btfVertexEquiv`, `Papers.arxiv_2609_14982.btfMatrix`,
  `Papers.arxiv_2609_14982.btfBlock`, `Papers.arxiv_2609_14982.btfBlock_eq_zero_of_lt`,
  `Papers.arxiv_2609_14982.singleton_btfBlock_eq_one`,
  `Papers.arxiv_2609_14982.btfForwardSolve`, `Papers.arxiv_2609_14982.prop_block_traversal`,
  `Papers.arxiv_2609_14982.cor_global_invertibility`.
* `Papers.arxiv_2609_14982.SourceTransportSetup`,
  `Papers.arxiv_2609_14982.buildSourceTransportSetup`,
  `Papers.arxiv_2609_14982.applyPrimalTraversal`,
  `Papers.arxiv_2609_14982.applyTransposeTraversal`,
  `Papers.arxiv_2609_14982.applyPrimalTraversal_eq_inv_mulVec`,
  `Papers.arxiv_2609_14982.applyTransposeTraversal_eq_transpose_inv_mulVec`,
  `Papers.arxiv_2609_14982.applyTraversal_adjoint_pairing`.
* `Papers.arxiv_2609_14982.relativeL2Error`, `Papers.arxiv_2609_14982.relativeLInfError`,
  `Papers.arxiv_2609_14982.observedConvergenceOrder`,
  `Papers.arxiv_2609_14982.inversePairError`,
  `Papers.arxiv_2609_14982.inversePairError_traversal_eq_zero`,
  `Papers.arxiv_2609_14982.exists_endToEnd_cyclic_scc_transport_witness`.

## Source correspondence

Corresponds to `METRIC_SISC_final_submission.tex`
(`arXiv:2609.14982v1`), Sections 4.1, 4.3, and 5.1–5.2.

## Formalization Notes

None.
-/

public section

open Finset Function Relation Matrix

namespace Papers.arxiv_2609_14982

/-! ### Section 4.1: SCC condensation and exact block triangularization -/

section BlockTriangularization

/-- Existence of a topological ordering `π : G.SCC ≃ Fin m` of the condensation DAG
`(dependencyDigraph A).condensation`, preserving the component reachability order. -/
theorem exists_sccTopologicalOrder {V : Type*} (A : Matrix V V ℝ)
    [Fintype (dependencyDigraph A).SCC] :
    ∃ π : (dependencyDigraph A).SCC ≃ Fin (Fintype.card (dependencyDigraph A).SCC),
      (∀ ⦃C₁ C₂ : (dependencyDigraph A).SCC⦄, C₁ ≤ C₂ → π C₁ ≤ π C₂) ∧
      (∀ ⦃j i : V⦄, (dependencyDigraph A).Adj j i →
        π ((dependencyDigraph A).toSCC j) ≤ π ((dependencyDigraph A).toSCC i)) := by
  let G := dependencyDigraph A
  obtain ⟨π, hπ_adj⟩ :=
    Digraph.isAcyclic_iff_exists_equiv_fin.mp (Digraph.isAcyclic_condensation G)
  have hπ_le : ∀ ⦃C₁ C₂ : G.SCC⦄, C₁ ≤ C₂ → π C₁ ≤ π C₂ := by
    intro C₁ C₂ hle
    have hrt : ReflTransGen G.condensation.Adj C₁ C₂ :=
      Digraph.reflTransGen_condensation_iff_le.mpr hle
    clear hle
    induction hrt with
    | refl => exact le_rfl
    | tail _ hadj ih => exact ih.trans (le_of_lt (hπ_adj hadj))
  exact ⟨π, hπ_le, fun _ _ hadj ↦ hπ_le (Digraph.toSCC_le_of_adj hadj)⟩

/-- Vertex permutation grouping `V` by strongly connected component in topological order `π`. -/
@[expose] noncomputable def btfVertexEquiv {V : Type*} [Fintype V] {G : Digraph V} {m : ℕ}
    (π : G.SCC ≃ Fin m) : (Σ k : Fin m, (π.symm k).finset) ≃ V where
  toFun p := p.2.1
  invFun v := ⟨π (G.toSCC v), ⟨v, by simp⟩⟩
  left_inv := fun ⟨k, ⟨v, hv⟩⟩ ↦ by
    have hk : π (G.toSCC v) = k := by
      have hC : G.toSCC v = π.symm k := Digraph.SCC.mem_finset.mp hv
      simpa using congrArg π hC
    exact Sigma.ext hk (Subtype.heq_iff_coe_eq (fun _ ↦ by simp [hk]) |>.mpr rfl)
  right_inv _ := rfl

@[simp] theorem btfVertexEquiv_apply {V : Type*} [Fintype V] {G : Digraph V} {m : ℕ}
    (π : G.SCC ≃ Fin m) (p : Σ k : Fin m, (π.symm k).finset) :
    btfVertexEquiv π p = p.2.1 := rfl

@[simp] theorem btfVertexEquiv_symm_apply {V : Type*} [Fintype V] {G : Digraph V} {m : ℕ}
    (π : G.SCC ≃ Fin m) (v : V) :
    (btfVertexEquiv π).symm v = ⟨π (G.toSCC v), ⟨v, by simp⟩⟩ := rfl

/-- SCC-permuted transport operator `Â = Π * A * Πᵀ` (Equation 18). -/
@[expose] noncomputable def btfMatrix {V : Type*} [Fintype V] (A : Matrix V V ℝ) {m : ℕ}
    (π : (dependencyDigraph A).SCC ≃ Fin m) :
    Matrix (Σ k : Fin m, (π.symm k).finset) (Σ k : Fin m, (π.symm k).finset) ℝ :=
  A.reindex (btfVertexEquiv π).symm (btfVertexEquiv π).symm

theorem btfMatrix_def {V : Type*} [Fintype V] (A : Matrix V V ℝ) {m : ℕ}
    (π : (dependencyDigraph A).SCC ≃ Fin m) :
    btfMatrix A π = A.reindex (btfVertexEquiv π).symm (btfVertexEquiv π).symm := rfl

@[simp] theorem btfMatrix_apply {V : Type*} [Fintype V] (A : Matrix V V ℝ) {m : ℕ}
    (π : (dependencyDigraph A).SCC ≃ Fin m) (p q : Σ k : Fin m, (π.symm k).finset) :
    btfMatrix A π p q = A p.2.1 q.2.1 := rfl

/-- `(k, l)` SCC block `A_{kl}` of the block-permuted matrix `btfMatrix A π` (Equation 18). -/
@[expose] noncomputable def btfBlock {V : Type*} [Fintype V] (A : Matrix V V ℝ) {m : ℕ}
    (π : (dependencyDigraph A).SCC ≃ Fin m) (k l : Fin m) :
    Matrix (π.symm k).finset (π.symm l).finset ℝ :=
  (btfMatrix A π).submatrix
    (fun i : (π.symm k).finset ↦ (⟨k, i⟩ : Σ r : Fin m, (π.symm r).finset))
    (fun j : (π.symm l).finset ↦ (⟨l, j⟩ : Σ r : Fin m, (π.symm r).finset))

theorem btfBlock_def {V : Type*} [Fintype V] (A : Matrix V V ℝ) {m : ℕ}
    (π : (dependencyDigraph A).SCC ≃ Fin m) (k l : Fin m) :
    btfBlock A π k l = (btfMatrix A π).submatrix
      (fun i : (π.symm k).finset ↦ (⟨k, i⟩ : Σ r : Fin m, (π.symm r).finset))
      (fun j : (π.symm l).finset ↦ (⟨l, j⟩ : Σ r : Fin m, (π.symm r).finset)) := rfl

@[simp] theorem btfBlock_apply {V : Type*} [Fintype V] (A : Matrix V V ℝ) {m : ℕ}
    (π : (dependencyDigraph A).SCC ≃ Fin m) (k l : Fin m)
    (i : (π.symm k).finset) (j : (π.symm l).finset) :
    btfBlock A π k l i j = A i.1 j.1 := rfl

theorem btfBlock_diag_eq_sccSubmatrix {V : Type*} [Fintype V] (A : Matrix V V ℝ) {m : ℕ}
    (π : (dependencyDigraph A).SCC ≃ Fin m) (k : Fin m) :
    btfBlock A π k k = sccSubmatrix A (π.symm k) := rfl

/-- Exact block lower-triangularity (Equation 18): for `k < l`, `A_{kl} = 0`. -/
theorem btfBlock_eq_zero_of_lt {V : Type*} [Fintype V] (A : Matrix V V ℝ) {m : ℕ}
    (π : (dependencyDigraph A).SCC ≃ Fin m)
    (hπ : ∀ ⦃C₁ C₂ : (dependencyDigraph A).SCC⦄, C₁ ≤ C₂ → π C₁ ≤ π C₂)
    {k l : Fin m} (hkl : k < l) :
    btfBlock A π k l = 0 := by
  ext i j
  simp only [btfBlock_apply, Matrix.zero_apply]
  by_contra hne
  have hi : (dependencyDigraph A).toSCC i.1 = π.symm k := Digraph.SCC.mem_finset.mp i.2
  have hj : (dependencyDigraph A).toSCC j.1 = π.symm l := Digraph.SCC.mem_finset.mp j.2
  have hij : i.1 ≠ j.1 := fun h ↦
    hkl.ne (π.symm.injective (hi.symm.trans ((congrArg _ h).trans hj)))
  have hle : π.symm l ≤ π.symm k := hj ▸ hi ▸ Digraph.toSCC_le_of_adj ⟨hij, hne⟩
  have hlk : l ≤ k := by simpa using hπ hle
  omega

/-- A singleton SCC (`card = 1`) yields the `1 × 1` identity block `[1]` for `A = I - W` when
`W i i = 0`. -/
theorem singleton_btfBlock_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (hW_diag : ∀ i, W i i = 0) {m : ℕ}
    (π : (dependencyDigraph (upwindTransportMatrix W)).SCC ≃ Fin m) (k : Fin m)
    (hcard : (π.symm k).finset.card = 1) :
    btfBlock (upwindTransportMatrix W) π k k = 1 := by
  have _ : Subsingleton (π.symm k).finset :=
    ⟨fun a b ↦ Subtype.ext (Finset.card_le_one.mp hcard.le a.1 a.2 b.1 b.2)⟩
  ext i j
  rw [Subsingleton.elim j i, btfBlock_apply,
    upwindTransportMatrix_apply_diag_of_zero (hW_diag i.1), Matrix.one_apply_eq]

/-- Block forward substitution across SCCs `k = 0, …, m - 1` parameterized by local diagonal
block solvers `solveDiag`. -/
@[expose] noncomputable def btfForwardSolveWith {V : Type*} [Fintype V] (A : Matrix V V ℝ) {m : ℕ}
    (π : (dependencyDigraph A).SCC ≃ Fin m)
    (solveDiag : ∀ k : Fin m, ((π.symm k).finset → ℝ) → ((π.symm k).finset → ℝ))
    (b : (Σ k : Fin m, (π.symm k).finset) → ℝ) :
    (Σ k : Fin m, (π.symm k).finset) → ℝ :=
  let blockVec : ∀ k : Fin m, (π.symm k).finset → ℝ :=
    WellFounded.fix (measure (fun k : Fin m ↦ k.1)).wf fun k ih ↦
      solveDiag k fun idx ↦ b ⟨k, idx⟩ - ∑ l : Fin m,
        if hl : l < k then (btfBlock A π k l *ᵥ fun j ↦ ih l hl j) idx else 0
  fun ⟨k, i⟩ ↦ blockVec k i

theorem btfForwardSolveWith_def {V : Type*} [Fintype V] (A : Matrix V V ℝ) {m : ℕ}
    (π : (dependencyDigraph A).SCC ≃ Fin m)
    (solveDiag : ∀ k : Fin m, ((π.symm k).finset → ℝ) → ((π.symm k).finset → ℝ))
    (b : (Σ k : Fin m, (π.symm k).finset) → ℝ) :
    btfForwardSolveWith A π solveDiag b =
      let blockVec : ∀ k : Fin m, (π.symm k).finset → ℝ :=
        WellFounded.fix (measure (fun k : Fin m ↦ k.1)).wf fun k ih ↦
          solveDiag k fun idx ↦ b ⟨k, idx⟩ - ∑ l : Fin m,
            if hl : l < k then (btfBlock A π k l *ᵥ fun j ↦ ih l hl j) idx else 0
      fun ⟨k, i⟩ ↦ blockVec k i := rfl

private lemma btfForwardSolveWith_block {V : Type*} [Fintype V] (A : Matrix V V ℝ) {m : ℕ}
    (π : (dependencyDigraph A).SCC ≃ Fin m)
    (solveDiag : ∀ k : Fin m, ((π.symm k).finset → ℝ) → ((π.symm k).finset → ℝ))
    (b : (Σ k : Fin m, (π.symm k).finset) → ℝ) (k : Fin m) :
    (fun i ↦ btfForwardSolveWith A π solveDiag b ⟨k, i⟩) =
      solveDiag k (fun idx ↦ b ⟨k, idx⟩ - ∑ l : Fin m,
        if l < k then (btfBlock A π k l *ᵥ fun j ↦ btfForwardSolveWith A π solveDiag b ⟨l, j⟩) idx
        else 0) := by
  ext i; dsimp only [btfForwardSolveWith_def]; rw [WellFounded.fix_eq]; rfl

private theorem btfMatrix_mulVec_btfForwardSolveWith {V : Type*} [Fintype V] (A : Matrix V V ℝ)
    {m : ℕ} (π : (dependencyDigraph A).SCC ≃ Fin m)
    (hπ : ∀ ⦃C₁ C₂ : (dependencyDigraph A).SCC⦄, C₁ ≤ C₂ → π C₁ ≤ π C₂)
    (solveDiag : ∀ k : Fin m, ((π.symm k).finset → ℝ) → ((π.symm k).finset → ℝ))
    (hsolve : ∀ (k : Fin m) (r : (π.symm k).finset → ℝ),
      btfBlock A π k k *ᵥ solveDiag k r = r)
    (b : (Σ k : Fin m, (π.symm k).finset) → ℝ) :
    btfMatrix A π *ᵥ btfForwardSolveWith A π solveDiag b = b := by
  ext ⟨k, i⟩
  set x := btfForwardSolveWith A π solveDiag b
  have hdiag : (btfBlock A π k k *ᵥ fun j ↦ x ⟨k, j⟩) i =
      b ⟨k, i⟩ - ∑ l : Fin m,
        if l < k then (btfBlock A π k l *ᵥ fun j ↦ x ⟨l, j⟩) i else 0 := by
    rw [btfForwardSolveWith_block A π solveDiag b k, hsolve]
  have hsum_sigma : (btfMatrix A π *ᵥ x) ⟨k, i⟩ =
      ∑ l : Fin m, (btfBlock A π k l *ᵥ fun j ↦ x ⟨l, j⟩) i := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, btfMatrix_apply, btfBlock_apply]
  have hterm : ∀ l : Fin m,
      (btfBlock A π k l *ᵥ fun j ↦ x ⟨l, j⟩) i =
        (if l = k then (btfBlock A π k k *ᵥ fun j ↦ x ⟨k, j⟩) i else 0) +
        (if l < k then (btfBlock A π k l *ᵥ fun j ↦ x ⟨l, j⟩) i else 0) := by
    intro l
    rcases lt_trichotomy l k with hlt | rfl | hgt
    · simp [hlt, hlt.ne]
    · simp
    · simp [hgt.ne', not_lt_of_gt hgt, btfBlock_eq_zero_of_lt A π hπ hgt]
  rw [hsum_sigma, Finset.sum_congr rfl fun l _ ↦ hterm l, Finset.sum_add_distrib]
  simp [hdiag]

/-- Exact block forward substitution `btfForwardSolve` across SCCs `k = 0, …, m - 1`
(Proposition 4.1). -/
@[expose] noncomputable def btfForwardSolve {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) {m : ℕ} (π : (dependencyDigraph A).SCC ≃ Fin m)
    (b : (Σ k : Fin m, (π.symm k).finset) → ℝ) :
    (Σ k : Fin m, (π.symm k).finset) → ℝ :=
  btfForwardSolveWith A π (fun k r ↦ (btfBlock A π k k)⁻¹ *ᵥ r) b

theorem btfForwardSolve_def {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) {m : ℕ}
    (π : (dependencyDigraph A).SCC ≃ Fin m)
    (b : (Σ k : Fin m, (π.symm k).finset) → ℝ) :
    btfForwardSolve A π b =
      btfForwardSolveWith A π (fun k r ↦ (btfBlock A π k k)⁻¹ *ᵥ r) b := rfl

/-- **Proposition 4.1 (`\label{prop:block-traversal}`, Exact block traversal)**:
if every diagonal SCC block `btfBlock A π k k` is nonsingular, topological block forward
substitution solves `btfMatrix A π *ᵥ x = b` exactly. -/
theorem prop_block_traversal {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) {m : ℕ}
    (π : (dependencyDigraph A).SCC ≃ Fin m)
    (hπ : ∀ ⦃C₁ C₂ : (dependencyDigraph A).SCC⦄, C₁ ≤ C₂ → π C₁ ≤ π C₂)
    (hunit : ∀ k : Fin m, IsUnit (btfBlock A π k k))
    (b : (Σ k : Fin m, (π.symm k).finset) → ℝ) :
    btfMatrix A π *ᵥ btfForwardSolve A π b = b := by
  refine btfMatrix_mulVec_btfForwardSolveWith A π hπ _ (fun k r ↦ ?_) b
  have hdet : IsUnit (btfBlock A π k k).det := (Matrix.isUnit_iff_isUnit_det _).mp (hunit k)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- **Corollary 4.3 (`\label{cor:global-invertibility}`, Global nonsingularity)**:
if every diagonal SCC block `btfBlock A π k k` is nonsingular, then `A` is nonsingular
(`IsUnit A` and `A.det ≠ 0`). -/
theorem cor_global_invertibility {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) {m : ℕ} (π : (dependencyDigraph A).SCC ≃ Fin m)
    (hπ : ∀ ⦃C₁ C₂ : (dependencyDigraph A).SCC⦄, C₁ ≤ C₂ → π C₁ ≤ π C₂)
    (hunit : ∀ k : Fin m, IsUnit (btfBlock A π k k)) :
    IsUnit A ∧ A.det ≠ 0 := by
  classical
  let R : Matrix (Σ k : Fin m, (π.symm k).finset) (Σ k : Fin m, (π.symm k).finset) ℝ :=
    Matrix.of fun p q ↦ btfForwardSolve A π (Pi.single q 1) p
  have hmul : btfMatrix A π * R = 1 := by
    ext p q
    have hcol : (btfMatrix A π * R) p q =
        (btfMatrix A π *ᵥ btfForwardSolve A π (Pi.single q 1)) p := rfl
    rw [hcol, prop_block_traversal A π hπ hunit, Pi.single_apply, Matrix.one_apply]
  have hdet_btf : (btfMatrix A π).det ≠ 0 := by
    have hprod := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hprod
    exact left_ne_zero_of_mul_eq_one hprod
  have hdetA : A.det ≠ 0 := by rwa [btfMatrix_def, Matrix.det_reindex_self] at hdet_btf
  exact ⟨(Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdetA), hdetA⟩

end BlockTriangularization

/-! ### Section 4.3: Global state-dependent setup and paired primal/transpose traversals -/

section ReusableSourceSetup

/-- Reusable state-dependent setup `𝒮_α = {T_α, A_α, 𝒢_α, Π_α, {P_C, L_C, U_C}_{C ∈ 𝒞_α}}`
(Equation 21b) constructed once at a frozen traveltime state `T_α`. -/
structure SourceTransportSetup (V : Type*) [Fintype V] [DecidableEq V] where
  /-- Frozen background traveltime `T_α`. -/
  T : V → ℝ
  /-- Frozen discrete transport matrix `A_α`. -/
  A : Matrix V V ℝ
  /-- Number `m` of strongly connected components of `𝒢_α = 𝒢(A_α)`. -/
  numSCC : ℕ
  /-- Topological ordering `Π_α : (dependencyDigraph A).SCC ≃ Fin m` of the condensation DAG. -/
  π : (dependencyDigraph A).SCC ≃ Fin numSCC
  hπ : ∀ ⦃C₁ C₂ : (dependencyDigraph A).SCC⦄, C₁ ≤ C₂ → π C₁ ≤ π C₂
  /-- Canonical `Fin k_c` vertex indexing of each SCC `C`. -/
  sccEquiv : ∀ C : (dependencyDigraph A).SCC, C.finset ≃ Fin C.finset.card
  /-- Reusable pivoted LU factorization `P_C * A_C = L_C * U_C` of each diagonal SCC block. -/
  localLU : ∀ C : (dependencyDigraph A).SCC,
    LocalBlockLU ((sccSubmatrix A C).reindex (sccEquiv C) (sccEquiv C))

/-- Dependency digraph `𝒢_α = 𝒢(A_α)` associated with `S`. -/
abbrev SourceTransportSetup.G {V : Type*} [Fintype V] [DecidableEq V]
    (S : SourceTransportSetup V) : Digraph V :=
  dependencyDigraph S.A

/-- Sufficient nonsingularity of all diagonal SCC blocks of `A = I - W` from Theorem 4.2 on
nontrivial SCCs and `[1]` on singleton SCCs. -/
theorem isUnit_sccSubmatrix_of_upwind {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (hW_nn : ∀ i j, 0 ≤ W i j) (hW_diag : ∀ i, W i i = 0)
    (hrow_le : ∀ i, ∑ j, W i j ≤ 1)
    (hrow_lt : ∀ C : (dependencyDigraph (upwindTransportMatrix W)).SCC,
      2 ≤ C.finset.card → ∃ i : C.finset, ∑ j : C.finset, sccSubmatrix W C i j < 1)
    (C : (dependencyDigraph (upwindTransportMatrix W)).SCC) :
    IsUnit (sccSubmatrix (upwindTransportMatrix W) C) := by
  by_cases hcard : 2 ≤ C.finset.card
  · have hirr := isIrreducible_sccSubmatrix hW_nn (dependencyDigraph_one_sub hW_nn) C hcard
    obtain ⟨-, -, hunit, -, -, -⟩ :=
      thm_local_invertibility hirr (sccSubmatrix_rowSum_le_one hW_nn hrow_le C) (hrow_lt C hcard)
    have heq : sccSubmatrix (upwindTransportMatrix W) C = 1 - sccSubmatrix W C := by
      ext i j; rw [sccSubmatrix_apply]
      by_cases hij : i = j
      · subst hij
        rw [upwindTransportMatrix_apply_diag, Matrix.sub_apply, Matrix.one_apply_eq,
          sccSubmatrix_apply]
      · simp [hij, Subtype.val_injective.ne hij]
    rwa [heq]
  · have _ : Subsingleton C.finset :=
      ⟨fun a b ↦ Subtype.ext (Finset.card_le_one.mp (by omega) a.1 a.2 b.1 b.2)⟩
    have hone : sccSubmatrix (upwindTransportMatrix W) C = 1 := by
      ext i j; rw [Subsingleton.elim j i, sccSubmatrix_apply,
        upwindTransportMatrix_apply_diag_of_zero (hW_diag i.1), Matrix.one_apply_eq]
    rw [hone]; exact isUnit_one

/-- One-time builder constructing `SourceTransportSetup` (`𝒮_α`, Eq. 21b) when every diagonal SCC
block is nonsingular. -/
@[expose] noncomputable def buildSourceTransportSetup {V : Type*} [Fintype V] [DecidableEq V]
    (T : V → ℝ) (A : Matrix V V ℝ)
    (hunit : ∀ C : (dependencyDigraph A).SCC, IsUnit (sccSubmatrix A C)) :
    SourceTransportSetup V := by
  let _ : Fintype (dependencyDigraph A).SCC := Fintype.ofFinite (dependencyDigraph A).SCC
  let π := Classical.choose (exists_sccTopologicalOrder A)
  have hπ : ∀ ⦃C₁ C₂ : (dependencyDigraph A).SCC⦄, C₁ ≤ C₂ → π C₁ ≤ π C₂ :=
    (Classical.choose_spec (exists_sccTopologicalOrder A)).1
  let sccEquiv : ∀ C : (dependencyDigraph A).SCC, C.finset ≃ Fin C.finset.card :=
    fun C ↦ (Fintype.equivFin C.finset).trans (finCongr (Fintype.card_coe C.finset))
  refine ⟨T, A, Fintype.card (dependencyDigraph A).SCC, π, hπ,
    sccEquiv, fun C ↦ Classical.choice (exists_localBlockLU ?_)⟩
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self, ← Matrix.isUnit_iff_isUnit_det]
  exact hunit C

private noncomputable def solveSetupDiagPrimal {V : Type*} [Fintype V] [DecidableEq V]
    (S : SourceTransportSetup V) (C : (dependencyDigraph S.A).SCC)
    (rhs : C.finset → ℝ) : C.finset → ℝ :=
  fun i ↦ solveLocalPrimal (S.localLU C) (fun a ↦ rhs ((S.sccEquiv C).symm a)) (S.sccEquiv C i)

private noncomputable def solveSetupDiagTranspose {V : Type*} [Fintype V] [DecidableEq V]
    (S : SourceTransportSetup V) (C : (dependencyDigraph S.A).SCC)
    (rhs : C.finset → ℝ) : C.finset → ℝ :=
  fun i ↦ solveLocalTranspose (S.localLU C)
    (fun a ↦ rhs ((S.sccEquiv C).symm a)) (S.sccEquiv C i)

private lemma sccSubmatrix_mulVec_solveSetupDiagPrimal {V : Type*} [Fintype V] [DecidableEq V]
    (S : SourceTransportSetup V) (C : (dependencyDigraph S.A).SCC) (rhs : C.finset → ℝ) :
    sccSubmatrix S.A C *ᵥ solveSetupDiagPrimal S C rhs = rhs := by
  let A_C := (sccSubmatrix S.A C).reindex (S.sccEquiv C) (S.sccEquiv C)
  have hdetB : IsUnit A_C.det := (Matrix.isUnit_iff_isUnit_det _).mp (S.localLU C).isUnit_block
  ext i
  have h1 : (A_C *ᵥ solveLocalPrimal (S.localLU C) (rhs ∘ (S.sccEquiv C).symm)) (S.sccEquiv C i) =
      (rhs ∘ (S.sccEquiv C).symm) (S.sccEquiv C i) := by
    rw [solveLocalPrimal_eq_inv_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdetB, Matrix.one_mulVec]
  simp only [A_C, Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    sccSubmatrix_apply, Function.comp_apply, Equiv.symm_apply_apply] at h1
  have h2 := (Equiv.sum_comp (S.sccEquiv C) _).trans h1
  simp only [Equiv.symm_apply_apply] at h2
  simpa [Function.comp_def, solveSetupDiagPrimal, Matrix.mulVec, dotProduct,
    sccSubmatrix_apply] using h2

private lemma sccSubmatrix_transpose_mulVec_solveSetupDiagTranspose {V : Type*} [Fintype V]
    [DecidableEq V] (S : SourceTransportSetup V) (C : (dependencyDigraph S.A).SCC)
    (rhs : C.finset → ℝ) :
    (sccSubmatrix S.A C)ᵀ *ᵥ solveSetupDiagTranspose S C rhs = rhs := by
  let A_C := (sccSubmatrix S.A C).reindex (S.sccEquiv C) (S.sccEquiv C)
  have hdetBt : IsUnit A_Cᵀ.det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp (S.localLU C).isUnit_block
  ext i
  have h1 : (A_Cᵀ *ᵥ solveLocalTranspose (S.localLU C) (rhs ∘ (S.sccEquiv C).symm))
      (S.sccEquiv C i) = (rhs ∘ (S.sccEquiv C).symm) (S.sccEquiv C i) := by
    rw [solveLocalTranspose_eq_transpose_inv_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdetBt, Matrix.one_mulVec]
  simp only [A_C, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, sccSubmatrix_apply, Function.comp_apply,
    Equiv.symm_apply_apply] at h1
  have h2 := (Equiv.sum_comp (S.sccEquiv C) _).trans h1
  simp only [Equiv.symm_apply_apply] at h2
  simpa [Function.comp_def, solveSetupDiagTranspose, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, sccSubmatrix_apply] using h2

private theorem dependencyDigraphTransposeEq {V : Type*} (A : Matrix V V ℝ) :
    dependencyDigraph Aᵀ = (dependencyDigraph A).reverse := by
  ext j i
  simp only [dependencyDigraph_adj, Matrix.transpose_apply, Digraph.reverse_adj]
  exact ⟨fun ⟨hij, hne⟩ ↦ ⟨hij.symm, hne⟩, fun ⟨hij, hne⟩ ↦ ⟨hij.symm, hne⟩⟩

private noncomputable def transposeSCCEquiv {V : Type*} (A : Matrix V V ℝ) :
    (dependencyDigraph Aᵀ).SCC ≃ (dependencyDigraph A).SCC :=
  (Equiv.cast (congrArg Digraph.SCC (dependencyDigraphTransposeEq A))).trans
    (Digraph.sccReverseEquiv (dependencyDigraph A))

private lemma finset_transposeSCCEquiv {V : Type*} [Fintype V] (A : Matrix V V ℝ)
    (C : (dependencyDigraph Aᵀ).SCC) :
    (transposeSCCEquiv A C).finset = C.finset := by
  ext v
  simp only [Digraph.SCC.mem_finset, transposeSCCEquiv, Equiv.trans_apply]
  rw [eq_comm, ← Equiv.eq_symm_apply, Digraph.sccReverseEquiv_symm_toSCC]
  have hcast : ∀ (G₁ G₂ : Digraph V) (h : G₁ = G₂) (x : V) (D : G₁.SCC),
      (Equiv.cast (congrArg Digraph.SCC h) D = G₂.toSCC x) ↔ (D = G₁.toSCC x) := by
    rintro G₁ _ rfl x D; rfl
  exact (hcast _ _ (dependencyDigraphTransposeEq A) v C).trans eq_comm

private lemma transposeSCCEquiv_le_iff {V : Type*} (A : Matrix V V ℝ)
    {C₁ C₂ : (dependencyDigraph Aᵀ).SCC} :
    transposeSCCEquiv A C₁ ≤ transposeSCCEquiv A C₂ ↔ C₂ ≤ C₁ := by
  simp only [transposeSCCEquiv, Equiv.trans_apply, Digraph.sccReverseEquiv_le_iff]
  have hcast : ∀ (G₁ G₂ : Digraph V) (h : G₁ = G₂) (D₁ D₂ : G₁.SCC),
      (Equiv.cast (congrArg Digraph.SCC h) D₁ ≤ Equiv.cast (congrArg Digraph.SCC h) D₂) ↔
        D₁ ≤ D₂ := by
    rintro G₁ _ rfl D₁ D₂; rfl
  exact hcast _ _ (dependencyDigraphTransposeEq A) C₂ C₁

private noncomputable def setupReverseOrder {V : Type*} [Fintype V] [DecidableEq V]
    (S : SourceTransportSetup V) : (dependencyDigraph S.Aᵀ).SCC ≃ Fin S.numSCC :=
  (transposeSCCEquiv S.A).trans (S.π.trans Fin.revPerm)

private lemma setupReverseOrder_mono {V : Type*} [Fintype V] [DecidableEq V]
    (S : SourceTransportSetup V) {C₁ C₂ : (dependencyDigraph S.Aᵀ).SCC} (hle : C₁ ≤ C₂) :
    setupReverseOrder S C₁ ≤ setupReverseOrder S C₂ := by
  simp only [setupReverseOrder, Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_le_rev]
  exact S.hπ ((transposeSCCEquiv_le_iff S.A).mpr hle)

private lemma finset_setupReverseOrder_symm {V : Type*} [Fintype V] [DecidableEq V]
    (S : SourceTransportSetup V) (k : Fin S.numSCC) :
    ((setupReverseOrder S).symm k).finset = (S.π.symm (Fin.revPerm k)).finset := by
  rw [← finset_transposeSCCEquiv S.A]
  simp [setupReverseOrder]

private def reindexFinsetVec {V : Type*} {s₁ s₂ : Finset V} (h : s₁ = s₂)
    (f : s₂ → ℝ) : s₁ → ℝ :=
  fun i ↦ f ⟨i.1, h ▸ i.2⟩

/-- Forward SCC/BTF traversal `ℬ_α` applying `A_α⁻¹ *ᵥ q` via topological block forward
substitution and the stored `LocalBlockLU` factors in `S`. -/
noncomputable def applyPrimalTraversal {V : Type*} [Fintype V] [DecidableEq V]
    (S : SourceTransportSetup V) (q : V → ℝ) : V → ℝ :=
  (btfForwardSolveWith S.A S.π (fun k rhs ↦ solveSetupDiagPrimal S (S.π.symm k) rhs)
    (q ∘ btfVertexEquiv S.π)) ∘ (btfVertexEquiv S.π).symm

/-- Reverse SCC/BTF traversal `ℬ_αᵀ` applying `(A_αᵀ)⁻¹ *ᵥ r` in reverse SCC topological order
`k = m - 1, …, 0`, reusing the stored `LocalBlockLU` factors via `solveLocalTranspose`. -/
noncomputable def applyTransposeTraversal {V : Type*} [Fintype V] [DecidableEq V]
    (S : SourceTransportSetup V) (r : V → ℝ) : V → ℝ :=
  let π_rev := setupReverseOrder S
  let e := btfVertexEquiv π_rev
  (btfForwardSolveWith S.Aᵀ π_rev
    (fun k rhs ↦ reindexFinsetVec (finset_setupReverseOrder_symm S k)
      (solveSetupDiagTranspose S (S.π.symm (Fin.revPerm k))
        (reindexFinsetVec (finset_setupReverseOrder_symm S k).symm rhs)))
    (r ∘ e)) ∘ e.symm

theorem SourceTransportSetup.isUnit_A {V : Type*} [Fintype V] [DecidableEq V]
    (S : SourceTransportSetup V) : IsUnit S.A := by
  refine (cor_global_invertibility S.A S.π S.hπ fun k ↦ ?_).1
  rw [btfBlock_diag_eq_sccSubmatrix, Matrix.isUnit_iff_isUnit_det,
    ← Matrix.det_reindex_self (S.sccEquiv (S.π.symm k)), ← Matrix.isUnit_iff_isUnit_det]
  exact (S.localLU (S.π.symm k)).isUnit_block

/-- Exact primal traversal operator identity: `ℬ_α q = A_α⁻¹ *ᵥ q`. -/
theorem applyPrimalTraversal_eq_inv_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (S : SourceTransportSetup V) (q : V → ℝ) :
    applyPrimalTraversal S q = S.A⁻¹ *ᵥ q := by
  let e := btfVertexEquiv S.π
  have hmul_btf : btfMatrix S.A S.π *ᵥ (applyPrimalTraversal S q ∘ e) = q ∘ e := by
    have hcomp : applyPrimalTraversal S q ∘ e =
        btfForwardSolveWith S.A S.π (fun k rhs ↦ solveSetupDiagPrimal S (S.π.symm k) rhs)
          (q ∘ e) := by
      ext p; dsimp only [applyPrimalTraversal, Function.comp_apply]; rw [Equiv.symm_apply_apply]
    rw [hcomp]
    exact btfMatrix_mulVec_btfForwardSolveWith S.A S.π S.hπ _
      (fun k rhs ↦ sccSubmatrix_mulVec_solveSetupDiagPrimal S (S.π.symm k) rhs) _
  have hmul : S.A *ᵥ applyPrimalTraversal S q = q := by
    ext v
    have h1 := congrFun hmul_btf (e.symm v)
    simp only [btfMatrix_def, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_symm, Function.comp_apply, Equiv.apply_symm_apply] at h1 ⊢
    rwa [← Equiv.sum_comp e]
  have hdet : IsUnit S.A.det := (Matrix.isUnit_iff_isUnit_det S.A).mp S.isUnit_A
  calc applyPrimalTraversal S q
      = (S.A⁻¹ * S.A) *ᵥ applyPrimalTraversal S q := by
        rw [Matrix.nonsing_inv_mul S.A hdet, Matrix.one_mulVec]
    _ = S.A⁻¹ *ᵥ q := by rw [← Matrix.mulVec_mulVec, hmul]

/-- Exact transpose traversal operator identity: `ℬ_αᵀ r = (A_αᵀ)⁻¹ *ᵥ r`. -/
theorem applyTransposeTraversal_eq_transpose_inv_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (S : SourceTransportSetup V) (r : V → ℝ) :
    applyTransposeTraversal S r = (S.Aᵀ)⁻¹ *ᵥ r := by
  let π_rev := setupReverseOrder S
  let e := btfVertexEquiv π_rev
  have hmul_btf : btfMatrix S.Aᵀ π_rev *ᵥ (applyTransposeTraversal S r ∘ e) = r ∘ e := by
    have hcomp : applyTransposeTraversal S r ∘ e =
        btfForwardSolveWith S.Aᵀ π_rev
          (fun k rhs ↦ reindexFinsetVec (finset_setupReverseOrder_symm S k)
            (solveSetupDiagTranspose S (S.π.symm (Fin.revPerm k))
              (reindexFinsetVec (finset_setupReverseOrder_symm S k).symm rhs)))
          (r ∘ e) := by
      ext p; dsimp only [applyTransposeTraversal, Function.comp_apply]; rw [Equiv.symm_apply_apply]
    rw [hcomp]
    refine btfMatrix_mulVec_btfForwardSolveWith S.Aᵀ π_rev
      (fun _ _ hle ↦ setupReverseOrder_mono S hle) _ (fun k rhs ↦ ?_) _
    let eFin : (π_rev.symm k).finset ≃ (S.π.symm (Fin.revPerm k)).finset :=
      Equiv.subtypeEquivRight fun x ↦ by rw [finset_setupReverseOrder_symm S k]
    ext i
    have hdiag := congrFun (sccSubmatrix_transpose_mulVec_solveSetupDiagTranspose S
      (S.π.symm (Fin.revPerm k))
      (reindexFinsetVec (finset_setupReverseOrder_symm S k).symm rhs)) (eFin i)
    simp only [sccSubmatrix_apply, reindexFinsetVec, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, eFin, Equiv.subtypeEquivRight_apply] at hdiag
    exact (Equiv.sum_comp eFin _).trans hdiag
  have hmul : S.Aᵀ *ᵥ applyTransposeTraversal S r = r := by
    ext v
    have h1 := congrFun hmul_btf (e.symm v)
    simp only [btfMatrix_def, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_symm, Function.comp_apply, Equiv.apply_symm_apply] at h1 ⊢
    rwa [← Equiv.sum_comp e]
  have hdet : IsUnit (S.Aᵀ).det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det S.A).mp S.isUnit_A
  calc applyTransposeTraversal S r
      = ((S.Aᵀ)⁻¹ * S.Aᵀ) *ᵥ applyTransposeTraversal S r := by
        rw [Matrix.nonsing_inv_mul S.Aᵀ hdet, Matrix.one_mulVec]
    _ = (S.Aᵀ)⁻¹ *ᵥ r := by rw [← Matrix.mulVec_mulVec, hmul]

/-- Exact discrete inner-product pairing `⟨ℬ_α q, r⟩ = ⟨q, ℬ_αᵀ r⟩` between the forward and
reverse SCC/BTF traversals. -/
theorem applyTraversal_adjoint_pairing {V : Type*} [Fintype V] [DecidableEq V]
    (S : SourceTransportSetup V) (q r : V → ℝ) :
    dotProduct (applyPrimalTraversal S q) r = dotProduct q (applyTransposeTraversal S r) := by
  calc dotProduct (applyPrimalTraversal S q) r
      = dotProduct (S.A⁻¹ *ᵥ q) r := by rw [applyPrimalTraversal_eq_inv_mulVec]
    _ = dotProduct q ((S.A⁻¹)ᵀ *ᵥ r) := by
        rw [← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec]
    _ = dotProduct q (applyTransposeTraversal S r) := by
        rw [Matrix.transpose_nonsing_inv, applyTransposeTraversal_eq_transpose_inv_mulVec]

end ReusableSourceSetup

/-! ### Section 5.1 & 5.2: Accuracy, convergence order, inverse-pair diagnostics, and witness -/

section DiagnosticsAndWitness

/-- Discrete `ℓ²` norm `‖u‖_{2, C} = √(∑ i ∈ C, u_i²)` on a retained subset `C : Finset V`. -/
@[expose] noncomputable def subsetL2Norm {V : Type*} (C : Finset V) (u : V → ℝ) : ℝ :=
  Real.sqrt (∑ i ∈ C, (u i) ^ 2)

theorem subsetL2Norm_def {V : Type*} (C : Finset V) (u : V → ℝ) :
    subsetL2Norm C u = Real.sqrt (∑ i ∈ C, (u i) ^ 2) := rfl

/-- Discrete `ℓ^∞` norm `‖u‖_{∞, C} = max_{i ∈ C} |u_i|` on a retained subset `C : Finset V`. -/
@[expose] noncomputable def subsetLInfNorm {V : Type*} (C : Finset V) (u : V → ℝ) : ℝ :=
  if hC : C.Nonempty then C.sup' hC (fun i ↦ |u i|) else 0

theorem subsetLInfNorm_def {V : Type*} (C : Finset V) (u : V → ℝ) :
    subsetLInfNorm C u = if hC : C.Nonempty then C.sup' hC (fun i ↦ |u i|) else 0 := rfl

/-- Relative `ℓ²` error `E_2(h) = ‖u_num - u_ex‖_{2, C_h} / ‖u_ex‖_{2, C_h}` (Equation 40). -/
@[expose] noncomputable def relativeL2Error {V : Type*} (C : Finset V)
    (uNum uExact : V → ℝ) : ℝ :=
  subsetL2Norm C (fun i ↦ uNum i - uExact i) / subsetL2Norm C uExact

theorem relativeL2Error_def {V : Type*} (C : Finset V) (uNum uExact : V → ℝ) :
    relativeL2Error C uNum uExact =
      subsetL2Norm C (fun i ↦ uNum i - uExact i) / subsetL2Norm C uExact := rfl

/-- Relative `ℓ^∞` error `E_∞(h) = ‖u_num - u_ex‖_{∞, C_h} / ‖u_ex‖_{∞, C_h}` (Equation 40). -/
@[expose] noncomputable def relativeLInfError {V : Type*} (C : Finset V)
    (uNum uExact : V → ℝ) : ℝ :=
  subsetLInfNorm C (fun i ↦ uNum i - uExact i) / subsetLInfNorm C uExact

theorem relativeLInfError_def {V : Type*} (C : Finset V) (uNum uExact : V → ℝ) :
    relativeLInfError C uNum uExact =
      subsetLInfNorm C (fun i ↦ uNum i - uExact i) / subsetLInfNorm C uExact := rfl

/-- Observed convergence order `p(h_c, h_f) = log(E(h_c) / E(h_f)) / log(h_c / h_f)`
between coarse mesh size `h_c` and fine mesh size `h_f` (Equation 41). -/
@[expose] noncomputable def observedConvergenceOrder (h_c h_f E_c E_f : ℝ) : ℝ :=
  Real.log (E_c / E_f) / Real.log (h_c / h_f)

theorem observedConvergenceOrder_def (h_c h_f E_c E_f : ℝ) :
    observedConvergenceOrder h_c h_f E_c E_f =
      Real.log (E_c / E_f) / Real.log (h_c / h_f) := rfl

/-- For an exact power-law error `E(h) = C * h ^ p` (`0 < C`, `0 < h_f < h_c`), the observed
convergence order recovers `p` identically. -/
theorem observedConvergenceOrder_eq_of_power {h_c h_f C p : ℝ} (hhf : 0 < h_f) (hhc : h_f < h_c)
    (hC : 0 < C) :
    observedConvergenceOrder h_c h_f (C * h_c ^ p) (C * h_f ^ p) = p := by
  have hhc_pos : 0 < h_c := hhf.trans hhc
  have hratio_pos : 0 < h_c / h_f := div_pos hhc_pos hhf
  have hratio_ne_one : h_c / h_f ≠ 1 :=
    fun h ↦ hhc.ne' ((div_eq_one_iff_eq hhf.ne').mp h)
  have hlog_ne : Real.log (h_c / h_f) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one hratio_pos hratio_ne_one
  rw [observedConvergenceOrder_def, mul_div_mul_left _ _ hC.ne',
    ← Real.div_rpow hhc_pos.le hhf.le, Real.log_rpow hratio_pos,
    mul_div_cancel_right₀ _ hlog_ne]

/-- Normalized inverse-pair adjoint consistency diagnostic `e_inv` (Equation 42):
`|⟨y, x_primal⟩ - ⟨x_transpose, b⟩| / max {|⟨y, x_primal⟩|, |⟨x_transpose, b⟩|, 1}`. -/
@[expose] noncomputable def inversePairError {V : Type*} [Fintype V]
    (xPrimal xTranspose b y : V → ℝ) : ℝ :=
  |dotProduct y xPrimal - dotProduct xTranspose b| /
    max |dotProduct y xPrimal| (max |dotProduct xTranspose b| 1)

theorem inversePairError_def {V : Type*} [Fintype V] (xPrimal xTranspose b y : V → ℝ) :
    inversePairError xPrimal xTranspose b y =
      |dotProduct y xPrimal - dotProduct xTranspose b| /
        max |dotProduct y xPrimal| (max |dotProduct xTranspose b| 1) := rfl

/-- Exact inverse-pair consistency (`e_inv = 0` identically) for the forward and reverse SCC/BTF
traversals `ℬ_α` and `ℬ_αᵀ` built from `SourceTransportSetup`. -/
theorem inversePairError_traversal_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (S : SourceTransportSetup V) (b y : V → ℝ) :
    inversePairError (applyPrimalTraversal S b) (applyTransposeTraversal S y) b y = 0 := by
  rw [inversePairError_def, dotProduct_comm y (applyPrimalTraversal S b),
    applyTraversal_adjoint_pairing S b y, dotProduct_comm (applyTransposeTraversal S y) b,
    sub_self, abs_zero, zero_div]

/-- End-to-end witness on `Fin 3`: a non-degenerate upwind transport system `A = I - W` with
source node `0` and a 2-vertex irreducible cyclic SCC `{1, 2}` where Theorem 4.2 proves local
M-matrix invertibility, `buildSourceTransportSetup` builds `𝒮_α`, `IsUnit A` holds by Corollary
4.3, and `applyPrimalTraversal` / `applyTransposeTraversal` match `A⁻¹` and `A⁻ᵀ` with
`e_inv = 0`. -/
theorem exists_endToEnd_cyclic_scc_transport_witness :
    let c : Fin 3 → Fin 3 → ℝ := fun i j ↦
      if (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0
    let W := normalizeUpwindWeights c (· = (0 : Fin 3))
    let A := upwindTransportMatrix W
    let G := dependencyDigraph A
    ∃ (S : SourceTransportSetup (Fin 3)),
      S.A = A ∧ ¬ G.IsAcyclic ∧
      (G.toSCC 0).finset = {0} ∧ (G.toSCC 1).finset = {1, 2} ∧
      (sccSubmatrix W (G.toSCC 1)).IsIrreducible ∧
      (sccSubmatrix A (G.toSCC 1)).IsNonsingularMMatrix ∧
      IsUnit A ∧
      (∀ q : Fin 3 → ℝ, applyPrimalTraversal S q = A⁻¹ *ᵥ q) ∧
      (∀ r : Fin 3 → ℝ, applyTransposeTraversal S r = (Aᵀ)⁻¹ *ᵥ r) ∧
      (∀ b y : Fin 3 → ℝ,
        inversePairError (applyPrimalTraversal S b) (applyTransposeTraversal S y) b y = 0) := by
  intro c W A G
  have hW_nn : ∀ i j, 0 ≤ W i j := normalizeUpwindWeights_nonneg
    (fun i j ↦ by simp only [c]; split_ifs <;> norm_num) (· = (0 : Fin 3))
  have hW_vals : W 0 0 = 0 ∧ W 0 1 = 0 ∧ W 0 2 = 0 ∧
      W 1 0 = 1 / 2 ∧ W 1 1 = 0 ∧ W 1 2 = 1 / 2 ∧
      W 2 0 = 0 ∧ W 2 1 = 1 ∧ W 2 2 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · simp only [W, normalizeUpwindWeights_def, Matrix.of_apply, Fin.sum_univ_three, c]
        norm_num
  have hW_diag : ∀ i, W i i = 0 := fun i ↦ by fin_cases i <;> simp [hW_vals]
  have hrow_le : ∀ i, ∑ j, W i j ≤ 1 := fun i ↦ by
    fin_cases i <;> simp [Fin.sum_univ_three, hW_vals]; norm_num
  have hG_adj : ∀ j i : Fin 3,
      G.Adj j i ↔ (j = 0 ∧ i = 1) ∨ (j = 2 ∧ i = 1) ∨ (j = 1 ∧ i = 2) := by
    intro j i
    change (dependencyDigraph (upwindTransportMatrix W)).Adj j i ↔ _
    rw [dependencyDigraph_one_sub hW_nn]
    fin_cases j <;> fin_cases i <;> simp [hW_vals]
  have h12 : G.toSCC 1 = G.toSCC 2 :=
    Digraph.toSCC_eq_iff.mpr
      ⟨.single ((hG_adj 1 2).mpr (.inr (.inr ⟨rfl, rfl⟩))),
       .single ((hG_adj 2 1).mpr (.inr (.inl ⟨rfl, rfl⟩)))⟩
  have h01 : G.toSCC 0 ≠ G.toSCC 1 := by
    intro heq
    have hreach : ReflTransGen G.Adj 1 0 := (Digraph.toSCC_eq_iff.mp heq).2
    have hno : ∀ v : Fin 3, ReflTransGen G.Adj 1 v → v ≠ 0 := by
      intro v hv; induction hv with
      | refl => decide
      | @tail x y _ hxy ih =>
        rcases (hG_adj x y).mp hxy with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    exact hno 0 hreach rfl
  have hfin0 : (G.toSCC 0).finset = {0} := by
    ext v; rw [Digraph.SCC.mem_finset, Finset.mem_singleton]
    fin_cases v
    · simp
    · simp [h01.symm]
    · simp [← h12, h01.symm]
  have hfin1 : (G.toSCC 1).finset = {1, 2} := by
    ext v; rw [Digraph.SCC.mem_finset, Finset.mem_insert, Finset.mem_singleton]
    fin_cases v
    · simp [h01]
    · simp
    · simp [← h12]
  have hrow_lt : ∀ C : G.SCC, 2 ≤ C.finset.card →
      ∃ i : C.finset, ∑ j : C.finset, sccSubmatrix W C i j < 1 := by
    intro C hcard
    have hC1 : C = G.toSCC 1 := by
      obtain ⟨v, hv⟩ := C.finset_nonempty
      have hvC : G.toSCC v = C := Digraph.SCC.mem_finset.mp hv
      fin_cases v <;> dsimp at hvC
      · rw [← hvC, hfin0] at hcard; simp at hcard
      · exact hvC.symm
      · rw [← hvC, h12]
    subst hC1
    refine exists_sccSubmatrix_rowSum_lt_one_of_incoming hW_nn hrow_le (G.toSCC 1)
      ⟨1, by rw [hfin1]; simp, 0, by rw [hfin1]; simp, by linarith [hW_vals.2.2.2.1]⟩
  have hunit_all : ∀ C : G.SCC, IsUnit (sccSubmatrix A C) :=
    isUnit_sccSubmatrix_of_upwind hW_nn hW_diag hrow_le hrow_lt
  have hirr1 : (sccSubmatrix W (G.toSCC 1)).IsIrreducible :=
    isIrreducible_sccSubmatrix hW_nn (dependencyDigraph_one_sub hW_nn) (G.toSCC 1)
      (by rw [hfin1]; decide)
  obtain ⟨-, hM1, -, -, -, -⟩ := thm_local_invertibility hirr1
    (sccSubmatrix_rowSum_le_one hW_nn hrow_le (G.toSCC 1))
    (hrow_lt (G.toSCC 1) (by rw [hfin1]; decide))
  have hM1_A : (sccSubmatrix A (G.toSCC 1)).IsNonsingularMMatrix := by
    have heq : sccSubmatrix A (G.toSCC 1) = 1 - sccSubmatrix W (G.toSCC 1) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [A, upwindTransportMatrix_def, sccSubmatrix_apply]
      · simp [A, upwindTransportMatrix_def, sccSubmatrix_apply, hij, Subtype.val_injective.ne hij]
    rwa [heq]
  let S := buildSourceTransportSetup (fun i : Fin 3 ↦ (i.1 : ℝ)) A hunit_all
  refine ⟨S, rfl, ?_, hfin0, hfin1, hirr1, hM1_A, S.isUnit_A,
    fun q ↦ applyPrimalTraversal_eq_inv_mulVec S q,
    fun r ↦ applyTransposeTraversal_eq_transpose_inv_mulVec S r,
    fun b y ↦ inversePairError_traversal_eq_zero S b y⟩
  intro hacyc
  exact hacyc 1 ((TransGen.single ((hG_adj 1 2).mpr (.inr (.inr ⟨rfl, rfl⟩)))).tail
    ((hG_adj 2 1).mpr (.inr (.inl ⟨rfl, rfl⟩))))

end DiagnosticsAndWitness

end Papers.arxiv_2609_14982
