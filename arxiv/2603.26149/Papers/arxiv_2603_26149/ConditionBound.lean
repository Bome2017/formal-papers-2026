module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yucheng Liu, Tak Shing Au Yeung, Eric T.
   Chung, Simon See, "Graph-Based Meshfree Multi-scale Coarse Space Approximation for Two-Level
   Schwarz Methods", arXiv:2603.26149, https://arxiv.org/abs/2603.26149. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Papers.arxiv_2603_26149.DomainDecomposition
public import Papers.arxiv_2603_26149.SubspaceDistance

import Mathlib.LinearAlgebra.Dimension.Free
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Subdomain Coloring and Two-Level Additive Schwarz Condition-Number Bounds

Formalization under standard Lean axioms of Section 3.2, Lemma `\label{cond}` and Lemma
`\label{conddep}` (subdomain interaction graph coloring, subspace-intrinsic and matrix-inverse
two-level Schwarz condition-number bounds, and split-projector range reduction) of Yucheng Liu,
Tak Shing Au Yeung, Eric T. Chung, and Simon See, *"Graph-Based Meshfree Multi-scale Coarse Space
Approximation for Two-Level Schwarz Methods"* (`arXiv:2603.26149v1`). Both the Moore–Penrose
subspace-intrinsic formulation (`twoLevelSchwarzPinv` / `TwoLevelSchwarzBound`, requiring no rank
assumption on $R_0$) and the nonsingular-inverse formulation (`twoLevelSchwarzInv` /
`TwoLevelSchwarzInvBound`, under full row rank `Function.Injective R_0ᵀ.mulVec`) are proved and
linked via `exists_fullRowRank_coarseBasis`.

## Main declarations

- **Subdomain interaction graph and chromatic number**: `subdomainGraph`, `subdomainGraph_adj`,
  `not_subdomainGraph_adj_iff_restrictMat_mul_eq_zero`, `subdomainChromaticNumber`,
  `subdomainChromaticNumber_def`, `colorable_subdomainGraph_subdomainChromaticNumber`,
  `subdomainChromaticNumber_le`, `one_le_subdomainChromaticNumber`,
  `exists_coloring_subdomainChromaticNumber`, `IsVertexPartition.univ_nonempty`,
  `pred_lt_card_localFinset`, `twoLevelC0Sq`, `twoLevelC0Sq_def`.
- **Subspace-intrinsic two-level Schwarz operators and basis invariance**: `coarseSchwarzPinv`,
  `twoLevelSchwarzPinv`, `twoLevelSymmPinv`, `coarseSchwarzPinv_eq_coarseSchwarzInv`,
  `twoLevelSchwarzPinv_eq_twoLevelSchwarzInv`, `twoLevelSymmPinv_eq_additiveSchwarzSymmMatrix`,
  `exists_fullRowRank_coarseBasis`.
- **Two-level Schwarz condition-number bounds**: `TwoLevelSchwarzBound`,
  `twoLevelSchwarzBound_def`, `twoLevelSchwarzBound_iff`, `TwoLevelSchwarzInvBound`,
  `twoLevelSchwarzInvBound_def`, `twoLevelSchwarzInvBound_iff`, `twoLevelSchwarzInv_cond_of_pinv`,
  `spectralCond_twoLevelSchwarz_le_of_local_proj`, `spectralCond_twoLevelSchwarz_le_of_euclidProj`,
  `spectralCond_twoLevelSchwarz_le_of_splitCoarseProj`,
  `spectralCond_twoLevelSchwarzInv_le_of_local_proj`,
  `spectralCond_twoLevelSchwarzInv_le_of_euclidProj`.

## Source correspondence

- `main.tex`, Section 3.2, Lemma `\label{cond}` and Lemma
  `\label{conddep}` (lines 554–619): `subdomainGraph`, `subdomainChromaticNumber`, `twoLevelC0Sq`,
  `TwoLevelSchwarzBound`, `TwoLevelSchwarzInvBound`,
  `spectralCond_twoLevelSchwarz_le_of_local_proj`, `spectralCond_twoLevelSchwarz_le_of_euclidProj`,
  `spectralCond_twoLevelSchwarz_le_of_splitCoarseProj`,
  `spectralCond_twoLevelSchwarzInv_le_of_local_proj`, and
  `spectralCond_twoLevelSchwarzInv_le_of_euclidProj`.
-/

@[expose] public section

open Matrix
open scoped Matrix MatrixOrder

namespace Papers.arxiv_2603_26149

/-! ### 1. Subdomain Interaction Graph and Chromatic Number $k_c$ -/

section SubdomainColoring

/-- Subdomain interaction simple graph on `ι`: two distinct subdomains `i ≠ j` are adjacent iff
there exist `u ∈ V_loc i` and `w ∈ V_loc j` with `A u w ≠ 0` or `A w u ≠ 0`. -/
def subdomainGraph {ι V : Type*} (A : Matrix V V ℝ) (V_loc : ι → Finset V) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ ∃ u ∈ V_loc i, ∃ w ∈ V_loc j, A u w ≠ 0 ∨ A w u ≠ 0
  symm := ⟨fun _ _ ⟨hne, u, hu, w, hw, hA⟩ ↦ ⟨hne.symm, w, hw, u, hu, hA.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `subdomainGraph`. -/
@[simp, grind =]
theorem subdomainGraph_adj {ι V : Type*} (A : Matrix V V ℝ) (V_loc : ι → Finset V) (i j : ι) :
    (subdomainGraph A V_loc).Adj i j ↔
      i ≠ j ∧ ∃ u ∈ V_loc i, ∃ w ∈ V_loc j, A u w ≠ 0 ∨ A w u ≠ 0 := Iff.rfl

/-- For symmetric `A` and distinct `i ≠ j`, non-adjacency in `subdomainGraph A V_loc` is
equivalent to $A$-orthogonality $R_i A R_j^\top = 0$ of the local spaces. -/
theorem not_subdomainGraph_adj_iff_restrictMat_mul_eq_zero {ι V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) {V_loc : ι → Finset V} {i j : ι} (hij : i ≠ j) :
    ¬ (subdomainGraph A V_loc).Adj i j ↔
      restrictMat (V_loc i) * A * (restrictMat (V_loc j))ᵀ = 0 := by
  rw [subdomainGraph_adj, not_and]; constructor
  · intro h; have h' := h hij; push Not at h'
    ext u w; rw [Matrix.zero_apply, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, restrictMat_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single_of_mem w.1 (Finset.mem_univ _) fun v _ hvw ↦ by
      split_ifs with h1 <;> [exact absurd h1.symm hvw; rfl], ite_eq_left (rfl : w.1 = w.1),
      Matrix.mul_apply]
    simp only [restrictMat_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single_of_mem u.1 (Finset.mem_univ _) fun v _ hvu ↦ by
      split_ifs with h1 <;> [exact absurd h1.symm hvu; rfl], ite_eq_left (rfl : u.1 = u.1)]
    exact (h' u.1 u.2 w.1 w.2).1
  · rintro hzero _ ⟨u, hu, w, hw, hAu | hAw⟩
    · have h0 := congr_fun (congr_fun hzero ⟨u, hu⟩) ⟨w, hw⟩; rw [Matrix.zero_apply] at h0
      have he : (restrictMat (V_loc i) * A * (restrictMat (V_loc j))ᵀ) ⟨u, hu⟩ ⟨w, hw⟩ = A u w := by
        simp [Matrix.mul_apply, restrictMat_apply]
      exact hAu (he.symm.trans h0)
    · have h0 := congr_fun (congr_fun hzero ⟨u, hu⟩) ⟨w, hw⟩; rw [Matrix.zero_apply] at h0
      have he : (restrictMat (V_loc i) * A * (restrictMat (V_loc j))ᵀ) ⟨u, hu⟩ ⟨w, hw⟩ = A u w := by
        simp [Matrix.mul_apply, restrictMat_apply]
      exact hAw ((congr_fun (congr_fun hA.eq w) u).symm.trans (he.symm.trans h0))

/-- Chromatic number $k_c = \chi(\mathscr{G}_{\mathrm{sub}}(A, V_{\mathrm{loc}}))$ of the
subdomain interaction graph. -/
noncomputable def subdomainChromaticNumber {ι V : Type*} (A : Matrix V V ℝ)
    (V_loc : ι → Finset V) : ℕ :=
  (subdomainGraph A V_loc).chromaticNumber.toNat

/-- Definitional expansion of `subdomainChromaticNumber`. -/
theorem subdomainChromaticNumber_def {ι V : Type*} (A : Matrix V V ℝ) (V_loc : ι → Finset V) :
    subdomainChromaticNumber A V_loc = (subdomainGraph A V_loc).chromaticNumber.toNat := rfl

/-- For finite `ι`, `subdomainGraph A V_loc` is colorable with `subdomainChromaticNumber A V_loc`
colors. -/
theorem colorable_subdomainGraph_subdomainChromaticNumber {ι V : Type*} [Finite ι]
    (A : Matrix V V ℝ) (V_loc : ι → Finset V) :
    (subdomainGraph A V_loc).Colorable (subdomainChromaticNumber A V_loc) := by
  have := Fintype.ofFinite ι
  rw [subdomainChromaticNumber_def]
  exact SimpleGraph.colorable_chromaticNumber (SimpleGraph.colorable_of_fintype _)

/-- Any valid `c`-coloring of `subdomainGraph A V_loc` bounds `subdomainChromaticNumber` above. -/
theorem subdomainChromaticNumber_le {ι V : Type*} (A : Matrix V V ℝ) (V_loc : ι → Finset V)
    {c : ℕ} (hc : (subdomainGraph A V_loc).Colorable c) : subdomainChromaticNumber A V_loc ≤ c := by
  rw [subdomainChromaticNumber_def]; exact ENat.toNat_le_of_le_natCast hc.chromaticNumber_le

/-- On a nonempty finite subdomain index type `ι`, `1 ≤ subdomainChromaticNumber A V_loc`. -/
theorem one_le_subdomainChromaticNumber {ι V : Type*} [Finite ι] [Nonempty ι]
    (A : Matrix V V ℝ) (V_loc : ι → Finset V) :
    1 ≤ subdomainChromaticNumber A V_loc := by
  have := Fintype.ofFinite ι
  have hpos : 0 < (subdomainGraph A V_loc).chromaticNumber :=
    (SimpleGraph.colorable_of_fintype (subdomainGraph A V_loc)).chromaticNumber_pos
  have hne_top : (subdomainGraph A V_loc).chromaticNumber ≠ ⊤ :=
    (SimpleGraph.chromaticNumber_ne_top_iff_exists).mpr
      ⟨Fintype.card ι, SimpleGraph.colorable_of_fintype _⟩
  rw [subdomainChromaticNumber_def]
  exact_mod_cast (ENat.natCast_toNat hne_top).symm ▸ Order.one_le_iff_pos.mpr hpos

/-- Existence of a proper `subdomainChromaticNumber`-coloring making same-colored distinct
subdomains $A$-orthogonal. -/
theorem exists_coloring_subdomainChromaticNumber {ι V : Type*} [Finite ι] [Fintype V]
    [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsSymm) (V_loc : ι → Finset V) :
    ∃ color : ι → Fin (subdomainChromaticNumber A V_loc),
      ∀ i j, color i = color j → i ≠ j →
        restrictMat (V_loc i) * A * (restrictMat (V_loc j))ᵀ = 0 := by
  obtain ⟨C⟩ := colorable_subdomainGraph_subdomainChromaticNumber A V_loc
  refine ⟨C, fun i j hcol hij ↦ ?_⟩
  rw [← not_subdomainGraph_adj_iff_restrictMat_mul_eq_zero hA hij]
  exact fun hadj ↦ C.valid hadj hcol

/-- A vertex partition of a nonempty vertex type `V` forces `Finset.univ : Finset ι` to be
nonempty. -/
theorem IsVertexPartition.univ_nonempty {ι V : Type*} [Fintype ι] [Nonempty V]
    {part : ι → Finset V} (hpart : IsVertexPartition part) :
    (Finset.univ : Finset ι).Nonempty := by
  obtain ⟨v₀⟩ := ‹Nonempty V›; obtain ⟨i₀, _⟩ := hpart.exists_mem v₀; exact ⟨i₀, Finset.mem_univ i₀⟩

/-- Index bound `nc - 1 < |V_i^δ|` whenever `1 ≤ nc ≤ rank(correctedLocalMatrix A part δ i)`. -/
theorem pred_lt_card_localFinset {ι V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    {part : ι → Finset V} {δ nc : ℕ} {i : ι} (hnc1 : 1 ≤ nc)
    (hnc : nc ≤ (correctedLocalMatrix A part δ i).rank) :
    nc - 1 < Fintype.card ↥(localFinset A part δ i) := by
  have := (correctedLocalMatrix A part δ i).rank_le_card_width; omega

/-- Two-level additive Schwarz stable-decomposition factor
$C_0^2 = 2 + (2 k_c + 1) k_m \max_i \tau_i$. -/
noncomputable def twoLevelC0Sq {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (V_loc : ι → Finset V) (hne : (Finset.univ : Finset ι).Nonempty)
    (τ : ι → ℝ) : ℝ :=
  2 + (2 * (subdomainChromaticNumber A V_loc : ℝ) + 1) * (maxCoverMult V_loc : ℝ) *
    Finset.univ.sup' hne τ

/-- Definitional expansion of `twoLevelC0Sq`. -/
theorem twoLevelC0Sq_def {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (V_loc : ι → Finset V) (hne : (Finset.univ : Finset ι).Nonempty)
    (τ : ι → ℝ) :
    twoLevelC0Sq A V_loc hne τ =
      2 + (2 * (subdomainChromaticNumber A V_loc : ℝ) + 1) * (maxCoverMult V_loc : ℝ) *
        Finset.univ.sup' hne τ := rfl

end SubdomainColoring

/-! ### 2. Subspace-Intrinsic Coarse Correction and Basis-Invariance Bridge -/

section SubspaceIntrinsicSchwarz

/-- Moore–Penrose coarse-level additive Schwarz operator $R_0^\top (R_0 A R_0^\top)^+ R_0$. -/
noncomputable def coarseSchwarzPinv {P₀ V : Type*} [Fintype P₀] [Fintype V]
    (R_0 : Matrix P₀ V ℝ) (A : Matrix V V ℝ) : Matrix V V ℝ :=
  R_0ᵀ * (R_0 * A * R_0ᵀ).pinv * R_0

/-- Definitional expansion of `coarseSchwarzPinv`. -/
theorem coarseSchwarzPinv_def {P₀ V : Type*} [Fintype P₀] [Fintype V]
    (R_0 : Matrix P₀ V ℝ) (A : Matrix V V ℝ) :
    coarseSchwarzPinv R_0 A = R_0ᵀ * (R_0 * A * R_0ᵀ).pinv * R_0 := rfl

/-- Subspace-intrinsic two-level additive Schwarz preconditioner inverse. -/
noncomputable def twoLevelSchwarzPinv {ι P₀ V : Type*} [Fintype ι] [Fintype P₀] [Fintype V]
    {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (R : ∀ i, Matrix (m i) V ℝ)
    (R_0 : Matrix P₀ V ℝ) (A : Matrix V V ℝ) : Matrix V V ℝ :=
  firstLevelSchwarzInv R A + coarseSchwarzPinv R_0 A

/-- Definitional expansion of `twoLevelSchwarzPinv`. -/
theorem twoLevelSchwarzPinv_def {ι P₀ V : Type*} [Fintype ι] [Fintype P₀] [Fintype V]
    {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (R : ∀ i, Matrix (m i) V ℝ)
    (R_0 : Matrix P₀ V ℝ) (A : Matrix V V ℝ) :
    twoLevelSchwarzPinv R R_0 A = firstLevelSchwarzInv R A + coarseSchwarzPinv R_0 A := rfl

/-- Symmetrized subspace-intrinsic two-level preconditioned operator
$A^{1/2} (M_1^{-1} + M_{2,+}^+) A^{1/2}$. -/
noncomputable def twoLevelSymmPinv {ι P₀ V : Type*} [Fintype ι] [Fintype P₀] [Fintype V]
    [DecidableEq V] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (R : ∀ i, Matrix (m i) V ℝ) (R_0 : Matrix P₀ V ℝ) (A : Matrix V V ℝ) : Matrix V V ℝ :=
  CFC.sqrt A * twoLevelSchwarzPinv R R_0 A * CFC.sqrt A

/-- Definitional expansion of `twoLevelSymmPinv`. -/
theorem twoLevelSymmPinv_def {ι P₀ V : Type*} [Fintype ι] [Fintype P₀] [Fintype V]
    [DecidableEq V] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (R : ∀ i, Matrix (m i) V ℝ) (R_0 : Matrix P₀ V ℝ) (A : Matrix V V ℝ) :
    twoLevelSymmPinv R R_0 A = CFC.sqrt A * twoLevelSchwarzPinv R R_0 A * CFC.sqrt A := rfl

/-- Under `A.PosDef` and full row rank of `R_0`, `coarseSchwarzPinv` agrees with
`coarseSchwarzInv`. -/
theorem coarseSchwarzPinv_eq_coarseSchwarzInv {P₀ V : Type*} [Fintype P₀] [DecidableEq P₀]
    [Fintype V] {R_0 : Matrix P₀ V ℝ} {A : Matrix V V ℝ} (hA : A.PosDef)
    (hR₀ : Function.Injective R_0ᵀ.mulVec) :
    coarseSchwarzPinv R_0 A = coarseSchwarzInv R_0 A := by
  have hgal : (R_0 * A * R_0ᵀ).PosDef := Matrix.posDef_galerkinLocalMatrix hA hR₀
  rw [coarseSchwarzPinv_def, coarseSchwarzInv_def, hgal.isUnit.pinv_eq_inv]

/-- Under `A.PosDef` and full row rank of `R_0`, `twoLevelSchwarzPinv` agrees with
`twoLevelSchwarzInv`. -/
theorem twoLevelSchwarzPinv_eq_twoLevelSchwarzInv {ι P₀ V : Type*} [Fintype ι] [Fintype P₀]
    [DecidableEq P₀] [Fintype V] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (R : ∀ i, Matrix (m i) V ℝ) {R_0 : Matrix P₀ V ℝ} {A : Matrix V V ℝ} (hA : A.PosDef)
    (hR₀ : Function.Injective R_0ᵀ.mulVec) :
    twoLevelSchwarzPinv R R_0 A = twoLevelSchwarzInv R R_0 A := by
  rw [twoLevelSchwarzPinv_def, twoLevelSchwarzInv_def, coarseSchwarzPinv_eq_coarseSchwarzInv hA hR₀]

/-- Under `A.PosDef` and full row rank of `R_0`, `twoLevelSymmPinv` agrees with
`Matrix.additiveSchwarzSymmMatrix`. -/
theorem twoLevelSymmPinv_eq_additiveSchwarzSymmMatrix.{u, v, w} {ι : Type v} {P₀ : Type u}
    {V : Type w} [Fintype ι] [Fintype P₀] [DecidableEq P₀] [Fintype V] [DecidableEq V]
    {m : ι → Type u} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (R : ∀ i, Matrix (m i) V ℝ)
    {R_0 : Matrix P₀ V ℝ} {A : Matrix V V ℝ} (hA : A.PosDef)
    (hR₀ : Function.Injective R_0ᵀ.mulVec) :
    twoLevelSymmPinv R R_0 A =
      Matrix.additiveSchwarzSymmMatrix (twoLevelRestrict R R_0)
        (fun k ↦ twoLevelRestrict R R_0 k * A * (twoLevelRestrict R R_0 k)ᵀ) A := by
  rw [twoLevelSymmPinv_def, twoLevelSchwarzPinv_eq_twoLevelSchwarzInv R hA hR₀,
    twoLevelSchwarzInv_eq_additiveSchwarzPrecondInv, Matrix.additiveSchwarzSymmMatrix_def]

private lemma isSymm_sqrt_cond {V : Type*} [Fintype V] (A : Matrix V V ℝ) :
    (by classical exact (CFC.sqrt A).IsSymm) := by
  classical
  exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.isSymm

private lemma sqrt_mul_coarseSchwarzPinv_mul_sqrt_eq_euclidProj {P₀ V : Type*} [Fintype P₀]
    [Fintype V] [DecidableEq V] (R_0 : Matrix P₀ V ℝ) {A : Matrix V V ℝ} (hA : A.PosDef) :
    CFC.sqrt A * coarseSchwarzPinv R_0 A * CFC.sqrt A =
      euclidSubspaceProjMat (LinearMap.range (CFC.sqrt A * R_0ᵀ).mulVecLin) := by
  have htr : (CFC.sqrt A)ᵀ = CFC.sqrt A := (isSymm_sqrt_cond A).eq
  have hC : (CFC.sqrt A * R_0ᵀ)ᴴ = R_0 * CFC.sqrt A := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose, htr]
  have hgram : (CFC.sqrt A * R_0ᵀ)ᴴ * (CFC.sqrt A * R_0ᵀ) = R_0 * A * R_0ᵀ := by
    rw [hC, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt A) (CFC.sqrt A),
      CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg, Matrix.mul_assoc]
  have h1 : CFC.sqrt A * coarseSchwarzPinv R_0 A * CFC.sqrt A =
      (CFC.sqrt A * R_0ᵀ) * ((CFC.sqrt A * R_0ᵀ)ᴴ * (CFC.sqrt A * R_0ᵀ)).pinv *
        (CFC.sqrt A * R_0ᵀ)ᴴ := by
    rw [coarseSchwarzPinv_def, hgram, hC]; simp only [Matrix.mul_assoc]
  rw [h1, Matrix.mul_pinv_conjTranspose_mul_self_mul_conjTranspose, ← Matrix.rangeProjector_def,
    rangeProjector_eq_euclidSubspaceProjMat]

private lemma conj_sqrt_inv_eq {V : Type*} [Fintype V] {A M N : Matrix V V ℝ} (hA : A.PosDef)
    (h : (by classical exact CFC.sqrt A * M * CFC.sqrt A = CFC.sqrt A * N * CFC.sqrt A)) :
    M = N := by
  classical
  have hS : IsUnit (CFC.sqrt A).det :=
    (isUnit_iff_isUnit_det _).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A)
  have hstep : ∀ X : Matrix V V ℝ,
      (CFC.sqrt A)⁻¹ * (CFC.sqrt A * X * CFC.sqrt A) * (CFC.sqrt A)⁻¹ = X := fun X ↦ by
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hS, Matrix.mul_one]
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hS, Matrix.one_mul]
  rw [← hstep M, ← hstep N, h]

/-- **Basis invariance of the coarse correction**: for `A.PosDef` and any coarse restriction matrix
`R_0 : Matrix P₀ V ℝ`, extracting a basis of `range R_0ᵀ.mulVecLin` gives a full-row-rank matrix
`Q_0 : Matrix (Fin d₀) V ℝ` with the same prolongation range, `coarseSchwarzPinv R_0 A =
coarseSchwarzInv Q_0 A`, and `twoLevelSchwarzPinv R R_0 A = twoLevelSchwarzInv R Q_0 A`. -/
theorem exists_fullRowRank_coarseBasis {ι P₀ V : Type*} [Fintype ι] [Fintype P₀] [Fintype V]
    {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (R : ∀ i, Matrix (m i) V ℝ)
    (R_0 : Matrix P₀ V ℝ) {A : Matrix V V ℝ} (hA : A.PosDef) :
    ∃ (d₀ : ℕ) (Q_0 : Matrix (Fin d₀) V ℝ),
      Function.Injective Q_0ᵀ.mulVec ∧
        LinearMap.range Q_0ᵀ.mulVecLin = LinearMap.range R_0ᵀ.mulVecLin ∧
        coarseSchwarzPinv R_0 A = coarseSchwarzInv Q_0 A ∧
        twoLevelSchwarzPinv R R_0 A = twoLevelSchwarzInv R Q_0 A := by
  classical
  let W := LinearMap.range R_0ᵀ.mulVecLin; let d₀ := Module.finrank ℝ W
  let b₀ : Module.Basis (Fin d₀) ℝ W := Module.finBasis ℝ W
  let Q_0 : Matrix (Fin d₀) V ℝ := Matrix.of fun r v ↦ (b₀ r).1 v
  have hQ_mulVec : ∀ c : Fin d₀ → ℝ, Q_0ᵀ *ᵥ c = ∑ r : Fin d₀, c r • (b₀ r).1 := fun c ↦ by
    ext v; simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.transpose_apply, Q_0, Matrix.of_apply]
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  have hQ_inj : Function.Injective Q_0ᵀ.mulVec := by
    intro c₁ c₂ hc; have hsub : Q_0ᵀ *ᵥ (c₁ - c₂) = 0 := by rw [Matrix.mulVec_sub, hc, sub_self]
    rw [hQ_mulVec] at hsub
    have hsubW : (∑ r : Fin d₀, (c₁ r - c₂ r) • b₀ r) = 0 := Subtype.ext (by
      simpa only [ZeroMemClass.coe_zero, Submodule.coe_sum, SetLike.val_smul, Pi.sub_apply]
        using hsub)
    ext r; exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp b₀.linearIndependent _ hsubW r)
  have hQ_range : LinearMap.range Q_0ᵀ.mulVecLin = W := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨c, rfl⟩; rw [Matrix.mulVecLin_apply, hQ_mulVec]
      exact Submodule.sum_mem W fun r _ ↦ Submodule.smul_mem W _ (b₀ r).2
    · intro x hx; let w : W := ⟨x, hx⟩; refine ⟨fun r ↦ b₀.repr w r, ?_⟩
      rw [Matrix.mulVecLin_apply, hQ_mulVec]
      simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val (b₀.sum_repr w)
  have hrange_sqrt : LinearMap.range (CFC.sqrt A * Q_0ᵀ).mulVecLin =
      LinearMap.range (CFC.sqrt A * R_0ᵀ).mulVecLin := by
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp, hQ_range,
      ← LinearMap.range_comp, ← Matrix.mulVecLin_mul]
  have hcoarse_pinv : coarseSchwarzPinv R_0 A = coarseSchwarzPinv Q_0 A :=
    conj_sqrt_inv_eq hA (by
      rw [sqrt_mul_coarseSchwarzPinv_mul_sqrt_eq_euclidProj R_0 hA,
        sqrt_mul_coarseSchwarzPinv_mul_sqrt_eq_euclidProj Q_0 hA, hrange_sqrt])
  refine ⟨d₀, Q_0, hQ_inj, hQ_range, ?_, ?_⟩
  · rw [hcoarse_pinv, coarseSchwarzPinv_eq_coarseSchwarzInv hA hQ_inj]
  · rw [twoLevelSchwarzPinv_def, twoLevelSchwarzInv_def, hcoarse_pinv,
      coarseSchwarzPinv_eq_coarseSchwarzInv hA hQ_inj]

end SubspaceIntrinsicSchwarz

/-! ### 3. Two-Level Additive Schwarz Condition-Number Lemma -/

section ConditionNumberLemma

/-- Subspace-intrinsic two-level additive Schwarz spectral condition-number bound
`κ ≤ (k_c + 1) C_0^2` and generalized eigenvalue enclosure `[C_0^{-2}, k_c + 1]`. -/
def TwoLevelSchwarzBound {ι P₀ V : Type*} [Fintype ι] [Fintype P₀] [Fintype V] [DecidableEq V]
    {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (R : ∀ i, Matrix (m i) V ℝ)
    (R_0 : Matrix P₀ V ℝ) (A : Matrix V V ℝ) (V_loc : ι → Finset V) (C0_sq : ℝ) : Prop :=
  (∃ hSymm : (twoLevelSymmPinv R R_0 A).PosDef,
    hSymm.spectralCond ≤ ((subdomainChromaticNumber A V_loc : ℝ) + 1) * C0_sq) ∧
  (∀ (μ : ℝ) (x : V → ℝ), x ≠ 0 →
    (twoLevelSchwarzPinv R R_0 A * A) *ᵥ x = μ • x →
      μ ∈ Set.Icc (C0_sq⁻¹) ((subdomainChromaticNumber A V_loc : ℝ) + 1))

/-- Definitional expansion of `TwoLevelSchwarzBound`. -/
theorem twoLevelSchwarzBound_def {ι P₀ V : Type*} [Fintype ι] [Fintype P₀] [Fintype V]
    [DecidableEq V] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (R : ∀ i, Matrix (m i) V ℝ) (R_0 : Matrix P₀ V ℝ) (A : Matrix V V ℝ)
    (V_loc : ι → Finset V) (C0_sq : ℝ) :
    TwoLevelSchwarzBound R R_0 A V_loc C0_sq ↔
      (∃ hSymm : (twoLevelSymmPinv R R_0 A).PosDef,
        hSymm.spectralCond ≤ ((subdomainChromaticNumber A V_loc : ℝ) + 1) * C0_sq) ∧
      (∀ (μ : ℝ) (x : V → ℝ), x ≠ 0 →
        (twoLevelSchwarzPinv R R_0 A * A) *ᵥ x = μ • x →
          μ ∈ Set.Icc (C0_sq⁻¹) ((subdomainChromaticNumber A V_loc : ℝ) + 1)) := Iff.rfl

/-- Characterization of `TwoLevelSchwarzBound`. -/
@[simp, grind =]
theorem twoLevelSchwarzBound_iff {ι P₀ V : Type*} [Fintype ι] [Fintype P₀] [Fintype V]
    [DecidableEq V] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (R : ∀ i, Matrix (m i) V ℝ) (R_0 : Matrix P₀ V ℝ) (A : Matrix V V ℝ)
    (V_loc : ι → Finset V) (C0_sq : ℝ) :
    TwoLevelSchwarzBound R R_0 A V_loc C0_sq ↔
      (∃ hSymm : (twoLevelSymmPinv R R_0 A).PosDef,
        hSymm.spectralCond ≤ ((subdomainChromaticNumber A V_loc : ℝ) + 1) * C0_sq) ∧
      (∀ (μ : ℝ) (x : V → ℝ), x ≠ 0 →
        (twoLevelSchwarzPinv R R_0 A * A) *ᵥ x = μ • x →
          μ ∈ Set.Icc (C0_sq⁻¹) ((subdomainChromaticNumber A V_loc : ℝ) + 1)) := Iff.rfl

/-- Two-level additive Schwarz spectral condition-number bound `κ ≤ (k_c + 1) C_0^2` and
spectrum enclosure `[C_0^{-2}, k_c + 1]` for `twoLevelSchwarzInv`. -/
def TwoLevelSchwarzInvBound {ι P₀ V : Type*} [Fintype ι] [Fintype P₀] [DecidableEq P₀]
    [Fintype V] [DecidableEq V] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (R : ∀ i, Matrix (m i) V ℝ) (R_0 : Matrix P₀ V ℝ) (A : Matrix V V ℝ)
    (V_loc : ι → Finset V) (C0_sq : ℝ) : Prop :=
  (∃ hSymm : (CFC.sqrt A * twoLevelSchwarzInv R R_0 A * CFC.sqrt A).PosDef,
    hSymm.spectralCond ≤ ((subdomainChromaticNumber A V_loc : ℝ) + 1) * C0_sq) ∧
  (∀ μ ∈ spectrum ℝ (twoLevelSchwarzInv R R_0 A * A),
    μ ∈ Set.Icc (C0_sq⁻¹) ((subdomainChromaticNumber A V_loc : ℝ) + 1))

/-- Definitional expansion of `TwoLevelSchwarzInvBound`. -/
theorem twoLevelSchwarzInvBound_def {ι P₀ V : Type*} [Fintype ι] [Fintype P₀] [DecidableEq P₀]
    [Fintype V] [DecidableEq V] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (R : ∀ i, Matrix (m i) V ℝ) (R_0 : Matrix P₀ V ℝ) (A : Matrix V V ℝ)
    (V_loc : ι → Finset V) (C0_sq : ℝ) :
    TwoLevelSchwarzInvBound R R_0 A V_loc C0_sq ↔
      (∃ hSymm : (CFC.sqrt A * twoLevelSchwarzInv R R_0 A * CFC.sqrt A).PosDef,
        hSymm.spectralCond ≤ ((subdomainChromaticNumber A V_loc : ℝ) + 1) * C0_sq) ∧
      (∀ μ ∈ spectrum ℝ (twoLevelSchwarzInv R R_0 A * A),
        μ ∈ Set.Icc (C0_sq⁻¹) ((subdomainChromaticNumber A V_loc : ℝ) + 1)) := Iff.rfl

/-- Characterization of `TwoLevelSchwarzInvBound`. -/
@[simp, grind =]
theorem twoLevelSchwarzInvBound_iff {ι P₀ V : Type*} [Fintype ι] [Fintype P₀] [DecidableEq P₀]
    [Fintype V] [DecidableEq V] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (R : ∀ i, Matrix (m i) V ℝ) (R_0 : Matrix P₀ V ℝ) (A : Matrix V V ℝ)
    (V_loc : ι → Finset V) (C0_sq : ℝ) :
    TwoLevelSchwarzInvBound R R_0 A V_loc C0_sq ↔
      (∃ hSymm : (CFC.sqrt A * twoLevelSchwarzInv R R_0 A * CFC.sqrt A).PosDef,
        hSymm.spectralCond ≤ ((subdomainChromaticNumber A V_loc : ℝ) + 1) * C0_sq) ∧
      (∀ μ ∈ spectrum ℝ (twoLevelSchwarzInv R R_0 A * A),
        μ ∈ Set.Icc (C0_sq⁻¹) ((subdomainChromaticNumber A V_loc : ℝ) + 1)) := Iff.rfl

private lemma twoLevel_stable_decomp_of_local_proj {ι V : Type*} [Fintype ι] [Fintype V]
    [DecidableEq V] [Nonempty V] {p : ι → Type*} [∀ i, Fintype (p i)]
    {A : Matrix V V ℝ} (hA_dd : IsSymmDiagDominant A) (hA : A.PosDef)
    {part : ι → Finset V} (hpart : IsVertexPartition part) {δ : ℕ} (hδ : 1 ≤ δ)
    {S : ∀ i, Submodule ℝ (↥(localFinset A part δ i) → ℝ)} {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i)
    {Z : ∀ i, Matrix ↥(localFinset A part δ i) (p i) ℝ}
    (hZ : ∀ i, LinearMap.range (Z i).mulVecLin = S i)
    (P_loc : ∀ i, Matrix ↥(localFinset A part δ i) ↥(localFinset A part δ i) ℝ)
    (hP_mem : ∀ i u, P_loc i *ᵥ u ∈ S i)
    (hP_err : ∀ i u,
      Matrix.qNormSq
          (pouDiag (localFinset A part δ) i * localMatrix A (localFinset A part δ i) *
            pouDiag (localFinset A part δ) i)
          (u - P_loc i *ᵥ u) ≤
        τ i * Matrix.qNormSq (correctedLocalMatrix A part δ i) u)
    {P₀ : Type*} [Fintype P₀] {Q_0 : Matrix P₀ V ℝ}
    (hQ_range : LinearMap.range Q_0ᵀ.mulVecLin =
      LinearMap.range (coarseRestriction (fun i ↦ restrictMat (localFinset A part δ i))
        (pouDiag (localFinset A part δ)) Z)ᵀ.mulVecLin)
    (u : V → ℝ) :
    let V_loc := localFinset A part δ
    let R := fun i ↦ restrictMat (V_loc i)
    ∃ (c_0 : P₀ → ℝ) (v_i : ∀ i : ι, ↥(V_loc i) → ℝ),
      u = Q_0ᵀ *ᵥ c_0 + ∑ i : ι, (R i)ᵀ *ᵥ v_i i ∧
        dotProduct c_0 ((Q_0 * A * Q_0ᵀ) *ᵥ c_0) +
            ∑ i : ι, dotProduct (v_i i) ((R i * A * (R i)ᵀ) *ᵥ v_i i) ≤
          twoLevelC0Sq A V_loc hpart.univ_nonempty τ * dotProduct u (A *ᵥ u) := by
  classical
  intro V_loc R
  let D := pouDiag V_loc; let R_0 := coarseRestriction R D Z
  let k_c := subdomainChromaticNumber A V_loc; let k_m := maxCoverMult V_loc
  let τ_max := Finset.univ.sup' hpart.univ_nonempty τ
  have hcov := hpart.exists_mem_localFinset A δ; have hPoU := isAlgebraicPoU_pouDiag hcov
  have hZ_spec : ∀ i, ∃ c_i : p i → ℝ, Z i *ᵥ c_i = P_loc i *ᵥ (R i *ᵥ u) := fun i ↦ by
    have hmem : P_loc i *ᵥ (R i *ᵥ u) ∈ LinearMap.range (Z i).mulVecLin :=
      (hZ i).symm ▸ hP_mem i (R i *ᵥ u)
    exact hmem
  let c : (Σ i, p i) → ℝ := fun iv ↦ (hZ_spec iv.1).choose iv.2
  have hc : ∀ i, Z i *ᵥ (fun r ↦ c ⟨i, r⟩) = P_loc i *ᵥ (R i *ᵥ u) := fun i ↦
    (hZ_spec i).choose_spec
  let w_0 : V → ℝ := R_0ᵀ *ᵥ c
  have hw₀_sum : w_0 = ∑ i : ι, (R i)ᵀ *ᵥ (D i *ᵥ (P_loc i *ᵥ (R i *ᵥ u))) := by
    dsimp [w_0, R_0]; rw [transpose_coarseRestriction_mulVec]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hc i]
  obtain ⟨c_0, hc_0⟩ : w_0 ∈ LinearMap.range Q_0ᵀ.mulVecLin := hQ_range ▸ ⟨c, rfl⟩
  have hc_0' : Q_0ᵀ *ᵥ c_0 = w_0 := hc_0
  let v_i : ∀ i : ι, ↥(V_loc i) → ℝ := fun i ↦ D i *ᵥ (R i *ᵥ u - P_loc i *ᵥ (R i *ᵥ u))
  have hdecomp : u = Q_0ᵀ *ᵥ c_0 + ∑ i : ι, (R i)ᵀ *ᵥ v_i i := by
    rw [hc_0', hw₀_sum]
    have hadd : ∑ i : ι, (R i)ᵀ *ᵥ (D i *ᵥ (P_loc i *ᵥ (R i *ᵥ u))) +
        ∑ i : ι, (R i)ᵀ *ᵥ v_i i = ∑ i : ι, (R i)ᵀ *ᵥ (D i *ᵥ (R i *ᵥ u)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [v_i]; rw [← Matrix.mulVec_add, ← Matrix.mulVec_add, add_sub_cancel]
    rw [hadd, hPoU.sum_mulVec]
  have hvi_qnorm : ∀ i : ι,
      dotProduct (v_i i) ((R i * A * (R i)ᵀ) *ᵥ v_i i) =
        Matrix.qNormSq (D i * localMatrix A (V_loc i) * D i)
          (R i *ᵥ u - P_loc i *ᵥ (R i *ᵥ u)) := fun i ↦ by
    set w := R i *ᵥ u - P_loc i *ᵥ (R i *ᵥ u)
    change dotProduct (D i *ᵥ w) ((R i * A * (R i)ᵀ) *ᵥ (D i *ᵥ w)) =
      Matrix.qNormSq (D i * localMatrix A (V_loc i) * D i) w
    rw [Matrix.qNormSq_def, Matrix.qInner_def, ← localMatrix_def, dotProduct_comm (D i *ᵥ w),
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_pouDiag V_loc i).eq,
      dotProduct_comm _ w, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hτ_max_pos : 0 < τ_max := by
    obtain ⟨i₀, _⟩ := hpart.univ_nonempty
    exact lt_of_lt_of_le (hτ i₀) (Finset.le_sup' τ (Finset.mem_univ i₀))
  have hsum_vi : ∑ i : ι, dotProduct (v_i i) ((R i * A * (R i)ᵀ) *ᵥ v_i i) ≤
      τ_max * ((k_m : ℝ) * dotProduct u (A *ᵥ u)) := by
    calc ∑ i : ι, dotProduct (v_i i) ((R i * A * (R i)ᵀ) *ᵥ v_i i)
        = ∑ i : ι, Matrix.qNormSq (D i * localMatrix A (V_loc i) * D i)
            (R i *ᵥ u - P_loc i *ᵥ (R i *ᵥ u)) := Finset.sum_congr rfl fun i _ ↦ hvi_qnorm i
      _ ≤ ∑ i : ι, τ i * Matrix.qNormSq (correctedLocalMatrix A part δ i) (R i *ᵥ u) :=
          Finset.sum_le_sum fun i _ ↦ hP_err i (R i *ᵥ u)
      _ ≤ ∑ i : ι, τ_max * Matrix.qNormSq (correctedLocalMatrix A part δ i) (R i *ᵥ u) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
            (Finset.le_sup' τ (Finset.mem_univ i))
            (Matrix.qNormSq_nonneg (posSemidef_correctedLocalMatrix hA_dd hδ i) _)
      _ = τ_max * ∑ i : ι, Matrix.qNormSq (correctedLocalMatrix A part δ i) (R i *ᵥ u) := by
          rw [Finset.mul_sum]
      _ ≤ τ_max * ((k_m : ℝ) * dotProduct u (A *ᵥ u)) := by
          refine mul_le_mul_of_nonneg_left ?_ hτ_max_pos.le
          simpa only [Matrix.qNormSq_def, Matrix.qInner_def] using
            sum_correctedLocalMatrix_dotProduct_le_maxCoverMult hA_dd hδ u
  obtain ⟨color, horth⟩ := exists_coloring_subdomainChromaticNumber hA.isHermitian.isSymm V_loc
  have hR_sum_energy :
      Matrix.qNormSq A (∑ i : ι, (R i)ᵀ *ᵥ v_i i) ≤
        (k_c : ℝ) * ∑ i : ι, dotProduct (v_i i) ((R i * A * (R i)ᵀ) *ᵥ v_i i) := by
    have h1 := Matrix.energy_sum_le_of_coloring (a := Matrix.toBilin' A)
      (R := fun i ↦ (R i)ᵀ.mulVecLin)
      (fun x y ↦ by simpa [Matrix.toBilin'_apply'] using
        (hA.isHermitian.isSymm.dotProduct_mulVec_comm (x := x) (y := y)))
      (fun x ↦ by simpa [Matrix.toBilin'_apply'] using hA.posSemidef.dotProduct_mulVec_nonneg x)
      color (fun i j hcol hij wi wj ↦ by
        simp only [Matrix.toBilin'_apply', Matrix.mulVecLin_apply]; dsimp only [R]
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.transpose_transpose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          horth i j hcol hij, Matrix.zero_mulVec, zero_dotProduct])
      v_i
    simp only [Matrix.toBilin'_apply', Matrix.mulVecLin_apply] at h1
    have hdiag : ∀ i : ι, dotProduct ((R i)ᵀ *ᵥ v_i i) (A *ᵥ ((R i)ᵀ *ᵥ v_i i)) =
        dotProduct (v_i i) ((R i * A * (R i)ᵀ) *ᵥ v_i i) := fun i ↦ by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose, dotProduct_comm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    simpa only [Matrix.qNormSq_def, Matrix.qInner_def, hdiag] using h1
  have hw0_eq : w_0 = u + -(∑ i : ι, (R i)ᵀ *ᵥ v_i i) := by
    have hsub : u - ∑ i : ι, (R i)ᵀ *ᵥ v_i i = w_0 := by
      rw [sub_eq_iff_eq_add, ← hc_0']; exact hdecomp
    rw [← hsub, sub_eq_add_neg]
  have hw0_energy : dotProduct c_0 ((Q_0 * A * Q_0ᵀ) *ᵥ c_0) ≤
      2 * dotProduct u (A *ᵥ u) +
        2 * (k_c : ℝ) * ∑ i : ι, dotProduct (v_i i) ((R i * A * (R i)ᵀ) *ᵥ v_i i) := by
    have hq_lhs : dotProduct c_0 ((Q_0 * A * Q_0ᵀ) *ᵥ c_0) = Matrix.qNormSq A w_0 := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hc_0', ← Matrix.qInner_def, ← Matrix.qNormSq_def]
    have hpara := Matrix.qNormSq_add_le_two_mul hA.posSemidef u (-(∑ i : ι, (R i)ᵀ *ᵥ v_i i))
    rw [← hw0_eq, Matrix.qNormSq_neg] at hpara
    simp only [Matrix.qNormSq_def, Matrix.qInner_def] at hpara hR_sum_energy
    rw [hq_lhs, Matrix.qNormSq_def, Matrix.qInner_def]; linarith [hpara, hR_sum_energy]
  refine ⟨c_0, v_i, hdecomp, ?_⟩
  have hstep2 := mul_le_mul_of_nonneg_left hsum_vi (show 0 ≤ 2 * (k_c : ℝ) + 1 by positivity)
  have hcomb : 2 * dotProduct u (A *ᵥ u) +
      (2 * (k_c : ℝ) + 1) * (τ_max * ((k_m : ℝ) * dotProduct u (A *ᵥ u))) =
      twoLevelC0Sq A V_loc hpart.univ_nonempty τ * dotProduct u (A *ᵥ u) := by
    rw [twoLevelC0Sq_def]; ring
  linarith

/-- Transfer `TwoLevelSchwarzBound` on `twoLevelSchwarzPinv` to `TwoLevelSchwarzInvBound` on
`twoLevelSchwarzInv` when `A` is positive definite and `R_0` has full row rank. -/
theorem twoLevelSchwarzInv_cond_of_pinv {ι P₀ V : Type*} [Fintype ι] [Fintype P₀]
    [DecidableEq P₀] [Fintype V] [DecidableEq V] {m : ι → Type*} [∀ i, Fintype (m i)]
    [∀ i, DecidableEq (m i)] (R : ∀ i, Matrix (m i) V ℝ) (R_0 : Matrix P₀ V ℝ)
    {A : Matrix V V ℝ} (hA : A.PosDef) (hR₀ : Function.Injective R_0ᵀ.mulVec)
    (V_loc : ι → Finset V) (C0_sq : ℝ) (hpinv : TwoLevelSchwarzBound R R_0 A V_loc C0_sq) :
    TwoLevelSchwarzInvBound R R_0 A V_loc C0_sq := by
  classical
  have heq : CFC.sqrt A * twoLevelSchwarzInv R R_0 A * CFC.sqrt A = twoLevelSymmPinv R R_0 A := by
    rw [twoLevelSymmPinv_def, twoLevelSchwarzPinv_eq_twoLevelSchwarzInv R hA hR₀]
  have hmul : twoLevelSchwarzInv R R_0 A * A = twoLevelSchwarzPinv R R_0 A * A := by
    rw [twoLevelSchwarzPinv_eq_twoLevelSchwarzInv R hA hR₀]
  obtain ⟨⟨hSymmP, hcond⟩, heig⟩ := hpinv
  refine ⟨⟨heq ▸ hSymmP, by simpa only [heq] using hcond⟩, fun μ hμ ↦ ?_⟩
  rw [hmul] at hμ
  obtain ⟨x, hx, hAx⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  exact heig μ x hx hAx

/-- **Two-level additive Schwarz condition-number lemma (general local projector family)**
without requiring full row rank of $R_0$. -/
theorem spectralCond_twoLevelSchwarz_le_of_local_proj {ι V : Type*} [Fintype ι] [Fintype V]
    [DecidableEq V] [Nonempty V] {p : ι → Type*} [∀ i, Fintype (p i)]
    {A : Matrix V V ℝ} (hA_dd : IsSymmDiagDominant A) (hA : A.PosDef)
    {part : ι → Finset V} (hpart : IsVertexPartition part) {δ : ℕ} (hδ : 1 ≤ δ)
    {S : ∀ i, Submodule ℝ (↥(localFinset A part δ i) → ℝ)} {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i)
    {Z : ∀ i, Matrix ↥(localFinset A part δ i) (p i) ℝ}
    (hZ : ∀ i, LinearMap.range (Z i).mulVecLin = S i)
    (P_loc : ∀ i, Matrix ↥(localFinset A part δ i) ↥(localFinset A part δ i) ℝ)
    (hP_mem : ∀ i u, P_loc i *ᵥ u ∈ S i)
    (hP_err : ∀ i u,
      Matrix.qNormSq
          (pouDiag (localFinset A part δ) i * localMatrix A (localFinset A part δ i) *
            pouDiag (localFinset A part δ) i)
          (u - P_loc i *ᵥ u) ≤
        τ i * Matrix.qNormSq (correctedLocalMatrix A part δ i) u) :
    TwoLevelSchwarzBound (fun i ↦ restrictMat (localFinset A part δ i))
      (coarseRestriction (fun i ↦ restrictMat (localFinset A part δ i))
        (pouDiag (localFinset A part δ)) Z)
      A (localFinset A part δ) (twoLevelC0Sq A (localFinset A part δ) hpart.univ_nonempty τ) := by
  classical
  let V_loc := localFinset A part δ; let R := fun i ↦ restrictMat (V_loc i)
  let R_0 := coarseRestriction R (pouDiag V_loc) Z
  let C0_sq := twoLevelC0Sq A V_loc hpart.univ_nonempty τ
  obtain ⟨d₀, Q_0, hQ_inj, hQ_range, _, hpinv_eq⟩ := exists_fullRowRank_coarseBasis R R_0 hA
  let Q_0' : Matrix (ULift (Fin d₀)) V ℝ := Matrix.of fun r v ↦ Q_0 r.down v
  have hQ'_mulVec : ∀ c : ULift (Fin d₀) → ℝ, Q_0'ᵀ *ᵥ c = Q_0ᵀ *ᵥ (fun r : Fin d₀ ↦ c ⟨r⟩) :=
    fun c ↦ by
      ext v; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Q_0', Matrix.of_apply]
      exact Equiv.ulift.sum_comp (fun r : Fin d₀ ↦ Q_0ᵀ v r * c ⟨r⟩)
  have hQ'_inj : Function.Injective Q_0'ᵀ.mulVec := fun c₁ c₂ hc ↦ by
    rw [hQ'_mulVec, hQ'_mulVec] at hc; ext ⟨r⟩; exact congrFun (hQ_inj hc) r
  have hQ'_range : LinearMap.range Q_0'ᵀ.mulVecLin = LinearMap.range Q_0ᵀ.mulVecLin := by
    ext x; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, hQ'_mulVec]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨fun r ↦ c ⟨r⟩, hc⟩, fun ⟨c, hc⟩ ↦ ⟨fun r ↦ c r.down, hc⟩⟩
  have hQ_all_inj : ∀ k : Option ι, Function.Injective (twoLevelRestrict R Q_0' k)ᵀ.mulVec
    | none => hQ'_inj
    | some i => restrictMat_transpose_mulVec_injective (V_loc i)
  have hC0_sq_pos : 0 < C0_sq := by
    obtain ⟨i₀, _⟩ := hpart.univ_nonempty
    have hτ_pos : 0 < Finset.univ.sup' hpart.univ_nonempty τ :=
      lt_of_lt_of_le (hτ i₀) (Finset.le_sup' τ (Finset.mem_univ i₀))
    dsimp only [C0_sq]; rw [twoLevelC0Sq_def]; positivity
  let C0 : ℝ := Real.sqrt C0_sq; have hC0_pos : 0 < C0 := Real.sqrt_pos.mpr hC0_sq_pos
  have hC0_sq_eq : C0 ^ 2 = C0_sq := Real.sq_sqrt hC0_sq_pos.le
  obtain ⟨color, horth⟩ := exists_coloring_subdomainChromaticNumber hA.isHermitian.isSymm V_loc
  have hstab : ∀ u : V → ℝ,
      ∃ x_k : ∀ k : Option ι, TwoLevelIdx (ULift (Fin d₀)) (fun i ↦ ↥(V_loc i)) k → ℝ,
        u = ∑ k : Option ι, (twoLevelRestrict R Q_0' k)ᵀ *ᵥ x_k k ∧
          ∑ k : Option ι, dotProduct (x_k k)
            ((twoLevelRestrict R Q_0' k * A * (twoLevelRestrict R Q_0' k)ᵀ) *ᵥ x_k k) ≤
            C0 ^ 2 * dotProduct u (A *ᵥ u) := fun u ↦ by
    obtain ⟨c_0, v_i, hdec, hbound⟩ := twoLevel_stable_decomp_of_local_proj hA_dd hA hpart hδ hτ
      hZ P_loc hP_mem hP_err (hQ'_range.trans hQ_range) u
    let x_k : ∀ k : Option ι, TwoLevelIdx (ULift (Fin d₀)) (fun i ↦ ↥(V_loc i)) k → ℝ
      | none => c_0
      | some i => v_i i
    exact ⟨x_k, by rw [Fintype.sum_option]; exact hdec,
      by rw [Fintype.sum_option, hC0_sq_eq]; exact hbound⟩
  have hgal := Matrix.spectralCond_additiveSchwarzSymmMatrix_galerkin_le_of_twoLevel_coloring
    hA hQ_all_inj hC0_pos hstab color fun i j hcol hij ↦ by
      rw [twoLevelRestrict_some, twoLevelRestrict_some]; exact horth i j hcol hij
  rcases hgal with ⟨_, ⟨hSymm_gal, hcond_gal⟩, heig_gal⟩
  have hrange_eq : LinearMap.range (CFC.sqrt A * Q_0ᵀ).mulVecLin =
      LinearMap.range (CFC.sqrt A * Q_0'ᵀ).mulVecLin := by
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp, ← hQ'_range,
      ← LinearMap.range_comp, ← Matrix.mulVecLin_mul]
  have hcoarse_inv_eq : coarseSchwarzInv Q_0 A = coarseSchwarzInv Q_0' A := by
    have h1 : coarseSchwarzPinv Q_0 A = coarseSchwarzPinv Q_0' A := conj_sqrt_inv_eq hA (by
      rw [sqrt_mul_coarseSchwarzPinv_mul_sqrt_eq_euclidProj Q_0 hA,
        sqrt_mul_coarseSchwarzPinv_mul_sqrt_eq_euclidProj Q_0' hA, hrange_eq])
    rw [← coarseSchwarzPinv_eq_coarseSchwarzInv hA hQ_inj,
      ← coarseSchwarzPinv_eq_coarseSchwarzInv hA hQ'_inj, h1]
  have hpinv_eq' : twoLevelSchwarzPinv R R_0 A = twoLevelSchwarzInv R Q_0' A := by
    rw [hpinv_eq, twoLevelSchwarzInv_def, twoLevelSchwarzInv_def, hcoarse_inv_eq]
  have hsymm_eq : twoLevelSymmPinv R R_0 A =
      Matrix.additiveSchwarzSymmMatrix (twoLevelRestrict R Q_0')
        (fun k ↦ twoLevelRestrict R Q_0' k * A * (twoLevelRestrict R Q_0' k)ᵀ) A := by
    rw [twoLevelSymmPinv_def, hpinv_eq', twoLevelSchwarzInv_eq_additiveSchwarzPrecondInv,
      Matrix.additiveSchwarzSymmMatrix_def]
  have hmul_eq : twoLevelSchwarzPinv R R_0 A * A =
      Matrix.additiveSchwarzMatrix (twoLevelRestrict R Q_0')
        (fun k ↦ twoLevelRestrict R Q_0' k * A * (twoLevelRestrict R Q_0' k)ᵀ) A := by
    rw [hpinv_eq', twoLevelSchwarzInv_mul_eq_additiveSchwarzMatrix]
  have hSymm : (twoLevelSymmPinv R R_0 A).PosDef := hsymm_eq ▸ hSymm_gal
  have hinv_sq : C0⁻¹ ^ 2 = C0_sq⁻¹ := by rw [inv_pow, hC0_sq_eq]
  refine ⟨⟨hSymm, ?_⟩, fun μ x hx heig ↦ ?_⟩
  · exact (by simpa only [hsymm_eq] using hcond_gal :
      hSymm.spectralCond ≤ C0 ^ 2 * _).trans_eq (by rw [hC0_sq_eq, mul_comm])
  · rw [hmul_eq] at heig; simpa only [hinv_sq] using heig_gal μ x hx heig

/-- **Two-level additive Schwarz condition-number lemma for Euclidean subspace projectors**. -/
theorem spectralCond_twoLevelSchwarz_le_of_euclidProj {ι V : Type*} [Fintype ι] [Fintype V]
    [DecidableEq V] [Nonempty V] {p : ι → Type*} [∀ i, Fintype (p i)]
    {A : Matrix V V ℝ} (hA_dd : IsSymmDiagDominant A) (hA : A.PosDef)
    {part : ι → Finset V} (hpart : IsVertexPartition part) {δ : ℕ} (hδ : 1 ≤ δ)
    {S : ∀ i, Submodule ℝ (↥(localFinset A part δ i) → ℝ)} {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i)
    {Z : ∀ i, Matrix ↥(localFinset A part δ i) (p i) ℝ}
    (hZ : ∀ i, LinearMap.range (Z i).mulVecLin = S i)
    (hEuclid : ∀ i u,
      Matrix.qNormSq
          (pouDiag (localFinset A part δ) i * localMatrix A (localFinset A part δ i) *
            pouDiag (localFinset A part δ) i)
          (u - euclidSubspaceProjMat (S i) *ᵥ u) ≤
        τ i * Matrix.qNormSq (correctedLocalMatrix A part δ i) u) :
    TwoLevelSchwarzBound (fun i ↦ restrictMat (localFinset A part δ i))
      (coarseRestriction (fun i ↦ restrictMat (localFinset A part δ i))
        (pouDiag (localFinset A part δ)) Z)
      A (localFinset A part δ) (twoLevelC0Sq A (localFinset A part δ) hpart.univ_nonempty τ) :=
  spectralCond_twoLevelSchwarz_le_of_local_proj hA_dd hA hpart hδ hτ hZ
    (fun i ↦ euclidSubspaceProjMat (S i))
    (fun i u ↦ euclidSubspaceProjMat_mulVec_mem (S i) u) hEuclid

/-- **Combined condition-number and range-reduction lemma via `splitCoarseProj`**: whenever
each local coarse space has the form `K_sub i ⊔ LinearMap.range (T i).mulVecLin` with
`nullComplement (D_i A_i D_i) Atilde_i ≤ K_sub i ≤ ker Atilde_i` and an `Atilde_i`-orthonormal
basis `T i` in `range Atilde_i` satisfying the range residual bound `hRange`, the two-level
additive Schwarz preconditioner satisfies `TwoLevelSchwarzBound`. -/
theorem spectralCond_twoLevelSchwarz_le_of_splitCoarseProj {ι V : Type*} [Fintype ι] [Fintype V]
    [DecidableEq V] [Nonempty V] {p q : ι → Type*} [∀ i, Fintype (p i)] [∀ i, Fintype (q i)]
    [∀ i, DecidableEq (q i)] {A : Matrix V V ℝ} (hA_dd : IsSymmDiagDominant A) (hA : A.PosDef)
    {part : ι → Finset V} (hpart : IsVertexPartition part) {δ : ℕ} (hδ : 1 ≤ δ)
    {K_sub : ∀ i, Submodule ℝ (↥(localFinset A part δ i) → ℝ)}
    {T : ∀ i, Matrix ↥(localFinset A part δ i) (q i) ℝ}
    (hI : ∀ i, LinearMap.range (T i).mulVecLin ≤
      LinearMap.range (correctedLocalMatrix A part δ i).mulVecLin)
    (hT : ∀ i, Matrix.IsQOrthonormal (correctedLocalMatrix A part δ i) (T i))
    (hK_low : ∀ i,
      nullComplement
          (pouDiag (localFinset A part δ) i * localMatrix A (localFinset A part δ i) *
            pouDiag (localFinset A part δ) i)
          (correctedLocalMatrix A part δ i) ≤
        K_sub i)
    (hK_high : ∀ i, K_sub i ≤ LinearMap.ker (correctedLocalMatrix A part δ i).mulVecLin)
    {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i)
    {Z : ∀ i, Matrix ↥(localFinset A part δ i) (p i) ℝ}
    (hZ : ∀ i, LinearMap.range (Z i).mulVecLin = K_sub i ⊔ LinearMap.range (T i).mulVecLin)
    (hRange : ∀ i, ∀ v ∈ LinearMap.range (correctedLocalMatrix A part δ i).mulVecLin,
      Matrix.qNormSq
          (pouDiag (localFinset A part δ) i * localMatrix A (localFinset A part δ i) *
            pouDiag (localFinset A part δ) i)
          (v - Matrix.qOrthProj (correctedLocalMatrix A part δ i) (T i) *ᵥ v) ≤
        τ i * Matrix.qNormSq (correctedLocalMatrix A part δ i) v) :
    TwoLevelSchwarzBound (fun i ↦ restrictMat (localFinset A part δ i))
      (coarseRestriction (fun i ↦ restrictMat (localFinset A part δ i))
        (pouDiag (localFinset A part δ)) Z)
      A (localFinset A part δ) (twoLevelC0Sq A (localFinset A part δ) hpart.univ_nonempty τ) := by
  let V_loc := localFinset A part δ
  let B := fun i ↦ pouDiag V_loc i * localMatrix A (V_loc i) * pouDiag V_loc i
  let Atilde := fun i ↦ correctedLocalMatrix A part δ i
  let P_loc := fun i ↦ splitCoarseProj (Atilde i) (K_sub i) (T i)
  have hAt_psd : ∀ i, (Atilde i).PosSemidef := fun i ↦ posSemidef_correctedLocalMatrix hA_dd hδ i
  have hB_psd : ∀ i, (B i).PosSemidef := fun i ↦
    (posDef_pouDiag_mul_localMatrix_mul_pouDiag hA (hpart.exists_mem_localFinset A δ) i).posSemidef
  have hP_mem : ∀ i u, P_loc i *ᵥ u ∈ K_sub i ⊔ LinearMap.range (T i).mulVecLin := fun i u ↦ by
    have hmem : P_loc i *ᵥ u ∈ LinearMap.range (P_loc i).mulVecLin := ⟨u, rfl⟩
    rwa [range_splitCoarseProj (hAt_psd i) (hK_high i) (hI i) (hT i)] at hmem
  have hP_err : ∀ i u, Matrix.qNormSq (B i) (u - P_loc i *ᵥ u) ≤
      τ i * Matrix.qNormSq (Atilde i) u := fun i ↦
    (qNormSq_sub_splitCoarseProj_le_iff (hB_psd i) (hAt_psd i) (hK_low i) (hK_high i) (T i)
      (τ i)).mpr (hRange i)
  exact spectralCond_twoLevelSchwarz_le_of_local_proj hA_dd hA hpart hδ hτ hZ P_loc hP_mem hP_err

/-- **Two-level additive Schwarz condition-number lemma on `twoLevelSchwarzInv`** when `R_0`
has full row rank. -/
theorem spectralCond_twoLevelSchwarzInv_le_of_local_proj {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [Nonempty V] {p : ι → Type*} [∀ i, Fintype (p i)]
    [∀ i, DecidableEq (p i)] {A : Matrix V V ℝ} (hA_dd : IsSymmDiagDominant A) (hA : A.PosDef)
    {part : ι → Finset V} (hpart : IsVertexPartition part) {δ : ℕ} (hδ : 1 ≤ δ)
    {S : ∀ i, Submodule ℝ (↥(localFinset A part δ i) → ℝ)} {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i)
    {Z : ∀ i, Matrix ↥(localFinset A part δ i) (p i) ℝ}
    (hZ : ∀ i, LinearMap.range (Z i).mulVecLin = S i)
    (P_loc : ∀ i, Matrix ↥(localFinset A part δ i) ↥(localFinset A part δ i) ℝ)
    (hP_mem : ∀ i u, P_loc i *ᵥ u ∈ S i)
    (hP_err : ∀ i u,
      Matrix.qNormSq
          (pouDiag (localFinset A part δ) i * localMatrix A (localFinset A part δ i) *
            pouDiag (localFinset A part δ) i)
          (u - P_loc i *ᵥ u) ≤
        τ i * Matrix.qNormSq (correctedLocalMatrix A part δ i) u)
    (hR₀ : Function.Injective
      (coarseRestriction (fun i ↦ restrictMat (localFinset A part δ i))
        (pouDiag (localFinset A part δ)) Z)ᵀ.mulVec) :
    TwoLevelSchwarzInvBound (fun i ↦ restrictMat (localFinset A part δ i))
      (coarseRestriction (fun i ↦ restrictMat (localFinset A part δ i))
        (pouDiag (localFinset A part δ)) Z)
      A (localFinset A part δ) (twoLevelC0Sq A (localFinset A part δ) hpart.univ_nonempty τ) :=
  twoLevelSchwarzInv_cond_of_pinv (fun i ↦ restrictMat (localFinset A part δ i)) _ hA hR₀ _ _
    (spectralCond_twoLevelSchwarz_le_of_local_proj hA_dd hA hpart hδ hτ hZ P_loc hP_mem hP_err)

/-- **Two-level additive Schwarz condition-number lemma on `twoLevelSchwarzInv` for Euclidean
subspace projectors** under `Function.Injective R_0ᵀ.mulVec`. -/
theorem spectralCond_twoLevelSchwarzInv_le_of_euclidProj {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [Nonempty V] {p : ι → Type*} [∀ i, Fintype (p i)]
    [∀ i, DecidableEq (p i)] {A : Matrix V V ℝ} (hA_dd : IsSymmDiagDominant A) (hA : A.PosDef)
    {part : ι → Finset V} (hpart : IsVertexPartition part) {δ : ℕ} (hδ : 1 ≤ δ)
    {S : ∀ i, Submodule ℝ (↥(localFinset A part δ i) → ℝ)} {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i)
    {Z : ∀ i, Matrix ↥(localFinset A part δ i) (p i) ℝ}
    (hZ : ∀ i, LinearMap.range (Z i).mulVecLin = S i)
    (hEuclid : ∀ i u,
      Matrix.qNormSq
          (pouDiag (localFinset A part δ) i * localMatrix A (localFinset A part δ i) *
            pouDiag (localFinset A part δ) i)
          (u - euclidSubspaceProjMat (S i) *ᵥ u) ≤
        τ i * Matrix.qNormSq (correctedLocalMatrix A part δ i) u)
    (hR₀ : Function.Injective
      (coarseRestriction (fun i ↦ restrictMat (localFinset A part δ i))
        (pouDiag (localFinset A part δ)) Z)ᵀ.mulVec) :
    TwoLevelSchwarzInvBound (fun i ↦ restrictMat (localFinset A part δ i))
      (coarseRestriction (fun i ↦ restrictMat (localFinset A part δ i))
        (pouDiag (localFinset A part δ)) Z)
      A (localFinset A part δ) (twoLevelC0Sq A (localFinset A part δ) hpart.univ_nonempty τ) :=
  twoLevelSchwarzInv_cond_of_pinv (fun i ↦ restrictMat (localFinset A part δ i)) _ hA hR₀ _ _
    (spectralCond_twoLevelSchwarz_le_of_euclidProj hA_dd hA hpart hδ hτ hZ hEuclid)

end ConditionNumberLemma

end Papers.arxiv_2603_26149
