module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eimear Byrne, Alain Couvreur, Lucien
   François, "Decoding Algorithms for Tensor Codes", arXiv:2604.16105 (v1),
   https://arxiv.org/abs/2604.16105v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_16105.EvaluationCodes

/-!
# Fibre, Slice-Space, and Max-Rank Weights and Distance Functions

This module formalizes the first half of Subsection 3.4
of Eimear Byrne, Alain Couvreur, and Lucien François, *"Decoding Algorithms for Tensor Codes"*
(`arXiv:2604.16105v1`):

1. **Fibre and Slice-Space Weights (Definitions 3.19–3.20, Proposition 3.21, Lemma 3.22)**:
   - Fibre weight `fibreWeight3` ($w_{\mathrm{fs}_3}(T) = \dim_F \mathrm{Span}_F\{T_{i_1, i_2}\}$)
     and flattening equivalence `fibreWeight3_eq_vecRankWeight_flatten`.
   - Slice-space weights `sliceWeight1` ($w_{\mathrm{ss}_1}(T) = \dim_F \mathcal{U}_1(T)$) and
     `sliceWeight2` ($w_{\mathrm{ss}_2}(T) = \dim_F \mathcal{U}_2(T)$).
   - Basis-independence correspondence with $\mathrm{ss}_1(\Gamma)$, $\mathrm{ss}_2(\Gamma)$, and
     $\mathrm{fs}_3(\Gamma)$ (Proposition 3.21).
   - Column and row max-rank upper bounds by slice-space weights (Lemma 3.22), bounds by fibre
     weight, and single-column /
     single-row sharpness (`sliceWeight1_eq_vecRankWeight_of_single_col`,
     `fibreWeight3_eq_vecRankWeight_of_single_col`, `sliceWeight2_eq_vecRankWeight_of_single_row`).

2. **Metric Laws and Minimum-Distance Bounds (Proposition 3.23)**:
   - Complete metric laws (`*_self`, `*_eq_zero_iff`, `*_comm`, `*_triangle`) for all five
     distance functions on $L^{n \times n}$: `fibreDist3` ($d_{\mathrm{fs}_3}$), `sliceDist1`
     ($d_{\mathrm{ss}_1}$), `sliceDist2` ($d_{\mathrm{ss}_2}$), `colMaxRankDist`
     ($d_{\mathrm{rk}_1}$), and `rowMaxRankDist` ($d_{\mathrm{rk}_2}$).
   - Minimum distances `minFibreDist3`, `minSliceDist1`, `minSliceDist2` and lower bounds on
     $\mathcal{C}_\alpha(\mathcal{S})$ (Proposition 3.23).

## Main declarations

- `Papers.arxiv_2604_16105.entrySpan`, `Papers.arxiv_2604_16105.fibreWeight3`
- `Papers.arxiv_2604_16105.rowSpanSubmodule`, `Papers.arxiv_2604_16105.colSpanSubmodule`
- `Papers.arxiv_2604_16105.sliceWeight1`, `Papers.arxiv_2604_16105.sliceWeight2`
- `Papers.arxiv_2604_16105.sliceWeight1_eq_finrank_sliceSpace1`,
  `Papers.arxiv_2604_16105.sliceWeight2_eq_finrank_sliceSpace2`,
  `Papers.arxiv_2604_16105.fibreWeight3_eq_finrank_fibreSpace3`
- `Papers.arxiv_2604_16105.vecRankWeight_col_le_sliceWeight1`,
  `Papers.arxiv_2604_16105.vecRankWeight_row_le_sliceWeight2`
- `Papers.arxiv_2604_16105.fibreDist3`, `Papers.arxiv_2604_16105.sliceDist1`,
  `Papers.arxiv_2604_16105.sliceDist2`, `Papers.arxiv_2604_16105.colMaxRankDist`,
  `Papers.arxiv_2604_16105.rowMaxRankDist`
- `Papers.arxiv_2604_16105.minFibreDist3`, `Papers.arxiv_2604_16105.minSliceDist1`,
  `Papers.arxiv_2604_16105.minSliceDist2`
- `Papers.arxiv_2604_16105.le_minFibreDist3_evalRothCode`,
  `Papers.arxiv_2604_16105.le_minSliceDist1_evalRothCode`,
  `Papers.arxiv_2604_16105.le_minSliceDist2_evalRothCode`

## Source correspondence

- Subsection 3.4, lines 621–709: Definitions 3.19–3.20,
  Proposition 3.21, Lemma 3.22, single-column sharpness, metric axioms for
  $d_{\mathrm{fs}_3}, d_{\mathrm{ss}_1}, d_{\mathrm{ss}_2}, d_{\mathrm{rk}_1}, d_{\mathrm{rk}_2}$,
  and Proposition 3.23.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_16105

open scoped Matrix

/-! ### Subsection 3.4: Fibre & Slice-Space Weights (Defs 3.19–3.20, Prop 3.21, Lem 3.22) -/

section FibreAndSliceWeights

variable (F : Type*) [Field F]
variable {L : Type*} [Field L] [Algebra F L]

/-- The $F$-subspace of $L$ spanned by all entries of $T \in L^{n \times n}$. -/
def entrySpan {n : ℕ} (T : Matrix (Fin n) (Fin n) L) : Submodule F L :=
  Submodule.span F (Set.range fun p : Fin n × Fin n ↦ T p.1 p.2)

theorem entrySpan_def {n : ℕ} (T : Matrix (Fin n) (Fin n) L) :
    entrySpan F T = Submodule.span F (Set.range fun p : Fin n × Fin n ↦ T p.1 p.2) := rfl

/-- Definition 3.19: the fibre weight $w_{\mathrm{fs}_3}(T)$ of a matrix $T \in L^{n \times n}$. -/
noncomputable def fibreWeight3 {n : ℕ} (T : Matrix (Fin n) (Fin n) L) : ℕ :=
  Module.finrank F (entrySpan F T)

theorem fibreWeight3_def {n : ℕ} (T : Matrix (Fin n) (Fin n) L) :
    fibreWeight3 F T = Module.finrank F (entrySpan F T) := rfl

/-- For any bijection $\sigma : \mathrm{Fin}\,(n^2) \simeq \mathrm{Fin}\,n \times \mathrm{Fin}\,n$,
$w_{\mathrm{fs}_3}(M) = \mathrm{rank}_F(\hat{\sigma}(M))$. -/
lemma fibreWeight3_eq_vecRankWeight_flatten {n : ℕ}
    (σ : Fin (n ^ 2) ≃ Fin n × Fin n) (M : Matrix (Fin n) (Fin n) L) :
    fibreWeight3 F M = vecRankWeight F (fun ℓ : Fin (n ^ 2) ↦ M (σ ℓ).1 (σ ℓ).2) := by
  have h : Set.range (fun p : Fin n × Fin n ↦ M p.1 p.2) =
      Set.range (fun ℓ : Fin (n ^ 2) ↦ M (σ ℓ).1 (σ ℓ).2) := by
    ext x; simp only [Set.mem_range]
    exact ⟨fun ⟨p, hp⟩ ↦ ⟨σ.symm p, by simp [hp]⟩, fun ⟨ℓ, hℓ⟩ ↦ ⟨σ ℓ, hℓ⟩⟩
  rw [fibreWeight3_def, vecRankWeight_def, entrySpan_def, h]

/-- The $F$-subspace $\mathcal{U}_1(T) \subseteq L^n$ spanned by all rows of $T$ over $F$. -/
def rowSpanSubmodule {n : ℕ} (T : Matrix (Fin n) (Fin n) L) : Submodule F (Fin n → L) :=
  Submodule.span F (Set.range fun i₁ : Fin n ↦ T i₁)

theorem rowSpanSubmodule_def {n : ℕ} (T : Matrix (Fin n) (Fin n) L) :
    rowSpanSubmodule F T = Submodule.span F (Set.range fun i₁ : Fin n ↦ T i₁) := rfl

/-- The $F$-subspace $\mathcal{U}_2(T) \subseteq L^n$ spanned by all columns of $T$ over $F$. -/
def colSpanSubmodule {n : ℕ} (T : Matrix (Fin n) (Fin n) L) : Submodule F (Fin n → L) :=
  Submodule.span F (Set.range fun i₂ : Fin n ↦ fun i₁ ↦ T i₁ i₂)

theorem colSpanSubmodule_def {n : ℕ} (T : Matrix (Fin n) (Fin n) L) :
    colSpanSubmodule F T = Submodule.span F (Set.range fun i₂ : Fin n ↦ fun i₁ ↦ T i₁ i₂) := rfl

/-- Definition 3.20 ($j = 1$): the $1$-slice space weight
$w_{\mathrm{ss}_1}(T) = \dim_F \mathcal{U}_1(T)$. -/
noncomputable def sliceWeight1 {n : ℕ} (T : Matrix (Fin n) (Fin n) L) : ℕ :=
  Module.finrank F (rowSpanSubmodule F T)

theorem sliceWeight1_def {n : ℕ} (T : Matrix (Fin n) (Fin n) L) :
    sliceWeight1 F T = Module.finrank F (rowSpanSubmodule F T) := rfl

/-- Definition 3.20 ($j = 2$): the $2$-slice space weight
$w_{\mathrm{ss}_2}(T) = \dim_F \mathcal{U}_2(T)$. -/
noncomputable def sliceWeight2 {n : ℕ} (T : Matrix (Fin n) (Fin n) L) : ℕ :=
  Module.finrank F (colSpanSubmodule F T)

theorem sliceWeight2_def {n : ℕ} (T : Matrix (Fin n) (Fin n) L) :
    sliceWeight2 F T = Module.finrank F (colSpanSubmodule F T) := rfl

variable {F}

@[simp, grind =] lemma sliceWeight2_transpose {n : ℕ} (T : Matrix (Fin n) (Fin n) L) :
    sliceWeight2 F Tᵀ = sliceWeight1 F T := rfl

@[simp, grind =] lemma sliceWeight1_transpose {n : ℕ} (T : Matrix (Fin n) (Fin n) L) :
    sliceWeight1 F Tᵀ = sliceWeight2 F T := rfl

@[simp, grind =] lemma fibreWeight3_transpose {n : ℕ} (T : Matrix (Fin n) (Fin n) L) :
    fibreWeight3 F Tᵀ = fibreWeight3 F T := by
  have h : Set.range (fun p : Fin n × Fin n ↦ Tᵀ p.1 p.2) =
      Set.range (fun p : Fin n × Fin n ↦ T p.1 p.2) := by
    ext x; simp only [Set.mem_range, Matrix.transpose_apply, Prod.exists]
    exact ⟨fun ⟨a, b, h⟩ ↦ ⟨b, a, h⟩, fun ⟨a, b, h⟩ ↦ ⟨b, a, h⟩⟩
  rw [fibreWeight3_def, fibreWeight3_def, entrySpan_def, entrySpan_def, h]

/-- The $F$-linear isomorphism $\phi : F^{n \times n} \simeq_F L^n$ from the proof of
Proposition 3.21 sending $M \mapsto \sum_{k=1}^n M[:, k] \omega_k$. -/
noncomputable def matrixToVecEquiv {n : ℕ} (ω : Module.Basis (Fin n) F L) :
    Matrix (Fin n) (Fin n) F ≃ₗ[F] (Fin n → L) :=
  LinearEquiv.piCongrRight (fun _ : Fin n ↦ ω.equivFun.symm)

@[simp, grind =] lemma matrixToVecEquiv_apply {n : ℕ} (ω : Module.Basis (Fin n) F L)
    (M : Matrix (Fin n) (Fin n) F) (i : Fin n) :
    matrixToVecEquiv ω M i = ∑ k : Fin n, M i k • ω k :=
  ω.equivFun_symm_apply (M i)

/-- In Proposition 3.21,
$\phi(\mathrm{ss}_1(\Gamma)) = \mathcal{U}_1(\mathfrak{s}_\omega(\Gamma))$. -/
lemma map_matrixToVecEquiv_sliceSpace1 {n : ℕ} (ω : Module.Basis (Fin n) F L)
    (Γ : Tensor3 n F) :
    (sliceSpace1 Γ).map (matrixToVecEquiv ω).toLinearMap =
      rowSpanSubmodule F (tensorToMatrixEquiv ω Γ) := by
  rw [sliceSpace1_def, rowSpanSubmodule_def, Submodule.map_span]
  refine congr_arg (Submodule.span F) ?_
  ext v; simp only [Set.mem_image, Set.mem_range, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨_, ⟨i₁, rfl⟩, rfl⟩; refine ⟨i₁, ?_⟩
    ext i₂; simp [matrixToVecEquiv_apply, slice1_apply, tensorToMatrixEquiv_apply]
  · rintro ⟨i₁, rfl⟩; refine ⟨slice1 Γ i₁, ⟨i₁, rfl⟩, ?_⟩
    ext i₂; simp [matrixToVecEquiv_apply, slice1_apply, tensorToMatrixEquiv_apply]

/-- In Proposition 3.21,
$\phi(\mathrm{ss}_2(\Gamma)) = \mathcal{U}_2(\mathfrak{s}_\omega(\Gamma))$. -/
lemma map_matrixToVecEquiv_sliceSpace2 {n : ℕ} (ω : Module.Basis (Fin n) F L)
    (Γ : Tensor3 n F) :
    (sliceSpace2 Γ).map (matrixToVecEquiv ω).toLinearMap =
      colSpanSubmodule F (tensorToMatrixEquiv ω Γ) := by
  rw [sliceSpace2_def, colSpanSubmodule_def, Submodule.map_span]
  refine congr_arg (Submodule.span F) ?_
  ext v; simp only [Set.mem_image, Set.mem_range, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨_, ⟨i₂, rfl⟩, rfl⟩; refine ⟨i₂, ?_⟩
    ext i₁; simp [matrixToVecEquiv_apply, slice2_apply, tensorToMatrixEquiv_apply]
  · rintro ⟨i₂, rfl⟩; refine ⟨slice2 Γ i₂, ⟨i₂, rfl⟩, ?_⟩
    ext i₁; simp [matrixToVecEquiv_apply, slice2_apply, tensorToMatrixEquiv_apply]

/-- In Proposition 3.21,
$\psi(\mathrm{fs}_3(\Gamma)) = \mathrm{entrySpan}_F(\mathfrak{s}_\omega(\Gamma))$. -/
lemma map_equivFunSymm_fibreSpace3 {n : ℕ} (ω : Module.Basis (Fin n) F L)
    (Γ : Tensor3 n F) :
    (fibreSpace3 Γ).map ω.equivFun.symm.toLinearMap =
      entrySpan F (tensorToMatrixEquiv ω Γ) := by
  rw [fibreSpace3_def, entrySpan_def, Submodule.map_span]
  refine congr_arg (Submodule.span F) ?_
  ext x; simp only [Set.mem_image, Set.mem_range, Prod.exists, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨_, ⟨i₁, i₂, rfl⟩, rfl⟩; refine ⟨i₁, i₂, ?_⟩
    simp [ω.equivFun_symm_apply, fibre3_apply, tensorToMatrixEquiv_apply]
  · rintro ⟨i₁, i₂, rfl⟩; refine ⟨fibre3 Γ (i₁, i₂), ⟨i₁, i₂, rfl⟩, ?_⟩
    simp [ω.equivFun_symm_apply, fibre3_apply, tensorToMatrixEquiv_apply]

/-- Proposition 3.21 (`\label{prop:correspondancetensormatrix}`, part 1):
$w_{\mathrm{ss}_1}(\mathfrak{s}_\omega(\Gamma)) = \dim_F \mathrm{ss}_1(\Gamma)$. -/
theorem sliceWeight1_eq_finrank_sliceSpace1 {n : ℕ} (ω : Module.Basis (Fin n) F L)
    (Γ : Tensor3 n F) :
    sliceWeight1 F (tensorToMatrixEquiv ω Γ) = Module.finrank F (sliceSpace1 Γ) := by
  rw [sliceWeight1_def, ← map_matrixToVecEquiv_sliceSpace1 ω Γ]
  exact ((matrixToVecEquiv ω).submoduleMap (sliceSpace1 Γ)).finrank_eq.symm

/-- Proposition 3.21 (`\label{prop:correspondancetensormatrix}`, part 2):
$w_{\mathrm{ss}_2}(\mathfrak{s}_\omega(\Gamma)) = \dim_F \mathrm{ss}_2(\Gamma)$. -/
theorem sliceWeight2_eq_finrank_sliceSpace2 {n : ℕ} (ω : Module.Basis (Fin n) F L)
    (Γ : Tensor3 n F) :
    sliceWeight2 F (tensorToMatrixEquiv ω Γ) = Module.finrank F (sliceSpace2 Γ) := by
  rw [sliceWeight2_def, ← map_matrixToVecEquiv_sliceSpace2 ω Γ]
  exact ((matrixToVecEquiv ω).submoduleMap (sliceSpace2 Γ)).finrank_eq.symm

/-- Proposition 3.21 (`\label{prop:correspondancetensormatrix}`, part 3):
$w_{\mathrm{fs}_3}(\mathfrak{s}_\omega(\Gamma)) = \dim_F \mathrm{fs}_3(\Gamma)$. -/
theorem fibreWeight3_eq_finrank_fibreSpace3 {n : ℕ} (ω : Module.Basis (Fin n) F L)
    (Γ : Tensor3 n F) :
    fibreWeight3 F (tensorToMatrixEquiv ω Γ) = Module.finrank F (fibreSpace3 Γ) := by
  rw [fibreWeight3_def, ← map_equivFunSymm_fibreSpace3 ω Γ]
  exact (ω.equivFun.symm.submoduleMap (fibreSpace3 Γ)).finrank_eq.symm

/-- Lemma 3.22 (`\label{lemma:maxrankandslicespaceweight}`, part 1):
the $F$-rank of each column of $T$ is bounded from above by $w_{\mathrm{ss}_1}(T)$. -/
theorem vecRankWeight_col_le_sliceWeight1 {n : ℕ} [FiniteDimensional F L]
    (T : Matrix (Fin n) (Fin n) L) (i₂ : Fin n) :
    vecRankWeight F (fun i₁ ↦ T i₁ i₂) ≤ sliceWeight1 F T := by
  rw [vecRankWeight_def, sliceWeight1_def]
  have hmap : Submodule.span F (Set.range fun i₁ : Fin n ↦ T i₁ i₂) =
      (rowSpanSubmodule F T).map (LinearMap.proj i₂) := by
    rw [rowSpanSubmodule_def, Submodule.map_span]; refine congr_arg (Submodule.span F) ?_
    ext x; simp only [Set.mem_range, Set.mem_image]
    exact ⟨fun ⟨i₁, h⟩ ↦ ⟨T i₁, ⟨i₁, rfl⟩, h⟩, fun ⟨_, ⟨i₁, rfl⟩, h⟩ ↦ ⟨i₁, h⟩⟩
  rw [hmap]; exact Submodule.finrank_map_le (LinearMap.proj i₂) (rowSpanSubmodule F T)

/-- Lemma 3.22 (`\label{lemma:maxrankandslicespaceweight}`, part 2):
the $F$-rank of each row of $T$ is bounded from above by $w_{\mathrm{ss}_2}(T)$. -/
theorem vecRankWeight_row_le_sliceWeight2 {n : ℕ} [FiniteDimensional F L]
    (T : Matrix (Fin n) (Fin n) L) (i₁ : Fin n) :
    vecRankWeight F (T i₁) ≤ sliceWeight2 F T := by
  simpa using vecRankWeight_col_le_sliceWeight1 (F := F) Tᵀ i₁

/-- The $F$-rank of each column of $T$ is bounded from above by $w_{\mathrm{fs}_3}(T)$. -/
lemma vecRankWeight_col_le_fibreWeight3 {n : ℕ} [FiniteDimensional F L]
    (T : Matrix (Fin n) (Fin n) L) (i₂ : Fin n) :
    vecRankWeight F (fun i₁ ↦ T i₁ i₂) ≤ fibreWeight3 F T := by
  rw [vecRankWeight_def, fibreWeight3_def, entrySpan_def]
  refine Submodule.finrank_mono (Submodule.span_mono ?_)
  rintro _ ⟨i₁, rfl⟩; exact ⟨(i₁, i₂), rfl⟩

/-- The $F$-rank of each row of $T$ is bounded from above by $w_{\mathrm{fs}_3}(T)$. -/
lemma vecRankWeight_row_le_fibreWeight3 {n : ℕ} [FiniteDimensional F L]
    (T : Matrix (Fin n) (Fin n) L) (i₁ : Fin n) :
    vecRankWeight F (T i₁) ≤ fibreWeight3 F T := by
  rw [vecRankWeight_def, fibreWeight3_def, entrySpan_def]
  refine Submodule.finrank_mono (Submodule.span_mono ?_)
  rintro _ ⟨i₂, rfl⟩; exact ⟨(i₁, i₂), rfl⟩

/-- Sharpness remark following Lemma 3.22 (lines 681–682): if $T$ is supported on a single
column $j_0$, then $w_{\mathrm{ss}_1}(T) = \mathrm{rank}_F T[:, j_0]$. -/
theorem sliceWeight1_eq_vecRankWeight_of_single_col {n : ℕ} [FiniteDimensional F L]
    (T : Matrix (Fin n) (Fin n) L) (j₀ : Fin n)
    (hT : ∀ i₁ i₂ : Fin n, i₂ ≠ j₀ → T i₁ i₂ = 0) :
    sliceWeight1 F T = vecRankWeight F (fun i₁ ↦ T i₁ j₀) := by
  classical
  refine le_antisymm ?_ (vecRankWeight_col_le_sliceWeight1 T j₀)
  let e : L →ₗ[F] (Fin n → L) := LinearMap.single F (fun _ ↦ L) j₀
  have hmap : rowSpanSubmodule F T =
      (Submodule.span F (Set.range fun i₁ : Fin n ↦ T i₁ j₀)).map e := by
    rw [rowSpanSubmodule_def, Submodule.map_span]; refine congr_arg (Submodule.span F) ?_
    ext v; simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨i₁, rfl⟩; refine ⟨T i₁ j₀, ⟨i₁, rfl⟩, ?_⟩
      ext i₂; by_cases h : i₂ = j₀
      · subst h; simp [e]
      · simp [e, Pi.single_eq_of_ne h, hT i₁ i₂ h]
    · rintro ⟨_, ⟨i₁, rfl⟩, rfl⟩; refine ⟨i₁, ?_⟩
      ext i₂; by_cases h : i₂ = j₀
      · subst h; simp [e]
      · simp [e, Pi.single_eq_of_ne h, hT i₁ i₂ h]
  rw [sliceWeight1_def, vecRankWeight_def, hmap]; exact Submodule.finrank_map_le e _

/-- Sharpness remark following Lemma 3.22 (lines 681–682): if $T$ is supported on a single
column $j_0$, then $w_{\mathrm{fs}_3}(T) = \mathrm{rank}_F T[:, j_0] = w_{\mathrm{ss}_1}(T)$. -/
theorem fibreWeight3_eq_vecRankWeight_of_single_col {n : ℕ} [FiniteDimensional F L]
    (T : Matrix (Fin n) (Fin n) L) (j₀ : Fin n)
    (hT : ∀ i₁ i₂ : Fin n, i₂ ≠ j₀ → T i₁ i₂ = 0) :
    fibreWeight3 F T = vecRankWeight F (fun i₁ ↦ T i₁ j₀) := by
  refine le_antisymm ?_ (vecRankWeight_col_le_fibreWeight3 T j₀)
  rw [fibreWeight3_def, vecRankWeight_def, entrySpan_def]
  refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨⟨i₁, i₂⟩, rfl⟩
  dsimp only
  by_cases h : i₂ = j₀
  · subst h; exact Submodule.subset_span ⟨i₁, rfl⟩
  · rw [hT i₁ i₂ h]; exact Submodule.zero_mem _

/-- Dual single-row sharpness of Lemma 3.22: if $T$ is supported on a single row $i_0$, then
$w_{\mathrm{ss}_2}(T) = \mathrm{rank}_F T[i_0, :]$. -/
theorem sliceWeight2_eq_vecRankWeight_of_single_row {n : ℕ} [FiniteDimensional F L]
    (T : Matrix (Fin n) (Fin n) L) (i₀ : Fin n)
    (hT : ∀ i₁ i₂ : Fin n, i₁ ≠ i₀ → T i₁ i₂ = 0) :
    sliceWeight2 F T = vecRankWeight F (T i₀) := by
  rw [← sliceWeight1_transpose]
  exact sliceWeight1_eq_vecRankWeight_of_single_col Tᵀ i₀ fun j₂ j₁ h ↦ hT j₁ j₂ h

@[simp, grind =] lemma fibreWeight3_zero {n : ℕ} :
    fibreWeight3 F (0 : Matrix (Fin n) (Fin n) L) = 0 := by
  have hbot : entrySpan F (0 : Matrix (Fin n) (Fin n) L) = ⊥ := by
    rw [entrySpan_def, Submodule.span_eq_bot]; rintro _ ⟨_, rfl⟩; rfl
  rw [fibreWeight3_def, hbot, finrank_bot]

@[simp, grind =] lemma sliceWeight1_zero {n : ℕ} :
    sliceWeight1 F (0 : Matrix (Fin n) (Fin n) L) = 0 := by
  have hbot : rowSpanSubmodule F (0 : Matrix (Fin n) (Fin n) L) = ⊥ := by
    rw [rowSpanSubmodule_def, Submodule.span_eq_bot]; rintro _ ⟨_, rfl⟩; rfl
  rw [sliceWeight1_def, hbot, finrank_bot]

@[simp, grind =] lemma sliceWeight2_zero {n : ℕ} :
    sliceWeight2 F (0 : Matrix (Fin n) (Fin n) L) = 0 := by
  rw [← sliceWeight1_transpose, Matrix.transpose_zero, sliceWeight1_zero]

@[simp, grind =] lemma fibreWeight3_neg {n : ℕ} (T : Matrix (Fin n) (Fin n) L) :
    fibreWeight3 F (-T) = fibreWeight3 F T := by
  have h : ∀ M : Matrix (Fin n) (Fin n) L, entrySpan F (-M) ≤ entrySpan F M := fun M ↦ by
    rw [entrySpan_def, entrySpan_def, Submodule.span_le]; rintro _ ⟨p, rfl⟩
    exact neg_mem (Submodule.subset_span ⟨p, rfl⟩)
  rw [fibreWeight3_def, fibreWeight3_def, le_antisymm (h T) (by simpa using h (-T))]

@[simp, grind =] lemma sliceWeight1_neg {n : ℕ} (T : Matrix (Fin n) (Fin n) L) :
    sliceWeight1 F (-T) = sliceWeight1 F T := by
  have h : ∀ M : Matrix (Fin n) (Fin n) L, rowSpanSubmodule F (-M) ≤ rowSpanSubmodule F M :=
    fun M ↦ by
      rw [rowSpanSubmodule_def, rowSpanSubmodule_def, Submodule.span_le]; rintro _ ⟨i₁, rfl⟩
      exact neg_mem (Submodule.subset_span ⟨i₁, rfl⟩)
  rw [sliceWeight1_def, sliceWeight1_def, le_antisymm (h T) (by simpa using h (-T))]

@[simp, grind =] lemma sliceWeight2_neg {n : ℕ} (T : Matrix (Fin n) (Fin n) L) :
    sliceWeight2 F (-T) = sliceWeight2 F T := by
  rw [← sliceWeight1_transpose, Matrix.transpose_neg, sliceWeight1_neg, sliceWeight1_transpose]

lemma fibreWeight3_add_le {n : ℕ} [FiniteDimensional F L]
    (T₁ T₂ : Matrix (Fin n) (Fin n) L) :
    fibreWeight3 F (T₁ + T₂) ≤ fibreWeight3 F T₁ + fibreWeight3 F T₂ := by
  rw [fibreWeight3_def, fibreWeight3_def, fibreWeight3_def]
  have hsub : entrySpan F (T₁ + T₂) ≤ entrySpan F T₁ ⊔ entrySpan F T₂ := by
    rw [entrySpan_def, entrySpan_def, entrySpan_def, Submodule.span_le]; rintro _ ⟨p, rfl⟩
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨p, rfl⟩) (Submodule.subset_span ⟨p, rfl⟩)
  have hle := Submodule.finrank_mono hsub
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (entrySpan F T₁) (entrySpan F T₂)
  omega

lemma sliceWeight1_add_le {n : ℕ} [FiniteDimensional F L]
    (T₁ T₂ : Matrix (Fin n) (Fin n) L) :
    sliceWeight1 F (T₁ + T₂) ≤ sliceWeight1 F T₁ + sliceWeight1 F T₂ := by
  rw [sliceWeight1_def, sliceWeight1_def, sliceWeight1_def]
  have hsub : rowSpanSubmodule F (T₁ + T₂) ≤ rowSpanSubmodule F T₁ ⊔ rowSpanSubmodule F T₂ := by
    rw [rowSpanSubmodule_def, rowSpanSubmodule_def, rowSpanSubmodule_def, Submodule.span_le]
    rintro _ ⟨i₁, rfl⟩
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨i₁, rfl⟩) (Submodule.subset_span ⟨i₁, rfl⟩)
  have hle := Submodule.finrank_mono hsub
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (rowSpanSubmodule F T₁) (rowSpanSubmodule F T₂)
  omega

lemma sliceWeight2_add_le {n : ℕ} [FiniteDimensional F L]
    (T₁ T₂ : Matrix (Fin n) (Fin n) L) :
    sliceWeight2 F (T₁ + T₂) ≤ sliceWeight2 F T₁ + sliceWeight2 F T₂ := by
  simpa [← sliceWeight1_transpose, Matrix.transpose_add] using sliceWeight1_add_le (F := F) T₁ᵀ T₂ᵀ

lemma fibreWeight3_eq_zero_iff {n : ℕ} [FiniteDimensional F L]
    (T : Matrix (Fin n) (Fin n) L) :
    fibreWeight3 F T = 0 ↔ T = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ fibreWeight3_zero⟩
  rw [fibreWeight3_def] at h
  have hbot : entrySpan F T = ⊥ := Submodule.finrank_eq_zero.mp h
  ext i₁ i₂
  have hmem : T i₁ i₂ ∈ entrySpan F T := by
    rw [entrySpan_def]; exact Submodule.subset_span ⟨(i₁, i₂), rfl⟩
  rwa [hbot, Submodule.mem_bot] at hmem

lemma sliceWeight1_eq_zero_iff {n : ℕ} [FiniteDimensional F L]
    (T : Matrix (Fin n) (Fin n) L) :
    sliceWeight1 F T = 0 ↔ T = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ sliceWeight1_zero⟩
  rw [sliceWeight1_def] at h
  have hbot : rowSpanSubmodule F T = ⊥ := Submodule.finrank_eq_zero.mp h
  ext i₁ i₂
  have hmem : T i₁ ∈ rowSpanSubmodule F T := by
    rw [rowSpanSubmodule_def]; exact Submodule.subset_span ⟨i₁, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem; exact congr_fun hmem i₂

lemma sliceWeight2_eq_zero_iff {n : ℕ} [FiniteDimensional F L]
    (T : Matrix (Fin n) (Fin n) L) :
    sliceWeight2 F T = 0 ↔ T = 0 := by
  rw [← sliceWeight1_transpose, sliceWeight1_eq_zero_iff, Matrix.transpose_eq_zero]

/-! ### Distance Functions, Metric Laws, and Minimum Distances (Proposition 3.23) -/

variable (F)

/-- The fibre distance $d_{\mathrm{fs}_3}(T_1, T_2) = w_{\mathrm{fs}_3}(T_1 - T_2)$. -/
noncomputable def fibreDist3 {n : ℕ} (T₁ T₂ : Matrix (Fin n) (Fin n) L) : ℕ :=
  fibreWeight3 F (T₁ - T₂)

theorem fibreDist3_def {n : ℕ} (T₁ T₂ : Matrix (Fin n) (Fin n) L) :
    fibreDist3 F T₁ T₂ = fibreWeight3 F (T₁ - T₂) := rfl

/-- The $1$-slice space distance $d_{\mathrm{ss}_1}(T_1, T_2) = w_{\mathrm{ss}_1}(T_1 - T_2)$. -/
noncomputable def sliceDist1 {n : ℕ} (T₁ T₂ : Matrix (Fin n) (Fin n) L) : ℕ :=
  sliceWeight1 F (T₁ - T₂)

theorem sliceDist1_def {n : ℕ} (T₁ T₂ : Matrix (Fin n) (Fin n) L) :
    sliceDist1 F T₁ T₂ = sliceWeight1 F (T₁ - T₂) := rfl

/-- The $2$-slice space distance $d_{\mathrm{ss}_2}(T_1, T_2) = w_{\mathrm{ss}_2}(T_1 - T_2)$. -/
noncomputable def sliceDist2 {n : ℕ} (T₁ T₂ : Matrix (Fin n) (Fin n) L) : ℕ :=
  sliceWeight2 F (T₁ - T₂)

theorem sliceDist2_def {n : ℕ} (T₁ T₂ : Matrix (Fin n) (Fin n) L) :
    sliceDist2 F T₁ T₂ = sliceWeight2 F (T₁ - T₂) := rfl

/-- The column max-rank weight $\max_{i_2} \mathrm{rank}_F T[:, i_2]$. -/
noncomputable def colMaxRankWeight {n : ℕ} (T : Matrix (Fin n) (Fin n) L) : ℕ :=
  Finset.sup Finset.univ fun i₂ : Fin n ↦ vecRankWeight F (fun i₁ ↦ T i₁ i₂)

theorem colMaxRankWeight_def {n : ℕ} (T : Matrix (Fin n) (Fin n) L) :
    colMaxRankWeight F T =
      Finset.sup Finset.univ (fun i₂ : Fin n ↦ vecRankWeight F (fun i₁ ↦ T i₁ i₂)) := rfl

/-- The row max-rank weight $\max_{i_1} \mathrm{rank}_F T[i_1, :]$. -/
noncomputable def rowMaxRankWeight {n : ℕ} (T : Matrix (Fin n) (Fin n) L) : ℕ :=
  Finset.sup Finset.univ fun i₁ : Fin n ↦ vecRankWeight F (T i₁)

theorem rowMaxRankWeight_def {n : ℕ} (T : Matrix (Fin n) (Fin n) L) :
    rowMaxRankWeight F T = Finset.sup Finset.univ (fun i₁ : Fin n ↦ vecRankWeight F (T i₁)) := rfl

/-- The column max-rank distance
$d_{\mathrm{rk}_1}(T_1, T_2) = \max_{i_2} \mathrm{rank}_F (T_1 - T_2)[:, i_2]$. -/
noncomputable def colMaxRankDist {n : ℕ} (T₁ T₂ : Matrix (Fin n) (Fin n) L) : ℕ :=
  colMaxRankWeight F (T₁ - T₂)

theorem colMaxRankDist_def {n : ℕ} (T₁ T₂ : Matrix (Fin n) (Fin n) L) :
    colMaxRankDist F T₁ T₂ = colMaxRankWeight F (T₁ - T₂) := rfl

/-- The row max-rank distance
$d_{\mathrm{rk}_2}(T_1, T_2) = \max_{i_1} \mathrm{rank}_F (T_1 - T_2)[i_1, :]$. -/
noncomputable def rowMaxRankDist {n : ℕ} (T₁ T₂ : Matrix (Fin n) (Fin n) L) : ℕ :=
  rowMaxRankWeight F (T₁ - T₂)

theorem rowMaxRankDist_def {n : ℕ} (T₁ T₂ : Matrix (Fin n) (Fin n) L) :
    rowMaxRankDist F T₁ T₂ = rowMaxRankWeight F (T₁ - T₂) := rfl

/-- The minimum fibre distance $d_{\mathrm{fs}_3}(\mathcal{C})$ of a matrix code $\mathcal{C}$. -/
noncomputable def minFibreDist3 {n : ℕ} (C : Submodule L (Matrix (Fin n) (Fin n) L)) : ℕ :=
  sInf {d : ℕ | ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ fibreDist3 F A B = d}

theorem minFibreDist3_def {n : ℕ} (C : Submodule L (Matrix (Fin n) (Fin n) L)) :
    minFibreDist3 F C = sInf {d : ℕ | ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ fibreDist3 F A B = d} := rfl

/-- The minimum $1$-slice space distance $d_{\mathrm{ss}_1}(\mathcal{C})$ of a matrix code
$\mathcal{C}$. -/
noncomputable def minSliceDist1 {n : ℕ} (C : Submodule L (Matrix (Fin n) (Fin n) L)) : ℕ :=
  sInf {d : ℕ | ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ sliceDist1 F A B = d}

theorem minSliceDist1_def {n : ℕ} (C : Submodule L (Matrix (Fin n) (Fin n) L)) :
    minSliceDist1 F C = sInf {d : ℕ | ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ sliceDist1 F A B = d} := rfl

/-- The minimum $2$-slice space distance $d_{\mathrm{ss}_2}(\mathcal{C})$ of a matrix code
$\mathcal{C}$. -/
noncomputable def minSliceDist2 {n : ℕ} (C : Submodule L (Matrix (Fin n) (Fin n) L)) : ℕ :=
  sInf {d : ℕ | ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ sliceDist2 F A B = d}

theorem minSliceDist2_def {n : ℕ} (C : Submodule L (Matrix (Fin n) (Fin n) L)) :
    minSliceDist2 F C = sInf {d : ℕ | ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ sliceDist2 F A B = d} := rfl

variable {F}

@[simp, grind =] lemma colMaxRankWeight_zero {n : ℕ} :
    colMaxRankWeight F (0 : Matrix (Fin n) (Fin n) L) = 0 := by
  rw [colMaxRankWeight_def]
  exact Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ ↦ by
    change vecRankWeight F (0 : Fin n → L) ≤ 0; rw [vecRankWeight_zero])

@[simp, grind =] lemma rowMaxRankWeight_zero {n : ℕ} :
    rowMaxRankWeight F (0 : Matrix (Fin n) (Fin n) L) = 0 := by
  rw [rowMaxRankWeight_def]
  exact Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ ↦ by
    change vecRankWeight F (0 : Fin n → L) ≤ 0; rw [vecRankWeight_zero])

@[simp, grind =] lemma colMaxRankWeight_neg {n : ℕ} (T : Matrix (Fin n) (Fin n) L) :
    colMaxRankWeight F (-T) = colMaxRankWeight F T := by
  rw [colMaxRankWeight_def, colMaxRankWeight_def]
  refine congr_arg (Finset.sup Finset.univ) (funext fun i₂ ↦ ?_)
  exact vecRankWeight_neg (fun i₁ ↦ T i₁ i₂)

@[simp, grind =] lemma rowMaxRankWeight_neg {n : ℕ} (T : Matrix (Fin n) (Fin n) L) :
    rowMaxRankWeight F (-T) = rowMaxRankWeight F T := by
  rw [rowMaxRankWeight_def, rowMaxRankWeight_def]
  refine congr_arg (Finset.sup Finset.univ) (funext fun i₁ ↦ ?_)
  exact vecRankWeight_neg (T i₁)

lemma colMaxRankWeight_add_le {n : ℕ} (T₁ T₂ : Matrix (Fin n) (Fin n) L) :
    colMaxRankWeight F (T₁ + T₂) ≤ colMaxRankWeight F T₁ + colMaxRankWeight F T₂ := by
  rw [colMaxRankWeight_def, colMaxRankWeight_def, colMaxRankWeight_def]
  refine Finset.sup_le fun i₂ _ ↦ ?_
  have htri : vecRankWeight F (fun i₁ ↦ (T₁ + T₂) i₁ i₂) ≤
      vecRankWeight F (fun i₁ ↦ T₁ i₁ i₂) + vecRankWeight F (fun i₁ ↦ T₂ i₁ i₂) :=
    vecRankWeight_add_le (fun i₁ ↦ T₁ i₁ i₂) (fun i₁ ↦ T₂ i₁ i₂)
  exact le_trans htri (Nat.add_le_add
    (Finset.le_sup (f := fun j ↦ vecRankWeight F (fun i₁ ↦ T₁ i₁ j)) (Finset.mem_univ i₂))
    (Finset.le_sup (f := fun j ↦ vecRankWeight F (fun i₁ ↦ T₂ i₁ j)) (Finset.mem_univ i₂)))

lemma rowMaxRankWeight_add_le {n : ℕ} (T₁ T₂ : Matrix (Fin n) (Fin n) L) :
    rowMaxRankWeight F (T₁ + T₂) ≤ rowMaxRankWeight F T₁ + rowMaxRankWeight F T₂ := by
  rw [rowMaxRankWeight_def, rowMaxRankWeight_def, rowMaxRankWeight_def]
  refine Finset.sup_le fun i₁ _ ↦ ?_
  exact le_trans (vecRankWeight_add_le (T₁ i₁) (T₂ i₁)) (Nat.add_le_add
    (Finset.le_sup (f := fun i ↦ vecRankWeight F (T₁ i)) (Finset.mem_univ i₁))
    (Finset.le_sup (f := fun i ↦ vecRankWeight F (T₂ i)) (Finset.mem_univ i₁)))

lemma colMaxRankWeight_eq_zero_iff {n : ℕ} (T : Matrix (Fin n) (Fin n) L) :
    colMaxRankWeight F T = 0 ↔ T = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ colMaxRankWeight_zero⟩
  rw [colMaxRankWeight_def, ← Nat.le_zero, Finset.sup_le_iff] at h
  ext i₁ i₂
  have hcol : (fun r ↦ T r i₂) = 0 :=
    (vecRankWeight_eq_zero_iff (F := F) _).mp (Nat.eq_zero_of_le_zero (h i₂ (Finset.mem_univ _)))
  exact congr_fun hcol i₁

lemma rowMaxRankWeight_eq_zero_iff {n : ℕ} (T : Matrix (Fin n) (Fin n) L) :
    rowMaxRankWeight F T = 0 ↔ T = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rowMaxRankWeight_zero⟩
  rw [rowMaxRankWeight_def, ← Nat.le_zero, Finset.sup_le_iff] at h
  ext i₁ i₂
  have hrow : T i₁ = 0 :=
    (vecRankWeight_eq_zero_iff (F := F) _).mp (Nat.eq_zero_of_le_zero (h i₁ (Finset.mem_univ _)))
  exact congr_fun hrow i₂

@[simp] theorem fibreDist3_self {n : ℕ} (T : Matrix (Fin n) (Fin n) L) :
    fibreDist3 F T T = 0 := by
  simp [fibreDist3_def]

theorem fibreDist3_eq_zero_iff {n : ℕ} [FiniteDimensional F L]
    (T₁ T₂ : Matrix (Fin n) (Fin n) L) :
    fibreDist3 F T₁ T₂ = 0 ↔ T₁ = T₂ := by
  rw [fibreDist3_def, fibreWeight3_eq_zero_iff, sub_eq_zero]

theorem fibreDist3_comm {n : ℕ} (T₁ T₂ : Matrix (Fin n) (Fin n) L) :
    fibreDist3 F T₁ T₂ = fibreDist3 F T₂ T₁ := by
  rw [fibreDist3_def, fibreDist3_def, ← neg_sub, fibreWeight3_neg]

theorem fibreDist3_triangle {n : ℕ} [FiniteDimensional F L]
    (T₁ T₂ T₃ : Matrix (Fin n) (Fin n) L) :
    fibreDist3 F T₁ T₃ ≤ fibreDist3 F T₁ T₂ + fibreDist3 F T₂ T₃ := by
  rw [fibreDist3_def, fibreDist3_def, fibreDist3_def,
    show T₁ - T₃ = (T₁ - T₂) + (T₂ - T₃) by abel]
  exact fibreWeight3_add_le (T₁ - T₂) (T₂ - T₃)

@[simp] theorem sliceDist1_self {n : ℕ} (T : Matrix (Fin n) (Fin n) L) :
    sliceDist1 F T T = 0 := by
  simp [sliceDist1_def]

theorem sliceDist1_eq_zero_iff {n : ℕ} [FiniteDimensional F L]
    (T₁ T₂ : Matrix (Fin n) (Fin n) L) :
    sliceDist1 F T₁ T₂ = 0 ↔ T₁ = T₂ := by
  rw [sliceDist1_def, sliceWeight1_eq_zero_iff, sub_eq_zero]

theorem sliceDist1_comm {n : ℕ} (T₁ T₂ : Matrix (Fin n) (Fin n) L) :
    sliceDist1 F T₁ T₂ = sliceDist1 F T₂ T₁ := by
  rw [sliceDist1_def, sliceDist1_def, ← neg_sub, sliceWeight1_neg]

theorem sliceDist1_triangle {n : ℕ} [FiniteDimensional F L]
    (T₁ T₂ T₃ : Matrix (Fin n) (Fin n) L) :
    sliceDist1 F T₁ T₃ ≤ sliceDist1 F T₁ T₂ + sliceDist1 F T₂ T₃ := by
  rw [sliceDist1_def, sliceDist1_def, sliceDist1_def,
    show T₁ - T₃ = (T₁ - T₂) + (T₂ - T₃) by abel]
  exact sliceWeight1_add_le (T₁ - T₂) (T₂ - T₃)

@[simp] theorem sliceDist2_self {n : ℕ} (T : Matrix (Fin n) (Fin n) L) :
    sliceDist2 F T T = 0 := by
  simp [sliceDist2_def]

theorem sliceDist2_eq_zero_iff {n : ℕ} [FiniteDimensional F L]
    (T₁ T₂ : Matrix (Fin n) (Fin n) L) :
    sliceDist2 F T₁ T₂ = 0 ↔ T₁ = T₂ := by
  rw [sliceDist2_def, sliceWeight2_eq_zero_iff, sub_eq_zero]

theorem sliceDist2_comm {n : ℕ} (T₁ T₂ : Matrix (Fin n) (Fin n) L) :
    sliceDist2 F T₁ T₂ = sliceDist2 F T₂ T₁ := by
  rw [sliceDist2_def, sliceDist2_def, ← neg_sub, sliceWeight2_neg]

theorem sliceDist2_triangle {n : ℕ} [FiniteDimensional F L]
    (T₁ T₂ T₃ : Matrix (Fin n) (Fin n) L) :
    sliceDist2 F T₁ T₃ ≤ sliceDist2 F T₁ T₂ + sliceDist2 F T₂ T₃ := by
  rw [sliceDist2_def, sliceDist2_def, sliceDist2_def,
    show T₁ - T₃ = (T₁ - T₂) + (T₂ - T₃) by abel]
  exact sliceWeight2_add_le (T₁ - T₂) (T₂ - T₃)

@[simp] theorem colMaxRankDist_self {n : ℕ} (T : Matrix (Fin n) (Fin n) L) :
    colMaxRankDist F T T = 0 := by
  simp [colMaxRankDist_def]

theorem colMaxRankDist_eq_zero_iff {n : ℕ} (T₁ T₂ : Matrix (Fin n) (Fin n) L) :
    colMaxRankDist F T₁ T₂ = 0 ↔ T₁ = T₂ := by
  rw [colMaxRankDist_def, colMaxRankWeight_eq_zero_iff, sub_eq_zero]

theorem colMaxRankDist_comm {n : ℕ} (T₁ T₂ : Matrix (Fin n) (Fin n) L) :
    colMaxRankDist F T₁ T₂ = colMaxRankDist F T₂ T₁ := by
  rw [colMaxRankDist_def, colMaxRankDist_def, ← neg_sub, colMaxRankWeight_neg]

theorem colMaxRankDist_triangle {n : ℕ} (T₁ T₂ T₃ : Matrix (Fin n) (Fin n) L) :
    colMaxRankDist F T₁ T₃ ≤ colMaxRankDist F T₁ T₂ + colMaxRankDist F T₂ T₃ := by
  rw [colMaxRankDist_def, colMaxRankDist_def, colMaxRankDist_def,
    show T₁ - T₃ = (T₁ - T₂) + (T₂ - T₃) by abel]
  exact colMaxRankWeight_add_le (T₁ - T₂) (T₂ - T₃)

@[simp] theorem rowMaxRankDist_self {n : ℕ} (T : Matrix (Fin n) (Fin n) L) :
    rowMaxRankDist F T T = 0 := by
  simp [rowMaxRankDist_def]

theorem rowMaxRankDist_eq_zero_iff {n : ℕ} (T₁ T₂ : Matrix (Fin n) (Fin n) L) :
    rowMaxRankDist F T₁ T₂ = 0 ↔ T₁ = T₂ := by
  rw [rowMaxRankDist_def, rowMaxRankWeight_eq_zero_iff, sub_eq_zero]

theorem rowMaxRankDist_comm {n : ℕ} (T₁ T₂ : Matrix (Fin n) (Fin n) L) :
    rowMaxRankDist F T₁ T₂ = rowMaxRankDist F T₂ T₁ := by
  rw [rowMaxRankDist_def, rowMaxRankDist_def, ← neg_sub, rowMaxRankWeight_neg]

theorem rowMaxRankDist_triangle {n : ℕ} (T₁ T₂ T₃ : Matrix (Fin n) (Fin n) L) :
    rowMaxRankDist F T₁ T₃ ≤ rowMaxRankDist F T₁ T₂ + rowMaxRankDist F T₂ T₃ := by
  rw [rowMaxRankDist_def, rowMaxRankDist_def, rowMaxRankDist_def,
    show T₁ - T₃ = (T₁ - T₂) + (T₂ - T₃) by abel]
  exact rowMaxRankWeight_add_le (T₁ - T₂) (T₂ - T₃)

lemma colMaxRankWeight_le_sliceWeight1 {n : ℕ} [FiniteDimensional F L]
    (T : Matrix (Fin n) (Fin n) L) :
    colMaxRankWeight F T ≤ sliceWeight1 F T := by
  rw [colMaxRankWeight_def]
  exact Finset.sup_le fun i₂ _ ↦ vecRankWeight_col_le_sliceWeight1 T i₂

lemma rowMaxRankWeight_le_sliceWeight2 {n : ℕ} [FiniteDimensional F L]
    (T : Matrix (Fin n) (Fin n) L) :
    rowMaxRankWeight F T ≤ sliceWeight2 F T := by
  rw [rowMaxRankWeight_def]
  exact Finset.sup_le fun i₁ _ ↦ vecRankWeight_row_le_sliceWeight2 T i₁

lemma colMaxRankWeight_le_fibreWeight3 {n : ℕ} [FiniteDimensional F L]
    (T : Matrix (Fin n) (Fin n) L) :
    colMaxRankWeight F T ≤ fibreWeight3 F T := by
  rw [colMaxRankWeight_def]
  exact Finset.sup_le fun i₂ _ ↦ vecRankWeight_col_le_fibreWeight3 T i₂

lemma rowMaxRankWeight_le_fibreWeight3 {n : ℕ} [FiniteDimensional F L]
    (T : Matrix (Fin n) (Fin n) L) :
    rowMaxRankWeight F T ≤ fibreWeight3 F T := by
  rw [rowMaxRankWeight_def]
  exact Finset.sup_le fun i₁ _ ↦ vecRankWeight_row_le_fibreWeight3 T i₁

lemma le_minFibreDist3_iff {n : ℕ} (C : Submodule L (Matrix (Fin n) (Fin n) L))
    (hC : ∃ A ∈ C, A ≠ 0) (m : ℕ) :
    m ≤ minFibreDist3 F C ↔ ∀ A ∈ C, A ≠ 0 → m ≤ fibreWeight3 F A := by
  rcases hC with ⟨A₀, hA₀, hA₀_ne⟩
  have hne : {d : ℕ | ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ fibreDist3 F A B = d}.Nonempty :=
    ⟨fibreDist3 F A₀ 0, A₀, hA₀, 0, C.zero_mem, hA₀_ne, rfl⟩
  rw [minFibreDist3_def, le_csInf_iff' hne]
  exact ⟨fun h A hA hAne ↦
      h (fibreWeight3 F A) ⟨A, hA, 0, C.zero_mem, hAne, by simp [fibreDist3_def]⟩,
    fun h _ ⟨A, hA, B, hB, hAB, hd⟩ ↦
      hd ▸ by simpa [fibreDist3_def] using h (A - B) (C.sub_mem hA hB) (sub_ne_zero.mpr hAB)⟩

lemma le_minSliceDist1_iff {n : ℕ} (C : Submodule L (Matrix (Fin n) (Fin n) L))
    (hC : ∃ A ∈ C, A ≠ 0) (m : ℕ) :
    m ≤ minSliceDist1 F C ↔ ∀ A ∈ C, A ≠ 0 → m ≤ sliceWeight1 F A := by
  rcases hC with ⟨A₀, hA₀, hA₀_ne⟩
  have hne : {d : ℕ | ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ sliceDist1 F A B = d}.Nonempty :=
    ⟨sliceDist1 F A₀ 0, A₀, hA₀, 0, C.zero_mem, hA₀_ne, rfl⟩
  rw [minSliceDist1_def, le_csInf_iff' hne]
  exact ⟨fun h A hA hAne ↦
      h (sliceWeight1 F A) ⟨A, hA, 0, C.zero_mem, hAne, by simp [sliceDist1_def]⟩,
    fun h _ ⟨A, hA, B, hB, hAB, hd⟩ ↦
      hd ▸ by simpa [sliceDist1_def] using h (A - B) (C.sub_mem hA hB) (sub_ne_zero.mpr hAB)⟩

lemma le_minSliceDist2_iff {n : ℕ} (C : Submodule L (Matrix (Fin n) (Fin n) L))
    (hC : ∃ A ∈ C, A ≠ 0) (m : ℕ) :
    m ≤ minSliceDist2 F C ↔ ∀ A ∈ C, A ≠ 0 → m ≤ sliceWeight2 F A := by
  rcases hC with ⟨A₀, hA₀, hA₀_ne⟩
  have hne : {d : ℕ | ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ sliceDist2 F A B = d}.Nonempty :=
    ⟨sliceDist2 F A₀ 0, A₀, hA₀, 0, C.zero_mem, hA₀_ne, rfl⟩
  rw [minSliceDist2_def, le_csInf_iff' hne]
  exact ⟨fun h A hA hAne ↦
      h (sliceWeight2 F A) ⟨A, hA, 0, C.zero_mem, hAne, by simp [sliceDist2_def]⟩,
    fun h _ ⟨A, hA, B, hB, hAB, hd⟩ ↦
      hd ▸ by simpa [sliceDist2_def] using h (A - B) (C.sub_mem hA hB) (sub_ne_zero.mpr hAB)⟩

variable [Fintype F]

/-- Existence of a non-zero codeword in $\mathcal{C}_\alpha(\mathcal{S})$ whenever
$\mathcal{S}$ is non-empty. -/
lemma exists_ne_zero_mem_evalRothCode {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (S : Finset (Fin n × Fin n)) (hS : S.Nonempty) :
    ∃ C ∈ evalRothCode α S, C ≠ 0 := by
  rcases hS with ⟨s₀, hs₀⟩
  have hpos : 0 < Module.finrank L (evalRothCode α S) := by
    rw [finrank_evalRothCode α S]; exact Finset.card_pos.mpr ⟨s₀, hs₀⟩
  have hbot : evalRothCode α S ≠ ⊥ := fun h ↦ by
    rw [h, finrank_bot] at hpos; exact Nat.lt_irrefl 0 hpos
  exact Submodule.exists_mem_ne_zero_of_ne_bot hbot

/-- Lower bound on $w_{\mathrm{ss}_1}(C)$ for any non-zero
$C \in \mathcal{C}_\alpha(\mathcal{S})$. -/
lemma le_sliceWeight1_of_mem_evalRothCode {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (S : Finset (Fin n × Fin n)) {C : Matrix (Fin n) (Fin n) L}
    (hC : C ∈ evalRothCode α S) (hCne : C ≠ 0) :
    n - maxProj1 S ≤ sliceWeight1 F C := by
  have : FiniteDimensional F L := Module.Finite.of_basis α
  have hex : ∃ i₁ i₂ : Fin n, C i₁ i₂ ≠ 0 := by
    by_contra h; push Not at h; exact hCne (Matrix.ext h)
  rcases hex with ⟨i₁, i₂, hi⟩
  have hcol_ne : (fun r ↦ C r i₂) ≠ 0 := fun h0 ↦ hi (congr_fun h0 i₁)
  have h1 := le_vecRankWeight_of_mem_gabidulinCode (Nat.succ_le_of_lt (maxProj1_lt S)) α
    (col_mem_gabidulinCode_of_mem_evalRothCode α S hC i₂) hcol_ne
  have h2 := vecRankWeight_col_le_sliceWeight1 (F := F) C i₂
  omega

/-- Lower bound on $w_{\mathrm{ss}_2}(C)$ for any non-zero
$C \in \mathcal{C}_\alpha(\mathcal{S})$. -/
lemma le_sliceWeight2_of_mem_evalRothCode {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (S : Finset (Fin n × Fin n)) {C : Matrix (Fin n) (Fin n) L}
    (hC : C ∈ evalRothCode α S) (hCne : C ≠ 0) :
    n - maxProj2 S ≤ sliceWeight2 F C := by
  have : FiniteDimensional F L := Module.Finite.of_basis α
  have hex : ∃ i₁ i₂ : Fin n, C i₁ i₂ ≠ 0 := by
    by_contra h; push Not at h; exact hCne (Matrix.ext h)
  rcases hex with ⟨i₁, i₂, hi⟩
  have hrow_ne : C i₁ ≠ 0 := fun h0 ↦ hi (congr_fun h0 i₂)
  have h1 := le_vecRankWeight_of_mem_gabidulinCode (Nat.succ_le_of_lt (maxProj2_lt S)) α
    (row_mem_gabidulinCode_of_mem_evalRothCode α S hC i₁) hrow_ne
  change n - (maxProj2 S + 1) + 1 ≤ vecRankWeight F (C i₁) at h1
  have h2 := vecRankWeight_row_le_sliceWeight2 (F := F) C i₁
  omega

/-- Lower bound on $w_{\mathrm{fs}_3}(C)$ for any non-zero
$C \in \mathcal{C}_\alpha(\mathcal{S})$. -/
lemma le_fibreWeight3_of_mem_evalRothCode {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (S : Finset (Fin n × Fin n)) {C : Matrix (Fin n) (Fin n) L}
    (hC : C ∈ evalRothCode α S) (hCne : C ≠ 0) :
    n - max (maxProj1 S) (maxProj2 S) ≤ fibreWeight3 F C := by
  have : FiniteDimensional F L := Module.Finite.of_basis α
  have hex : ∃ i₁ i₂ : Fin n, C i₁ i₂ ≠ 0 := by
    by_contra h; push Not at h; exact hCne (Matrix.ext h)
  rcases hex with ⟨i₁, i₂, hi⟩
  have hcol_ne : (fun r ↦ C r i₂) ≠ 0 := fun h0 ↦ hi (congr_fun h0 i₁)
  have h1 := le_vecRankWeight_of_mem_gabidulinCode (Nat.succ_le_of_lt (maxProj1_lt S)) α
    (col_mem_gabidulinCode_of_mem_evalRothCode α S hC i₂) hcol_ne
  have h2 := vecRankWeight_col_le_fibreWeight3 (F := F) C i₂
  omega

/-- Proposition 3.23 (`\label{prop:UpperBoundDistance}`, part 1):
for a non-empty $\mathcal{S} \subseteq \llbracket 0, n - 1 \rrbracket^2$,
$d_{\mathrm{fs}_3}(\mathcal{C}_\alpha(\mathcal{S})) \ge
  n - \max\{\max \pi_1(\mathcal{S}), \max \pi_2(\mathcal{S})\}$. -/
theorem le_minFibreDist3_evalRothCode {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (S : Finset (Fin n × Fin n)) (hS : S.Nonempty) :
    n - max (maxProj1 S) (maxProj2 S) ≤ minFibreDist3 F (evalRothCode α S) := by
  rw [le_minFibreDist3_iff (evalRothCode α S) (exists_ne_zero_mem_evalRothCode α S hS)]
  exact fun _ hC hCne ↦ le_fibreWeight3_of_mem_evalRothCode α S hC hCne

/-- Proposition 3.23 (`\label{prop:UpperBoundDistance}`, part 2, $j = 1$):
for a non-empty $\mathcal{S} \subseteq \llbracket 0, n - 1 \rrbracket^2$,
$d_{\mathrm{ss}_1}(\mathcal{C}_\alpha(\mathcal{S})) \ge n - \max \pi_1(\mathcal{S})$. -/
theorem le_minSliceDist1_evalRothCode {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (S : Finset (Fin n × Fin n)) (hS : S.Nonempty) :
    n - maxProj1 S ≤ minSliceDist1 F (evalRothCode α S) := by
  rw [le_minSliceDist1_iff (evalRothCode α S) (exists_ne_zero_mem_evalRothCode α S hS)]
  exact fun _ hC hCne ↦ le_sliceWeight1_of_mem_evalRothCode α S hC hCne

/-- Proposition 3.23 (`\label{prop:UpperBoundDistance}`, part 2, $j = 2$):
for a non-empty $\mathcal{S} \subseteq \llbracket 0, n - 1 \rrbracket^2$,
$d_{\mathrm{ss}_2}(\mathcal{C}_\alpha(\mathcal{S})) \ge n - \max \pi_2(\mathcal{S})$. -/
theorem le_minSliceDist2_evalRothCode {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (S : Finset (Fin n × Fin n)) (hS : S.Nonempty) :
    n - maxProj2 S ≤ minSliceDist2 F (evalRothCode α S) := by
  rw [le_minSliceDist2_iff (evalRothCode α S) (exists_ne_zero_mem_evalRothCode α S hS)]
  exact fun _ hC hCne ↦ le_sliceWeight2_of_mem_evalRothCode α S hC hCne

end FibreAndSliceWeights

end Papers.arxiv_2604_16105
