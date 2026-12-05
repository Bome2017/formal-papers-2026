module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Hudoba de Badyn, Tyler Summers,
   "Optimizing Weighted Hodge Laplacian Flows on Simplicial Complexes", arXiv:2602.03763 (v1),
   https://arxiv.org/abs/2602.03763, DOI: https://doi.org/10.1109/CDC57313.2025.11312795.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex
public import Papers.arxiv_2602_03763.HodgeFlows
public import Papers.arxiv_2602_03763.SpectralOptimization

/-!
# Concrete Simplicial Examples, Vietoris–Rips Complexes, Non-Vacuity, and Errata Witnesses

Formalization of:
- Section II.C.1–2 (`initial.tex`, lines 250–277): explicit Hodge Laplacian formulas for
  2-dimensional complexes (`L_0, L_1, L_2`) and 1-dimensional complexes / edge consensus
  (`L_0, L_1`).
- Section V (`initial.tex`, line 532): closed-threshold Vietoris–Rips complex
  `closedVietorisRipsComplex` and its exact inclusion bridge with the canonical
  `AbstractSimplicialComplex.vietorisRipsComplex`.
- Joint non-vacuity witness on a 4-vertex complex `diamondComplex` (5 edges, 1 filled triangle,
  1 hollow triangle) where all three Hodge summands are simultaneously nontrivial and all
  hypotheses of Theorems 4–6, Corollary 7, and Propositions 8–9 are jointly satisfied.
- Compiling counterexamples on genuine `AbstractSimplicialComplex` carriers with strictly
  positive weights for the well-typed false statements (Items 1, 2, and 5) documented in
  `README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2602_03763.hodgeLaplacianMatrix_twoDim_formulas`,
  `hodgeLaplacianMatrix_oneDim_formulas`: Section II.C.1–2 formulas.
- `Papers.arxiv_2602_03763.closedVietorisRipsComplex`,
  `vietorisRipsComplex_le_closedVietorisRipsComplex`,
  `closedVietorisRipsComplex_le_vietorisRipsComplex`,
  `closedVietorisRipsComplex_eq_vietorisRipsComplex_of_no_eq_dist`: Section V Vietoris–Rips
  complex and canonical carrier bridge.
- `Papers.arxiv_2602_03763.edgeComplex`, `triangleComplex`, `diamondComplex`: concrete finite
  simplicial complexes on `Fin 2`, `Fin 3`, and `Fin 4`.
- `Papers.arxiv_2602_03763.erratum_thm4_part2_zero_eigenvalue`,
  `erratum_thm4_part3_shared_eigenvalue`,
  `erratum_hodgeLaplacian_not_symmetric`,
  `erratum_prop8_tracePseudoInverse_not_convex_in_lower_weights`,
  `erratum_prop9_minNonzeroEigenvalue_not_concave_and_unbounded`: compiling
  `README.md#formalization-notes` witnesses.
- `Papers.arxiv_2602_03763.diamondComplex_joint_nonvacuity`: joint non-vacuity witness for
  Theorems 4–6, Corollary 7, and Propositions 8–9.
-/

@[expose] public section

noncomputable section

open Matrix Set AbstractSimplicialComplex
open scoped BigOperators

namespace Papers.arxiv_2602_03763

/-! ### Part 1: Section II.C.1–2 Explicit Low-Dimensional Hodge Laplacian Formulas -/

section LowDimensionalExamples

variable {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  [Finite (TauCeti.SetLike.Face K)]

/-- **Section II.C.1** (`initial.tex`, lines 250–257): for a 2-dimensional simplicial complex
(no 3-simplices), the three weighted Hodge Laplacians are
`L_0 = W_0^{-1} B_1 W_1 B_1^T`,
`L_1 = W_1^{-1} B_2 W_2 B_2^T + B_1^T W_0^{-1} B_1 W_1`, and
`L_2 = B_2^T W_1^{-1} B_2 W_2`. -/
theorem hodgeLaplacianMatrix_twoDim_formulas (hdim : IsEmpty (K.RealizationCell 3))
    (w : ∀ n : ℕ, K.RealizationCell n → ℝ) :
    hodgeLaplacianMatrix K w 0 =
      invWeightMatrix K w 0 * incidenceMatrix K 0 *
        weightMatrix K w 1 * (incidenceMatrix K 0)ᵀ ∧
    hodgeLaplacianMatrix K w 1 =
      invWeightMatrix K w 1 * incidenceMatrix K 1 *
        weightMatrix K w 2 * (incidenceMatrix K 1)ᵀ +
      (incidenceMatrix K 0)ᵀ * invWeightMatrix K w 0 *
        incidenceMatrix K 0 * weightMatrix K w 1 ∧
    hodgeLaplacianMatrix K w 2 =
      (incidenceMatrix K 1)ᵀ * invWeightMatrix K w 1 *
        incidenceMatrix K 1 * weightMatrix K w 2 := by
  refine ⟨hodgeLaplacianMatrix_zero K w, ?_, ?_⟩
  · rw [hodgeLaplacianMatrix_def, upLaplacian_eq, downLaplacian_succ_eq]
  · rw [hodgeLaplacianMatrix_eq_down_of_isEmpty K w hdim, downLaplacian_succ_eq]

/-- **Section II.C.2** (`initial.tex`, lines 268–275): for a 1-dimensional simplicial complex
(graph, no 2-simplices), the two weighted Hodge Laplacians are the weighted graph Laplacian
`L_0 = W_0^{-1} B_1 W_1 B_1^T` and the weighted edge Laplacian
`L_1 = B_1^T W_0^{-1} B_1 W_1`. -/
theorem hodgeLaplacianMatrix_oneDim_formulas (hdim : IsEmpty (K.RealizationCell 2))
    (w : ∀ n : ℕ, K.RealizationCell n → ℝ) :
    hodgeLaplacianMatrix K w 0 =
      invWeightMatrix K w 0 * incidenceMatrix K 0 *
        weightMatrix K w 1 * (incidenceMatrix K 0)ᵀ ∧
    hodgeLaplacianMatrix K w 1 =
      (incidenceMatrix K 0)ᵀ * invWeightMatrix K w 0 *
        incidenceMatrix K 0 * weightMatrix K w 1 :=
  ⟨hodgeLaplacianMatrix_zero K w,
    by rw [hodgeLaplacianMatrix_eq_down_of_isEmpty K w hdim, downLaplacian_succ_eq]⟩

end LowDimensionalExamples

/-! ### Part 2: Section V Closed-Threshold Vietoris–Rips Complex -/

section VietorisRips

/-- Closed-threshold Vietoris–Rips complex (`initial.tex`, Section V, line 532): a nonempty finite
subset `σ` of a metric space `X` is a simplex iff `dist x y ≤ ε` for all `x, y ∈ σ`. -/
def closedVietorisRipsComplex (X : Type*) [PseudoMetricSpace X] (ε : ℝ) (hε : 0 ≤ ε) :
    AbstractSimplicialComplex X where
  faces := {σ : Finset X | σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ ε}
  isRelLowerSet_faces := by
    intro σ hσ
    exact ⟨hσ.1, fun τ hτσ hτne ↦ ⟨hτne, fun x hx y hy ↦ hσ.2 x (hτσ hx) y (hτσ hy)⟩⟩
  singleton_mem := fun v ↦ ⟨Finset.singleton_nonempty v, by
    intro x hx y hy
    simp only [Finset.mem_singleton] at hx hy
    subst hx; subst hy
    simpa [dist_self] using hε⟩

/-- Membership characterization for `closedVietorisRipsComplex`. -/
@[simp, grind =]
theorem mem_closedVietorisRipsComplex_iff {X : Type*} [PseudoMetricSpace X] {ε : ℝ}
    {hε : 0 ≤ ε} {σ : Finset X} :
    σ ∈ closedVietorisRipsComplex X ε hε ↔
      σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ ε := Iff.rfl

/-- Monotonicity of `closedVietorisRipsComplex` in the threshold `ε`. -/
theorem closedVietorisRipsComplex_mono (X : Type*) [PseudoMetricSpace X] {ε₁ ε₂ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (h : ε₁ ≤ ε₂) :
    closedVietorisRipsComplex X ε₁ hε₁ ≤ closedVietorisRipsComplex X ε₂ hε₂ :=
  fun _ hσ ↦ ⟨hσ.1, fun x hx y hy ↦ (hσ.2 x hx y hy).trans h⟩

/-- Inclusion of the canonical open-threshold `vietorisRipsComplex` into
`closedVietorisRipsComplex` at the same threshold `ε > 0`. -/
theorem vietorisRipsComplex_le_closedVietorisRipsComplex (X : Type*) [PseudoMetricSpace X]
    {ε : ℝ} (hε : 0 < ε) :
    vietorisRipsComplex X ε hε ≤ closedVietorisRipsComplex X ε hε.le := by
  intro σ hσ
  have hσ' : σ ∈ vietorisRipsComplex X ε hε := hσ
  rw [mem_vietorisRipsComplex_iff] at hσ'
  exact ⟨hσ'.1, fun x hx y hy ↦ (hσ'.2 x hx y hy).le⟩

/-- Inclusion of `closedVietorisRipsComplex` at threshold `ε` into `vietorisRipsComplex` at any
strictly larger threshold `r > ε`. -/
theorem closedVietorisRipsComplex_le_vietorisRipsComplex (X : Type*) [PseudoMetricSpace X]
    {ε r : ℝ} (hε : 0 ≤ ε) (hr : 0 < r) (h : ε < r) :
    closedVietorisRipsComplex X ε hε ≤ vietorisRipsComplex X r hr := by
  intro σ hσ
  change σ ∈ vietorisRipsComplex X r hr
  rw [mem_vietorisRipsComplex_iff]
  exact ⟨hσ.1, fun x hx y hy ↦ lt_of_le_of_lt (hσ.2 x hx y hy) h⟩

/-- Exact agreement between `closedVietorisRipsComplex` and canonical `vietorisRipsComplex`
whenever no pair of points attains distance exactly equal to `ε`. -/
theorem closedVietorisRipsComplex_eq_vietorisRipsComplex_of_no_eq_dist (X : Type*)
    [PseudoMetricSpace X] {ε : ℝ} (hε : 0 < ε) (hno : ∀ x y : X, dist x y ≠ ε) :
    closedVietorisRipsComplex X ε hε.le = vietorisRipsComplex X ε hε := by
  apply le_antisymm
  · intro σ hσ
    change σ ∈ vietorisRipsComplex X ε hε
    rw [mem_vietorisRipsComplex_iff]
    exact ⟨hσ.1, fun x hx y hy ↦ lt_of_le_of_ne (hσ.2 x hx y hy) (hno x y)⟩
  · exact vietorisRipsComplex_le_closedVietorisRipsComplex X hε

end VietorisRips

/-! ### Part 3: Concrete 1-Simplex `edgeComplex` and Errata 1, 5.1–5.3 -/

section EdgeComplexAndErrata

/-- The 1-simplex `K_2` on `Fin 2`: 2 vertices `{0}, {1}` and 1 edge `{0, 1}`. -/
def edgeComplex : AbstractSimplicialComplex (Fin 2) := ⊤

/-- Vertex `0` of `edgeComplex`. -/
def edgeV0 : edgeComplex.RealizationCell 0 := RealizationCell.vertex edgeComplex 0

/-- Vertex `1` of `edgeComplex`. -/
def edgeV1 : edgeComplex.RealizationCell 0 := RealizationCell.vertex edgeComplex 1

/-- The unique 1-cell `{0, 1}` of `edgeComplex`. -/
def edgeE01 : edgeComplex.RealizationCell 1 :=
  ⟨⟨{0, 1}, Finset.insert_nonempty 0 {1}⟩, by decide⟩

private lemma edgeV0_ne_edgeV1 : edgeV0 ≠ edgeV1 := by
  intro h
  have h1 : edgeV0.1.1 = edgeV1.1.1 := congrArg (fun c ↦ c.1.1) h
  simp only [edgeV0, edgeV1, RealizationCell.vertex_val] at h1
  exact absurd h1 (by decide)

private lemma edgeComplex_cell0_eq (c : edgeComplex.RealizationCell 0) :
    c = edgeV0 ∨ c = edgeV1 := by
  have h := c.eq_vertex
  generalize hv : c.vertexEmbedding 0 = v at h
  fin_cases v
  · exact Or.inl h
  · exact Or.inr h

private lemma edgeComplex_cell1_eq (c : edgeComplex.RealizationCell 1) :
    c = edgeE01 := by
  apply RealizationCell.ext
  have hsub : c.1.1 ⊆ Finset.univ := Finset.subset_univ _
  have hcard : c.1.1.card = (Finset.univ : Finset (Fin 2)).card := by
    rw [c.2]; decide
  have heq : c.1.1 = Finset.univ := Finset.eq_of_subset_of_card_le hsub hcard.ge
  rw [heq]
  change (Finset.univ : Finset (Fin 2)) = {0, 1}
  decide

private lemma edgeComplex_cell2_isEmpty : IsEmpty (edgeComplex.RealizationCell 2) :=
  ⟨fun c ↦ by
    have hle : c.1.1.card ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_le_univ _
    have hcard : c.1.1.card = 3 := c.2
    have huniv : (Finset.univ : Finset (Fin 2)).card = 2 := by decide
    omega⟩

private lemma edgeComplex_univ0 :
    (Finset.univ : Finset (edgeComplex.RealizationCell 0)) = {edgeV0, edgeV1} := by
  ext c
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact edgeComplex_cell0_eq c

private lemma edgeComplex_univ1 :
    (Finset.univ : Finset (edgeComplex.RealizationCell 1)) = {edgeE01} := by
  ext c
  simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
  exact edgeComplex_cell1_eq c

private lemma edgeE01_face_zero : edgeE01.face 0 = edgeV1 := by
  have hlt : edgeE01.vertexEmbedding 0 < edgeE01.vertexEmbedding 1 :=
    edgeE01.strictMono_vertexEmbedding (by decide)
  have h0 : edgeE01.vertexEmbedding 0 = 0 := by omega
  apply RealizationCell.ext
  rw [RealizationCell.face_val, h0]
  simp only [edgeE01, edgeV1, RealizationCell.vertex_val]
  decide

private lemma edgeE01_face_one : edgeE01.face 1 = edgeV0 := by
  have hlt : edgeE01.vertexEmbedding 0 < edgeE01.vertexEmbedding 1 :=
    edgeE01.strictMono_vertexEmbedding (by decide)
  have h1 : edgeE01.vertexEmbedding 1 = 1 := by omega
  apply RealizationCell.ext
  rw [RealizationCell.face_val, h1]
  simp only [edgeE01, edgeV0, RealizationCell.vertex_val]
  decide

private lemma edgeComplex_B1_v1 : incidenceMatrix edgeComplex 0 edgeV1 edgeE01 = 1 := by
  rw [← edgeE01_face_zero, incidenceMatrix_apply_face]
  norm_num

private lemma edgeComplex_B1_v0 : incidenceMatrix edgeComplex 0 edgeV0 edgeE01 = -1 := by
  rw [← edgeE01_face_one, incidenceMatrix_apply_face]
  norm_num

/-- **Erratum 1 witness** (Theorem 4, Part 2, `thr:1`, `initial.tex` line 293):
when `λ = 0`, the constant `0`-chain `v = (1, 1)` on `edgeComplex` (`K_2`) with unit weights is
a nonzero `0`-eigenvector of `L_0^u`, yet `B_1^T v = 0`, so `B_1^T v` is not an eigenvector of
`L_1^d`. Thus the condition `λ ≠ 0` is required in Theorem 4 Part 2. -/
theorem erratum_thm4_part2_zero_eigenvalue :
    ∃ v : edgeComplex.RealizationCell 0 → ℝ,
      v ≠ 0 ∧
      upLaplacian edgeComplex edgeComplex.unitSimplicialWeight 0 *ᵥ v = (0 : ℝ) • v ∧
      coboundaryMatrix edgeComplex 0 *ᵥ v = 0 := by
  refine ⟨fun _ ↦ 1, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h edgeV0
    norm_num at h0
  · have hcb : coboundaryMatrix edgeComplex 0 *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
      ext e
      rw [edgeComplex_cell1_eq e]
      simp only [coboundaryMatrix_def, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        edgeComplex_univ0, Finset.sum_pair edgeV0_ne_edgeV1, edgeComplex_B1_v0,
        edgeComplex_B1_v1, Pi.zero_apply]
      ring
    rw [upLaplacian_def, ← Matrix.mulVec_mulVec, hcb, Matrix.mulVec_zero, zero_smul]
  · ext e
    rw [edgeComplex_cell1_eq e]
    simp only [coboundaryMatrix_def, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      edgeComplex_univ0, Finset.sum_pair edgeV0_ne_edgeV1, edgeComplex_B1_v0,
      edgeComplex_B1_v1, Pi.zero_apply]
    ring

/-- Strictly positive nonuniform weight on `edgeComplex` with `w_0(v0) = 1`, `w_0(v1) = 2`,
and `w_1(e01) = 1`. -/
def edgeAsymWeight : ∀ n : ℕ, edgeComplex.RealizationCell n → ℝ
  | 0, c => if c = edgeV0 then 1 else 2
  | _ + 1, _ => 1

private lemma edgeAsymWeight_pos : edgeComplex.IsPositiveSimplicialWeight edgeAsymWeight := by
  intro n c
  cases n with
  | zero =>
    dsimp [edgeAsymWeight]
    split_ifs <;> norm_num
  | succ m =>
    dsimp [edgeAsymWeight]
    norm_num

/-- **Erratum 5.1 witness** (Propositions 8 and 9, `initial.tex` lines 485–525):
for nonuniform `k`-level weights `W_k`, the matrix `L_k` is not symmetric. On `edgeComplex` at
`k = 0` with strictly positive weights `w_0 = (1, 2)` and `w_1 = (1)`, `L_0(v0, v1) = -1` while
`L_0(v1, v0) = -1/2`, so `L_0 ≠ L_0ᵀ`. -/
theorem erratum_hodgeLaplacian_not_symmetric :
    edgeComplex.IsPositiveSimplicialWeight edgeAsymWeight ∧
      hodgeLaplacianMatrix edgeComplex edgeAsymWeight 0 ≠
        (hodgeLaplacianMatrix edgeComplex edgeAsymWeight 0)ᵀ := by
  refine ⟨edgeAsymWeight_pos, ?_⟩
  intro hsym
  have hent := congrFun (congrFun hsym edgeV0) edgeV1
  simp only [hodgeLaplacianMatrix_zero, invWeightMatrix_def, weightMatrix_def,
    Matrix.transpose_apply, Matrix.mul_apply, Matrix.diagonal_apply, edgeComplex_univ0,
    edgeComplex_univ1, Finset.sum_singleton, Finset.sum_pair edgeV0_ne_edgeV1, edgeComplex_B1_v0,
    edgeComplex_B1_v1, edgeV0_ne_edgeV1, edgeV0_ne_edgeV1.symm, ↓reduceIte, edgeAsymWeight] at hent
  norm_num at hent

/-- Strictly positive simplex-normalized lower vertex weights `w_0 = (a, 1 - a)` with fixed
unit edge weight `W_1 = I_1` on `edgeComplex`. -/
def edgeLowerWeight (a : ℝ) : ∀ n : ℕ, edgeComplex.RealizationCell n → ℝ
  | 0, c => if c = edgeV0 then a else 1 - a
  | _ + 1, _ => 1

/-- For `a ∈ (0, 1)`, `edgeLowerWeight a` is strictly positive and satisfies `∑ w_0 = 1`. -/
theorem edgeLowerWeight_pos_and_sum {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    edgeComplex.IsPositiveSimplicialWeight (edgeLowerWeight a) ∧
      ∑ v : edgeComplex.RealizationCell 0, edgeLowerWeight a 0 v = 1 := by
  refine ⟨fun n c ↦ ?_, ?_⟩
  · cases n with
    | zero =>
      dsimp [edgeLowerWeight]
      split_ifs <;> linarith
    | succ m =>
      dsimp [edgeLowerWeight]
      norm_num
  · rw [edgeComplex_univ0, Finset.sum_pair edgeV0_ne_edgeV1]
    simp [edgeLowerWeight, edgeV0_ne_edgeV1.symm]

private lemma edgeLowerWeight_L1_entry (a : ℝ) :
    hodgeLaplacianMatrix edgeComplex (edgeLowerWeight a) 1 edgeE01 edgeE01 =
      a⁻¹ + (1 - a)⁻¹ := by
  have h1 := (hodgeLaplacianMatrix_oneDim_formulas edgeComplex edgeComplex_cell2_isEmpty
    (edgeLowerWeight a)).2
  rw [h1]
  simp only [invWeightMatrix_def, weightMatrix_def, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.diagonal_apply, edgeComplex_univ0, edgeComplex_univ1, Finset.sum_singleton,
    Finset.sum_pair edgeV0_ne_edgeV1, edgeComplex_B1_v0, edgeComplex_B1_v1,
    edgeV0_ne_edgeV1, edgeV0_ne_edgeV1.symm, ↓reduceIte, edgeLowerWeight]
  ring

private lemma edgeLowerWeight_L1_eq_smul (a : ℝ) :
    hodgeLaplacianMatrix edgeComplex (edgeLowerWeight a) 1 =
      (a⁻¹ + (1 - a)⁻¹) • (1 : Matrix _ _ ℝ) := by
  ext e₁ e₂
  rw [edgeComplex_cell1_eq e₁, edgeComplex_cell1_eq e₂, edgeLowerWeight_L1_entry]
  simp

private lemma edgeLowerWeight_L1_posDef {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (hodgeLaplacianMatrix edgeComplex (edgeLowerWeight a) 1).PosDef := by
  rw [edgeLowerWeight_L1_eq_smul]
  have hpos : 0 < a⁻¹ + (1 - a)⁻¹ := add_pos (inv_pos.mpr ha0) (inv_pos.mpr (by linarith))
  exact Matrix.PosDef.one.smul hpos

/-- Explicit pseudoinverse trace formula on `edgeComplex` at `k = 1`:
`tr(L_1(a)^+) = a (1 - a)` for `a ∈ (0, 1)`. -/
theorem edgeLowerWeight_tracePseudoInverse {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (hodgeLaplacianMatrix edgeComplex (edgeLowerWeight a) 1).hermitianPseudoInverse.trace =
      a * (1 - a) := by
  have hPos := edgeLowerWeight_L1_posDef ha0 ha1
  rw [Matrix.hermitianPseudoInverse_of_posDef hPos]
  have hsum_pos : 0 < a⁻¹ + (1 - a)⁻¹ := add_pos (inv_pos.mpr ha0) (inv_pos.mpr (by linarith))
  have hinv :
      (hodgeLaplacianMatrix edgeComplex (edgeLowerWeight a) 1)⁻¹ =
        (a⁻¹ + (1 - a)⁻¹)⁻¹ • (1 : Matrix _ _ ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [edgeLowerWeight_L1_eq_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ hsum_pos.ne', one_smul]
  rw [hinv, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  have hcard : Fintype.card (edgeComplex.RealizationCell 1) = 1 := by
    change Finset.univ.card = 1
    rw [edgeComplex_univ1, Finset.card_singleton]
  rw [hcard, Nat.cast_one, mul_one]
  have h1a : 1 - a ≠ 0 := by linarith
  field_simp [ha0.ne', h1a]
  ring

/-- Explicit smallest nonzero eigenvalue formula on `edgeComplex` at `k = 1`:
`λ_min^+(L_1(a)) = a⁻¹ + (1 - a)⁻¹` for `a ∈ (0, 1)`. -/
theorem edgeLowerWeight_minNonzeroEigenvalue {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    minNonzeroEigenvalue (hodgeLaplacianMatrix edgeComplex (edgeLowerWeight a) 1) =
      a⁻¹ + (1 - a)⁻¹ := by
  let lam := a⁻¹ + (1 - a)⁻¹
  have hlam : 0 < lam := add_pos (inv_pos.mpr ha0) (inv_pos.mpr (by linarith))
  have hEq : hodgeLaplacianMatrix edgeComplex (edgeLowerWeight a) 1 = lam • 1 :=
    edgeLowerWeight_L1_eq_smul a
  rw [minNonzeroEigenvalue_def]
  have hset :
      {r : ℝ | ∃ x : edgeComplex.RealizationCell 1 → ℝ,
        x ⬝ᵥ x = 1 ∧
        (∀ v : edgeComplex.RealizationCell 1 → ℝ,
          hodgeLaplacianMatrix edgeComplex (edgeLowerWeight a) 1 *ᵥ v = 0 → v ⬝ᵥ x = 0) ∧
        r = x ⬝ᵥ (hodgeLaplacianMatrix edgeComplex (edgeLowerWeight a) 1 *ᵥ x)} = {lam} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx1, -, rfl⟩
      rw [hEq, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hx1, mul_one]
    · rintro rfl
      refine ⟨fun _ ↦ 1, ?_, ?_, ?_⟩
      · simp [dotProduct, edgeComplex_univ1]
      · intro v hv
        rw [hEq, Matrix.smul_mulVec, Matrix.one_mulVec] at hv
        have hv0 : v = 0 := (smul_eq_zero.mp hv).resolve_left hlam.ne'
        rw [hv0, zero_dotProduct]
      · rw [hEq, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
        simp [dotProduct, edgeComplex_univ1]
  rw [hset, csInf_singleton]

/-- **Erratum 5.2 witness** (Proposition 8, `sdp-traceinv`, `initial.tex` lines 485–507):
`tr(L_k^+)` is NOT convex in the lower weights `w_{k-1}` when `W_k` is fixed. On `edgeComplex`
at `k = 1` with `W_1 = I_1` and `w_0(a) = (a, 1 - a)` on the simplex, `tr(L_1(a)^+) = a (1 - a)`
strictly violates Jensen's inequality at `a₁ = 1/4` and `a₂ = 3/4`:
`tr(L_1(1/2)^+) = 1/4 > 3/16 = (1/2) tr(L_1(1/4)^+) + (1/2) tr(L_1(3/4)^+)`. -/
theorem erratum_prop8_tracePseudoInverse_not_convex_in_lower_weights :
    (1 / 2 : ℝ) *
        (hodgeLaplacianMatrix edgeComplex
          (edgeLowerWeight (1 / 4)) 1).hermitianPseudoInverse.trace +
      (1 / 2 : ℝ) *
        (hodgeLaplacianMatrix edgeComplex
          (edgeLowerWeight (3 / 4)) 1).hermitianPseudoInverse.trace <
      (hodgeLaplacianMatrix edgeComplex
        (edgeLowerWeight (1 / 2)) 1).hermitianPseudoInverse.trace := by
  rw [edgeLowerWeight_tracePseudoInverse (by norm_num) (by norm_num),
    edgeLowerWeight_tracePseudoInverse (by norm_num) (by norm_num),
    edgeLowerWeight_tracePseudoInverse (by norm_num) (by norm_num)]
  norm_num

/-- **Erratum 5.3 witness** (Proposition 9, `sdp-mineig`, `initial.tex` lines 511–525):
`λ_min^+(L_k)` is NOT concave in the lower weights `w_{k-1}`, and maximizing it over
`w_{k-1} ≥ 0, ∑ w_{k-1} = 1` is unbounded above. On `edgeComplex` at `k = 1` with `W_1 = I_1`
and `w_0(a) = (a, 1 - a)`:
1. `λ_min^+(L_1(1/2)) = 4 < 16/3 = (1/2) λ_min^+(L_1(1/4)) + (1/2) λ_min^+(L_1(3/4))`,
2. For every `M : ℝ`, there exists `a ∈ (0, 1)` with `λ_min^+(L_1(a)) > M`. -/
theorem erratum_prop9_minNonzeroEigenvalue_not_concave_and_unbounded :
    (minNonzeroEigenvalue (hodgeLaplacianMatrix edgeComplex (edgeLowerWeight (1 / 2)) 1) <
      (1 / 2 : ℝ) *
          minNonzeroEigenvalue (hodgeLaplacianMatrix edgeComplex (edgeLowerWeight (1 / 4)) 1) +
        (1 / 2 : ℝ) *
          minNonzeroEigenvalue (hodgeLaplacianMatrix edgeComplex (edgeLowerWeight (3 / 4)) 1)) ∧
    (∀ M : ℝ, ∃ a : ℝ, 0 < a ∧ a < 1 ∧
      M < minNonzeroEigenvalue (hodgeLaplacianMatrix edgeComplex (edgeLowerWeight a) 1)) := by
  constructor
  · rw [edgeLowerWeight_minNonzeroEigenvalue (by norm_num) (by norm_num),
      edgeLowerWeight_minNonzeroEigenvalue (by norm_num) (by norm_num),
      edgeLowerWeight_minNonzeroEigenvalue (by norm_num) (by norm_num)]
    norm_num
  · intro M
    let a : ℝ := (max M 0 + 2)⁻¹
    have hden : 0 < max M 0 + 2 := by linarith [le_max_right M 0]
    have ha0 : 0 < a := inv_pos.mpr hden
    have ha1 : a < 1 := by
      dsimp [a]
      rw [inv_lt_one_iff₀]
      right
      linarith [le_max_right M 0]
    refine ⟨a, ha0, ha1, ?_⟩
    rw [edgeLowerWeight_minNonzeroEigenvalue ha0 ha1]
    have hpos2 : 0 < (1 - a)⁻¹ := inv_pos.mpr (by linarith)
    have hinv : a⁻¹ = max M 0 + 2 := inv_inv _
    linarith [le_max_left M 0]

end EdgeComplexAndErrata

/-! ### Part 4: Concrete 2-Simplex `triangleComplex` and Erratum 2 -/

section TriangleComplexAndErratum2

/-- The filled 2-simplex `Δ_2` on `Fin 3`: 3 vertices, 3 edges, and 1 face `{0, 1, 2}`. -/
def triangleComplex : AbstractSimplicialComplex (Fin 3) := ⊤

/-- Vertex `0` of `triangleComplex`. -/
def triV0 : triangleComplex.RealizationCell 0 := RealizationCell.vertex triangleComplex 0
/-- Vertex `1` of `triangleComplex`. -/
def triV1 : triangleComplex.RealizationCell 0 := RealizationCell.vertex triangleComplex 1
/-- Vertex `2` of `triangleComplex`. -/
def triV2 : triangleComplex.RealizationCell 0 := RealizationCell.vertex triangleComplex 2

/-- Edge `{0, 1}` of `triangleComplex`. -/
def triE01 : triangleComplex.RealizationCell 1 :=
  ⟨⟨{0, 1}, Finset.insert_nonempty 0 {1}⟩, by decide⟩

/-- Edge `{0, 2}` of `triangleComplex`. -/
def triE02 : triangleComplex.RealizationCell 1 :=
  ⟨⟨{0, 2}, Finset.insert_nonempty 0 {2}⟩, by decide⟩

/-- Edge `{1, 2}` of `triangleComplex`. -/
def triE12 : triangleComplex.RealizationCell 1 :=
  ⟨⟨{1, 2}, Finset.insert_nonempty 1 {2}⟩, by decide⟩

/-- The unique 2-cell `{0, 1, 2}` of `triangleComplex`. -/
def triF012 : triangleComplex.RealizationCell 2 :=
  ⟨⟨{0, 1, 2}, Finset.insert_nonempty 0 {1, 2}⟩, by decide⟩

private lemma tri_cell0_cases (c : triangleComplex.RealizationCell 0) :
    c = triV0 ∨ c = triV1 ∨ c = triV2 := by
  have h := c.eq_vertex
  generalize hv : c.vertexEmbedding 0 = v at h
  fin_cases v
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

private lemma tri_cell1_cases (c : triangleComplex.RealizationCell 1) :
    c = triE01 ∨ c = triE02 ∨ c = triE12 := by
  have hlt : c.vertexEmbedding 0 < c.vertexEmbedding 1 :=
    c.strictMono_vertexEmbedding (by decide)
  have himg : c.1.1 = {c.vertexEmbedding 0, c.vertexEmbedding 1} := by
    rw [← c.image_vertexEmbedding]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  generalize ha : c.vertexEmbedding 0 = a at hlt himg
  generalize hb : c.vertexEmbedding 1 = b at hlt himg
  fin_cases a <;> fin_cases b
  · exact absurd hlt (by decide)
  · exact Or.inl (RealizationCell.ext himg)
  · exact Or.inr (Or.inl (RealizationCell.ext himg))
  · exact absurd hlt (by decide)
  · exact absurd hlt (by decide)
  · exact Or.inr (Or.inr (RealizationCell.ext himg))
  · exact absurd hlt (by decide)
  · exact absurd hlt (by decide)
  · exact absurd hlt (by decide)

private lemma tri_cell2_eq (c : triangleComplex.RealizationCell 2) : c = triF012 := by
  apply RealizationCell.ext
  have hsub : c.1.1 ⊆ Finset.univ := Finset.subset_univ _
  have hcard : c.1.1.card = (Finset.univ : Finset (Fin 3)).card := by rw [c.2]; decide
  rw [Finset.eq_of_subset_of_card_le hsub hcard.ge]
  change (Finset.univ : Finset (Fin 3)) = {0, 1, 2}
  decide

private lemma triV0_ne_triV1 : triV0 ≠ triV1 := by
  intro h; have h1 := congrArg (fun c ↦ c.1.1) h
  simp only [triV0, triV1, RealizationCell.vertex_val] at h1; exact absurd h1 (by decide)
private lemma triV0_ne_triV2 : triV0 ≠ triV2 := by
  intro h; have h1 := congrArg (fun c ↦ c.1.1) h
  simp only [triV0, triV2, RealizationCell.vertex_val] at h1; exact absurd h1 (by decide)
private lemma triV1_ne_triV2 : triV1 ≠ triV2 := by
  intro h; have h1 := congrArg (fun c ↦ c.1.1) h
  simp only [triV1, triV2, RealizationCell.vertex_val] at h1; exact absurd h1 (by decide)
private lemma triE01_ne_triE02 : triE01 ≠ triE02 := by
  intro h; have h1 := congrArg (fun c ↦ c.1.1) h
  change ({0, 1} : Finset (Fin 3)) = {0, 2} at h1; exact absurd h1 (by decide)
private lemma triE01_ne_triE12 : triE01 ≠ triE12 := by
  intro h; have h1 := congrArg (fun c ↦ c.1.1) h
  change ({0, 1} : Finset (Fin 3)) = {1, 2} at h1; exact absurd h1 (by decide)
private lemma triE02_ne_triE12 : triE02 ≠ triE12 := by
  intro h; have h1 := congrArg (fun c ↦ c.1.1) h
  change ({0, 2} : Finset (Fin 3)) = {1, 2} at h1; exact absurd h1 (by decide)

private lemma tri_univ0 :
    (Finset.univ : Finset (triangleComplex.RealizationCell 0)) = {triV0, triV1, triV2} := by
  ext c; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact tri_cell0_cases c

private lemma tri_univ1 :
    (Finset.univ : Finset (triangleComplex.RealizationCell 1)) = {triE01, triE02, triE12} := by
  ext c; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact tri_cell1_cases c

private lemma tri_univ2 :
    (Finset.univ : Finset (triangleComplex.RealizationCell 2)) = {triF012} := by
  ext c; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
  exact tri_cell2_eq c

private lemma tri_face_pair (e : triangleComplex.RealizationCell 1) (a b : Fin 3) (hab : a < b)
    (he : e.1.1 = {a, b}) :
    e.face 0 = RealizationCell.vertex triangleComplex b ∧
      e.face 1 = RealizationCell.vertex triangleComplex a := by
  have hlt := e.strictMono_vertexEmbedding (show (0 : Fin 2) < 1 by decide)
  have hm0 : e.vertexEmbedding 0 ∈ ({a, b} : Finset (Fin 3)) := he ▸ e.vertexEmbedding_mem 0
  have hm1 : e.vertexEmbedding 1 ∈ ({a, b} : Finset (Fin 3)) := he ▸ e.vertexEmbedding_mem 1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
  have h0 : e.vertexEmbedding 0 = a := by omega
  have h1 : e.vertexEmbedding 1 = b := by omega
  constructor
  · apply RealizationCell.ext
    rw [RealizationCell.face_val, h0, he, RealizationCell.vertex_val]
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl⟩
      · exact absurd rfl hne
      · rfl
    · rintro rfl; exact ⟨hab.ne', Or.inr rfl⟩
  · apply RealizationCell.ext
    rw [RealizationCell.face_val, h1, he, RealizationCell.vertex_val]
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl⟩
      · rfl
      · exact absurd rfl hne
    · rintro rfl; exact ⟨hab.ne, Or.inl rfl⟩

private lemma triF012_faces :
    triF012.face 0 = triE12 ∧ triF012.face 1 = triE02 ∧ triF012.face 2 = triE01 := by
  have hlt01 := triF012.strictMono_vertexEmbedding (show (0 : Fin 3) < 1 by decide)
  have hlt12 := triF012.strictMono_vertexEmbedding (show (1 : Fin 3) < 2 by decide)
  have h0 : triF012.vertexEmbedding 0 = 0 := by omega
  have h1 : triF012.vertexEmbedding 1 = 1 := by omega
  have h2 : triF012.vertexEmbedding 2 = 2 := by omega
  refine ⟨RealizationCell.ext ?_, RealizationCell.ext ?_, RealizationCell.ext ?_⟩
  · rw [RealizationCell.face_val, h0]
    change ({0, 1, 2} : Finset (Fin 3)).erase 0 = {1, 2}; decide
  · rw [RealizationCell.face_val, h1]
    change ({0, 1, 2} : Finset (Fin 3)).erase 1 = {0, 2}; decide
  · rw [RealizationCell.face_val, h2]
    change ({0, 1, 2} : Finset (Fin 3)).erase 2 = {0, 1}; decide

private lemma tri_B1_vals :
    incidenceMatrix triangleComplex 0 triV0 triE01 = -1 ∧
    incidenceMatrix triangleComplex 0 triV1 triE01 = 1 ∧
    incidenceMatrix triangleComplex 0 triV2 triE01 = 0 ∧
    incidenceMatrix triangleComplex 0 triV0 triE02 = -1 ∧
    incidenceMatrix triangleComplex 0 triV1 triE02 = 0 ∧
    incidenceMatrix triangleComplex 0 triV2 triE02 = 1 ∧
    incidenceMatrix triangleComplex 0 triV0 triE12 = 0 ∧
    incidenceMatrix triangleComplex 0 triV1 triE12 = -1 ∧
    incidenceMatrix triangleComplex 0 triV2 triE12 = 1 := by
  have f01 := tri_face_pair triE01 0 1 (by decide) rfl
  have f02 := tri_face_pair triE02 0 2 (by decide) rfl
  have f12 := tri_face_pair triE12 1 2 (by decide) rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show triV0 = triE01.face 1 from f01.2.symm, incidenceMatrix_apply_face]; norm_num
  · rw [show triV1 = triE01.face 0 from f01.1.symm, incidenceMatrix_apply_face]; norm_num
  · exact incidenceMatrix_apply_of_not_subset _ _ _ (by
      simp only [triV2, RealizationCell.vertex_val]
      change ¬ ({2} : Finset (Fin 3)) ⊆ {0, 1}; decide)
  · rw [show triV0 = triE02.face 1 from f02.2.symm, incidenceMatrix_apply_face]; norm_num
  · exact incidenceMatrix_apply_of_not_subset _ _ _ (by
      simp only [triV1, RealizationCell.vertex_val]
      change ¬ ({1} : Finset (Fin 3)) ⊆ {0, 2}; decide)
  · rw [show triV2 = triE02.face 0 from f02.1.symm, incidenceMatrix_apply_face]; norm_num
  · exact incidenceMatrix_apply_of_not_subset _ _ _ (by
      simp only [triV0, RealizationCell.vertex_val]
      change ¬ ({0} : Finset (Fin 3)) ⊆ {1, 2}; decide)
  · rw [show triV1 = triE12.face 1 from f12.2.symm, incidenceMatrix_apply_face]; norm_num
  · rw [show triV2 = triE12.face 0 from f12.1.symm, incidenceMatrix_apply_face]; norm_num

private lemma tri_B2_vals :
    incidenceMatrix triangleComplex 1 triE01 triF012 = 1 ∧
    incidenceMatrix triangleComplex 1 triE02 triF012 = -1 ∧
    incidenceMatrix triangleComplex 1 triE12 triF012 = 1 := by
  obtain ⟨hf0, hf1, hf2⟩ := triF012_faces
  refine ⟨?_, ?_, ?_⟩
  · rw [← hf2, incidenceMatrix_apply_face]; norm_num
  · rw [← hf1, incidenceMatrix_apply_face]; norm_num
  · rw [← hf0, incidenceMatrix_apply_face]; norm_num

/-- **Erratum 2 witness** (Theorem 4, Part 3, `thr:1`, `initial.tex` line 294):
on the filled triangle `triangleComplex` (`Δ_2`) with unit weights in degree `k = 1`,
`L_1 = 3 I_3` (so `3` is a shared nonzero eigenvalue of both `L_1^d` and `L_1^u`). The standard
basis vector `x = Pi.single triE01 1` is a nonzero `3`-eigenvector of `L_1`, yet it is NOT an
eigenvector of `L_1^d` and NOT an eigenvector of `L_1^u`. -/
theorem erratum_thm4_part3_shared_eigenvalue :
    let x : triangleComplex.RealizationCell 1 → ℝ := Pi.single triE01 1
    x ≠ 0 ∧
    hodgeLaplacianMatrix triangleComplex triangleComplex.unitSimplicialWeight 1 *ᵥ x = (3 : ℝ) • x ∧
    (∀ μ : ℝ, downLaplacian triangleComplex triangleComplex.unitSimplicialWeight 1 *ᵥ x ≠ μ • x) ∧
    (∀ μ : ℝ, upLaplacian triangleComplex triangleComplex.unitSimplicialWeight 1 *ᵥ x ≠ μ • x) := by
  intro x
  obtain ⟨b01_0, b01_1, b01_2, b02_0, b02_1, b02_2, b12_0, b12_1, b12_2⟩ := tri_B1_vals
  obtain ⟨c01, c02, c12⟩ := tri_B2_vals
  have hdn_e01 :
      (downLaplacian triangleComplex triangleComplex.unitSimplicialWeight 1 *ᵥ x) triE01 = 2 := by
    rw [downLaplacian_succ_unitSimplicialWeight]
    simp only [x, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      tri_univ0, tri_univ1, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      triV0_ne_triV1, triV0_ne_triV2, triV1_ne_triV2, triE01_ne_triE02, triE01_ne_triE12,
      triE02_ne_triE12, or_self, not_false_eq_true, Finset.sum_singleton, Pi.single_apply,
      ↓reduceIte, triE01_ne_triE02.symm, triE01_ne_triE12.symm, b01_0, b01_1, b01_2]
    ring
  have hdn_e02 :
      (downLaplacian triangleComplex triangleComplex.unitSimplicialWeight 1 *ᵥ x) triE02 = 1 := by
    rw [downLaplacian_succ_unitSimplicialWeight]
    simp only [x, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      tri_univ0, tri_univ1, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      triV0_ne_triV1, triV0_ne_triV2, triV1_ne_triV2, triE01_ne_triE02, triE01_ne_triE12,
      triE02_ne_triE12, or_self, not_false_eq_true, Finset.sum_singleton, Pi.single_apply,
      ↓reduceIte, triE01_ne_triE02.symm, triE01_ne_triE12.symm,
      b01_0, b01_1, b01_2, b02_0, b02_1, b02_2]
    ring
  have hdn_e12 :
      (downLaplacian triangleComplex triangleComplex.unitSimplicialWeight 1 *ᵥ x) triE12 = -1 := by
    rw [downLaplacian_succ_unitSimplicialWeight]
    simp only [x, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      tri_univ0, tri_univ1, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      triV0_ne_triV1, triV0_ne_triV2, triV1_ne_triV2, triE01_ne_triE02, triE01_ne_triE12,
      triE02_ne_triE12, or_self, not_false_eq_true, Finset.sum_singleton, Pi.single_apply,
      ↓reduceIte, triE01_ne_triE02.symm, triE01_ne_triE12.symm,
      b01_0, b01_1, b01_2, b12_0, b12_1, b12_2]
    ring
  have hup_e01 :
      (upLaplacian triangleComplex triangleComplex.unitSimplicialWeight 1 *ᵥ x) triE01 = 1 := by
    rw [upLaplacian_unitSimplicialWeight]
    simp only [x, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      tri_univ1, tri_univ2, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      triE01_ne_triE02, triE01_ne_triE12, triE02_ne_triE12, or_self, not_false_eq_true,
      Finset.sum_singleton, Pi.single_apply, ↓reduceIte, triE01_ne_triE02.symm,
      triE01_ne_triE12.symm, c01]
    ring
  have hup_e02 :
      (upLaplacian triangleComplex triangleComplex.unitSimplicialWeight 1 *ᵥ x) triE02 = -1 := by
    rw [upLaplacian_unitSimplicialWeight]
    simp only [x, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      tri_univ1, tri_univ2, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      triE01_ne_triE02, triE01_ne_triE12, triE02_ne_triE12, or_self, not_false_eq_true,
      Finset.sum_singleton, Pi.single_apply, ↓reduceIte, triE01_ne_triE02.symm,
      triE01_ne_triE12.symm, c01, c02]
    ring
  have hup_e12 :
      (upLaplacian triangleComplex triangleComplex.unitSimplicialWeight 1 *ᵥ x) triE12 = 1 := by
    rw [upLaplacian_unitSimplicialWeight]
    simp only [x, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      tri_univ1, tri_univ2, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      triE01_ne_triE02, triE01_ne_triE12, triE02_ne_triE12, or_self, not_false_eq_true,
      Finset.sum_singleton, Pi.single_apply, ↓reduceIte, triE01_ne_triE02.symm,
      triE01_ne_triE12.symm, c01, c12]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hx0
    have h := congrFun hx0 triE01
    simp [x] at h
  · ext e
    rw [hodgeLaplacianMatrix_def, Matrix.add_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases tri_cell1_cases e with rfl | rfl | rfl
    · rw [hdn_e01, hup_e01]; simp [x]; ring
    · rw [hdn_e02, hup_e02]; simp [x, triE01_ne_triE02.symm]
    · rw [hdn_e12, hup_e12]; simp [x, triE01_ne_triE12.symm]
  · intro μ hμ
    have h2 := congrFun hμ triE02
    rw [hdn_e02, Pi.smul_apply, smul_eq_mul] at h2
    simp [x, triE01_ne_triE02.symm] at h2
  · intro μ hμ
    have h2 := congrFun hμ triE02
    rw [hup_e02, Pi.smul_apply, smul_eq_mul] at h2
    simp [x, triE01_ne_triE02.symm] at h2

end TriangleComplexAndErratum2

/-! ### Part 5: Joint Non-Vacuity Witness `diamondComplex` on `Fin 4` -/

section DiamondNonVacuity

/-- The 4-vertex diamond complex with 5 edges `{0,1},{0,2},{0,3},{1,2},{2,3}` and 1 filled
triangle `{0,1,2}` (leaving the 3-cycle `{0,2,3}` hollow). At `k = 1`, all three Hodge summands
`Im(B_1^T)` (dim 3), `ker(L_1)` (dim 1), and `Im(B_2)` (dim 1) are simultaneously nontrivial. -/
def diamondComplex : AbstractSimplicialComplex (Fin 4) where
  faces := {σ : Finset (Fin 4) |
    σ.Nonempty ∧ (σ ⊆ {0, 1, 2} ∨ σ ⊆ {0, 2} ∨ σ ⊆ {0, 3} ∨ σ ⊆ {2, 3})}
  isRelLowerSet_faces := by
    intro σ hσ
    refine ⟨hσ.1, fun τ hτσ hτne ↦ ⟨hτne, ?_⟩⟩
    rcases hσ.2 with h | h | h | h
    · exact Or.inl (hτσ.trans h)
    · exact Or.inr (Or.inl (hτσ.trans h))
    · exact Or.inr (Or.inr (Or.inl (hτσ.trans h)))
    · exact Or.inr (Or.inr (Or.inr (hτσ.trans h)))
  singleton_mem := fun v ↦ by
    refine ⟨Finset.singleton_nonempty v, ?_⟩
    fin_cases v <;> decide

/-- Vertex `0` of `diamondComplex`. -/
def diaV0 : diamondComplex.RealizationCell 0 := RealizationCell.vertex diamondComplex 0
/-- Vertex `1` of `diamondComplex`. -/
def diaV1 : diamondComplex.RealizationCell 0 := RealizationCell.vertex diamondComplex 1
/-- Vertex `2` of `diamondComplex`. -/
def diaV2 : diamondComplex.RealizationCell 0 := RealizationCell.vertex diamondComplex 2
/-- Vertex `3` of `diamondComplex`. -/
def diaV3 : diamondComplex.RealizationCell 0 := RealizationCell.vertex diamondComplex 3

/-- Edge `{0, 1}` of `diamondComplex`. -/
def diaE01 : diamondComplex.RealizationCell 1 :=
  ⟨⟨{0, 1}, ⟨by decide, Or.inl (by decide)⟩⟩, by decide⟩
/-- Edge `{0, 2}` of `diamondComplex`. -/
def diaE02 : diamondComplex.RealizationCell 1 :=
  ⟨⟨{0, 2}, ⟨by decide, Or.inl (by decide)⟩⟩, by decide⟩
/-- Edge `{0, 3}` of `diamondComplex`. -/
def diaE03 : diamondComplex.RealizationCell 1 :=
  ⟨⟨{0, 3}, ⟨by decide, Or.inr (Or.inr (Or.inl (by decide)))⟩⟩, by decide⟩
/-- Edge `{1, 2}` of `diamondComplex`. -/
def diaE12 : diamondComplex.RealizationCell 1 :=
  ⟨⟨{1, 2}, ⟨by decide, Or.inl (by decide)⟩⟩, by decide⟩
/-- Edge `{2, 3}` of `diamondComplex`. -/
def diaE23 : diamondComplex.RealizationCell 1 :=
  ⟨⟨{2, 3}, ⟨by decide, Or.inr (Or.inr (Or.inr (by decide)))⟩⟩, by decide⟩

/-- The unique 2-simplex `{0, 1, 2}` of `diamondComplex`. -/
def diaF012 : diamondComplex.RealizationCell 2 :=
  ⟨⟨{0, 1, 2}, ⟨by decide, Or.inl (by decide)⟩⟩, by decide⟩

private lemma dia_cell0_cases (c : diamondComplex.RealizationCell 0) :
    c = diaV0 ∨ c = diaV1 ∨ c = diaV2 ∨ c = diaV3 := by
  have h := c.eq_vertex
  generalize hv : c.vertexEmbedding 0 = v at h
  fin_cases v
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

private lemma dia_cell1_cases (c : diamondComplex.RealizationCell 1) :
    c = diaE01 ∨ c = diaE02 ∨ c = diaE03 ∨ c = diaE12 ∨ c = diaE23 := by
  have hlt := c.strictMono_vertexEmbedding (show (0 : Fin 2) < 1 by decide)
  have himg : c.1.1 = {c.vertexEmbedding 0, c.vertexEmbedding 1} := by
    rw [← c.image_vertexEmbedding]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hmem := c.1.2.2
  rw [himg] at hmem
  generalize ha : c.vertexEmbedding 0 = a at hlt himg hmem
  generalize hb : c.vertexEmbedding 1 = b at hlt himg hmem
  fin_cases a <;> fin_cases b
  · exact absurd hlt (by decide)
  · exact Or.inl (RealizationCell.ext himg)
  · exact Or.inr (Or.inl (RealizationCell.ext himg))
  · exact Or.inr (Or.inr (Or.inl (RealizationCell.ext himg)))
  · exact absurd hlt (by decide)
  · exact absurd hlt (by decide)
  · exact Or.inr (Or.inr (Or.inr (Or.inl (RealizationCell.ext himg))))
  · exfalso; rcases hmem with h | h | h | h <;> exact absurd h (by decide)
  · exact absurd hlt (by decide)
  · exact absurd hlt (by decide)
  · exact absurd hlt (by decide)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (RealizationCell.ext himg))))
  · exact absurd hlt (by decide)
  · exact absurd hlt (by decide)
  · exact absurd hlt (by decide)
  · exact absurd hlt (by decide)

private lemma dia_cell2_eq (c : diamondComplex.RealizationCell 2) : c = diaF012 := by
  have hmem := c.1.2.2
  have hcard : c.1.1.card = 3 := c.2
  rcases hmem with h | h | h | h
  · apply RealizationCell.ext
    exact Finset.eq_of_subset_of_card_le h (by rw [hcard]; decide)
  · exfalso
    have hle := Finset.card_le_card h
    have h2 : ({0, 2} : Finset (Fin 4)).card = 2 := by decide
    omega
  · exfalso
    have hle := Finset.card_le_card h
    have h2 : ({0, 3} : Finset (Fin 4)).card = 2 := by decide
    omega
  · exfalso
    have hle := Finset.card_le_card h
    have h2 : ({2, 3} : Finset (Fin 4)).card = 2 := by decide
    omega

private lemma dia_univ0 :
    (Finset.univ : Finset (diamondComplex.RealizationCell 0)) =
      {diaV0, diaV1, diaV2, diaV3} := by
  ext c; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact dia_cell0_cases c

private lemma dia_univ1 :
    (Finset.univ : Finset (diamondComplex.RealizationCell 1)) =
      {diaE01, diaE02, diaE03, diaE12, diaE23} := by
  ext c; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact dia_cell1_cases c

private lemma dia_univ2 :
    (Finset.univ : Finset (diamondComplex.RealizationCell 2)) = {diaF012} := by
  ext c; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
  exact dia_cell2_eq c

private lemma diaE_ne :
    diaE01 ≠ diaE02 ∧ diaE01 ≠ diaE03 ∧ diaE01 ≠ diaE12 ∧ diaE01 ≠ diaE23 ∧
    diaE02 ≠ diaE03 ∧ diaE02 ≠ diaE12 ∧ diaE02 ≠ diaE23 ∧
    diaE03 ≠ diaE12 ∧ diaE03 ≠ diaE23 ∧ diaE12 ≠ diaE23 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have h1 := congrArg (fun c ↦ c.1.1) h;
      dsimp [diaE01, diaE02, diaE03, diaE12, diaE23] at h1; exact absurd h1 (by decide))

private lemma dia_sum1 (f : diamondComplex.RealizationCell 1 → ℝ) :
    ∑ e : diamondComplex.RealizationCell 1, f e =
      f diaE01 + f diaE02 + f diaE03 + f diaE12 + f diaE23 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := diaE_ne
  rw [dia_univ1]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, or_self, not_false_eq_true, Finset.sum_singleton]
  ring

private lemma dia_face_pair (e : diamondComplex.RealizationCell 1) (a b : Fin 4) (hab : a < b)
    (he : e.1.1 = {a, b}) :
    e.face 0 = RealizationCell.vertex diamondComplex b ∧
      e.face 1 = RealizationCell.vertex diamondComplex a := by
  have hlt := e.strictMono_vertexEmbedding (show (0 : Fin 2) < 1 by decide)
  have hm0 : e.vertexEmbedding 0 ∈ ({a, b} : Finset (Fin 4)) := he ▸ e.vertexEmbedding_mem 0
  have hm1 : e.vertexEmbedding 1 ∈ ({a, b} : Finset (Fin 4)) := he ▸ e.vertexEmbedding_mem 1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
  have h0 : e.vertexEmbedding 0 = a := by omega
  have h1 : e.vertexEmbedding 1 = b := by omega
  constructor
  · apply RealizationCell.ext
    rw [RealizationCell.face_val, h0, he, RealizationCell.vertex_val]
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl⟩
      · exact absurd rfl hne
      · rfl
    · rintro rfl; exact ⟨hab.ne', Or.inr rfl⟩
  · apply RealizationCell.ext
    rw [RealizationCell.face_val, h1, he, RealizationCell.vertex_val]
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl⟩
      · rfl
      · exact absurd rfl hne
    · rintro rfl; exact ⟨hab.ne, Or.inl rfl⟩

private lemma diaF012_faces :
    diaF012.face 0 = diaE12 ∧ diaF012.face 1 = diaE02 ∧ diaF012.face 2 = diaE01 := by
  have hlt01 := diaF012.strictMono_vertexEmbedding (show (0 : Fin 3) < 1 by decide)
  have hlt12 := diaF012.strictMono_vertexEmbedding (show (1 : Fin 3) < 2 by decide)
  have hm0 : diaF012.vertexEmbedding 0 ∈ ({0, 1, 2} : Finset (Fin 4)) :=
    diaF012.vertexEmbedding_mem 0
  have hm1 : diaF012.vertexEmbedding 1 ∈ ({0, 1, 2} : Finset (Fin 4)) :=
    diaF012.vertexEmbedding_mem 1
  have hm2 : diaF012.vertexEmbedding 2 ∈ ({0, 1, 2} : Finset (Fin 4)) :=
    diaF012.vertexEmbedding_mem 2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1 hm2
  have h0 : diaF012.vertexEmbedding 0 = 0 := by omega
  have h1 : diaF012.vertexEmbedding 1 = 1 := by omega
  have h2 : diaF012.vertexEmbedding 2 = 2 := by omega
  refine ⟨RealizationCell.ext ?_, RealizationCell.ext ?_, RealizationCell.ext ?_⟩
  · rw [RealizationCell.face_val, h0]
    change ({0, 1, 2} : Finset (Fin 4)).erase 0 = {1, 2}; decide
  · rw [RealizationCell.face_val, h1]
    change ({0, 1, 2} : Finset (Fin 4)).erase 1 = {0, 2}; decide
  · rw [RealizationCell.face_val, h2]
    change ({0, 1, 2} : Finset (Fin 4)).erase 2 = {0, 1}; decide

private lemma dia_B1_mulVec (x : diamondComplex.RealizationCell 1 → ℝ) :
    (incidenceMatrix diamondComplex 0 *ᵥ x) diaV0 = -(x diaE01) - x diaE02 - x diaE03 ∧
    (incidenceMatrix diamondComplex 0 *ᵥ x) diaV1 = x diaE01 - x diaE12 ∧
    (incidenceMatrix diamondComplex 0 *ᵥ x) diaV2 = x diaE02 + x diaE12 - x diaE23 ∧
    (incidenceMatrix diamondComplex 0 *ᵥ x) diaV3 = x diaE03 + x diaE23 := by
  have f01 := dia_face_pair diaE01 0 1 (by decide) rfl
  have f02 := dia_face_pair diaE02 0 2 (by decide) rfl
  have f03 := dia_face_pair diaE03 0 3 (by decide) rfl
  have f12 := dia_face_pair diaE12 1 2 (by decide) rfl
  have f23 := dia_face_pair diaE23 2 3 (by decide) rfl
  have b_v0_01 : incidenceMatrix diamondComplex 0 diaV0 diaE01 = -1 := by
    rw [show diaV0 = diaE01.face 1 from f01.2.symm, incidenceMatrix_apply_face]; norm_num
  have b_v1_01 : incidenceMatrix diamondComplex 0 diaV1 diaE01 = 1 := by
    rw [show diaV1 = diaE01.face 0 from f01.1.symm, incidenceMatrix_apply_face]; norm_num
  have b_v2_01 : incidenceMatrix diamondComplex 0 diaV2 diaE01 = 0 :=
    incidenceMatrix_apply_of_not_subset _ _ _ (by
      simp only [diaV2, RealizationCell.vertex_val]
      change ¬ ({2} : Finset (Fin 4)) ⊆ {0, 1}; decide)
  have b_v3_01 : incidenceMatrix diamondComplex 0 diaV3 diaE01 = 0 :=
    incidenceMatrix_apply_of_not_subset _ _ _ (by
      simp only [diaV3, RealizationCell.vertex_val]
      change ¬ ({3} : Finset (Fin 4)) ⊆ {0, 1}; decide)
  have b_v0_02 : incidenceMatrix diamondComplex 0 diaV0 diaE02 = -1 := by
    rw [show diaV0 = diaE02.face 1 from f02.2.symm, incidenceMatrix_apply_face]; norm_num
  have b_v1_02 : incidenceMatrix diamondComplex 0 diaV1 diaE02 = 0 :=
    incidenceMatrix_apply_of_not_subset _ _ _ (by
      simp only [diaV1, RealizationCell.vertex_val]
      change ¬ ({1} : Finset (Fin 4)) ⊆ {0, 2}; decide)
  have b_v2_02 : incidenceMatrix diamondComplex 0 diaV2 diaE02 = 1 := by
    rw [show diaV2 = diaE02.face 0 from f02.1.symm, incidenceMatrix_apply_face]; norm_num
  have b_v3_02 : incidenceMatrix diamondComplex 0 diaV3 diaE02 = 0 :=
    incidenceMatrix_apply_of_not_subset _ _ _ (by
      simp only [diaV3, RealizationCell.vertex_val]
      change ¬ ({3} : Finset (Fin 4)) ⊆ {0, 2}; decide)
  have b_v0_03 : incidenceMatrix diamondComplex 0 diaV0 diaE03 = -1 := by
    rw [show diaV0 = diaE03.face 1 from f03.2.symm, incidenceMatrix_apply_face]; norm_num
  have b_v1_03 : incidenceMatrix diamondComplex 0 diaV1 diaE03 = 0 :=
    incidenceMatrix_apply_of_not_subset _ _ _ (by
      simp only [diaV1, RealizationCell.vertex_val]
      change ¬ ({1} : Finset (Fin 4)) ⊆ {0, 3}; decide)
  have b_v2_03 : incidenceMatrix diamondComplex 0 diaV2 diaE03 = 0 :=
    incidenceMatrix_apply_of_not_subset _ _ _ (by
      simp only [diaV2, RealizationCell.vertex_val]
      change ¬ ({2} : Finset (Fin 4)) ⊆ {0, 3}; decide)
  have b_v3_03 : incidenceMatrix diamondComplex 0 diaV3 diaE03 = 1 := by
    rw [show diaV3 = diaE03.face 0 from f03.1.symm, incidenceMatrix_apply_face]; norm_num
  have b_v0_12 : incidenceMatrix diamondComplex 0 diaV0 diaE12 = 0 :=
    incidenceMatrix_apply_of_not_subset _ _ _ (by
      simp only [diaV0, RealizationCell.vertex_val]
      change ¬ ({0} : Finset (Fin 4)) ⊆ {1, 2}; decide)
  have b_v1_12 : incidenceMatrix diamondComplex 0 diaV1 diaE12 = -1 := by
    rw [show diaV1 = diaE12.face 1 from f12.2.symm, incidenceMatrix_apply_face]; norm_num
  have b_v2_12 : incidenceMatrix diamondComplex 0 diaV2 diaE12 = 1 := by
    rw [show diaV2 = diaE12.face 0 from f12.1.symm, incidenceMatrix_apply_face]; norm_num
  have b_v3_12 : incidenceMatrix diamondComplex 0 diaV3 diaE12 = 0 :=
    incidenceMatrix_apply_of_not_subset _ _ _ (by
      simp only [diaV3, RealizationCell.vertex_val]
      change ¬ ({3} : Finset (Fin 4)) ⊆ {1, 2}; decide)
  have b_v0_23 : incidenceMatrix diamondComplex 0 diaV0 diaE23 = 0 :=
    incidenceMatrix_apply_of_not_subset _ _ _ (by
      simp only [diaV0, RealizationCell.vertex_val]
      change ¬ ({0} : Finset (Fin 4)) ⊆ {2, 3}; decide)
  have b_v1_23 : incidenceMatrix diamondComplex 0 diaV1 diaE23 = 0 :=
    incidenceMatrix_apply_of_not_subset _ _ _ (by
      simp only [diaV1, RealizationCell.vertex_val]
      change ¬ ({1} : Finset (Fin 4)) ⊆ {2, 3}; decide)
  have b_v2_23 : incidenceMatrix diamondComplex 0 diaV2 diaE23 = -1 := by
    rw [show diaV2 = diaE23.face 1 from f23.2.symm, incidenceMatrix_apply_face]; norm_num
  have b_v3_23 : incidenceMatrix diamondComplex 0 diaV3 diaE23 = 1 := by
    rw [show diaV3 = diaE23.face 0 from f23.1.symm, incidenceMatrix_apply_face]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct, dia_sum1, b_v0_01, b_v0_02, b_v0_03, b_v0_12, b_v0_23]
    ring
  · simp only [Matrix.mulVec, dotProduct, dia_sum1, b_v1_01, b_v1_02, b_v1_03, b_v1_12, b_v1_23]
    ring
  · simp only [Matrix.mulVec, dotProduct, dia_sum1, b_v2_01, b_v2_02, b_v2_03, b_v2_12, b_v2_23]
    ring
  · simp only [Matrix.mulVec, dotProduct, dia_sum1, b_v3_01, b_v3_02, b_v3_03, b_v3_12, b_v3_23]
    ring

private lemma dia_B2T_mulVec (x : diamondComplex.RealizationCell 1 → ℝ) :
    ((incidenceMatrix diamondComplex 1)ᵀ *ᵥ x) diaF012 = x diaE01 - x diaE02 + x diaE12 := by
  obtain ⟨hf0, hf1, hf2⟩ := diaF012_faces
  have c01 : incidenceMatrix diamondComplex 1 diaE01 diaF012 = 1 := by
    rw [← hf2, incidenceMatrix_apply_face]; norm_num
  have c02 : incidenceMatrix diamondComplex 1 diaE02 diaF012 = -1 := by
    rw [← hf1, incidenceMatrix_apply_face]; norm_num
  have c12 : incidenceMatrix diamondComplex 1 diaE12 diaF012 = 1 := by
    rw [← hf0, incidenceMatrix_apply_face]; norm_num
  have c03 : incidenceMatrix diamondComplex 1 diaE03 diaF012 = 0 :=
    incidenceMatrix_apply_of_not_subset _ _ _ (by
      change ¬ ({0, 3} : Finset (Fin 4)) ⊆ {0, 1, 2}; decide)
  have c23 : incidenceMatrix diamondComplex 1 diaE23 diaF012 = 0 :=
    incidenceMatrix_apply_of_not_subset _ _ _ (by
      change ¬ ({2, 3} : Finset (Fin 4)) ⊆ {0, 1, 2}; decide)
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, dia_sum1, c01, c02, c03, c12, c23]
  ring

/-- Explicit unnormalized harmonic 1-chain `h = (1, 2, -3, 1, 3)` on `diamondComplex`. -/
def diamondHarmonicVec (e : diamondComplex.RealizationCell 1) : ℝ :=
  if e = diaE01 then 1
  else if e = diaE02 then 2
  else if e = diaE03 then -3
  else if e = diaE12 then 1
  else 3

/-- Orthonormal basis matrix `K_ker` (`5 × 1`) for the 1-dimensional harmonic kernel of
`L_1` on `diamondComplex` with unit `1`-cell weights. -/
def diamondKernelBasis : Matrix (diamondComplex.RealizationCell 1) (Fin 1) ℝ :=
  fun e _ ↦ (Real.sqrt 24)⁻¹ * diamondHarmonicVec e

/-- Explicit unit non-harmonic vector `x_0 = (e01 - e02 + e12) / √3` on `diamondComplex`. -/
def diamondNonHarmonic (e : diamondComplex.RealizationCell 1) : ℝ :=
  if e = diaE01 then (Real.sqrt 3)⁻¹
  else if e = diaE02 then -(Real.sqrt 3)⁻¹
  else if e = diaE12 then (Real.sqrt 3)⁻¹
  else 0

/-- **Joint non-vacuity witness** on `diamondComplex` (`Fin 4`, 5 edges, 1 filled triangle,
1 hollow triangle):
1. All three Hodge decomposition summands `Im(B_1^T)`, `ker(L_1)`, and `Im(B_2)` are
   simultaneously nonzero (Theorems 4–6 and Corollary 7).
2. `diamondKernelBasis` is an orthonormal kernel basis for `paramSymmHodgeLaplacian` at
   `w_mid ≡ 1` with `K_kerᵀ * K_ker = 1`, `B_1 *ᵥ x = 0`, `B_2ᵀ *ᵥ x = 0` on `range K_ker`.
3. At feasible simplex weights `u ≡ 1/4`, `v ≡ 1`, `L̃_1(u, v) + K_ker K_kerᵀ ≻ 0` is strictly
   positive definite, and `diamondNonHarmonic` is a unit vector orthogonal to `K_ker`
   (Propositions 8 and 9). -/
theorem diamondComplex_joint_nonvacuity :
    let w := diamondComplex.unitSimplicialWeight
    let u₀ : diamondComplex.RealizationCell 0 → ℝ := fun _ ↦ 1 / 4
    let v₀ : diamondComplex.RealizationCell 2 → ℝ := fun _ ↦ 1
    diamondComplex.IsPositiveSimplicialWeight w ∧
    (∃ (α : diamondComplex.RealizationCell 0 → ℝ)
       (x_H : diamondComplex.RealizationCell 1 → ℝ)
       (β : diamondComplex.RealizationCell 2 → ℝ),
      coboundaryMatrix diamondComplex 0 *ᵥ α ≠ 0 ∧
      x_H ≠ 0 ∧
      hodgeLaplacianMatrix diamondComplex w 1 *ᵥ x_H = 0 ∧
      weightedBoundaryMatrix diamondComplex w 1 *ᵥ β ≠ 0) ∧
    diamondKernelBasisᵀ * diamondKernelBasis = 1 ∧
    (∀ x ∈ LinearMap.range diamondKernelBasis.mulVecLin,
      (incidenceMatrix diamondComplex 0 * Matrix.diagonal (fun _ ↦ Real.sqrt (1 : ℝ))) *ᵥ x = 0 ∧
      ((incidenceMatrix diamondComplex 1)ᵀ *
        Matrix.diagonal (fun _ ↦ (Real.sqrt (1 : ℝ))⁻¹)) *ᵥ x = 0) ∧
    (∀ c, 0 ≤ u₀ c) ∧ ∑ c, u₀ c = 1 ∧
    (∀ c, 0 ≤ v₀ c) ∧ ∑ c, v₀ c = 1 ∧
    (paramSymmHodgeLaplacian diamondComplex 0 (fun _ ↦ 1) u₀ v₀ +
      diamondKernelBasis * diamondKernelBasisᵀ).PosDef ∧
    (diamondNonHarmonic ⬝ᵥ diamondNonHarmonic = 1 ∧
      diamondKernelBasisᵀ *ᵥ diamondNonHarmonic = 0) := by
  intro w u₀ v₀
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := diaE_ne
  have hval :
      diamondHarmonicVec diaE01 = 1 ∧
      diamondHarmonicVec diaE02 = 2 ∧
      diamondHarmonicVec diaE03 = -3 ∧
      diamondHarmonicVec diaE12 = 1 ∧
      diamondHarmonicVec diaE23 = 3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [diamondHarmonicVec]
    · simp [diamondHarmonicVec, h1.symm]
    · simp [diamondHarmonicVec, h2.symm, h5.symm]
    · simp [diamondHarmonicVec, h3.symm, h6.symm, h8.symm]
    · simp [diamondHarmonicVec, h4.symm, h7.symm, h9.symm, h10.symm]
  have hB1_h : incidenceMatrix diamondComplex 0 *ᵥ diamondHarmonicVec = 0 := by
    obtain ⟨e0, e1, e2, e3⟩ := dia_B1_mulVec diamondHarmonicVec
    ext v
    rcases dia_cell0_cases v with rfl | rfl | rfl | rfl
    · rw [e0, hval.1, hval.2.1, hval.2.2.1]; norm_num
    · rw [e1, hval.1, hval.2.2.2.1]; norm_num
    · rw [e2, hval.2.1, hval.2.2.2.1, hval.2.2.2.2]; norm_num
    · rw [e3, hval.2.2.1, hval.2.2.2.2]; norm_num
  have hB2T_h : (incidenceMatrix diamondComplex 1)ᵀ *ᵥ diamondHarmonicVec = 0 := by
    ext f
    rw [dia_cell2_eq f, dia_B2T_mulVec, hval.1, hval.2.1, hval.2.2.2.1]
    norm_num
  have hdiag1 :
      Matrix.diagonal (fun _ : diamondComplex.RealizationCell 1 ↦ Real.sqrt (1 : ℝ)) = 1 := by
    ext i j; by_cases h : i = j <;> simp [Matrix.diagonal, Matrix.one_apply, h]
  have hdiag2 :
      Matrix.diagonal (fun _ : diamondComplex.RealizationCell 1 ↦ (Real.sqrt (1 : ℝ))⁻¹) = 1 := by
    ext i j; by_cases h : i = j <;> simp [Matrix.diagonal, Matrix.one_apply, h]
  have hK_orth : diamondKernelBasisᵀ * diamondKernelBasis = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
      diamondKernelBasis, dia_sum1, hval.1, hval.2.1, hval.2.2.1, hval.2.2.2.1, hval.2.2.2.2]
    have hsq : Real.sqrt 24 * Real.sqrt 24 = 24 := Real.mul_self_sqrt (by norm_num)
    have hsne : Real.sqrt 24 ≠ 0 := by positivity
    field_simp [hsne]
    nlinarith
  have hK_sub : ∀ x ∈ LinearMap.range diamondKernelBasis.mulVecLin,
      (incidenceMatrix diamondComplex 0 * Matrix.diagonal (fun _ ↦ Real.sqrt (1 : ℝ))) *ᵥ x = 0 ∧
      ((incidenceMatrix diamondComplex 1)ᵀ *
        Matrix.diagonal (fun _ ↦ (Real.sqrt (1 : ℝ))⁻¹)) *ᵥ x = 0 := by
    rintro x ⟨y, rfl⟩
    have hx_eq : diamondKernelBasis.mulVecLin y =
        ((Real.sqrt 24)⁻¹ * y 0) • diamondHarmonicVec := by
      ext e
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, diamondKernelBasis, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hx_eq, hdiag1, hdiag2, Matrix.mul_one, Matrix.mul_one, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hB1_h, hB2T_h, smul_zero, smul_zero]
    exact ⟨rfl, rfl⟩
  have hL_psd : (paramSymmHodgeLaplacian diamondComplex 0 (fun _ ↦ 1) u₀ v₀).PosSemidef :=
    posSemidef_paramSymmHodgeLaplacian diamondComplex 0 (fun _ ↦ 1)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  have hPos : (paramSymmHodgeLaplacian diamondComplex 0 (fun _ ↦ 1) u₀ v₀ +
      diamondKernelBasis * diamondKernelBasisᵀ).PosDef := by
    apply posDef_add_kernelProj hL_psd
    refine ⟨hK_orth, le_antisymm ?_ ?_⟩
    · intro x hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      rw [ker_paramSymmHodgeLaplacian_eq diamondComplex 0
        (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)]
      exact hK_sub x hx
    · intro x hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
        ker_paramSymmHodgeLaplacian_eq diamondComplex 0
          (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)] at hx
      rw [hdiag1, hdiag2, Matrix.mul_one, Matrix.mul_one] at hx
      obtain ⟨e0, e1, e2, e3⟩ := dia_B1_mulVec x
      have h0 : -(x diaE01) - x diaE02 - x diaE03 = 0 := by rw [← e0, hx.1]; rfl
      have h1' : x diaE01 - x diaE12 = 0 := by rw [← e1, hx.1]; rfl
      have h2' : x diaE02 + x diaE12 - x diaE23 = 0 := by rw [← e2, hx.1]; rfl
      have h3' : x diaE03 + x diaE23 = 0 := by rw [← e3, hx.1]; rfl
      have hf : x diaE01 - x diaE02 + x diaE12 = 0 := by
        rw [← dia_B2T_mulVec x, hx.2]; rfl
      refine ⟨fun _ ↦ Real.sqrt 24 * x diaE01, ?_⟩
      ext e
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, diamondKernelBasis]
      have hsne : Real.sqrt 24 ≠ 0 := by positivity
      have hcancel : (Real.sqrt 24)⁻¹ * diamondHarmonicVec e * (Real.sqrt 24 * x diaE01) =
          diamondHarmonicVec e * x diaE01 := by
        field_simp [hsne]
      rw [hcancel]
      rcases dia_cell1_cases e with rfl | rfl | rfl | rfl | rfl
      · rw [hval.1]; ring
      · rw [hval.2.1]; linarith
      · rw [hval.2.2.1]; linarith
      · rw [hval.2.2.2.1]; linarith
      · rw [hval.2.2.2.2]; linarith
  have hsu : ∑ c : diamondComplex.RealizationCell 0, u₀ c = 1 := by
    have hv_ne : diaV0 ≠ diaV1 ∧ diaV0 ≠ diaV2 ∧ diaV0 ≠ diaV3 ∧
        diaV1 ≠ diaV2 ∧ diaV1 ≠ diaV3 ∧ diaV2 ≠ diaV3 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (intro h; have h1 := congrArg (fun c ↦ c.1.1) h;
          simp only [diaV0, diaV1, diaV2, diaV3, RealizationCell.vertex_val] at h1;
          exact absurd h1 (by decide))
    rw [dia_univ0]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      hv_ne.1, hv_ne.2.1, hv_ne.2.2.1, hv_ne.2.2.2.1, hv_ne.2.2.2.2.1, hv_ne.2.2.2.2.2,
      or_self, not_false_eq_true, Finset.sum_singleton, u₀]
    norm_num
  have hsv : ∑ c : diamondComplex.RealizationCell 2, v₀ c = 1 := by
    rw [dia_univ2, Finset.sum_singleton]
  have hnh_vals :
      diamondNonHarmonic diaE01 = (Real.sqrt 3)⁻¹ ∧
      diamondNonHarmonic diaE02 = -(Real.sqrt 3)⁻¹ ∧
      diamondNonHarmonic diaE03 = 0 ∧
      diamondNonHarmonic diaE12 = (Real.sqrt 3)⁻¹ ∧
      diamondNonHarmonic diaE23 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [diamondNonHarmonic]
    · simp [diamondNonHarmonic, h1.symm]
    · simp [diamondNonHarmonic, h2.symm, h5.symm, h8]
    · simp [diamondNonHarmonic, h3.symm, h6.symm]
    · simp [diamondNonHarmonic, h4.symm, h7.symm, h10.symm]
  have hnh_norm : diamondNonHarmonic ⬝ᵥ diamondNonHarmonic = 1 := by
    simp only [dotProduct, dia_sum1, hnh_vals.1, hnh_vals.2.1, hnh_vals.2.2.1,
      hnh_vals.2.2.2.1, hnh_vals.2.2.2.2]
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hsne3 : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hsne3]
    nlinarith
  have hnh_orth : diamondKernelBasisᵀ *ᵥ diamondNonHarmonic = 0 := by
    ext i
    fin_cases i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, diamondKernelBasis,
      dia_sum1, hval.1, hval.2.1, hval.2.2.1, hval.2.2.2.1, hval.2.2.2.2,
      hnh_vals.1, hnh_vals.2.1, hnh_vals.2.2.1, hnh_vals.2.2.2.1, hnh_vals.2.2.2.2,
      Pi.zero_apply]
    ring
  have hwb_unit : ∀ m : ℕ, weightedBoundaryMatrix diamondComplex w m =
      incidenceMatrix diamondComplex m := fun m ↦ by
    have hdiag_w : ∀ r : ℕ, weightMatrix diamondComplex w r = 1 := fun r ↦ by
      ext i j; by_cases h : i = j <;>
        simp [w, weightMatrix_def, Matrix.diagonal, Matrix.one_apply, h]
    have hdiag_inv : ∀ r : ℕ, invWeightMatrix diamondComplex w r = 1 := fun r ↦ by
      ext i j; by_cases h : i = j <;>
        simp [w, invWeightMatrix_def, Matrix.diagonal, Matrix.one_apply, h]
    rw [weightedBoundaryMatrix_def, hdiag_inv, hdiag_w, Matrix.one_mul, Matrix.mul_one]
  refine ⟨diamondComplex.isPositiveSimplicialWeight_unitSimplicialWeight, ?_, hK_orth, hK_sub,
    fun _ ↦ by norm_num, hsu, fun _ ↦ by norm_num, hsv, hPos, hnh_norm, hnh_orth⟩
  refine ⟨Pi.single diaV0 1, diamondHarmonicVec, fun _ ↦ 1, ?_, ?_, ?_, ?_⟩
  · intro h0
    have he := congrFun h0 diaE01
    have f01 := dia_face_pair diaE01 0 1 (by decide) rfl
    have b_v0_01 : incidenceMatrix diamondComplex 0 diaV0 diaE01 = -1 := by
      rw [show diaV0 = diaE01.face 1 from f01.2.symm, incidenceMatrix_apply_face]; norm_num
    simp only [coboundaryMatrix_def, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
      Matrix.col_apply, Matrix.transpose_apply, b_v0_01, Pi.zero_apply] at he
    norm_num at he
  · intro h0
    have he := congrFun h0 diaE01
    rw [hval.1] at he
    norm_num at he
  · rw [mem_ker_hodgeLaplacian_succ_iff diamondComplex
      diamondComplex.isPositiveSimplicialWeight_unitSimplicialWeight 0]
    refine ⟨?_, ?_⟩
    · rw [hwb_unit 0]; exact hB1_h
    · rw [coboundaryMatrix_def]; exact hB2T_h
  · intro h0
    have he := congrFun h0 diaE01
    obtain ⟨-, -, hf2⟩ := diaF012_faces
    have c01 : incidenceMatrix diamondComplex 1 diaE01 diaF012 = 1 := by
      rw [← hf2, incidenceMatrix_apply_face]; norm_num
    simp only [hwb_unit 1, Matrix.mulVec, dotProduct,
      dia_univ2, Finset.sum_singleton, c01, Pi.zero_apply] at he
    norm_num at he

end DiamondNonVacuity

end Papers.arxiv_2602_03763
