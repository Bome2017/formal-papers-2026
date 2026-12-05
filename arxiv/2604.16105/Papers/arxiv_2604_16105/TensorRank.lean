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

public import Papers.arxiv_2604_16105.Distances
public import PaperLib.LinearAlgebra.PiTensorProduct.Basic
public import PaperLib.LinearAlgebra.PiTensorProduct.SegreCone
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Tensor-Rank, Matrix Rank-One Decompositions, and Slice/Fibre Equality

This module formalizes the tensor-rank infrastructure of Subsection 3.4
(`\label{subsec:distancesinthecode}`, lines 711–890) of Eimear Byrne, Alain Couvreur, and
Lucien François, *"Decoding Algorithms for Tensor Codes"* (`arXiv:2604.16105v1`):

1. **Tensor-Rank and Canonical `PiTensorProduct.tensorRank` Bridge**:
   - Coordinate tensor-rank `tensorRank3` on `Tensor3 n F`, linear equivalence
     `tensor3ToPiTensorEquiv` onto $\bigotimes_{j \in \mathrm{Fin}\,3} (F^n)$, and exact agreement
     `tensorRank3_eq_piTensorProduct_tensorRank` with `PiTensorProduct.tensorRank`.
   - Matrix tensor-rank `matrixTensorRank` ($\mathrm{trank}_F(T)$, Definition 3.26), metric laws
     for both `tensorRank3Dist` and `matrixTensorRankDist`, and basis independence +
     $\mathrm{GL}_n(F)$-invariance (Lemma 3.24).
   - Minimum tensor-rank distance `minTensorRankDist` (Definition 3.27).

2. **Gabidulin Generator in $\mathcal{C}_\alpha(\llbracket 0, \mu\rrbracket^2)$ and Slice/Fibre
   Dimension Identities (Example 3.28, Lemma 3.30, Proposition 3.31, Corollary 3.32)**:
   - Invertibility of square Moore submatrices (`exists_mul_eq_one_mooreSubmatrix`) and
     construction of `exists_gabidulinGenerator_in_evalRothCode` (Example 3.28).
   - $\dim_F \mathrm{ss}_j(\Gamma) = \dim_F \mathrm{fs}_j(\Gamma)$ for $j \in \{1, 2, 3\}$
     (Lemma 3.30).
   - Weight vs tensor-rank bounds $w_{\mathrm{fs}_3}(T), w_{\mathrm{ss}_1}(T),
     w_{\mathrm{ss}_2}(T) \le \mathrm{trank}_F(T)$ (Proposition 3.31) and row/column max-rank
     bounds + $d_{\mathrm{trank}}(\mathcal{C}_\alpha(\mathcal{S}))$ lower bound (Corollary 3.32).

3. **Concrete Tensor-Rank Examples (Example 3.33 and Figure 2)**:
   - Complete verification of Example 3.33 and Figure 2:
     slice and fibre weights and exact tensor-ranks $\mathrm{trank}(\Gamma_1) = 1$,
     $\mathrm{trank}(\Gamma_2) = 2$, and $\mathrm{trank}(\Gamma_3) = 3$.

## Main declarations

- `Papers.arxiv_2604_16105.tensor3ToPiTensorEquiv`,
  `Papers.arxiv_2604_16105.tensorRank3_eq_piTensorProduct_tensorRank`
- `Papers.arxiv_2604_16105.matrixTensorRank`,
  `Papers.arxiv_2604_16105.matrixTensorRank_eq_tensorRank3`,
  `Papers.arxiv_2604_16105.matrixTensorRank_units_mul_eq`
- `Papers.arxiv_2604_16105.minTensorRankDist`,
  `Papers.arxiv_2604_16105.exists_gabidulinGenerator_in_evalRothCode`
- `Papers.arxiv_2604_16105.finrank_sliceSpace3_eq_finrank_fibreSpace3`,
  `Papers.arxiv_2604_16105.finrank_sliceSpace1_eq_finrank_fibreSpace1`,
  `Papers.arxiv_2604_16105.finrank_sliceSpace2_eq_finrank_fibreSpace2`
- `Papers.arxiv_2604_16105.fibreWeight3_le_matrixTensorRank`,
  `Papers.arxiv_2604_16105.sliceWeight1_le_matrixTensorRank`,
  `Papers.arxiv_2604_16105.sliceWeight2_le_matrixTensorRank`
- `Papers.arxiv_2604_16105.le_minTensorRankDist_evalRothCode`
- `Papers.arxiv_2604_16105.weights_example3_33`,
  `Papers.arxiv_2604_16105.tensorRank3_example3_33_Gamma1`,
  `Papers.arxiv_2604_16105.tensorRank3_example3_33_Gamma2`,
  `Papers.arxiv_2604_16105.tensorRank3_example3_33_Gamma3`,
  `Papers.arxiv_2604_16105.matrixTensorRank_example3_33`

## Source correspondence

- Subsection 3.4, lines 711–890: tensor-rank,
  Lemma 3.24, Definitions 3.26–3.27, Example 3.28, Lemma 3.30, Proposition 3.31,
  Corollary 3.32, and Example 3.33 (Figure 2).

## Formalization Notes

- In Example 3.33 (lines 831, 835–836), the preprint prints $\Gamma_1[2, 1, 1] = 0$ (actually
  $1 \ne 0$, `example3_33_Gamma1_erratum`), $\mathcal{U}_2(M_2) = \mathrm{Span}((\omega_1 +
  \omega_1, \omega_2))$ (actually $(\omega_1 + \omega_2, \omega_2)$,
  `example3_33_Gamma2_colSpan_erratum`), and $\mathrm{ss}_1(\Gamma_3) = \mathrm{Span}
  (\left[\begin{smallmatrix} 1 & 0 \\ 0 & 0 \end{smallmatrix}\right],
  \left[\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\right])$ (which is actually
  $\mathrm{ss}_2(\Gamma_3)$; `sliceSpace1 example3_33_Gamma3` does not contain
  $\left[\begin{smallmatrix} 1 & 0 \\ 0 & 0 \end{smallmatrix}\right]$, whose role belongs to
  $\left[\begin{smallmatrix} 0 & 0 \\ 1 & 0 \end{smallmatrix}\right]$, proved in
  `example3_33_Gamma3_sliceSpace1_erratum`). See `## Formalization Notes` in
  `Papers/arxiv_2604_16105/README.md`.
  (Proposition 3.34 and its clipped-triangle counterexample appear in `TensorRankBounds.lean`.)
-/

public section

namespace Papers.arxiv_2604_16105

open scoped Matrix BigOperators TensorProduct

section TensorRank

variable {F : Type*} [Field F]
variable {L : Type*} [Field L] [Algebra F L]

/-- The elementary 3-tensor $a \otimes b \otimes c \in (F^n)^{\otimes 3}$ with coordinates
$(a \otimes b \otimes c)_{i_1, i_2, i_3} = a_{i_1} b_{i_2} c_{i_3}$. -/
def elementaryTensor3 {n : ℕ} (a b c : Fin n → F) : Tensor3 n F :=
  fun i₁ i₂ i₃ ↦ a i₁ * b i₂ * c i₃

@[simp, grind =] lemma elementaryTensor3_apply {n : ℕ} (a b c : Fin n → F) (i₁ i₂ i₃ : Fin n) :
    elementaryTensor3 a b c i₁ i₂ i₃ = a i₁ * b i₂ * c i₃ := by rfl

/-- Predicate that $\Gamma \in (F^n)^{\otimes 3}$ can be written as a sum of $R$ elementary
3-tensors. -/
@[expose] def HasTensorRankLe {n : ℕ} (Γ : Tensor3 n F) (R : ℕ) : Prop :=
  ∃ a b c : Fin R → Fin n → F, Γ = ∑ r : Fin R, elementaryTensor3 (a r) (b r) (c r)

/-- Every 3-tensor in $(F^n)^{\otimes 3}$ is a sum of $n^3$ elementary tensors. -/
lemma hasTensorRankLe_cube {n : ℕ} (Γ : Tensor3 n F) :
    HasTensorRankLe Γ (n ^ 3) := by
  classical
  let e : Fin (n ^ 3) ≃ Fin n × (Fin n × Fin n) :=
    (finCongr (by ring : n ^ 3 = n * (n * n))).trans
      (finProdFinEquiv.symm.trans (Equiv.prodCongrRight fun _ ↦ finProdFinEquiv.symm))
  refine ⟨fun r ↦ Pi.single (e r).1 (Γ (e r).1 (e r).2.1 (e r).2.2),
    fun r ↦ Pi.single (e r).2.1 1, fun r ↦ Pi.single (e r).2.2 1, ?_⟩
  ext i₁ i₂ i₃; simp only [Finset.sum_apply, elementaryTensor3_apply]
  rw [Finset.sum_eq_single (e.symm (i₁, (i₂, i₃)))]
  · simp
  · intro r _ hr
    have hne : e r ≠ (i₁, (i₂, i₃)) := fun h ↦ hr (by rw [← h, Equiv.symm_apply_apply])
    by_cases h1 : (e r).1 = i₁
    · by_cases h2 : (e r).2.1 = i₂
      · have h3 : (e r).2.2 ≠ i₃ := fun h3 ↦ hne (by ext <;> simp [h1, h2, h3])
        simp [Pi.single_eq_of_ne' h3]
      · simp [Pi.single_eq_of_ne' h2]
    · simp [Pi.single_eq_of_ne' h1]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- The tensor-rank $\mathrm{trank}(\Gamma)$ of an element $\Gamma \in (F^n)^{\otimes 3}$. -/
noncomputable def tensorRank3 {n : ℕ} (Γ : Tensor3 n F) : ℕ :=
  sInf {R : ℕ | HasTensorRankLe Γ R}

theorem tensorRank3_def {n : ℕ} (Γ : Tensor3 n F) :
    tensorRank3 Γ = sInf {R : ℕ | HasTensorRankLe Γ R} := by rfl

lemma hasTensorRankLe_tensorRank3 {n : ℕ} (Γ : Tensor3 n F) :
    HasTensorRankLe Γ (tensorRank3 Γ) :=
  Nat.sInf_mem (s := {R : ℕ | HasTensorRankLe Γ R}) ⟨n ^ 3, hasTensorRankLe_cube Γ⟩

lemma tensorRank3_le_of_hasTensorRankLe {n : ℕ} {Γ : Tensor3 n F} {R : ℕ}
    (h : HasTensorRankLe Γ R) : tensorRank3 Γ ≤ R :=
  Nat.sInf_le h

/-! ### Canonical Bridge to `PiTensorProduct.tensorRank` -/

variable (F) in
/-- Canonical $F$-linear isomorphism $\mathfrak{c}_3 : (F^n)^{\otimes 3} \simeqₗ[F]
\bigotimes_{j : \mathrm{Fin}\,3} (F^n)$ via `PiTensorProduct.piFunEquiv`. -/
noncomputable def tensor3ToPiTensorEquiv (n : ℕ) :
    Tensor3 n F ≃ₗ[F] (⨂[F] _ : Fin 3, (Fin n → F)) :=
  let finThreeCurryEquiv : ((∀ _ : Fin 3, Fin n) → F) ≃ₗ[F] Tensor3 n F :=
    { toFun := fun g i₁ i₂ i₃ ↦ g ![i₁, i₂, i₃]
      invFun := fun Γ p ↦ Γ (p 0) (p 1) (p 2)
      left_inv := fun g ↦ funext fun p ↦ congr_arg g (by ext k; fin_cases k <;> rfl)
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  ((PiTensorProduct.piFunEquiv (R := F) (fun _ : Fin 3 ↦ Fin n)).trans
    finThreeCurryEquiv).symm

@[simp, grind =] lemma tensor3ToPiTensorEquiv_symm_tprod {n : ℕ} (m : Fin 3 → Fin n → F) :
    (tensor3ToPiTensorEquiv F n).symm (⨂ₜ[F] k, m k) =
      elementaryTensor3 (m 0) (m 1) (m 2) := by
  ext i₁ i₂ i₃
  change ((PiTensorProduct.piFunEquiv (R := F) (fun _ : Fin 3 ↦ Fin n)) (⨂ₜ[F] k, m k))
    ![i₁, i₂, i₃] = _
  rw [PiTensorProduct.piFunEquiv_tprod_apply, Fin.prod_univ_three]
  rfl

/-- Exact equivalence between `HasTensorRankLe Γ R` and the canonical
`PiTensorProduct.HasTensorRankAtMost` predicate on `tensor3ToPiTensorEquiv F n Γ`. -/
theorem hasTensorRankLe_iff_hasTensorRankAtMost {n : ℕ} (Γ : Tensor3 n F) (R : ℕ) :
    HasTensorRankLe Γ R ↔
      PiTensorProduct.HasTensorRankAtMost F (fun _ : Fin 3 ↦ Fin n → F) R
        (tensor3ToPiTensorEquiv F n Γ) := by
  rw [PiTensorProduct.hasTensorRankAtMost_iff]
  constructor
  · rintro ⟨a, b, c, rfl⟩
    refine ⟨fun r k ↦ ![a r, b r, c r] k, ?_⟩
    apply (tensor3ToPiTensorEquiv F n).symm.injective
    rw [LinearEquiv.symm_apply_apply, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [tensor3ToPiTensorEquiv_symm_tprod]
    rfl
  · rintro ⟨f, hf⟩
    refine ⟨fun r ↦ f r 0, fun r ↦ f r 1, fun r ↦ f r 2, ?_⟩
    have h := congr_arg (tensor3ToPiTensorEquiv F n).symm hf
    rw [LinearEquiv.symm_apply_apply, map_sum] at h
    rw [← h]
    exact Finset.sum_congr rfl fun r _ ↦ tensor3ToPiTensorEquiv_symm_tprod (f r)

/-- Exact equality between `tensorRank3 Γ` and the canonical `PiTensorProduct.tensorRank` of
`tensor3ToPiTensorEquiv F n Γ`. -/
theorem tensorRank3_eq_piTensorProduct_tensorRank {n : ℕ} (Γ : Tensor3 n F) :
    tensorRank3 Γ =
      PiTensorProduct.tensorRank F (fun _ : Fin 3 ↦ Fin n → F) (tensor3ToPiTensorEquiv F n Γ) := by
  rw [tensorRank3_def, PiTensorProduct.tensorRank_def]
  congr 1; ext R
  exact hasTensorRankLe_iff_hasTensorRankAtMost Γ R

@[simp, grind =] lemma tensorRank3_zero {n : ℕ} :
    tensorRank3 (0 : Tensor3 n F) = 0 :=
  Nat.eq_zero_of_le_zero <|
    tensorRank3_le_of_hasTensorRankLe ⟨Fin.elim0, Fin.elim0, Fin.elim0, by simp⟩

@[simp, grind =] lemma tensorRank3_eq_zero_iff {n : ℕ} (Γ : Tensor3 n F) :
    tensorRank3 Γ = 0 ↔ Γ = 0 := by
  rw [tensorRank3_eq_piTensorProduct_tensorRank, PiTensorProduct.tensorRank_eq_zero_iff]
  exact (tensor3ToPiTensorEquiv F n).map_eq_zero_iff

@[simp, grind =] lemma tensorRank3_neg {n : ℕ} (Γ : Tensor3 n F) :
    tensorRank3 (-Γ) = tensorRank3 Γ := by
  rw [tensorRank3_def, tensorRank3_def]; congr 1; ext R
  constructor <;> (rintro ⟨a, b, c, h⟩; refine ⟨-a, b, c, ?_⟩)
  · have h' : Γ = -∑ r : Fin R, elementaryTensor3 (a r) (b r) (c r) := neg_eq_iff_eq_neg.mp h
    rw [h', ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ext i₁ i₂ i₃; simp [elementaryTensor3_apply]
  · rw [h, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ext i₁ i₂ i₃; simp [elementaryTensor3_apply]

lemma tensorRank3_add_le {n : ℕ} (Γ₁ Γ₂ : Tensor3 n F) :
    tensorRank3 (Γ₁ + Γ₂) ≤ tensorRank3 Γ₁ + tensorRank3 Γ₂ := by
  rcases hasTensorRankLe_tensorRank3 Γ₁ with ⟨a₁, b₁, c₁, h₁⟩
  rcases hasTensorRankLe_tensorRank3 Γ₂ with ⟨a₂, b₂, c₂, h₂⟩
  refine tensorRank3_le_of_hasTensorRankLe
    ⟨Fin.append a₁ a₂, Fin.append b₁ b₂, Fin.append c₁ c₂, ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, ← h₁, ← h₂]

/-- The tensor-rank distance $d_{\mathrm{trank}}(\Gamma_1, \Gamma_2) = \mathrm{trank}(\Gamma_1 -
\Gamma_2)$ on $(F^n)^{\otimes 3}$. -/
noncomputable def tensorRank3Dist {n : ℕ} (Γ₁ Γ₂ : Tensor3 n F) : ℕ :=
  tensorRank3 (Γ₁ - Γ₂)

theorem tensorRank3Dist_def {n : ℕ} (Γ₁ Γ₂ : Tensor3 n F) :
    tensorRank3Dist Γ₁ Γ₂ = tensorRank3 (Γ₁ - Γ₂) := by rfl

@[simp] theorem tensorRank3Dist_self {n : ℕ} (Γ : Tensor3 n F) :
    tensorRank3Dist Γ Γ = 0 := by
  simp [tensorRank3Dist_def]

theorem tensorRank3Dist_eq_zero_iff {n : ℕ} (Γ₁ Γ₂ : Tensor3 n F) :
    tensorRank3Dist Γ₁ Γ₂ = 0 ↔ Γ₁ = Γ₂ := by
  rw [tensorRank3Dist_def, tensorRank3_eq_zero_iff, sub_eq_zero]

theorem tensorRank3Dist_comm {n : ℕ} (Γ₁ Γ₂ : Tensor3 n F) :
    tensorRank3Dist Γ₁ Γ₂ = tensorRank3Dist Γ₂ Γ₁ := by
  rw [tensorRank3Dist_def, tensorRank3Dist_def, ← neg_sub, tensorRank3_neg]

theorem tensorRank3Dist_triangle {n : ℕ} (Γ₁ Γ₂ Γ₃ : Tensor3 n F) :
    tensorRank3Dist Γ₁ Γ₃ ≤ tensorRank3Dist Γ₁ Γ₂ + tensorRank3Dist Γ₂ Γ₃ := by
  rw [tensorRank3Dist_def, tensorRank3Dist_def, tensorRank3Dist_def,
    show Γ₁ - Γ₃ = (Γ₁ - Γ₂) + (Γ₂ - Γ₃) by abel]
  exact tensorRank3_add_le (Γ₁ - Γ₂) (Γ₂ - Γ₃)

/-- Outer-product matrix $a^\top b \in F^{n \times n}$ with
$(a^\top b)_{i_1, i_2} = a_{i_1} b_{i_2}$. -/
def outerMatrix {n : ℕ} (a b : Fin n → F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i₁ i₂ ↦ a i₁ * b i₂

@[simp, grind =] lemma outerMatrix_apply {n : ℕ} (a b : Fin n → F) (i₁ i₂ : Fin n) :
    outerMatrix a b i₁ i₂ = a i₁ * b i₂ := by rfl

/-- Scaling a base-field matrix $A \in F^{n \times n}$ by $\gamma \in L$ to produce
$\gamma A \in L^{n \times n}$. -/
def scaleBaseMatrix {n : ℕ} (γ : L) (A : Matrix (Fin n) (Fin n) F) :
    Matrix (Fin n) (Fin n) L :=
  Matrix.of fun i₁ i₂ ↦ A i₁ i₂ • γ

@[simp, grind =] lemma scaleBaseMatrix_apply {n : ℕ} (γ : L) (A : Matrix (Fin n) (Fin n) F)
    (i₁ i₂ : Fin n) :
    scaleBaseMatrix γ A i₁ i₂ = A i₁ i₂ • γ := by rfl

variable (F)

/-- Predicate that $T \in L^{n \times n}$ can be written as a sum $T = \sum_{r=1}^R \gamma_r A_r$
of $R$ outer-product matrices $A_r = a_r^\top b_r \in F^{n \times n}$ scaled by $\gamma_r \in L$. -/
@[expose] def HasMatrixTensorRankLe {n : ℕ} (T : Matrix (Fin n) (Fin n) L) (R : ℕ) : Prop :=
  ∃ (a b : Fin R → Fin n → F) (γ : Fin R → L),
    T = ∑ r : Fin R, scaleBaseMatrix (γ r) (outerMatrix (a r) (b r))

/-- Definition 3.26 & Lemma 3.24: the tensor-rank $\mathrm{trank}_F(T)$ of
$T \in L^{n \times n}$. -/
noncomputable def matrixTensorRank {n : ℕ} (T : Matrix (Fin n) (Fin n) L) : ℕ :=
  sInf {R : ℕ | HasMatrixTensorRankLe F T R}

theorem matrixTensorRank_def {n : ℕ} (T : Matrix (Fin n) (Fin n) L) :
    matrixTensorRank F T = sInf {R : ℕ | HasMatrixTensorRankLe F T R} := by rfl

variable {F}

lemma hasMatrixTensorRankLe_sq {n : ℕ} (T : Matrix (Fin n) (Fin n) L) :
    HasMatrixTensorRankLe F T (n ^ 2) := by
  classical
  let e : Fin (n ^ 2) ≃ Fin n × Fin n :=
    (finCongr (by ring : n ^ 2 = n * n)).trans finProdFinEquiv.symm
  refine ⟨fun r ↦ Pi.single (e r).1 1, fun r ↦ Pi.single (e r).2 1,
    fun r ↦ T (e r).1 (e r).2, ?_⟩
  ext i₁ i₂
  simp only [Matrix.sum_apply, scaleBaseMatrix_apply, outerMatrix_apply]
  rw [Finset.sum_eq_single (e.symm (i₁, i₂))]
  · simp
  · intro r _ hr
    have hne : e r ≠ (i₁, i₂) := fun h ↦ hr (by rw [← h, Equiv.symm_apply_apply])
    by_cases h1 : (e r).1 = i₁
    · have h2 : (e r).2 ≠ i₂ := fun h2 ↦ hne (Prod.ext h1 h2)
      simp [Pi.single_eq_of_ne' h2]
    · simp [Pi.single_eq_of_ne' h1]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

lemma hasMatrixTensorRankLe_matrixTensorRank {n : ℕ} (T : Matrix (Fin n) (Fin n) L) :
    HasMatrixTensorRankLe F T (matrixTensorRank F T) :=
  Nat.sInf_mem (s := {R : ℕ | HasMatrixTensorRankLe F T R}) ⟨n ^ 2, hasMatrixTensorRankLe_sq T⟩

lemma matrixTensorRank_le_of_hasMatrixTensorRankLe {n : ℕ} {T : Matrix (Fin n) (Fin n) L}
    {R : ℕ} (h : HasMatrixTensorRankLe F T R) :
    matrixTensorRank F T ≤ R :=
  Nat.sInf_le h

/-- Under $\mathfrak{s}_\omega$, an elementary tensor $a \otimes b \otimes c$ corresponds to the
scaled outer-product matrix $(\sum_k c_k \omega_k) (a^\top b)$. -/
lemma tensorToMatrixEquiv_elementaryTensor3 {n : ℕ} (ω : Module.Basis (Fin n) F L)
    (a b c : Fin n → F) :
    tensorToMatrixEquiv ω (elementaryTensor3 a b c) =
      scaleBaseMatrix (∑ k : Fin n, c k • ω k) (outerMatrix a b) := by
  ext i₁ i₂
  simp only [tensorToMatrixEquiv_apply, elementaryTensor3_apply, scaleBaseMatrix_apply,
    outerMatrix_apply, Finset.smul_sum, mul_smul]

/-- Equivalence of `HasTensorRankLe Γ R` and `HasMatrixTensorRankLe F (s_ω(Γ)) R` for any
$F$-basis $\omega$ of $L$ (Lemma 3.24). -/
lemma hasTensorRankLe_iff_hasMatrixTensorRankLe {n : ℕ} (ω : Module.Basis (Fin n) F L)
    (Γ : Tensor3 n F) (R : ℕ) :
    HasTensorRankLe Γ R ↔ HasMatrixTensorRankLe F (tensorToMatrixEquiv ω Γ) R := by
  constructor
  · rintro ⟨a, b, c, rfl⟩
    refine ⟨a, b, fun r ↦ ∑ k : Fin n, c r k • ω k, ?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun r _ ↦ tensorToMatrixEquiv_elementaryTensor3 ω (a r) (b r) (c r)
  · rintro ⟨a, b, γ, hT⟩
    refine ⟨a, b, fun r k ↦ ω.repr (γ r) k, ?_⟩
    apply (tensorToMatrixEquiv ω).injective
    rw [hT, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [tensorToMatrixEquiv_elementaryTensor3]
    exact congr_arg (fun z ↦ scaleBaseMatrix z (outerMatrix (a r) (b r))) (ω.sum_repr (γ r)).symm

/-- Lemma 3.24 (`\label{lemma:tensorrankdecompositionasmatrices}`, part 1) & Definition 3.26:
for any $F$-basis $\omega$ of $L$ and $T \in L^{n \times n}$,
$\mathrm{trank}_F(T) = \mathrm{trank}(\mathfrak{s}_\omega^{-1}(T))$, independent of $\omega$. -/
theorem matrixTensorRank_eq_tensorRank3 {n : ℕ} (ω : Module.Basis (Fin n) F L)
    (T : Matrix (Fin n) (Fin n) L) :
    matrixTensorRank F T = tensorRank3 ((tensorToMatrixEquiv ω).symm T) := by
  rw [matrixTensorRank_def, tensorRank3_def]; congr 1; ext R
  simpa using (hasTensorRankLe_iff_hasMatrixTensorRankLe ω ((tensorToMatrixEquiv ω).symm T) R).symm

lemma tensorRank3_eq_matrixTensorRank {n : ℕ} (ω : Module.Basis (Fin n) F L)
    (Γ : Tensor3 n F) :
    tensorRank3 Γ = matrixTensorRank F (tensorToMatrixEquiv ω Γ) := by
  rw [matrixTensorRank_eq_tensorRank3 ω, LinearEquiv.symm_apply_apply]

@[simp, grind =] lemma matrixTensorRank_zero {n : ℕ} :
    matrixTensorRank F (0 : Matrix (Fin n) (Fin n) L) = 0 :=
  Nat.eq_zero_of_le_zero <|
    matrixTensorRank_le_of_hasMatrixTensorRankLe ⟨Fin.elim0, Fin.elim0, Fin.elim0, by simp⟩

@[simp, grind =] lemma matrixTensorRank_eq_zero_iff {n : ℕ} (T : Matrix (Fin n) (Fin n) L) :
    matrixTensorRank F T = 0 ↔ T = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ matrixTensorRank_zero⟩
  have h0 := hasMatrixTensorRankLe_matrixTensorRank (F := F) T
  rw [h] at h0
  rcases h0 with ⟨_, _, _, hT⟩
  simpa using hT

@[simp, grind =] lemma matrixTensorRank_neg {n : ℕ} (T : Matrix (Fin n) (Fin n) L) :
    matrixTensorRank F (-T) = matrixTensorRank F T := by
  rw [matrixTensorRank_def, matrixTensorRank_def]; congr 1; ext R
  constructor <;> (rintro ⟨a, b, γ, h⟩; refine ⟨a, b, -γ, ?_⟩)
  · have h' : T = -∑ r : Fin R, scaleBaseMatrix (γ r) (outerMatrix (a r) (b r)) :=
      neg_eq_iff_eq_neg.mp h
    rw [h', ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ext i₁ i₂; simp [scaleBaseMatrix_apply]
  · rw [h, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ext i₁ i₂; simp [scaleBaseMatrix_apply]

lemma matrixTensorRank_add_le {n : ℕ} (T₁ T₂ : Matrix (Fin n) (Fin n) L) :
    matrixTensorRank F (T₁ + T₂) ≤ matrixTensorRank F T₁ + matrixTensorRank F T₂ := by
  rcases hasMatrixTensorRankLe_matrixTensorRank (F := F) T₁ with ⟨a₁, b₁, γ₁, h₁⟩
  rcases hasMatrixTensorRankLe_matrixTensorRank (F := F) T₂ with ⟨a₂, b₂, γ₂, h₂⟩
  refine matrixTensorRank_le_of_hasMatrixTensorRankLe
    ⟨Fin.append a₁ a₂, Fin.append b₁ b₂, Fin.append γ₁ γ₂, ?_⟩
  rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right, ← h₁, ← h₂]

/-- Multiplying a scaled outer-product matrix on the left and right by $P, Q \in F^{n \times n}$
yields a scaled outer-product matrix with vectors $P \cdot a$ and $Q^\top \cdot b$. -/
lemma mul_scaleBaseMatrix_outerMatrix_mul {n : ℕ}
    (P Q : Matrix (Fin n) (Fin n) F) (γ : L) (a b : Fin n → F) :
    P.map (algebraMap F L) * scaleBaseMatrix γ (outerMatrix a b) * Q.map (algebraMap F L) =
      scaleBaseMatrix γ (outerMatrix (P.mulVec a) (Qᵀ.mulVec b)) := by
  ext i₁ i₂
  simp only [Matrix.mul_apply, Matrix.map_apply, scaleBaseMatrix_apply, outerMatrix_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Algebra.smul_def, Finset.sum_mul, Finset.mul_sum, map_sum, map_mul]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Lemma 3.24 (`\label{lemma:tensorrankdecompositionasmatrices}`, part 2, inequality):
for every $T \in L^{n \times n}$ and $P, Q \in F^{n \times n}$,
$\mathrm{trank}_F(P T Q) \le \mathrm{trank}_F(T)$. -/
theorem matrixTensorRank_mul_le {n : ℕ}
    (T : Matrix (Fin n) (Fin n) L) (P Q : Matrix (Fin n) (Fin n) F) :
    matrixTensorRank F (P.map (algebraMap F L) * T * Q.map (algebraMap F L)) ≤
      matrixTensorRank F T := by
  rcases hasMatrixTensorRankLe_matrixTensorRank (F := F) T with ⟨a, b, γ, hT⟩
  refine matrixTensorRank_le_of_hasMatrixTensorRankLe
    ⟨fun r ↦ P.mulVec (a r), fun r ↦ Qᵀ.mulVec (b r), γ, ?_⟩
  conv_lhs => rw [hT]
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun r _ ↦ mul_scaleBaseMatrix_outerMatrix_mul P Q (γ r) (a r) (b r)

/-- Recovering $T$ from $P T Q$ when $P, Q \in \mathrm{GL}_n(F)$. -/
lemma units_map_inv_mul_cancel {n : ℕ} (T : Matrix (Fin n) (Fin n) L)
    (P Q : Matrix.GeneralLinearGroup (Fin n) F) :
    (P.inv.map (algebraMap F L)) *
      ((P.val.map (algebraMap F L)) * T * (Q.val.map (algebraMap F L))) *
      (Q.inv.map (algebraMap F L)) = T := by
  have hP : (P.inv.map (algebraMap F L)) * (P.val.map (algebraMap F L)) = 1 := by
    rw [← Matrix.map_mul, P.inv_val, Matrix.map_one _ (map_zero _) (map_one _)]
  have hQ : (Q.val.map (algebraMap F L)) * (Q.inv.map (algebraMap F L)) = 1 := by
    rw [← Matrix.map_mul, Q.val_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  calc (P.inv.map (algebraMap F L)) *
        ((P.val.map (algebraMap F L)) * T * (Q.val.map (algebraMap F L))) *
        (Q.inv.map (algebraMap F L))
    _ = ((P.inv.map (algebraMap F L)) * (P.val.map (algebraMap F L))) * T *
        ((Q.val.map (algebraMap F L)) * (Q.inv.map (algebraMap F L))) := by
        simp only [Matrix.mul_assoc]
    _ = 1 * T * 1 := by rw [hP, hQ]
    _ = T := by simp

/-- Lemma 3.24 (`\label{lemma:tensorrankdecompositionasmatrices}`, part 2, equality):
if $P, Q \in \mathrm{GL}_n(F)$, then $\mathrm{trank}_F(P T Q) = \mathrm{trank}_F(T)$. -/
theorem matrixTensorRank_units_mul_eq {n : ℕ}
    (T : Matrix (Fin n) (Fin n) L) (P Q : Matrix.GeneralLinearGroup (Fin n) F) :
    matrixTensorRank F
        ((P.val.map (algebraMap F L)) * T * (Q.val.map (algebraMap F L))) =
      matrixTensorRank F T := by
  refine le_antisymm (matrixTensorRank_mul_le T P.val Q.val) ?_
  conv_lhs => rw [← units_map_inv_mul_cancel T P Q]
  exact matrixTensorRank_mul_le _ P.inv Q.inv

variable (F)

/-- The tensor-rank distance $d_{\mathrm{trank}}(T_1, T_2) = \mathrm{trank}_F(T_1 - T_2)$. -/
noncomputable def matrixTensorRankDist {n : ℕ} (T₁ T₂ : Matrix (Fin n) (Fin n) L) : ℕ :=
  matrixTensorRank F (T₁ - T₂)

theorem matrixTensorRankDist_def {n : ℕ} (T₁ T₂ : Matrix (Fin n) (Fin n) L) :
    matrixTensorRankDist F T₁ T₂ = matrixTensorRank F (T₁ - T₂) := by rfl

/-- Definition 3.27: the minimum tensor-rank distance $d_{\mathrm{trank}}(\mathcal{C})$ of a
tensor code $\mathcal{C} \subseteq L^{n \times n}$. -/
noncomputable def minTensorRankDist {n : ℕ} (C : Submodule L (Matrix (Fin n) (Fin n) L)) : ℕ :=
  sInf {d : ℕ | ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ matrixTensorRankDist F A B = d}

theorem minTensorRankDist_def {n : ℕ} (C : Submodule L (Matrix (Fin n) (Fin n) L)) :
    minTensorRankDist F C =
      sInf {d : ℕ | ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ matrixTensorRankDist F A B = d} := by rfl

variable {F}

@[simp] theorem matrixTensorRankDist_self {n : ℕ} (T : Matrix (Fin n) (Fin n) L) :
    matrixTensorRankDist F T T = 0 := by
  simp [matrixTensorRankDist_def]

theorem matrixTensorRankDist_eq_zero_iff {n : ℕ} (T₁ T₂ : Matrix (Fin n) (Fin n) L) :
    matrixTensorRankDist F T₁ T₂ = 0 ↔ T₁ = T₂ := by
  rw [matrixTensorRankDist_def, matrixTensorRank_eq_zero_iff, sub_eq_zero]

theorem matrixTensorRankDist_comm {n : ℕ} (T₁ T₂ : Matrix (Fin n) (Fin n) L) :
    matrixTensorRankDist F T₁ T₂ = matrixTensorRankDist F T₂ T₁ := by
  rw [matrixTensorRankDist_def, matrixTensorRankDist_def, ← neg_sub, matrixTensorRank_neg]

theorem matrixTensorRankDist_triangle {n : ℕ} (T₁ T₂ T₃ : Matrix (Fin n) (Fin n) L) :
    matrixTensorRankDist F T₁ T₃ ≤ matrixTensorRankDist F T₁ T₂ + matrixTensorRankDist F T₂ T₃ := by
  rw [matrixTensorRankDist_def, matrixTensorRankDist_def, matrixTensorRankDist_def,
    show T₁ - T₃ = (T₁ - T₂) + (T₂ - T₃) by abel]
  exact matrixTensorRank_add_le (T₁ - T₂) (T₂ - T₃)

lemma le_minTensorRankDist_iff {n : ℕ} (C : Submodule L (Matrix (Fin n) (Fin n) L))
    (hC : ∃ A ∈ C, A ≠ 0) (m : ℕ) :
    m ≤ minTensorRankDist F C ↔ ∀ A ∈ C, A ≠ 0 → m ≤ matrixTensorRank F A := by
  rcases hC with ⟨A₀, hA₀, hA₀_ne⟩
  have hne : {d : ℕ | ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ matrixTensorRankDist F A B = d}.Nonempty :=
    ⟨matrixTensorRankDist F A₀ 0, A₀, hA₀, 0, C.zero_mem, hA₀_ne, rfl⟩
  rw [minTensorRankDist_def, le_csInf_iff' hne]
  constructor
  · intro h A hA hAne
    exact h (matrixTensorRank F A) ⟨A, hA, 0, C.zero_mem, hAne, by simp [matrixTensorRankDist_def]⟩
  · intro h _ hb
    rcases hb with ⟨A, hA, B, hB, hAB, rfl⟩
    simpa [matrixTensorRankDist_def] using h (A - B) (C.sub_mem hA hB) (sub_ne_zero.mpr hAB)

/-! ### Invertibility of Square Moore Submatrices and Example 3.28 -/

section MooreSubmatrixAndExample3_28

variable [Fintype F]

/-- The $m \times m$ Moore matrix $(w_t^{q^r})_{t, r \in \mathrm{Fin}\,m}$ associated to an
$m$-tuple $w : \mathrm{Fin}\,m \to L$. -/
def mooreSubmatrix {m : ℕ} (w : Fin m → L) : Matrix (Fin m) (Fin m) L :=
  Matrix.of fun t r ↦ (w t) ^ (Fintype.card F ^ r.1)

omit [Field F] [Algebra F L] in
@[simp, grind =] lemma mooreSubmatrix_apply {m : ℕ} (w : Fin m → L) (t r : Fin m) :
    mooreSubmatrix (F := F) w t r = (w t) ^ (Fintype.card F ^ r.1) := by rfl

/-- If $w_1, \dots, w_m \in L$ are $F$-linearly independent, then the $m \times m$ Moore matrix
$(w_t^{q^r})_{t, r \in \mathrm{Fin}\,m}$ has trivial right kernel over $L$. -/
lemma mooreSubmatrix_mulVecLin_injective [FiniteDimensional F L] {m : ℕ}
    {w : Fin m → L} (hw : LinearIndependent F w) :
    Function.Injective (mooreSubmatrix (F := F) w).mulVecLin := by
  classical
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc; rw [LinearMap.mem_ker] at hc
  by_contra hc_ne
  have hex : ∃ i : Fin m, c i ≠ 0 := by
    by_contra hall; push Not at hall; exact hc_ne (funext hall)
  let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ c i ≠ 0
  have hS : S.Nonempty := by
    rcases hex with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let j₀ : Fin m := S.max' hS
  have hj₀_ne : c j₀ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hj₀_max : ∀ i : Fin m, j₀ < i → c i = 0 := fun i hi ↦ by
    by_contra hci
    exact not_lt_of_ge (Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩)) hi
  let c' : Fin (j₀.1 + 1) → L := fun i ↦ c ⟨i.1, lt_of_lt_of_le i.2 j₀.2⟩
  have hw_ker : Submodule.span F (Set.range w) ≤
      LinearMap.ker (RankMetric.skewPolyEval F (frobEquiv (F := F)) c') := by
    rw [Submodule.span_le]; rintro _ ⟨t, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← evalLinearized_eq_skewPolyEval, evalLinearized_apply]
    have hct := congr_fun hc t
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mooreSubmatrix,
      Matrix.of_apply, Pi.zero_apply] at hct
    have hsplit : (∑ r : Fin m, (w t) ^ (Fintype.card F ^ r.1) * c r) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r.1 < j₀.1 + 1),
          (w t) ^ (Fintype.card F ^ r.1) * c r := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr
      rw [hj₀_max r (Fin.lt_def.mpr (by omega)), mul_zero]
    rw [hsplit] at hct; rw [← hct]
    refine Finset.sum_bij (fun (i : Fin (j₀.1 + 1)) _ ↦ ⟨i.1, lt_of_lt_of_le i.2 j₀.2⟩)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun r hr ↦ ⟨⟨r.1, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ ↦ by dsimp only [c']; ring)
  have hdim1 : Module.finrank F (Submodule.span F (Set.range w)) = m := by
    rw [finrank_span_eq_card hw, Fintype.card_fin]
  have hdim2 := Submodule.finrank_mono hw_ker
  have hdim3 := RankMetric.finrank_ker_skewPolyEval_le_of_last_ne_zero (frobEquiv (F := F))
    (fun x hx ↦ (frobEquiv_fixed_iff_mem_range x).mp hx) c' (by simpa [c'] using hj₀_ne)
  have hj₀_lt : j₀.1 < m := j₀.2
  omega

/-- If $w_1, \dots, w_m \in L$ are $F$-linearly independent, then the $m \times m$ Moore matrix
$(w_t^{q^r})_{t, r \in \mathrm{Fin}\,m}$ has a right inverse over $L$. -/
lemma exists_mul_eq_one_mooreSubmatrix [FiniteDimensional F L] {m : ℕ}
    {w : Fin m → L} (hw : LinearIndependent F w) :
    ∃ B : Matrix (Fin m) (Fin m) L, mooreSubmatrix (F := F) w * B = 1 := by
  classical
  have hinj := mooreSubmatrix_mulVecLin_injective hw
  have hsurj : Function.Surjective (mooreSubmatrix (F := F) w).mulVecLin :=
    LinearMap.injective_iff_surjective.mp hinj
  choose b hb using fun s : Fin m ↦ hsurj (Pi.single s 1)
  refine ⟨Matrix.of fun r s ↦ b s r, ?_⟩; ext t s
  simpa [Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.one_apply, Pi.single_apply, eq_comm] using congr_fun (hb s) t

/-- Example 3.28: for $\mu \in \mathrm{Fin}\,n$, there exists a
codeword $C_f \in \mathcal{C}_\alpha(\llbracket 0, \mu \rrbracket^2)$ whose first $\mu + 1$
rows form the generator matrix $M_{\mu+1}(\alpha)$ of $\mathscr{G}_{\mu+1}(\alpha)$. -/
theorem exists_gabidulinGenerator_in_evalRothCode {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (μ : Fin n) :
    ∃ C_f ∈ evalRothCode α (finIic μ.1 ×ˢ finIic μ.1),
      ∀ (i₁ : Fin (μ.1 + 1)) (i₂ : Fin n),
        C_f ⟨i₁.1, Nat.lt_of_lt_of_le i₁.2 μ.2⟩ i₂ =
          truncMooreMatrix F (μ.1 + 1) α i₁ i₂ := by
  classical
  have : FiniteDimensional F L := Module.Finite.of_basis α
  let f : Fin (μ.1 + 1) → Fin n := fun t ↦ ⟨t.1, Nat.lt_of_lt_of_le t.2 μ.2⟩
  have hf_inj : Function.Injective f := fun a b h ↦ Fin.ext (Fin.mk.inj h)
  let w : Fin (μ.1 + 1) → L := α ∘ f
  have hw : LinearIndependent F w := α.linearIndependent.comp f hf_inj
  rcases exists_mul_eq_one_mooreSubmatrix hw with ⟨B, hMB⟩
  let K : Matrix (Fin n) (Fin n) L :=
    Matrix.of fun s₁ s₂ ↦
      if hs₁ : s₁.1 < μ.1 + 1 then
        if hs₂ : s₂.1 < μ.1 + 1 then B ⟨s₁.1, hs₁⟩ ⟨s₂.1, hs₂⟩ else 0
      else 0
  have hK_mem : K ∈ supportedMatrixSubmodule L (finIic μ.1 ×ˢ finIic μ.1) := fun s₁ s₂ hs ↦ by
    simp only [Finset.mem_product, mem_finIic] at hs
    dsimp only [K, Matrix.of_apply]; split_ifs with h1 h2
    · exfalso; exact hs ⟨Nat.le_of_lt_succ h1, Nat.le_of_lt_succ h2⟩
    · rfl
    · rfl
  refine ⟨isoI2 α K, (evalRothCode_eq_map_isoI2 α _).symm ▸ Submodule.mem_map_of_mem hK_mem, ?_⟩
  intro i₁ i₂
  simp only [isoI2_apply, Matrix.mul_apply, Matrix.transpose_apply, mooreMatrix_apply,
    truncMooreMatrix_apply]
  have hsum1 : ∀ s₂ : Fin n,
      (∑ s₁ : Fin n, (α (f i₁)) ^ (Fintype.card F ^ s₁.1) * K s₁ s₂) =
      if hs₂ : s₂.1 < μ.1 + 1 then (mooreSubmatrix (F := F) w * B) i₁ ⟨s₂.1, hs₂⟩ else 0 :=
    fun s₂ ↦ by
      by_cases hs₂ : s₂.1 < μ.1 + 1
      · simp only [hs₂, ↓reduceDIte, Matrix.mul_apply]
        have hsplit : (∑ s₁ : Fin n, (α (f i₁)) ^ (Fintype.card F ^ s₁.1) * K s₁ s₂) =
            ∑ s₁ ∈ Finset.univ.image f, (α (f i₁)) ^ (Fintype.card F ^ s₁.1) * K s₁ s₂ := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun s₁ _ hs₁ ↦ ?_
          have hnot : ¬ s₁.1 < μ.1 + 1 := fun hlt ↦
            hs₁ (Finset.mem_image.mpr ⟨⟨s₁.1, hlt⟩, Finset.mem_univ _, rfl⟩)
          have hK0 : K s₁ s₂ = 0 := by dsimp only [K, Matrix.of_apply]; split_ifs; rfl
          rw [hK0, mul_zero]
        rw [hsplit, Finset.sum_image (fun a _ b _ h ↦ hf_inj h)]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hKt : K (f t) s₂ = B t ⟨s₂.1, hs₂⟩ := by
          dsimp only [K, f, Matrix.of_apply]; split_ifs with h1
          · rfl
          · exact (h1 t.2).elim
        rw [hKt]; rfl
      · simp only [hs₂, ↓reduceDIte]
        refine Finset.sum_eq_zero fun s₁ _ ↦ ?_
        have hK0 : K s₁ s₂ = 0 := by dsimp only [K, Matrix.of_apply]; split_ifs <;> rfl
        rw [hK0, mul_zero]
  change ∑ x : Fin n, (∑ x_1 : Fin n, (α (f i₁)) ^ (Fintype.card F ^ x_1.1) * K x_1 x) *
      (α i₂) ^ (Fintype.card F ^ x.1) = _
  simp_rw [hsum1, hMB]
  rw [Finset.sum_eq_single (f i₁)]
  · simp [f, i₁.2]
  · intro s₂ _ hs₂
    by_cases hlt : s₂.1 < μ.1 + 1
    · have hne : i₁ ≠ ⟨s₂.1, hlt⟩ := fun h ↦
        hs₂ (Fin.ext (by simpa [f] using (congr_arg Fin.val h).symm))
      simp [hlt, Matrix.one_apply_ne hne]
    · simp [hlt]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

end MooreSubmatrixAndExample3_28

/-! ### Lemma 3.30 -/

section SliceAndFibreDimensions

/-- Helper lemma: for any matrix
$A \in F^{(\mathrm{Fin}\,n \times \mathrm{Fin}\,n) \times \mathrm{Fin}\,n}$,
the dimension of the row span equals the dimension of the column span. -/
private lemma finrank_rowSpan_eq_finrank_colSpan {n : ℕ}
    (A : Matrix (Fin n × Fin n) (Fin n) F) :
    Module.finrank F (Submodule.span F (Set.range fun p : Fin n × Fin n ↦ A p)) =
      Module.finrank F
        (Submodule.span F (Set.range fun k : Fin n ↦ fun p : Fin n × Fin n ↦ A p k)) := by
  have hrow : Submodule.span F (Set.range fun p : Fin n × Fin n ↦ A p) =
      LinearMap.range Aᵀ.mulVecLin := by rw [Matrix.range_mulVecLin]; rfl
  have hcol : Submodule.span F (Set.range fun k : Fin n ↦ fun p : Fin n × Fin n ↦ A p k) =
      LinearMap.range A.mulVecLin := by rw [Matrix.range_mulVecLin]; rfl
  rw [hrow, hcol]; exact Matrix.rank_transpose A

/-- Linear equivalence flattening an $n \times n$ matrix over $F$ into a function on
$\mathrm{Fin}\,n \times \mathrm{Fin}\,n$. -/
private def matrixFlattenLinearEquiv {n : ℕ} :
    Matrix (Fin n) (Fin n) F ≃ₗ[F] (Fin n × Fin n → F) where
  toFun M p := M p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := Matrix.of fun i j ↦ f (i, j)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Lemma 3.30 (`\label{lemma:SliceSpacefibreSpaceDimension}`, $j = 3$):
for every $\Gamma \in (F^n)^{\otimes 3}$,
$\dim_F \mathrm{ss}_3(\Gamma) = \dim_F \mathrm{fs}_3(\Gamma)$. -/
theorem finrank_sliceSpace3_eq_finrank_fibreSpace3 {n : ℕ} (Γ : Tensor3 n F) :
    Module.finrank F (sliceSpace3 Γ) = Module.finrank F (fibreSpace3 Γ) := by
  let A : Matrix (Fin n × Fin n) (Fin n) F := Matrix.of fun p k ↦ Γ p.1 p.2 k
  have hfs : fibreSpace3 Γ = Submodule.span F (Set.range fun p : Fin n × Fin n ↦ A p) := by
    rw [fibreSpace3_def]; refine congr_arg (Submodule.span F) ?_
    ext v; simp only [Set.mem_range, Prod.exists]; rfl
  have hss : (sliceSpace3 Γ).map matrixFlattenLinearEquiv.toLinearMap =
      Submodule.span F (Set.range fun k : Fin n ↦ fun p : Fin n × Fin n ↦ A p k) := by
    rw [sliceSpace3_def, Submodule.map_span]; refine congr_arg (Submodule.span F) ?_
    ext f; simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩; exact ⟨slice3 Γ k, ⟨k, rfl⟩, rfl⟩
  rw [(matrixFlattenLinearEquiv.submoduleMap (sliceSpace3 Γ)).finrank_eq, hss, hfs]
  exact (finrank_rowSpan_eq_finrank_colSpan A).symm

/-- Lemma 3.30 (`\label{lemma:SliceSpacefibreSpaceDimension}`, $j = 1$):
for every $\Gamma \in (F^n)^{\otimes 3}$,
$\dim_F \mathrm{ss}_1(\Gamma) = \dim_F \mathrm{fs}_1(\Gamma)$. -/
theorem finrank_sliceSpace1_eq_finrank_fibreSpace1 {n : ℕ} (Γ : Tensor3 n F) :
    Module.finrank F (sliceSpace1 Γ) = Module.finrank F (fibreSpace1 Γ) := by
  let A : Matrix (Fin n × Fin n) (Fin n) F := Matrix.of fun p i₁ ↦ Γ i₁ p.1 p.2
  have hfs : fibreSpace1 Γ = Submodule.span F (Set.range fun p : Fin n × Fin n ↦ A p) := by
    rw [fibreSpace1_def]; refine congr_arg (Submodule.span F) ?_
    ext v; simp only [Set.mem_range, Prod.exists]; rfl
  have hss : (sliceSpace1 Γ).map matrixFlattenLinearEquiv.toLinearMap =
      Submodule.span F (Set.range fun i₁ : Fin n ↦ fun p : Fin n × Fin n ↦ A p i₁) := by
    rw [sliceSpace1_def, Submodule.map_span]; refine congr_arg (Submodule.span F) ?_
    ext f; simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨i₁, rfl⟩, rfl⟩; exact ⟨i₁, rfl⟩
    · rintro ⟨i₁, rfl⟩; exact ⟨slice1 Γ i₁, ⟨i₁, rfl⟩, rfl⟩
  rw [(matrixFlattenLinearEquiv.submoduleMap (sliceSpace1 Γ)).finrank_eq, hss, hfs]
  exact (finrank_rowSpan_eq_finrank_colSpan A).symm

/-- Lemma 3.30 (`\label{lemma:SliceSpacefibreSpaceDimension}`, $j = 2$):
for every $\Gamma \in (F^n)^{\otimes 3}$,
$\dim_F \mathrm{ss}_2(\Gamma) = \dim_F \mathrm{fs}_2(\Gamma)$. -/
theorem finrank_sliceSpace2_eq_finrank_fibreSpace2 {n : ℕ} (Γ : Tensor3 n F) :
    Module.finrank F (sliceSpace2 Γ) = Module.finrank F (fibreSpace2 Γ) := by
  let A : Matrix (Fin n × Fin n) (Fin n) F := Matrix.of fun p i₂ ↦ Γ p.1 i₂ p.2
  have hfs : fibreSpace2 Γ = Submodule.span F (Set.range fun p : Fin n × Fin n ↦ A p) := by
    rw [fibreSpace2_def]; refine congr_arg (Submodule.span F) ?_
    ext v; simp only [Set.mem_range, Prod.exists]; rfl
  have hss : (sliceSpace2 Γ).map matrixFlattenLinearEquiv.toLinearMap =
      Submodule.span F (Set.range fun i₂ : Fin n ↦ fun p : Fin n × Fin n ↦ A p i₂) := by
    rw [sliceSpace2_def, Submodule.map_span]; refine congr_arg (Submodule.span F) ?_
    ext f; simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨i₂, rfl⟩, rfl⟩; exact ⟨i₂, rfl⟩
    · rintro ⟨i₂, rfl⟩; exact ⟨slice2 Γ i₂, ⟨i₂, rfl⟩, rfl⟩
  rw [(matrixFlattenLinearEquiv.submoduleMap (sliceSpace2 Γ)).finrank_eq, hss, hfs]
  exact (finrank_rowSpan_eq_finrank_colSpan A).symm

end SliceAndFibreDimensions

/-! ### Proposition 3.31 &
  Corollary 3.32 -/

section TensorRankBounds

private lemma finrank_le_of_le_span_fin_range {M : Type*} [AddCommGroup M] [Module F M]
    {R : ℕ} (U : Submodule F M) (v : Fin R → M) (hsub : U ≤ Submodule.span F (Set.range v)) :
    Module.finrank F U ≤ R := by
  classical
  have _ : Module.Finite F (Submodule.span F (Set.range v)) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range v))
  calc Module.finrank F U
    _ ≤ Module.finrank F (Submodule.span F (Set.range v)) := Submodule.finrank_mono hsub
    _ ≤ (Set.range v).toFinset.card := finrank_span_le_card (Set.range v)
    _ ≤ R := by rw [Set.toFinset_range]; exact le_trans Finset.card_image_le (by simp)

/-- Proposition 3.31 (`\label{prop:weightsandtensorrank}`, fibre weight):
for every $T \in L^{n \times n}$, $w_{\mathrm{fs}_3}(T) \le \mathrm{trank}_F(T)$. -/
theorem fibreWeight3_le_matrixTensorRank {n : ℕ} (T : Matrix (Fin n) (Fin n) L) :
    fibreWeight3 F T ≤ matrixTensorRank F T := by
  have hR := hasMatrixTensorRankLe_matrixTensorRank (F := F) T
  generalize matrixTensorRank F T = R at hR ⊢
  rcases hR with ⟨a, b, γ, hT⟩
  rw [fibreWeight3_def]
  refine finrank_le_of_le_span_fin_range _ γ ?_
  rw [entrySpan_def, Submodule.span_le]; rintro _ ⟨⟨i₁, i₂⟩, rfl⟩
  dsimp only; rw [hT]
  simp only [Matrix.sum_apply, scaleBaseMatrix_apply, outerMatrix_apply]
  exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)

/-- Proposition 3.31 (`\label{prop:weightsandtensorrank}`, $1$-slice space weight):
for every $T \in L^{n \times n}$, $w_{\mathrm{ss}_1}(T) \le \mathrm{trank}_F(T)$. -/
theorem sliceWeight1_le_matrixTensorRank {n : ℕ} (T : Matrix (Fin n) (Fin n) L) :
    sliceWeight1 F T ≤ matrixTensorRank F T := by
  have hR := hasMatrixTensorRankLe_matrixTensorRank (F := F) T
  generalize matrixTensorRank F T = R at hR ⊢
  rcases hR with ⟨a, b, γ, hT⟩
  let v : Fin R → (Fin n → L) := fun r i₂ ↦ (b r i₂) • γ r
  rw [sliceWeight1_def]
  refine finrank_le_of_le_span_fin_range _ v ?_
  rw [rowSpanSubmodule_def, Submodule.span_le]; rintro _ ⟨i₁, rfl⟩
  have hrow : T i₁ = ∑ r : Fin R, (a r i₁) • v r := by
    ext i₂; rw [hT]
    simp only [v, scaleBaseMatrix_apply, outerMatrix_apply, Matrix.sum_apply,
      Finset.sum_apply, Pi.smul_apply, mul_smul]
  dsimp only; rw [hrow]
  exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)

/-- Proposition 3.31 (`\label{prop:weightsandtensorrank}`, $2$-slice space weight):
for every $T \in L^{n \times n}$, $w_{\mathrm{ss}_2}(T) \le \mathrm{trank}_F(T)$. -/
theorem sliceWeight2_le_matrixTensorRank {n : ℕ} (T : Matrix (Fin n) (Fin n) L) :
    sliceWeight2 F T ≤ matrixTensorRank F T := by
  have hR := hasMatrixTensorRankLe_matrixTensorRank (F := F) T
  generalize matrixTensorRank F T = R at hR ⊢
  rcases hR with ⟨a, b, γ, hT⟩
  let v : Fin R → (Fin n → L) := fun r i₁ ↦ (a r i₁) • γ r
  rw [sliceWeight2_def]
  refine finrank_le_of_le_span_fin_range _ v ?_
  rw [colSpanSubmodule_def, Submodule.span_le]; rintro _ ⟨i₂, rfl⟩
  have hcol : (fun i₁ ↦ T i₁ i₂) = ∑ r : Fin R, (b r i₂) • v r := by
    ext i₁; rw [hT]
    simp only [v, scaleBaseMatrix_apply, outerMatrix_apply, Matrix.sum_apply,
      Finset.sum_apply, Pi.smul_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [mul_comm, mul_smul]
  dsimp only; rw [hcol]
  exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)

/-- Corollary 3.32 (`\label{corol:maxrankslicesvstrank}`, row bound):
for every $T \in L^{n \times n}$ and $i_1 \in \mathrm{Fin}\,n$,
$\mathrm{rank}_F T[i_1, :] \le \mathrm{trank}_F(T)$. -/
theorem vecRankWeight_row_le_matrixTensorRank {n : ℕ} [FiniteDimensional F L]
    (T : Matrix (Fin n) (Fin n) L) (i₁ : Fin n) :
    vecRankWeight F (T i₁) ≤ matrixTensorRank F T :=
  le_trans (vecRankWeight_row_le_sliceWeight2 T i₁) (sliceWeight2_le_matrixTensorRank T)

/-- Corollary 3.32 (`\label{corol:maxrankslicesvstrank}`, column bound):
for every $T \in L^{n \times n}$ and $i_2 \in \mathrm{Fin}\,n$,
$\mathrm{rank}_F T[:, i_2] \le \mathrm{trank}_F(T)$. -/
theorem vecRankWeight_col_le_matrixTensorRank {n : ℕ} [FiniteDimensional F L]
    (T : Matrix (Fin n) (Fin n) L) (i₂ : Fin n) :
    vecRankWeight F (fun i₁ ↦ T i₁ i₂) ≤ matrixTensorRank F T :=
  le_trans (vecRankWeight_col_le_sliceWeight1 T i₂) (sliceWeight1_le_matrixTensorRank T)

/-- Corollary 3.32 (`\label{corol:maxrankslicesvstrank}`, minimum distance bound):
if $\mathcal{S} \subseteq \llbracket 0, n - 1 \rrbracket^2$ is non-empty, then
$d_{\mathrm{trank}}(\mathcal{C}_\alpha(\mathcal{S})) \ge
  n - \max\{\max \pi_1(\mathcal{S}), \max \pi_2(\mathcal{S})\}$. -/
theorem le_minTensorRankDist_evalRothCode [Fintype F] {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (S : Finset (Fin n × Fin n)) (hS : S.Nonempty) :
    n - max (maxProj1 S) (maxProj2 S) ≤ minTensorRankDist F (evalRothCode α S) := by
  rw [le_minTensorRankDist_iff (evalRothCode α S) (exists_ne_zero_mem_evalRothCode α S hS)]
  exact fun C hC hCne ↦ le_trans (le_fibreWeight3_of_mem_evalRothCode α S hC hCne)
    (fibreWeight3_le_matrixTensorRank C)

end TensorRankBounds

end TensorRank

/-! ### Complete Verification of Example 3.33 and Figure 2 -/

section Example3_33

/-- The 3-tensor $\Gamma_1 = (1, 1) \otimes (1, 2) \otimes (1, 2) \in
  ((\mathrm{ZMod}\,3)^2)^{\otimes 3}$ from Example 3.33 and Figure 2. -/
def example3_33_Gamma1 : Tensor3 2 (ZMod 3) :=
  elementaryTensor3 ![1, 1] ![1, 2] ![1, 2]

/-- The 3-tensor
$\Gamma_2 = (1, 1) \otimes (1, 1) \otimes (1, 1) + (0, 2) \otimes (1, 1) \otimes (1, 0)$
from Example 3.33 and Figure 2. -/
def example3_33_Gamma2 : Tensor3 2 (ZMod 3) :=
  elementaryTensor3 ![1, 1] ![1, 1] ![1, 1] +
    elementaryTensor3 ![0, 2] ![1, 1] ![1, 0]

/-- The 3-tensor $\Gamma_3 = (1, 0) \otimes (1, 0) \otimes (1, 0) +
  (0, 1) \otimes (0, 1) \otimes (1, 0) + (1, 0) \otimes (0, 1) \otimes (0, 1)$
from Example 3.33 and Figure 2. -/
def example3_33_Gamma3 : Tensor3 2 (ZMod 3) :=
  elementaryTensor3 ![1, 0] ![1, 0] ![1, 0] +
    elementaryTensor3 ![0, 1] ![0, 1] ![1, 0] +
    elementaryTensor3 ![1, 0] ![0, 1] ![0, 1]

/-- Coordinate checks for $\Gamma_1$ in Example 3.33:
$\Gamma_1[1, 1, 1] = 1$, $\Gamma_1[1, 1, 2] = 2$, and $\Gamma_1[2, 1, 1] = 1$. -/
lemma example3_33_Gamma1_coords :
    example3_33_Gamma1 0 0 0 = 1 ∧
      example3_33_Gamma1 0 0 1 = 2 ∧
      example3_33_Gamma1 1 0 0 = 1 := by
  decide

/-- Figure 2 correspondence for $\Gamma_1, \Gamma_2, \Gamma_3$ under $\mathfrak{s}_\omega$. -/
lemma tensorToMatrixEquiv_example3_33 {L : Type*} [Field L] [Algebra (ZMod 3) L]
    (ω : Module.Basis (Fin 2) (ZMod 3) L) :
    tensorToMatrixEquiv ω example3_33_Gamma1 =
      (Matrix.of fun i j : Fin 2 ↦ match i.1, j.1 with
        | 0, 0 => ω 0 - ω 1
        | 0, 1 => ω 1 - ω 0
        | 1, 0 => ω 0 - ω 1
        | _, _ => ω 1 - ω 0) ∧
    tensorToMatrixEquiv ω example3_33_Gamma2 =
      (Matrix.of fun i j : Fin 2 ↦ match i.1, j.1 with
        | 0, 0 => ω 0 + ω 1
        | 0, 1 => ω 0 + ω 1
        | _, _ => ω 1) ∧
    tensorToMatrixEquiv ω example3_33_Gamma3 =
      (Matrix.of fun i j : Fin 2 ↦ match i.1, j.1 with
        | 0, 0 => ω 0
        | 0, 1 => ω 1
        | 1, 0 => 0
        | _, _ => ω 0) := by
  have hchar : (2 : ZMod 3) = -1 := by decide
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [tensorToMatrixEquiv_apply, example3_33_Gamma1, example3_33_Gamma2, example3_33_Gamma3,
        elementaryTensor3_apply, Fin.sum_univ_two, hchar, sub_eq_add_neg, add_comm])

private lemma finrank_span_range_singleton_of_eq_smul
    (S : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 3)) (c : ZMod 3)
    (h1 : S 1 = c • S 0) (h00 : S 0 0 0 ≠ 0) :
    Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (Set.range S)) = 1 := by
  have hsp : Submodule.span (ZMod 3) (Set.range S) =
      Submodule.span (ZMod 3) ({S 0} : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.subset_span (Set.mem_singleton _)
      · change S 1 ∈ _
        rw [h1]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rintro _ rfl; exact ⟨0, rfl⟩
  have hne : S 0 ≠ 0 := fun h ↦ h00 (by rw [h]; rfl)
  rw [hsp, finrank_span_singleton hne]

private lemma finrank_span_range_pair_of_det_ne_zero
    (S : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 3)) (a₁ b₁ a₂ b₂ : Fin 2)
    (hdet : S 0 a₁ b₁ * S 1 a₂ b₂ - S 1 a₁ b₁ * S 0 a₂ b₂ ≠ 0) :
    Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (Set.range S)) = 2 := by
  have hli : LinearIndependent (ZMod 3) S := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    have h1 := congr_fun (congr_fun hg a₁) b₁
    have h2 := congr_fun (congr_fun hg a₂) b₂
    simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul] at h1 h2
    have hg0 : g 0 = 0 :=
      (mul_eq_zero.mp (by linear_combination S 1 a₂ b₂ * h1 - S 1 a₁ b₁ * h2 :
        (S 0 a₁ b₁ * S 1 a₂ b₂ - S 1 a₁ b₁ * S 0 a₂ b₂) * g 0 = 0)).resolve_left hdet
    have hg1 : g 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination S 0 a₁ b₁ * h2 - S 0 a₂ b₂ * h1 :
        (S 0 a₁ b₁ * S 1 a₂ b₂ - S 1 a₁ b₁ * S 0 a₂ b₂) * g 1 = 0)).resolve_left hdet
    fin_cases i
    · exact hg0
    · exact hg1
  simpa using finrank_span_eq_card hli

private lemma sliceSpace1_Gamma1_finrank :
    Module.finrank (ZMod 3) (sliceSpace1 example3_33_Gamma1) = 1 := by
  rw [sliceSpace1_def]
  exact finrank_span_range_singleton_of_eq_smul _ 1
    (by ext i j; fin_cases i <;> fin_cases j <;> decide) (by decide)

private lemma sliceSpace2_Gamma1_finrank :
    Module.finrank (ZMod 3) (sliceSpace2 example3_33_Gamma1) = 1 := by
  rw [sliceSpace2_def]
  exact finrank_span_range_singleton_of_eq_smul _ 2
    (by ext i j; fin_cases i <;> fin_cases j <;> decide) (by decide)

private lemma fibreSpace3_Gamma1_finrank :
    Module.finrank (ZMod 3) (fibreSpace3 example3_33_Gamma1) = 1 := by
  rw [← finrank_sliceSpace3_eq_finrank_fibreSpace3, sliceSpace3_def]
  exact finrank_span_range_singleton_of_eq_smul _ 2
    (by ext i j; fin_cases i <;> fin_cases j <;> decide) (by decide)

private lemma sliceSpace1_Gamma2_finrank :
    Module.finrank (ZMod 3) (sliceSpace1 example3_33_Gamma2) = 2 := by
  rw [sliceSpace1_def]
  exact finrank_span_range_pair_of_det_ne_zero _ 0 0 0 1 (by decide)

private lemma sliceSpace2_Gamma2_finrank :
    Module.finrank (ZMod 3) (sliceSpace2 example3_33_Gamma2) = 1 := by
  rw [sliceSpace2_def]
  exact finrank_span_range_singleton_of_eq_smul _ 1
    (by ext i j; fin_cases i <;> fin_cases j <;> decide) (by decide)

private lemma fibreSpace3_Gamma2_finrank :
    Module.finrank (ZMod 3) (fibreSpace3 example3_33_Gamma2) = 2 := by
  rw [← finrank_sliceSpace3_eq_finrank_fibreSpace3, sliceSpace3_def]
  exact finrank_span_range_pair_of_det_ne_zero _ 0 0 1 0 (by decide)

private lemma sliceSpace1_Gamma3_finrank :
    Module.finrank (ZMod 3) (sliceSpace1 example3_33_Gamma3) = 2 := by
  rw [sliceSpace1_def]
  exact finrank_span_range_pair_of_det_ne_zero _ 0 0 1 0 (by decide)

private lemma sliceSpace2_Gamma3_finrank :
    Module.finrank (ZMod 3) (sliceSpace2 example3_33_Gamma3) = 2 := by
  rw [sliceSpace2_def]
  exact finrank_span_range_pair_of_det_ne_zero _ 0 0 0 1 (by decide)

private lemma fibreSpace3_Gamma3_finrank :
    Module.finrank (ZMod 3) (fibreSpace3 example3_33_Gamma3) = 2 := by
  rw [← finrank_sliceSpace3_eq_finrank_fibreSpace3, sliceSpace3_def]
  exact finrank_span_range_pair_of_det_ne_zero _ 0 0 0 1 (by decide)

/-- In Example 3.33, the slice and fibre weights of $M_1 = \mathfrak{s}_\omega(\Gamma_1)$ all
equal $1$, those of $M_2 = \mathfrak{s}_\omega(\Gamma_2)$ are $(2, 1, 2)$, and those of
$M_3 = \mathfrak{s}_\omega(\Gamma_3)$ all equal $2$. -/
theorem weights_example3_33 {L : Type*} [Field L] [Algebra (ZMod 3) L]
    (ω : Module.Basis (Fin 2) (ZMod 3) L) :
    (sliceWeight1 (ZMod 3) (tensorToMatrixEquiv ω example3_33_Gamma1) = 1 ∧
      sliceWeight2 (ZMod 3) (tensorToMatrixEquiv ω example3_33_Gamma1) = 1 ∧
      fibreWeight3 (ZMod 3) (tensorToMatrixEquiv ω example3_33_Gamma1) = 1) ∧
    (sliceWeight1 (ZMod 3) (tensorToMatrixEquiv ω example3_33_Gamma2) = 2 ∧
      sliceWeight2 (ZMod 3) (tensorToMatrixEquiv ω example3_33_Gamma2) = 1 ∧
      fibreWeight3 (ZMod 3) (tensorToMatrixEquiv ω example3_33_Gamma2) = 2) ∧
    (sliceWeight1 (ZMod 3) (tensorToMatrixEquiv ω example3_33_Gamma3) = 2 ∧
      sliceWeight2 (ZMod 3) (tensorToMatrixEquiv ω example3_33_Gamma3) = 2 ∧
      fibreWeight3 (ZMod 3) (tensorToMatrixEquiv ω example3_33_Gamma3) = 2) := by
  simp only [sliceWeight1_eq_finrank_sliceSpace1, sliceWeight2_eq_finrank_sliceSpace2,
    fibreWeight3_eq_finrank_fibreSpace3,
    sliceSpace1_Gamma1_finrank, sliceSpace2_Gamma1_finrank, fibreSpace3_Gamma1_finrank,
    sliceSpace1_Gamma2_finrank, sliceSpace2_Gamma2_finrank, fibreSpace3_Gamma2_finrank,
    sliceSpace1_Gamma3_finrank, sliceSpace2_Gamma3_finrank, fibreSpace3_Gamma3_finrank,
    and_self]

/-- In Example 3.33, $\mathrm{trank}(\Gamma_1) = 1$. -/
theorem tensorRank3_example3_33_Gamma1 :
    tensorRank3 example3_33_Gamma1 = 1 := by
  refine le_antisymm ?_ ?_
  · refine tensorRank3_le_of_hasTensorRankLe ⟨fun _ ↦ ![1, 1], fun _ ↦ ![1, 2], fun _ ↦ ![1, 2], ?_⟩
    ext i₁ i₂ i₃; simp [example3_33_Gamma1]
  · by_contra hlt
    have h0 : tensorRank3 example3_33_Gamma1 = 0 := by omega
    have hmem := hasTensorRankLe_tensorRank3 example3_33_Gamma1
    rw [h0] at hmem; rcases hmem with ⟨a, b, c, hEq⟩
    have h1 : example3_33_Gamma1 0 0 0 = 0 := by rw [hEq]; simp
    have h2 : example3_33_Gamma1 0 0 0 = 1 := by decide
    exact zero_ne_one (h1.symm.trans h2)

/-- In Example 3.33, $\mathrm{trank}(\Gamma_2) = 2$. -/
theorem tensorRank3_example3_33_Gamma2 :
    tensorRank3 example3_33_Gamma2 = 2 := by
  refine le_antisymm ?_ ?_
  · refine tensorRank3_le_of_hasTensorRankLe
      ⟨![![1, 1], ![0, 2]], ![![1, 1], ![1, 1]], ![![1, 1], ![1, 0]], ?_⟩
    ext i₁ i₂ i₃
    simp [example3_33_Gamma2, Fin.sum_univ_two]
  · by_contra hlt
    have hmem := hasTensorRankLe_tensorRank3 example3_33_Gamma2
    have hR : tensorRank3 example3_33_Gamma2 = 0 ∨ tensorRank3 example3_33_Gamma2 = 1 := by omega
    rcases hR with h0 | h1
    · rw [h0] at hmem; rcases hmem with ⟨_, _, _, hEq⟩
      have h000 : example3_33_Gamma2 0 0 0 = 0 := by rw [hEq]; simp
      exact zero_ne_one (h000.symm.trans (by decide : example3_33_Gamma2 0 0 0 = 1))
    · rw [h1] at hmem; rcases hmem with ⟨a, b, c, hEq⟩
      have hEval : ∀ i₁ i₂ i₃ : Fin 2,
          example3_33_Gamma2 i₁ i₂ i₃ = a 0 i₁ * b 0 i₂ * c 0 i₃ := fun i₁ i₂ i₃ ↦ by
        have := congr_fun (congr_fun (congr_fun hEq i₁) i₂) i₃
        simpa [Fin.sum_univ_one] using this
      have hdet : example3_33_Gamma2 0 0 0 * example3_33_Gamma2 1 0 1 -
          example3_33_Gamma2 0 0 1 * example3_33_Gamma2 1 0 0 = 0 := by
        rw [hEval 0 0 0, hEval 1 0 1, hEval 0 0 1, hEval 1 0 0]; ring
      have h1' : example3_33_Gamma2 0 0 0 * example3_33_Gamma2 1 0 1 -
          example3_33_Gamma2 0 0 1 * example3_33_Gamma2 1 0 0 = 1 := by decide
      exact zero_ne_one (hdet.symm.trans h1')

/-- In Example 3.33, $\mathrm{trank}(\Gamma_3) = 3$. -/
theorem tensorRank3_example3_33_Gamma3 :
    tensorRank3 example3_33_Gamma3 = 3 := by
  refine le_antisymm ?_ ?_
  · refine tensorRank3_le_of_hasTensorRankLe
      ⟨![![1, 0], ![0, 1], ![1, 0]], ![![1, 0], ![0, 1], ![0, 1]],
        ![![1, 0], ![1, 0], ![0, 1]], ?_⟩
    ext i₁ i₂ i₃
    simp [example3_33_Gamma3, Fin.sum_univ_three, add_assoc]
  · by_contra hlt
    have hmem := hasTensorRankLe_tensorRank3 example3_33_Gamma3
    have hR : tensorRank3 example3_33_Gamma3 = 0 ∨
        tensorRank3 example3_33_Gamma3 = 1 ∨
        tensorRank3 example3_33_Gamma3 = 2 := by omega
    rcases hR with h0 | h1 | h2
    · rw [h0] at hmem; rcases hmem with ⟨_, _, _, hEq⟩
      have h000 : example3_33_Gamma3 0 0 0 = 0 := by rw [hEq]; simp
      exact zero_ne_one (h000.symm.trans (by decide : example3_33_Gamma3 0 0 0 = 1))
    · rw [h1] at hmem; rcases hmem with ⟨a, b, c, hEq⟩
      have hEval : ∀ i₁ i₂ i₃ : Fin 2,
          example3_33_Gamma3 i₁ i₂ i₃ = a 0 i₁ * b 0 i₂ * c 0 i₃ := fun i₁ i₂ i₃ ↦ by
        have := congr_fun (congr_fun (congr_fun hEq i₁) i₂) i₃
        simpa [Fin.sum_univ_one] using this
      have hdet : example3_33_Gamma3 0 0 0 * example3_33_Gamma3 0 1 1 -
          example3_33_Gamma3 0 0 1 * example3_33_Gamma3 0 1 0 = 0 := by
        rw [hEval 0 0 0, hEval 0 1 1, hEval 0 0 1, hEval 0 1 0]; ring
      have h1' : example3_33_Gamma3 0 0 0 * example3_33_Gamma3 0 1 1 -
          example3_33_Gamma3 0 0 1 * example3_33_Gamma3 0 1 0 = 1 := by decide
      exact zero_ne_one (hdet.symm.trans h1')
    · rw [h2] at hmem; rcases hmem with ⟨a, b, c, hEq⟩
      have hEval : ∀ i₁ j k : Fin 2, example3_33_Gamma3 i₁ j k =
          a 0 i₁ * b 0 j * c 0 k + a 1 i₁ * b 1 j * c 1 k := fun i₁ j k ↦ by
        have := congr_fun (congr_fun (congr_fun hEq i₁) j) k
        simpa [Fin.sum_univ_two] using this
      let detA : ZMod 3 := a 0 0 * a 1 1 - a 1 0 * a 0 1
      have hElim0 : ∀ j k : Fin 2,
          a 1 1 * example3_33_Gamma3 0 j k - a 1 0 * example3_33_Gamma3 1 j k =
            detA * (b 0 j * c 0 k) := fun j k ↦ by
        rw [hEval 0 j k, hEval 1 j k]; dsimp only [detA]; ring
      have hElim1 : ∀ j k : Fin 2,
          -a 0 1 * example3_33_Gamma3 0 j k + a 0 0 * example3_33_Gamma3 1 j k =
            detA * (b 1 j * c 1 k) := fun j k ↦ by
        rw [hEval 0 j k, hEval 1 j k]; dsimp only [detA]; ring
      have he00 : example3_33_Gamma3 0 0 0 = 1 := by decide
      have he01 : example3_33_Gamma3 0 0 1 = 0 := by decide
      have he10 : example3_33_Gamma3 0 1 0 = 0 := by decide
      have he11 : example3_33_Gamma3 0 1 1 = 1 := by decide
      have hf00 : example3_33_Gamma3 1 0 0 = 0 := by decide
      have hf01 : example3_33_Gamma3 1 0 1 = 0 := by decide
      have hf10 : example3_33_Gamma3 1 1 0 = 1 := by decide
      have hf11 : example3_33_Gamma3 1 1 1 = 0 := by decide
      have ha11_sq : a 1 1 * a 1 1 = 0 := by
        have h00 := hElim0 0 0; rw [he00, hf00, mul_one, mul_zero, sub_zero] at h00
        have h11 := hElim0 1 1; rw [he11, hf11, mul_one, mul_zero, sub_zero] at h11
        have h01 := hElim0 0 1; rw [he01, hf01, mul_zero, mul_zero, sub_zero] at h01
        have h10 := hElim0 1 0; rw [he10, hf10, mul_zero, mul_one, zero_sub] at h10
        calc a 1 1 * a 1 1
          _ = (detA * (b 0 0 * c 0 0)) * (detA * (b 0 1 * c 0 1)) := by rw [← h00, ← h11]
          _ = (detA * (b 0 0 * c 0 1)) * (detA * (b 0 1 * c 0 0)) := by ring
          _ = 0 * (-a 1 0) := by rw [← h01, ← h10]
          _ = 0 := zero_mul _
      have ha01_sq : a 0 1 * a 0 1 = 0 := by
        have h00 := hElim1 0 0; rw [he00, hf00, mul_one, mul_zero, add_zero] at h00
        have h11 := hElim1 1 1; rw [he11, hf11, mul_one, mul_zero, add_zero] at h11
        have h01 := hElim1 0 1; rw [he01, hf01, mul_zero, mul_zero, add_zero] at h01
        have h10 := hElim1 1 0; rw [he10, hf10, mul_zero, mul_one, zero_add] at h10
        calc a 0 1 * a 0 1
          _ = (-a 0 1) * (-a 0 1) := by ring
          _ = (detA * (b 1 0 * c 1 0)) * (detA * (b 1 1 * c 1 1)) := by rw [← h00, ← h11]
          _ = (detA * (b 1 0 * c 1 1)) * (detA * (b 1 1 * c 1 0)) := by ring
          _ = 0 * a 0 0 := by rw [← h01, ← h10]
          _ = 0 := zero_mul _
      have ha11 : a 1 1 = 0 := mul_self_eq_zero.mp ha11_sq
      have ha01 : a 0 1 = 0 := mul_self_eq_zero.mp ha01_sq
      have hbad : (1 : ZMod 3) = 0 := by
        rw [← hf10, hEval 1 1 0, ha01, ha11]; ring
      exact one_ne_zero hbad

/-- Matrix tensor-ranks in Example 3.33 / Figure 2:
$\mathrm{trank}_{\mathbb{F}_3}(M_1) = 1$, $\mathrm{trank}_{\mathbb{F}_3}(M_2) = 2$, and
$\mathrm{trank}_{\mathbb{F}_3}(M_3) = 3$. -/
theorem matrixTensorRank_example3_33 {L : Type*} [Field L] [Algebra (ZMod 3) L]
    (ω : Module.Basis (Fin 2) (ZMod 3) L) :
    matrixTensorRank (ZMod 3) (tensorToMatrixEquiv ω example3_33_Gamma1) = 1 ∧
      matrixTensorRank (ZMod 3) (tensorToMatrixEquiv ω example3_33_Gamma2) = 2 ∧
      matrixTensorRank (ZMod 3) (tensorToMatrixEquiv ω example3_33_Gamma3) = 3 := by
  simp only [← tensorRank3_eq_matrixTensorRank ω, tensorRank3_example3_33_Gamma1,
    tensorRank3_example3_33_Gamma2, tensorRank3_example3_33_Gamma3, and_self]

/-- **Erratum in Example 3.33 (line 831)**: The text prints $\Gamma_1[2, 1, 1] = 0$, whereas
$\Gamma_1[2, 1, 1] = 1 \ne 0$ (0-indexed `example3_33_Gamma1 1 0 0 = 1 ≠ 0`). -/
theorem example3_33_Gamma1_erratum :
    example3_33_Gamma1 1 0 0 = 1 ∧ example3_33_Gamma1 1 0 0 ≠ 0 := by
  decide

/-- **Erratum in Example 3.33 (line 835)**: The text prints $\mathcal{U}_2(M_2) =
\mathrm{Span}((\omega_1 + \omega_1, \omega_2))$, whereas
$\mathcal{U}_2(M_2) = \mathrm{Span}((\omega_0 + \omega_1, \omega_1))$ does not contain
$(\omega_0 + \omega_0, \omega_1)$. -/
theorem example3_33_Gamma2_colSpan_erratum {L : Type*} [Field L] [Algebra (ZMod 3) L]
    (ω : Module.Basis (Fin 2) (ZMod 3) L) :
    let M2 := tensorToMatrixEquiv ω example3_33_Gamma2
    (![ω 0 + ω 1, ω 1] : Fin 2 → L) ∈ colSpanSubmodule (ZMod 3) M2 ∧
      colSpanSubmodule (ZMod 3) M2 =
        Submodule.span (ZMod 3) {![ω 0 + ω 1, ω 1]} ∧
      (![ω 0 + ω 0, ω 1] : Fin 2 → L) ∉ colSpanSubmodule (ZMod 3) M2 := by
  have hM2 : tensorToMatrixEquiv ω example3_33_Gamma2 =
      Matrix.of fun i j : Fin 2 ↦ match i.1, j.1 with
        | 0, 0 => ω 0 + ω 1
        | 0, 1 => ω 0 + ω 1
        | _, _ => ω 1 :=
    (tensorToMatrixEquiv_example3_33 ω).2.1
  intro M2
  have hcol0 : (fun i₁ ↦ M2 i₁ 0) = ![ω 0 + ω 1, ω 1] := by
    ext i₁; fin_cases i₁ <;> simp [M2, hM2]
  have hcol1 : (fun i₁ ↦ M2 i₁ 1) = ![ω 0 + ω 1, ω 1] := by
    ext i₁; fin_cases i₁ <;> simp [M2, hM2]
  have hsp : colSpanSubmodule (ZMod 3) M2 = Submodule.span (ZMod 3) {![ω 0 + ω 1, ω 1]} := by
    rw [colSpanSubmodule_def]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨j, rfl⟩
      fin_cases j
      · change (fun i₁ ↦ M2 i₁ 0) ∈ _; rw [hcol0]; exact Submodule.subset_span (Set.mem_singleton _)
      · change (fun i₁ ↦ M2 i₁ 1) ∈ _; rw [hcol1]; exact Submodule.subset_span (Set.mem_singleton _)
    · rintro _ rfl
      exact hcol0 ▸ Submodule.subset_span ⟨0, rfl⟩
  refine ⟨hsp ▸ Submodule.subset_span (Set.mem_singleton _), hsp, ?_⟩
  rw [hsp, Submodule.mem_span_singleton]
  rintro ⟨c, hc⟩
  have h0 := congr_fun hc 0
  have h1 := congr_fun hc 1
  simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hω1' : (c - 1) • ω 1 = 0 := by rw [sub_smul, one_smul, h1, sub_self]
  have hc1 : c = 1 :=
    sub_eq_zero.mp ((smul_eq_zero.mp hω1').resolve_right (ω.ne_zero 1))
  subst hc1
  rw [one_smul] at h0
  have hω1_eq : ω 1 = ω 0 := by
    calc ω 1 = (ω 0 + ω 1) - ω 0 := by ring
      _ = (ω 0 + ω 0) - ω 0 := by rw [h0]
      _ = ω 0 := by ring
  have hrel : Finsupp.single (1 : Fin 2) (1 : ZMod 3) - Finsupp.single (0 : Fin 2) 1 = 0 :=
    ω.linearIndependent (by simp [Finsupp.linearCombination_single, hω1_eq])
  have hzero := congr_arg (fun f : Fin 2 →₀ ZMod 3 ↦ f 0) hrel
  simp at hzero

/-- **Erratum in Example 3.33 (line 836)**: The text prints
$\mathrm{ss}_1(\Gamma_3) = \mathrm{Span}(\left[\begin{smallmatrix}1&0\\0&0\end{smallmatrix}\right],
\left[\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right])$, whose rank-1 matrices are multiples of
$\left[\begin{smallmatrix}1&0\\0&0\end{smallmatrix}\right]$. In fact, that subspace is
$\mathrm{ss}_2(\Gamma_3)$ (`sliceSpace2 example3_33_Gamma3`), whereas
$\mathrm{ss}_1(\Gamma_3)$ (`sliceSpace1 example3_33_Gamma3`) equals
$\mathrm{Span}(\left[\begin{smallmatrix}1&0\\0&1\end{smallmatrix}\right],
\left[\begin{smallmatrix}0&0\\1&0\end{smallmatrix}\right])$, does not contain
$\left[\begin{smallmatrix}1&0\\0&0\end{smallmatrix}\right]$, and has rank-1 matrices strictly equal
to nonzero scalar multiples of $\left[\begin{smallmatrix}0&0\\1&0\end{smallmatrix}\right]$
(still admitting no rank-1 basis). -/
theorem example3_33_Gamma3_sliceSpace1_erratum :
    let E00 : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    let E10 : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
      Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
    let A0110 : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
      Matrix.of fun i j ↦ if i ≠ j then 1 else 0
    let I2 : Matrix (Fin 2) (Fin 2) (ZMod 3) := 1
    sliceSpace2 example3_33_Gamma3 = Submodule.span (ZMod 3) {E00, A0110} ∧
      sliceSpace1 example3_33_Gamma3 = Submodule.span (ZMod 3) {I2, E10} ∧
      E00 ∉ sliceSpace1 example3_33_Gamma3 ∧
      ∀ A ∈ sliceSpace1 example3_33_Gamma3, A.rank = 1 → ∃ c : ZMod 3, c ≠ 0 ∧ A = c • E10 := by
  intro E00 E10 A0110 I2
  have hs20 : slice2 example3_33_Gamma3 0 = E00 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hs21 : slice2 example3_33_Gamma3 1 = A0110 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hs2_eq : sliceSpace2 example3_33_Gamma3 = Submodule.span (ZMod 3) {E00, A0110} := by
    rw [sliceSpace2_def]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i₂, rfl⟩
      fin_cases i₂
      · change slice2 example3_33_Gamma3 0 ∈ _
        rw [hs20]; exact Submodule.subset_span (Set.mem_insert _ _)
      · change slice2 example3_33_Gamma3 1 ∈ _
        rw [hs21]; exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · intro M hM
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hM
      rcases hM with rfl | rfl
      · rw [← hs20]; exact Submodule.subset_span ⟨0, rfl⟩
      · rw [← hs21]; exact Submodule.subset_span ⟨1, rfl⟩
  have hs10 : slice1 example3_33_Gamma3 0 = I2 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hs11 : slice1 example3_33_Gamma3 1 = E10 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hs1_eq : sliceSpace1 example3_33_Gamma3 = Submodule.span (ZMod 3) {I2, E10} := by
    rw [sliceSpace1_def]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i₁, rfl⟩
      fin_cases i₁
      · change slice1 example3_33_Gamma3 0 ∈ _
        rw [hs10]; exact Submodule.subset_span (Set.mem_insert _ _)
      · change slice1 example3_33_Gamma3 1 ∈ _
        rw [hs11]; exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · intro M hM
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hM
      rcases hM with rfl | rfl
      · rw [← hs10]; exact Submodule.subset_span ⟨0, rfl⟩
      · rw [← hs11]; exact Submodule.subset_span ⟨1, rfl⟩
  have hmem_iff : ∀ A ∈ sliceSpace1 example3_33_Gamma3,
      ∃ a b : ZMod 3, A = a • I2 + b • E10 := fun A hA ↦ by
    rw [hs1_eq, Submodule.mem_span_pair] at hA
    rcases hA with ⟨a, b, rfl⟩
    exact ⟨a, b, rfl⟩
  have hE00_not : E00 ∉ sliceSpace1 example3_33_Gamma3 := by
    intro hmem
    rcases hmem_iff E00 hmem with ⟨a, b, hEq⟩
    have h00 := congr_fun (congr_fun hEq 0) 0
    have h11 := congr_fun (congr_fun hEq 1) 1
    have h00' : (1 : ZMod 3) = a := by
      have hL : E00 0 0 = 1 := by decide
      have hR : (a • I2 + b • E10) 0 0 = a := by
        simp only [I2, E10, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
          Matrix.of_apply, smul_eq_mul, mul_one, mul_ite, mul_zero, add_eq_left,
          ite_eq_right_iff, and_imp]
        intro h; exact absurd h (by decide)
      exact hL ▸ hR ▸ h00
    have h11' : (0 : ZMod 3) = a := by
      have hL : E00 1 1 = 0 := by decide
      have hR : (a • I2 + b • E10) 1 1 = a := by
        simp only [I2, E10, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
          Matrix.of_apply, smul_eq_mul, mul_one, mul_ite, mul_zero, add_eq_left,
          ite_eq_right_iff, and_imp]
        intro _ h; exact absurd h (by decide)
      exact hL ▸ hR ▸ h11
    exact one_ne_zero (h00'.trans h11'.symm)
  refine ⟨hs2_eq, hs1_eq, hE00_not, fun A hA hrk ↦ ?_⟩
  rcases hmem_iff A hA with ⟨a, b, rfl⟩
  by_cases ha : a = 0
  · subst ha
    rw [zero_smul, zero_add] at hrk ⊢
    refine ⟨b, fun hb ↦ by rw [hb, zero_smul, Matrix.rank_zero] at hrk; omega, rfl⟩
  · exfalso
    have hdet : (a • I2 + b • E10).det = a ^ 2 := by
      rw [Matrix.det_fin_two]
      simp [I2, E10]; ring
    have hdet_ne : (a • I2 + b • E10).det ≠ 0 := by rw [hdet]; exact pow_ne_zero 2 ha
    have hisUnit : IsUnit (a • I2 + b • E10) := (Matrix.isUnit_iff_isUnit_det _).mpr hdet_ne.isUnit
    have hfull : (a • I2 + b • E10).rank = 2 := by
      simpa using Matrix.rank_of_isUnit _ hisUnit
    omega

end Example3_33

end Papers.arxiv_2604_16105
