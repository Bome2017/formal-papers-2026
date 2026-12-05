module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoki Sadatoshi, Antonis
   Papachristodoulou, Yutaka Hori, "Acceleration of Moment Bound Optimization for Stochastic
   Chemical Reactions Using Reaction-wise Sparsity of Moment Equations", arXiv:2604.03791,
   https://arxiv.org/abs/2604.03791. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_03791.Defs

/-!
# Reaction-wise Matrix Decomposition and Relaxed Moment-Bounding SDPs

This module formalizes Section 3.2 of Sadatoshi, Papachristodoulou, and Hori (`arXiv:2604.03791`):

1. **Block covers, reduced moment/localizing matrices (Eqs. 12–14), and Table II dimensions**:
   `BlockCover`, `reducedMomentMatrix`, `reducedLocalizingMatrix`, `card_reducedMomentMatrix_le`,
   and `card_reducedLocalizingMatrix_le`.
2. **Lemma 1 (`lemma:equality_coef`, Eqs. 15–16) and Eq. 8**: `frobInner`,
   `frobInner_eq_sum_submatrix`, `lemma_equality_coef_moment`, `lemma_equality_coef_localizing`,
   and `exists_reaction_moment_matrix_repr`.
3. **Lemma 2 (`lemma:PSD_nec`, Eqs. 21–22)**: `momentMatrix_posSemidef_imp_reduced` and
   `localizingMatrix_posSemidef_imp_reduced`.
4. **Theorem 1 (`thm:con_momopt`), Theorem 3 (`thm:proposed_opt`, Eqs. 23–26), and relaxation
   sandwich**: `SparsityDecomposition`, `IsProposedFeasible`,
   `isProposedFeasible_of_isOriginalFeasible`, `StationaryProcess.isProposedFeasible`, and
   `hat_rho_min_le_rho_min_le_stationary_le_rho_max_le_hat_rho_max`.
-/

public section

open scoped BigOperators
open MvPolynomial Optimization.SumOfSquares

namespace Papers.arxiv_2604_03791

/-! ### 1. Block covers, reduced moment/localizing submatrices (Eqs. 12–14), and Table II -/

/-- A finite block cover of the complement of `core : Finset α`, inducing overlapping cliques
`core ∪ blocks j` (Eqs. 12–14). -/
structure BlockCover {α : Type*} [Fintype α] [DecidableEq α] (core : Finset α) where
  /-- Number of blocks partitioning the complement of `core`. -/
  numBlocks : ℕ
  pos_numBlocks : 0 < numBlocks
  /-- The `j`-th block subset $\bar{\Phi}_{i,j}$ or $\bar{\Omega}_{i,j}^{(k)}$. -/
  blocks : Fin numBlocks → Finset α
  disjoint_core : ∀ j, Disjoint core (blocks j)
  cover : core ∪ Finset.univ.biUnion blocks = Finset.univ

namespace BlockCover

variable {α : Type*} [Fintype α] [DecidableEq α] {core : Finset α}

/-- The `j`-th clique $\Phi_i \cup \bar{\Phi}_{i,j}$ (or
$\Omega_i^{(k)} \cup \bar{\Omega}_{i,j}^{(k)}$) associated to a block cover `C`. -/
def clique (C : BlockCover core) (j : Fin C.numBlocks) : Finset α := core ∪ C.blocks j

lemma clique_def (C : BlockCover core) (j : Fin C.numBlocks) : C.clique j = core ∪ C.blocks j :=
  by simp only [clique]

@[simp] lemma mem_clique_iff (C : BlockCover core) (j : Fin C.numBlocks) (x : α) :
    x ∈ C.clique j ↔ x ∈ core ∨ x ∈ C.blocks j := by simp [clique]

theorem mem_core_or_exists_mem_blocks (C : BlockCover core) (u : α) :
    u ∈ core ∨ ∃ j : Fin C.numBlocks, u ∈ C.blocks j := by
  simpa [← C.cover] using (Finset.mem_univ u : u ∈ Finset.univ)

theorem exists_mem_clique (C : BlockCover core) (u : α) :
    ∃ j : Fin C.numBlocks, u ∈ C.clique j := by
  rcases C.mem_core_or_exists_mem_blocks u with hu | ⟨j, hj⟩
  · exact ⟨⟨0, C.pos_numBlocks⟩, by simp [hu]⟩
  · exact ⟨j, by simp [hj]⟩

/-- Table II clique cardinality identity $|\Phi_i \cup \bar{\Phi}_{i,j}| = |\Phi_i| +
|\bar{\Phi}_{i,j}|$. -/
theorem card_clique_eq_add (C : BlockCover core) (j : Fin C.numBlocks) :
    Fintype.card (C.clique j) = core.card + (C.blocks j).card := by
  rw [Fintype.card_coe, clique, Finset.card_union_of_disjoint (C.disjoint_core j)]

end BlockCover

/-- The reduced moment matrix $\hat{M}_{i,j}$ (Eq. 13) indexed by `S`. -/
noncomputable def reducedMomentMatrix {σ : Type*} (μ : ℕ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (S : Finset (BoundedDegreeIndex σ (momentHalfDegree μ))) : Matrix S S ℝ :=
  (momentMatrix (momentHalfDegree μ) L).submatrix Subtype.val Subtype.val

lemma reducedMomentMatrix_def {σ : Type*} (μ : ℕ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (S : Finset (BoundedDegreeIndex σ (momentHalfDegree μ))) :
    reducedMomentMatrix μ L S =
      (momentMatrix (momentHalfDegree μ) L).submatrix Subtype.val Subtype.val := by
  simp only [reducedMomentMatrix]

@[simp] lemma reducedMomentMatrix_apply {σ : Type*} (μ : ℕ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (S : Finset (BoundedDegreeIndex σ (momentHalfDegree μ))) (u v : S) :
    reducedMomentMatrix μ L S u v = momentMatrix (momentHalfDegree μ) L u.1 v.1 := by
  simp only [reducedMomentMatrix, Matrix.submatrix_apply]

/-- The reduced localizing matrix $\hat{N}_{i,j}^{(k)}$ (Eq. 14) indexed by `T`. -/
noncomputable def reducedLocalizingMatrix {σ : Type*} (μ : ℕ) (k : σ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (T : Finset (BoundedDegreeIndex σ (localizingHalfDegree μ))) : Matrix T T ℝ :=
  (localizingMatrix (localizingHalfDegree μ) (X k) L).submatrix Subtype.val Subtype.val

lemma reducedLocalizingMatrix_def {σ : Type*} (μ : ℕ) (k : σ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (T : Finset (BoundedDegreeIndex σ (localizingHalfDegree μ))) :
    reducedLocalizingMatrix μ k L T =
      (localizingMatrix (localizingHalfDegree μ) (X k) L).submatrix Subtype.val Subtype.val := by
  simp only [reducedLocalizingMatrix]

@[simp] lemma reducedLocalizingMatrix_apply {σ : Type*} (μ : ℕ) (k : σ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (T : Finset (BoundedDegreeIndex σ (localizingHalfDegree μ))) (u v : T) :
    reducedLocalizingMatrix μ k L T u v =
      localizingMatrix (localizingHalfDegree μ) (X k) L u.1 v.1 := by
  simp only [reducedLocalizingMatrix, Matrix.submatrix_apply]

/-- Table II dimension bound for reduced moment matrices. -/
theorem card_reducedMomentMatrix_le {σ : Type*} [Fintype σ] [DecidableEq σ] (μ : ℕ)
    {core : Finset (BoundedDegreeIndex σ (momentHalfDegree μ))}
    (C : BlockCover core) (j : Fin C.numBlocks) :
    Fintype.card (C.clique j) ≤ Fintype.card (BoundedDegreeIndex σ (momentHalfDegree μ)) ∧
      Fintype.card (BoundedDegreeIndex σ (momentHalfDegree μ)) =
        (momentHalfDegree μ + Fintype.card σ).choose (Fintype.card σ) :=
  ⟨by rw [Fintype.card_coe]; exact Finset.card_le_univ _, card_boundedDegreeIndex σ _⟩

/-- Table II dimension bound for reduced localizing matrices. -/
theorem card_reducedLocalizingMatrix_le {σ : Type*} [Fintype σ] [DecidableEq σ] (μ : ℕ)
    {core : Finset (BoundedDegreeIndex σ (localizingHalfDegree μ))}
    (C : BlockCover core) (j : Fin C.numBlocks) :
    Fintype.card (C.clique j) ≤
        Fintype.card (BoundedDegreeIndex σ (localizingHalfDegree μ)) ∧
      Fintype.card (BoundedDegreeIndex σ (localizingHalfDegree μ)) =
        (localizingHalfDegree μ + Fintype.card σ).choose (Fintype.card σ) :=
  ⟨by rw [Fintype.card_coe]; exact Finset.card_le_univ _, card_boundedDegreeIndex σ _⟩

/-! ### 2. Lemma 1 (`lemma:equality_coef`, Eqs. 15–16) and Eq. 8 -/

/-- Frobenius inner product $\langle A, B \rangle = \sum_{u, v} A_{uv} B_{uv}$. -/
def frobInner {m : Type*} [Fintype m] (A B : Matrix m m ℝ) : ℝ := ∑ u, ∑ v, A u v * B u v

lemma frobInner_def {m : Type*} [Fintype m] (A B : Matrix m m ℝ) : frobInner A B =
    ∑ u, ∑ v, A u v * B u v := by simp only [frobInner]

@[simp] lemma frobInner_apply {m : Type*} [Fintype m] (A B : Matrix m m ℝ) : frobInner A B =
    ∑ u, ∑ v, A u v * B u v := by simp only [frobInner]

theorem frobInner_zero_left {m : Type*} [Fintype m] (B : Matrix m m ℝ) :
    frobInner 0 B = 0 := by simp [frobInner]

theorem frobInner_zero_right {m : Type*} [Fintype m] (A : Matrix m m ℝ) :
    frobInner A 0 = 0 := by simp [frobInner]

theorem frobInner_add_left {m : Type*} [Fintype m] (A₁ A₂ B : Matrix m m ℝ) :
    frobInner (A₁ + A₂) B = frobInner A₁ B + frobInner A₂ B := by
  simp only [frobInner, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem frobInner_smul_left {m : Type*} [Fintype m] (c : ℝ) (A B : Matrix m m ℝ) :
    frobInner (c • A) B = c * frobInner A B := by
  simp only [frobInner, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem frobInner_sum_left {κ m : Type*} [Fintype m] (s : Finset κ)
    (A : κ → Matrix m m ℝ) (B : Matrix m m ℝ) :
    frobInner (∑ i ∈ s, A i) B = ∑ i ∈ s, frobInner (A i) B := by
  classical
  induction s using Finset.induction_on <;> simp_all [frobInner, add_mul, Finset.sum_add_distrib]

theorem frobInner_single_left {m : Type*} [Fintype m] [DecidableEq m]
    (u₀ v₀ : m) (c : ℝ) (B : Matrix m m ℝ) :
    frobInner (Matrix.single u₀ v₀ c) B = c * B u₀ v₀ := by
  simp [frobInner, Matrix.single_apply, ite_and]

private noncomputable def assignBlock {α : Type*} [Fintype α] [DecidableEq α] {core : Finset α}
    (C : BlockCover core) (u v : α) : Option (Fin C.numBlocks) :=
  if _ : u ∈ core then
    if hv : v ∈ core then some ⟨0, C.pos_numBlocks⟩
    else some (Classical.choose ((C.mem_core_or_exists_mem_blocks v).resolve_left hv))
  else if _ : v ∈ core then
    some (Classical.choose ((C.mem_core_or_exists_mem_blocks u).resolve_left ‹u ∉ core›))
  else none

private lemma assignBlock_mem_clique {α : Type*} [Fintype α] [DecidableEq α] {core : Finset α}
    (C : BlockCover core) {u v : α} {j : Fin C.numBlocks}
    (h : assignBlock C u v = some j) : u ∈ C.clique j ∧ v ∈ C.clique j := by
  unfold assignBlock at h; split_ifs at h with hu hv hv'
  · cases h; exact ⟨(C.mem_clique_iff _ u).mpr (Or.inl hu), (C.mem_clique_iff _ v).mpr (Or.inl hv)⟩
  · cases h; have hj := Classical.choose_spec ((C.mem_core_or_exists_mem_blocks v).resolve_left hv)
    exact ⟨(C.mem_clique_iff _ u).mpr (Or.inl hu), (C.mem_clique_iff _ v).mpr (Or.inr hj)⟩
  · cases h; have hj := Classical.choose_spec ((C.mem_core_or_exists_mem_blocks u).resolve_left hu)
    exact ⟨(C.mem_clique_iff _ u).mpr (Or.inr hj), (C.mem_clique_iff _ v).mpr (Or.inl hv')⟩

private lemma assignBlock_eq_none_iff {α : Type*} [Fintype α] [DecidableEq α] {core : Finset α}
    (C : BlockCover core) (u v : α) : assignBlock C u v = none ↔ u ∉ core ∧ v ∉ core := by
  unfold assignBlock; split_ifs <;> simp_all

private lemma sum_clique_eq_sum_ite {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (f : α → ℝ) : ∑ x : s, f x.1 = ∑ x : α, if x ∈ s then f x else 0 := by
  rw [Finset.sum_coe_sort s f, ← Finset.univ_inter s, ← Finset.sum_ite_mem]; simp

/-- **Block-arrow Frobenius decomposition**: any matrix `A` supported outside `(coreᶜ × coreᶜ)`
splits as a sum of Frobenius inner products against the clique submatrices of any `BlockCover`
of `core`. -/
theorem frobInner_eq_sum_submatrix {α : Type*} [Fintype α] [DecidableEq α]
    {core : Finset α} (C : BlockCover core) {A : Matrix α α ℝ}
    (hA : ∀ u v, u ∉ core → v ∉ core → A u v = 0) :
    ∃ Â : (j : Fin C.numBlocks) → Matrix (C.clique j) (C.clique j) ℝ,
      ∀ M : Matrix α α ℝ,
        frobInner A M = ∑ j, frobInner (Â j) (M.submatrix Subtype.val Subtype.val) := by
  classical
  refine ⟨fun j a b ↦ if assignBlock C a.1 b.1 = some j then A a.1 b.1 else 0, fun M ↦ ?_⟩
  have hterm : ∀ j : Fin C.numBlocks,
      frobInner (fun a b : C.clique j ↦ if assignBlock C a.1 b.1 = some j then A a.1 b.1 else 0)
        (M.submatrix Subtype.val Subtype.val) =
      ∑ u : α, ∑ v : α, if assignBlock C u v = some j then A u v * M u v else 0 := by
    intro j; simp only [frobInner, Matrix.submatrix_apply]
    rw [sum_clique_eq_sum_ite (C.clique j) (fun u ↦ ∑ v : C.clique j,
      (if assignBlock C u v.1 = some j then A u v.1 else 0) * M u v.1)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : u ∈ C.clique j
    · simp only [hu, ↓reduceIte]
      rw [sum_clique_eq_sum_ite (C.clique j)
        (fun v ↦ (if assignBlock C u v = some j then A u v else 0) * M u v)]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : v ∈ C.clique j
      · simp only [hv, ↓reduceIte]; split_ifs <;> simp
      · have hne : assignBlock C u v ≠ some j := fun h ↦ hv (assignBlock_mem_clique C h).2
        simp [hv, hne]
    · have hne : ∀ v, assignBlock C u v ≠ some j := fun v h ↦ hu (assignBlock_mem_clique C h).1
      simp [hu, hne]
  simp_rw [hterm]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  cases hopt : assignBlock C u v with
  | none => rcases (assignBlock_eq_none_iff C u v).mp hopt with ⟨hu, hv⟩; simp [hA u v hu hv]
  | some j₀ =>
    rw [Finset.sum_eq_single j₀] <;> simp_all [ne_comm]

/-- **Lemma 1 (`lemma:equality_coef`, Eq. 15)**: any moment-matrix linear form
$\langle A_i(\bm{\alpha}), M \rangle$ whose entries outside `core` vanish decomposes into a sum
over the reduced moment submatrices $\hat{M}_{i,j}$. -/
theorem lemma_equality_coef_moment {σ : Type*} [Fintype σ] [DecidableEq σ] (μ : ℕ)
    {core : Finset (BoundedDegreeIndex σ (momentHalfDegree μ))} (C : BlockCover core)
    {A : Matrix (BoundedDegreeIndex σ (momentHalfDegree μ))
      (BoundedDegreeIndex σ (momentHalfDegree μ)) ℝ}
    (hA : ∀ u v, u ∉ core → v ∉ core → A u v = 0) :
    ∃ Â : (j : Fin C.numBlocks) → Matrix (C.clique j) (C.clique j) ℝ,
      ∀ L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ,
        frobInner A (momentMatrix (momentHalfDegree μ) L) =
          ∑ j, frobInner (Â j) (reducedMomentMatrix μ L (C.clique j)) :=
  let ⟨Â, hL⟩ := frobInner_eq_sum_submatrix C hA
  ⟨Â, fun L ↦ by simp only [reducedMomentMatrix_def]; exact hL _⟩

/-- **Lemma 1 (`lemma:equality_coef`, Eq. 16)**: any localizing-matrix linear form
$\langle A_i^{(k)}(\bm{\alpha}), N^{(k)} \rangle$ whose entries outside `core` vanish decomposes
into a sum over the reduced localizing submatrices $\hat{N}_{i,j}^{(k)}$. -/
theorem lemma_equality_coef_localizing {σ : Type*} [Fintype σ] [DecidableEq σ] (μ : ℕ) (k : σ)
    {core : Finset (BoundedDegreeIndex σ (localizingHalfDegree μ))} (C : BlockCover core)
    {A : Matrix (BoundedDegreeIndex σ (localizingHalfDegree μ))
      (BoundedDegreeIndex σ (localizingHalfDegree μ)) ℝ}
    (hA : ∀ u v, u ∉ core → v ∉ core → A u v = 0) :
    ∃ Â : (j : Fin C.numBlocks) → Matrix (C.clique j) (C.clique j) ℝ,
      ∀ L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ,
        frobInner A (localizingMatrix (localizingHalfDegree μ) (X k) L) =
          ∑ j, frobInner (Â j) (reducedLocalizingMatrix μ k L (C.clique j)) :=
  let ⟨Â, hL⟩ := frobInner_eq_sum_submatrix C hA
  ⟨Â, fun L ↦ by simp only [reducedLocalizingMatrix_def]; exact hL _⟩

private lemma exists_add_eq_of_degree_le_add {σ : Type*} :
    ∀ {d₁ d₂ : ℕ} {δ : σ →₀ ℕ}, δ.degree ≤ d₁ + d₂ →
      ∃ (u : BoundedDegreeIndex σ d₁) (v : BoundedDegreeIndex σ d₂), u.1 + v.1 = δ := by
  intro d₁ d₂ δ; induction δ using Finsupp.induction generalizing d₁ d₂ with
  | zero => intro _; exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩, add_zero 0⟩
  | single_add j c δ _ _ ih =>
    intro hdeg; rw [map_add, Finsupp.degree_single] at hdeg
    set a := min c d₁; set b := c - a
    have ha : a ≤ d₁ := min_le_right c d₁; have hb : b ≤ d₂ := by omega
    have hab : a + b = c := by omega
    rcases ih (by omega : δ.degree ≤ (d₁ - a) + (d₂ - b)) with ⟨u', v', huv'⟩
    refine ⟨⟨Finsupp.single j a + u'.1, ?_⟩, ⟨Finsupp.single j b + v'.1, ?_⟩, ?_⟩
    · rw [map_add, Finsupp.degree_single]; have := u'.2; omega
    · rw [map_add, Finsupp.degree_single]; have := v'.2; omega
    · rw [add_add_add_comm, ← Finsupp.single_add, hab, huv']

private lemma shiftedMonomial_eq_aeval {σ : Type*} (R : ElementaryReaction σ) (α : σ →₀ ℕ) :
    R.shiftedMonomial α = aeval (fun j ↦ X j + C (R.stoich j : ℝ)) (monomial α (1 : ℕ)) := rfl

private lemma shiftedMonomial_zero {σ : Type*} (R : ElementaryReaction σ) :
    R.shiftedMonomial 0 = 1 := by rw [shiftedMonomial_eq_aeval]; simp

private lemma shiftedMonomial_single {σ : Type*} (R : ElementaryReaction σ) (j : σ) (c : ℕ) :
    R.shiftedMonomial (Finsupp.single j c) = (X j + C (R.stoich j : ℝ)) ^ c := by
  rw [shiftedMonomial_eq_aeval, aeval_monomial, map_one, one_mul,
    Finsupp.prod_single_index (h := fun i k ↦ (X i + C (R.stoich i : ℝ)) ^ k) (pow_zero _)]

private lemma shiftedMonomial_add {σ : Type*} (R : ElementaryReaction σ) (α β : σ →₀ ℕ) :
    R.shiftedMonomial (α + β) = R.shiftedMonomial α * R.shiftedMonomial β := by
  classical
  simp only [shiftedMonomial_eq_aeval, aeval_monomial, map_one, one_mul]
  exact Finsupp.prod_add_index (fun _ _ ↦ pow_zero _) (fun _ _ _ _ ↦ pow_add _ _ _)

private lemma totalDegree_finset_sum_le {ι σ : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) (d : ℕ) (h : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]; exact le_trans (totalDegree_add _ _)
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

private lemma totalDegree_X_le_one {σ : Type*} (j : σ) : (X j : MvPolynomial σ ℝ).totalDegree ≤ 1 :=
  by rw [X]; exact le_trans (MvPolynomial.totalDegree_monomial_le _ _) (by simp)

private lemma totalDegree_X_add_C_pow_le {σ : Type*} (j : σ) (s : ℝ) (c : ℕ) :
    ((X j + C s : MvPolynomial σ ℝ) ^ c).totalDegree ≤ c := by
  have h1 := le_trans (totalDegree_add (X j : MvPolynomial σ ℝ) (C s))
    (max_le (totalDegree_X_le_one j) (by simp))
  exact le_trans (totalDegree_pow _ c) (by simpa using Nat.mul_le_mul_left c h1)

private lemma totalDegree_X_add_C_pow_sub_X_pow_le {σ : Type*} (j : σ) (s : ℝ) (c : ℕ) :
    ((X j + C s : MvPolynomial σ ℝ) ^ c - X j ^ c).totalDegree ≤ c - 1 := by
  rw [add_pow, Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, add_sub_cancel_right]
  refine totalDegree_finset_sum_le (Finset.range c) _ (c - 1) fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  have hc : (c.choose m : MvPolynomial σ ℝ) = C (c.choose m : ℝ) := by simp
  have h1 := totalDegree_mul ((X j : MvPolynomial σ ℝ) ^ m * C s ^ (c - m))
    (c.choose m : MvPolynomial σ ℝ)
  have h2 := totalDegree_mul ((X j : MvPolynomial σ ℝ) ^ m) (C s ^ (c - m) : MvPolynomial σ ℝ)
  have h3 := Nat.mul_le_mul_left m (totalDegree_X_le_one j)
  have h4 := totalDegree_pow (X j : MvPolynomial σ ℝ) m
  rw [hc, ← C_pow] at h1 ⊢; rw [← C_pow] at h2; rw [totalDegree_C] at h1 h2; omega

private lemma totalDegree_shiftedMonomial_le {σ : Type*} (R : ElementaryReaction σ) (β : σ →₀ ℕ) :
    (R.shiftedMonomial β).totalDegree ≤ β.degree := by
  induction β using Finsupp.induction with
  | zero => simp [shiftedMonomial_zero]
  | single_add j c β _ _ ih =>
    rw [shiftedMonomial_add, shiftedMonomial_single, map_add, Finsupp.degree_single]
    exact le_trans (totalDegree_mul _ _) (Nat.add_le_add (totalDegree_X_add_C_pow_le j _ c) ih)

private lemma degree_pos_of_ne_zero {σ : Type*} {β : σ →₀ ℕ} (hβ : β ≠ 0) : 1 ≤ β.degree := by
  by_contra h; apply hβ; ext l; simp only [Finsupp.coe_zero, Pi.zero_apply]; by_contra hl
  have hle : β l ≤ β.degree := Finset.single_le_sum (f := fun x ↦ β x) (fun _ _ ↦ Nat.zero_le _)
    (Finsupp.mem_support_iff.mpr hl)
  omega

private lemma monomial_single_one_eq_X_pow {σ : Type*} (j : σ) (c : ℕ) :
    monomial (Finsupp.single j c) (1 : ℝ) = X j ^ c := by
  rw [X]; induction c with
  | zero => simp
  | succ c ih => rw [pow_succ, ← ih, monomial_mul_monomial, mul_one, ← Finsupp.single_add]

private lemma totalDegree_shiftedMonomial_sub_le {σ : Type*} (R : ElementaryReaction σ) :
    ∀ {β : σ →₀ ℕ}, β ≠ 0 →
      (R.shiftedMonomial β - monomial β 1).totalDegree ≤ β.degree - 1 := by
  intro β; induction β using Finsupp.induction with
  | zero => intro h; exact absurd rfl h
  | single_add j c β _ _ ih =>
    intro _
    have hmon : monomial (Finsupp.single j c + β) (1 : ℝ) = X j ^ c * monomial β 1 := by
      rw [← one_mul (1 : ℝ), ← monomial_mul_monomial, mul_one, monomial_single_one_eq_X_pow]
    have hsplit : (X j + C (R.stoich j : ℝ)) ^ c * R.shiftedMonomial β -
        X j ^ c * monomial β 1 =
        ((X j + C (R.stoich j : ℝ)) ^ c - X j ^ c) * R.shiftedMonomial β +
          X j ^ c * (R.shiftedMonomial β - monomial β 1) := by ring
    rw [shiftedMonomial_add, shiftedMonomial_single, hmon, map_add, Finsupp.degree_single, hsplit]
    refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
    · have h1 := totalDegree_mul ((X j + C (R.stoich j : ℝ)) ^ c - X j ^ c) (R.shiftedMonomial β)
      have h2 := totalDegree_X_add_C_pow_sub_X_pow_le j (R.stoich j : ℝ) c
      have h3 := totalDegree_shiftedMonomial_le R β; omega
    · by_cases hβ : β = 0
      · subst hβ; simp [shiftedMonomial_zero]
      · have hpos := degree_pos_of_ne_zero hβ
        have h1 := totalDegree_mul (X j ^ c : MvPolynomial σ ℝ)
          (R.shiftedMonomial β - monomial β 1)
        have h2 := totalDegree_pow (X j : MvPolynomial σ ℝ) c
        have h3 := Nat.mul_le_mul_left c (totalDegree_X_le_one j); have h4 := ih hβ; omega

private lemma genPoly_support_dichotomy {σ : Type*} [DecidableEq σ]
    (R : ElementaryReaction σ) (μ : ℕ) (α : BoundedDegreeIndex σ μ)
    {δ : σ →₀ ℕ} (hδ : δ ∈ (R.genPoly α.1).support) :
    δ.degree ≤ 2 * momentHalfDegree μ ∨
      ∃ k ∈ R.reactantSet, 1 ≤ δ k ∧
        (δ - Finsupp.single k 1).degree ≤ 2 * localizingHalfDegree μ := by
  by_cases hα : α.1 = 0
  · simp [ElementaryReaction.genPoly_def, hα, shiftedMonomial_zero] at hδ
  · have hα_pos : 1 ≤ α.1.degree := degree_pos_of_ne_zero hα
    have hα_le : α.1.degree ≤ μ := α.2; have hμ : 1 ≤ μ := le_trans hα_pos hα_le
    rw [ElementaryReaction.genPoly_def] at hδ
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hδ) with ⟨η, hη, γ, hγ, rfl⟩
    have hη_deg : η.degree ≤ μ - 1 := by
      have h1 : η.degree ≤ _ := MvPolynomial.le_totalDegree hη
      have h2 := totalDegree_shiftedMonomial_sub_le R hα; omega
    cases R with
    | mk kind rate stoich =>
      cases kind with
      | zerothOrder =>
        have hprop : ({ kind := .zerothOrder, rate := rate, stoich := stoich } :
            ElementaryReaction σ).propensity = monomial 0 rate := by
          rw [ElementaryReaction.propensity_zerothOrder, C_apply]
        rw [hprop] at hγ
        obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγ)
        left; simp only [add_zero, momentHalfDegree_def]; omega
      | unimolecular j =>
        have hprop : ({ kind := .unimolecular j, rate := rate, stoich := stoich } :
            ElementaryReaction σ).propensity = monomial (Finsupp.single j 1) rate := by
          rw [ElementaryReaction.propensity_unimolecular, X, C_mul_monomial, mul_one]
        rw [hprop] at hγ
        obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγ)
        left; rw [map_add, Finsupp.degree_single]; simp only [momentHalfDegree_def]; omega
      | homoBimolecular j =>
        have hprop : ({ kind := .homoBimolecular j, rate := rate, stoich := stoich } :
            ElementaryReaction σ).propensity = monomial (Finsupp.single j 2) (rate / 2) -
              monomial (Finsupp.single j 1) (rate / 2) := by
          rw [ElementaryReaction.propensity_homoBimolecular, mul_sub, mul_sub, mul_one,
            ← mul_assoc, X, C_mul_monomial, mul_one, monomial_mul_monomial, mul_one,
            ← Finsupp.single_add]
        rw [hprop] at hγ
        rcases Finset.mem_union.mp (Finsupp.support_sub hγ) with h2 | h1
        · obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h2)
          by_cases hle : (η + Finsupp.single j 2).degree ≤ 2 * momentHalfDegree μ
          · exact Or.inl hle
          · right; refine ⟨j, by simp, by simp, ?_⟩
            have hsub : η + Finsupp.single j 2 - Finsupp.single j 1 = η + Finsupp.single j 1 := by
              ext l; by_cases hlj : l = j <;> simp [hlj]
            rw [hsub, map_add, Finsupp.degree_single]; rw [map_add, Finsupp.degree_single] at hle
            simp only [momentHalfDegree_def, localizingHalfDegree_def] at hle ⊢; omega
        · obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h1)
          left; rw [map_add, Finsupp.degree_single]; simp only [momentHalfDegree_def]; omega
      | heteroBimolecular j k hjk =>
        have hprop : ({ kind := .heteroBimolecular j k hjk, rate := rate, stoich := stoich } :
            ElementaryReaction σ).propensity =
            monomial (Finsupp.single j 1 + Finsupp.single k 1) rate := by
          rw [ElementaryReaction.propensity_heteroBimolecular, ← mul_assoc, X, X,
            C_mul_monomial, mul_one, monomial_mul_monomial, mul_one]
        rw [hprop] at hγ
        obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγ)
        by_cases hle : (η + (Finsupp.single j 1 + Finsupp.single k 1)).degree ≤
            2 * momentHalfDegree μ
        · exact Or.inl hle
        · right; refine ⟨j, by simp, ?_, ?_⟩
          · simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega
          · have hsub : η + (Finsupp.single j 1 + Finsupp.single k 1) - Finsupp.single j 1 =
                η + Finsupp.single k 1 := by
              ext l; by_cases hlj : l = j <;> by_cases hlk : l = k <;> simp [hlj, hlk, hjk]
            rw [hsub, map_add, Finsupp.degree_single]
            rw [map_add, map_add, Finsupp.degree_single, Finsupp.degree_single] at hle
            simp only [momentHalfDegree_def, localizingHalfDegree_def] at hle ⊢; omega

/-- **Reaction-wise Frobenius matrix representation (Eq. 8)**: for every elementary reaction `R`,
truncation order `μ`, and test multi-index `α` with `|α| ≤ μ`, there exist coefficient matrices
`A` and `Ak` (indexed by `k ∈ R.reactantSet`) representing `L (R.genPoly α.1)` via Frobenius
inner products against the moment and localizing matrices of `L`. -/
theorem exists_reaction_moment_matrix_repr {σ : Type*} [Fintype σ] [DecidableEq σ]
    (R : ElementaryReaction σ) (μ : ℕ) (α : BoundedDegreeIndex σ μ) :
    ∃ (A : Matrix (BoundedDegreeIndex σ (momentHalfDegree μ))
          (BoundedDegreeIndex σ (momentHalfDegree μ)) ℝ)
      (Ak : R.reactantSet → Matrix (BoundedDegreeIndex σ (localizingHalfDegree μ))
          (BoundedDegreeIndex σ (localizingHalfDegree μ)) ℝ),
      ∀ L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ,
        L (R.genPoly α.1) =
          frobInner A (momentMatrix (momentHalfDegree μ) L) +
            ∑ k : R.reactantSet,
              frobInner (Ak k) (localizingMatrix (localizingHalfDegree μ) (X k.1) L) := by
  classical
  have hterm : ∀ δ ∈ (R.genPoly α.1).support,
      ∃ (Aδ : Matrix (BoundedDegreeIndex σ (momentHalfDegree μ))
            (BoundedDegreeIndex σ (momentHalfDegree μ)) ℝ)
        (Akδ : R.reactantSet → Matrix (BoundedDegreeIndex σ (localizingHalfDegree μ))
            (BoundedDegreeIndex σ (localizingHalfDegree μ)) ℝ),
        ∀ L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ,
          L (C ((R.genPoly α.1).coeff δ) * monomial δ 1) =
            frobInner Aδ (momentMatrix (momentHalfDegree μ) L) +
              ∑ k : R.reactantSet,
                frobInner (Akδ k) (localizingMatrix (localizingHalfDegree μ) (X k.1) L) := by
    intro δ hδ; set c := (R.genPoly α.1).coeff δ
    rcases genPoly_support_dichotomy R μ α hδ with hM | ⟨k, hk, h1, hN⟩
    · rcases exists_add_eq_of_degree_le_add
        (by omega : δ.degree ≤ momentHalfDegree μ + momentHalfDegree μ) with ⟨u, v, huv⟩
      refine ⟨Matrix.single u v c, fun _ ↦ 0, fun L ↦ ?_⟩
      rw [← smul_eq_C_mul, map_smul, smul_eq_mul, frobInner_single_left, momentMatrix_apply, huv]
      simp only [frobInner_zero_left, Finset.sum_const_zero, add_zero]
    · rcases exists_add_eq_of_degree_le_add (by omega :
        (δ - Finsupp.single k 1).degree ≤ localizingHalfDegree μ + localizingHalfDegree μ) with
        ⟨u, v, huv⟩
      refine ⟨0, fun k' ↦ if k' = ⟨k, hk⟩ then Matrix.single u v c else 0, fun L ↦ ?_⟩
      have hδeq : Finsupp.single k 1 + (u.1 + v.1) = δ := by
        rw [huv]; ext l; by_cases hlk : l = k <;> simp [hlk]; omega
      have hmon : monomial δ (1 : ℝ) = X k * monomial (u.1 + v.1) 1 := by
        rw [← hδeq, X, monomial_mul_monomial, one_mul]
      rw [hmon, ← smul_eq_C_mul, map_smul, smul_eq_mul, frobInner_zero_left, zero_add,
        Finset.sum_eq_single ⟨k, hk⟩]
      · simp only [↓reduceIte, frobInner_single_left, localizingMatrix_apply]
      · intro k' _ hne; simp only [hne, ↓reduceIte, frobInner_zero_left]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
  choose Aδ Akδ hAδ using hterm
  refine ⟨∑ δ ∈ (R.genPoly α.1).support.attach, Aδ δ.1 δ.2,
    fun k ↦ ∑ δ ∈ (R.genPoly α.1).support.attach, Akδ δ.1 δ.2 k, fun L ↦ ?_⟩
  conv_lhs =>
    rw [(R.genPoly α.1).as_sum, map_sum, Finset.sum_congr rfl (g := fun δ ↦
      L (C ((R.genPoly α.1).coeff δ) * monomial δ 1)) fun x _ ↦ by rw [C_mul_monomial, mul_one]]
  rw [← Finset.sum_attach (R.genPoly α.1).support
    (fun δ ↦ L (C ((R.genPoly α.1).coeff δ) * monomial δ 1)),
    Finset.sum_congr rfl fun δ _ ↦ hAδ δ.1 δ.2 L, Finset.sum_add_distrib, frobInner_sum_left]
  congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ (frobInner_sum_left _ _ _).symm

/-! ### 3. Lemma 2 (`lemma:PSD_nec`, Eqs. 21–22) -/

/-- **Lemma 2 (`lemma:PSD_nec`, Eq. 21)**: if $M(\mathcal{L}) \succeq O$, then every principal
submatrix $\hat{M}_{i,j} \succeq O$. -/
theorem momentMatrix_posSemidef_imp_reduced {σ : Type*} (μ : ℕ) {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hM : (momentMatrix (momentHalfDegree μ) L).PosSemidef)
    (S : Finset (BoundedDegreeIndex σ (momentHalfDegree μ))) :
    (reducedMomentMatrix μ L S).PosSemidef := hM.submatrix Subtype.val

/-- **Lemma 2 (`lemma:PSD_nec`, Eq. 22)**: if $N^{(k)}(\mathcal{L}) \succeq O$, then every
principal submatrix $\hat{N}_{i,j}^{(k)} \succeq O$. -/
theorem localizingMatrix_posSemidef_imp_reduced {σ : Type*} (μ : ℕ) (k : σ)
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hN : (localizingMatrix (localizingHalfDegree μ) (X k) L).PosSemidef)
    (T : Finset (BoundedDegreeIndex σ (localizingHalfDegree μ))) :
    (reducedLocalizingMatrix μ k L T).PosSemidef := hN.submatrix Subtype.val

/-! ### 4. Theorem 1 (`thm:con_momopt`), Theorem 3 (`thm:proposed_opt`), and relaxation sandwich -/

/-- A reaction-wise block-arrow sparsity decomposition for `N` at truncation order `μ`, bundling
the core sets $\Phi_i, \Omega_i^{(k)}$, their block covers inducing $\hat{M}_{i,j},
\hat{N}_{i,j}^{(k)}$, and the reduced coefficient matrices $\hat{A}_{i,j}(\bm{\alpha}),
\hat{A}_{i,j}^{(k)}(\bm{\alpha})$ (Eqs. 12–16, 24–26). -/
structure SparsityDecomposition {ι σ : Type*} [Fintype σ] [DecidableEq σ]
    (N : ReactionNetwork ι σ) (μ : ℕ) where
  /-- Active moment-matrix core set $\Phi_i$ for reaction `i`. -/
  momentCore : ι → Finset (BoundedDegreeIndex σ (momentHalfDegree μ))
  /-- Block cover of $\mathcal{M}_{\lceil \mu / 2 \rceil} \setminus \Phi_i$ for reaction `i`. -/
  momentCover : (i : ι) → BlockCover (momentCore i)
  /-- Active localizing-matrix core set $\Omega_i^{(k)}$ for reaction `i` and reactant `k`. -/
  localizingCore : (i : ι) → (N.reactions i).reactantSet →
    Finset (BoundedDegreeIndex σ (localizingHalfDegree μ))
  /-- Block cover of $\mathcal{M}_{\lceil (\mu - 1)/2 \rceil} \setminus \Omega_i^{(k)}$. -/
  localizingCover : (i : ι) → (k : (N.reactions i).reactantSet) → BlockCover (localizingCore i k)
  /-- Reduced moment-block coefficient matrices $\hat{A}_{i,j}(\bm{\alpha})$ (Eq. 15). -/
  momentCoeff : (i : ι) → BoundedDegreeIndex σ μ → (j : Fin (momentCover i).numBlocks) →
    Matrix ((momentCover i).clique j) ((momentCover i).clique j) ℝ
  /-- Reduced localizing-block coefficient matrices $\hat{A}_{i,j}^{(k)}(\bm{\alpha})$ (Eq. 16). -/
  localizingCoeff : (i : ι) → BoundedDegreeIndex σ μ → (k : (N.reactions i).reactantSet) →
    (j : Fin (localizingCover i k).numBlocks) →
    Matrix ((localizingCover i k).clique j) ((localizingCover i k).clique j) ℝ
  reaction_eq : ∀ (i : ι) (α : BoundedDegreeIndex σ μ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ),
    L ((N.reactions i).genPoly α.1) =
      (∑ j, frobInner (momentCoeff i α j) (reducedMomentMatrix μ L ((momentCover i).clique j))) +
        ∑ k : (N.reactions i).reactantSet, ∑ j, frobInner (localizingCoeff i α k j)
          (reducedLocalizingMatrix μ k.1 L ((localizingCover i k).clique j))

/-- Feasibility predicate for the proposed sparsity-exploiting relaxed SDP (Theorem 3,
Eqs. 24–26, together with probability normalization $\mathcal{L}(1) = 1$). -/
def IsProposedFeasible {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ]
    (N : ReactionNetwork ι σ) (μ : ℕ) (D : SparsityDecomposition N μ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) : Prop :=
  L 1 = 1 ∧
  (∀ α : BoundedDegreeIndex σ μ, ∑ i : ι,
    ((∑ j, frobInner (D.momentCoeff i α j)
        (reducedMomentMatrix μ L ((D.momentCover i).clique j))) +
      ∑ k : (N.reactions i).reactantSet, ∑ j, frobInner (D.localizingCoeff i α k j)
        (reducedLocalizingMatrix μ k.1 L ((D.localizingCover i k).clique j))) = 0) ∧
  (∀ (i : ι) (j : Fin (D.momentCover i).numBlocks),
    (reducedMomentMatrix μ L ((D.momentCover i).clique j)).PosSemidef) ∧
  (∀ (i : ι) (k : (N.reactions i).reactantSet) (j : Fin (D.localizingCover i k).numBlocks),
    (reducedLocalizingMatrix μ k.1 L ((D.localizingCover i k).clique j)).PosSemidef)

lemma isProposedFeasible_def {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ]
    (N : ReactionNetwork ι σ) (μ : ℕ) (D : SparsityDecomposition N μ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    IsProposedFeasible N μ D L = (L 1 = 1 ∧
      (∀ α : BoundedDegreeIndex σ μ, ∑ i : ι,
        ((∑ j, frobInner (D.momentCoeff i α j)
            (reducedMomentMatrix μ L ((D.momentCover i).clique j))) +
          ∑ k : (N.reactions i).reactantSet, ∑ j, frobInner (D.localizingCoeff i α k j)
            (reducedLocalizingMatrix μ k.1 L ((D.localizingCover i k).clique j))) = 0) ∧
      (∀ (i : ι) (j : Fin (D.momentCover i).numBlocks),
        (reducedMomentMatrix μ L ((D.momentCover i).clique j)).PosSemidef) ∧
      (∀ (i : ι) (k : (N.reactions i).reactantSet) (j : Fin (D.localizingCover i k).numBlocks),
        (reducedLocalizingMatrix μ k.1 L ((D.localizingCover i k).clique j)).PosSemidef)) := by
  simp only [IsProposedFeasible]

/-- Every feasible functional of the baseline SDP (`IsOriginalFeasible`) is feasible for the
reduced sparsity-exploiting SDP (`IsProposedFeasible`). -/
theorem isProposedFeasible_of_isOriginalFeasible {ι σ : Type*} [Fintype ι] [Fintype σ]
    [DecidableEq σ] {N : ReactionNetwork ι σ} {μ : ℕ} {D : SparsityDecomposition N μ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hOrig : IsOriginalFeasible N μ L) :
    IsProposedFeasible N μ D L := by
  refine ⟨hOrig.1, fun α ↦ ?_,
    fun i j ↦ momentMatrix_posSemidef_imp_reduced μ hOrig.2.2.1 ((D.momentCover i).clique j),
    fun i k j ↦ localizingMatrix_posSemidef_imp_reduced μ k.1 (hOrig.2.2.2 k.1)
      ((D.localizingCover i k).clique j)⟩
  rw [Finset.sum_congr rfl fun i _ ↦ (D.reaction_eq i α L).symm]; exact hOrig.2.1 α

/-- **Theorem 3 (`thm:proposed_opt`, feasibility)**: the stationary moment functional
$\mathcal{L}^*$ of any stationary process (Assumption 1) is feasible for the proposed reduced
SDP. -/
theorem StationaryProcess.isProposedFeasible {ι σ : Type*} [Fintype ι] [Fintype σ]
    [DecidableEq σ] [MeasurableSpace (σ → ℕ)] {N : ReactionNetwork ι σ}
    (P : StationaryProcess N) (μ : ℕ) (D : SparsityDecomposition N μ) :
    IsProposedFeasible N μ D P.functional :=
  isProposedFeasible_of_isOriginalFeasible (P.isOriginalFeasible μ)

/-- **Theorem 1 (`thm:con_momopt`)**: the baseline SDP bounds $\rho_{\min}$ and $\rho_{\max}$
bracket $\mathcal{L}^*(p)$. -/
theorem original_rho_min_le_stationary_le_rho_max {ι σ : Type*} [Fintype ι] [Finite σ]
    [MeasurableSpace (σ → ℕ)] {N : ReactionNetwork ι σ}
    (P : StationaryProcess N) (μ : ℕ) (p : MvPolynomial σ ℝ)
    (hbddBelow : BddBelow {x : ℝ | ∃ L, IsOriginalFeasible N μ L ∧ L p = x})
    (hbddAbove : BddAbove {x : ℝ | ∃ L, IsOriginalFeasible N μ L ∧ L p = x}) :
    sInf {x : ℝ | ∃ L, IsOriginalFeasible N μ L ∧ L p = x} ≤ P.functional p ∧
      P.functional p ≤ sSup {x : ℝ | ∃ L, IsOriginalFeasible N μ L ∧ L p = x} :=
  ⟨csInf_le hbddBelow ⟨P.functional, P.isOriginalFeasible μ, rfl⟩,
    le_csSup hbddAbove ⟨P.functional, P.isOriginalFeasible μ, rfl⟩⟩

/-- **Theorem 3 (`thm:proposed_opt`, bound validity)**: the reduced SDP bounds $\hat{\rho}_{\min}$
and $\hat{\rho}_{\max}$ bracket $\mathcal{L}^*(p)$. -/
theorem proposed_rho_min_le_stationary_le_rho_max {ι σ : Type*} [Fintype ι] [Fintype σ]
    [DecidableEq σ] [MeasurableSpace (σ → ℕ)] {N : ReactionNetwork ι σ}
    (P : StationaryProcess N) (μ : ℕ) (D : SparsityDecomposition N μ) (p : MvPolynomial σ ℝ)
    (hbddBelow : BddBelow {x : ℝ | ∃ L, IsProposedFeasible N μ D L ∧ L p = x})
    (hbddAbove : BddAbove {x : ℝ | ∃ L, IsProposedFeasible N μ D L ∧ L p = x}) :
    sInf {x : ℝ | ∃ L, IsProposedFeasible N μ D L ∧ L p = x} ≤ P.functional p ∧
      P.functional p ≤ sSup {x : ℝ | ∃ L, IsProposedFeasible N μ D L ∧ L p = x} :=
  ⟨csInf_le hbddBelow ⟨P.functional, P.isProposedFeasible μ D, rfl⟩,
    le_csSup hbddAbove ⟨P.functional, P.isProposedFeasible μ D, rfl⟩⟩

/-- **Full relaxation bound sandwich (Theorems 1 & 3)**:
$\hat{\rho}_{\min} \le \rho_{\min} \le \mathcal{L}^*(p) \le \rho_{\max} \le \hat{\rho}_{\max}$. -/
theorem hat_rho_min_le_rho_min_le_stationary_le_rho_max_le_hat_rho_max
    {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ] [MeasurableSpace (σ → ℕ)]
    {N : ReactionNetwork ι σ} (P : StationaryProcess N) (μ : ℕ)
    (D : SparsityDecomposition N μ) (p : MvPolynomial σ ℝ)
    (hbddBelow : BddBelow {x : ℝ | ∃ L, IsProposedFeasible N μ D L ∧ L p = x})
    (hbddAbove : BddAbove {x : ℝ | ∃ L, IsProposedFeasible N μ D L ∧ L p = x}) :
    sInf {x : ℝ | ∃ L, IsProposedFeasible N μ D L ∧ L p = x} ≤
        sInf {x : ℝ | ∃ L, IsOriginalFeasible N μ L ∧ L p = x} ∧
      sInf {x : ℝ | ∃ L, IsOriginalFeasible N μ L ∧ L p = x} ≤ P.functional p ∧
      P.functional p ≤ sSup {x : ℝ | ∃ L, IsOriginalFeasible N μ L ∧ L p = x} ∧
      sSup {x : ℝ | ∃ L, IsOriginalFeasible N μ L ∧ L p = x} ≤
        sSup {x : ℝ | ∃ L, IsProposedFeasible N μ D L ∧ L p = x} := by
  have hsub : {x : ℝ | ∃ L, IsOriginalFeasible N μ L ∧ L p = x} ⊆
      {x : ℝ | ∃ L, IsProposedFeasible N μ D L ∧ L p = x} := by
    rintro x ⟨L, hL, rfl⟩; exact ⟨L, isProposedFeasible_of_isOriginalFeasible hL, rfl⟩
  have hmem : P.functional p ∈ {x : ℝ | ∃ L, IsOriginalFeasible N μ L ∧ L p = x} :=
    ⟨P.functional, P.isOriginalFeasible μ, rfl⟩
  have hne : {x : ℝ | ∃ L, IsOriginalFeasible N μ L ∧ L p = x}.Nonempty := ⟨P.functional p, hmem⟩
  exact ⟨csInf_le_csInf hbddBelow hne hsub, csInf_le (hbddBelow.mono hsub) hmem,
    le_csSup (hbddAbove.mono hsub) hmem, csSup_le_csSup hbddAbove hne hsub⟩

end Papers.arxiv_2604_03791
