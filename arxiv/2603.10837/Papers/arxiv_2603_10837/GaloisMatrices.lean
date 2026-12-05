module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliann Geraci, Alexander B. Kunin,
   Alexandra Seceleanu, "Adjoints of Morphisms of Neural Codes", arXiv:2603.10837,
   https://arxiv.org/abs/2603.10837. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10837.Pullbacks
public import Mathlib.Order.GaloisConnection.Basic

/-!
# Galois Connections, Boolean Matrix Residuals, and Factorizations

Formalization of Sections 4.3 and 5.1 of `arXiv:2603.10837v1` under standard Lean axioms:

* Section 4.3: `galoisLower`, `galoisLowerVec`, `galoisUpper`, `galoisUpperVec`, Lemma 4.6
  (`lem:galoisconnection`), Lemma 4.7 (`lem:morphismasmatrixoperations`), Lemma 4.8 (`lem:images`)
  together with the exact `insert ∅` / `insert univ` guards, the zero-row/zero-column special
  cases, and the explicit Erratum #2 witness on `exampleMatH`, plus `boolMatrix_le_iff`,
  `boolMatrixResidual`, and Remark 4.9 (`rmk:residual`, Luce 1952 Theorem 5.2).
* Section 5.1: Proposition 5.1 (`prop:imagefixedpoints`), Corollary 5.2
  (`lem:useHtogetfactorization`), Example 5.3 (`exampleMatV₁`, `exampleMatV₁_def`, `exampleMatV₂`,
  `exampleMatV₂_def`), Corollary 5.4 (`lem:Hmaximalfactorizationmorphism`), and Plemmons 1971
  Lemma 1.1 (`exists_boolMatrix_mul_eq_iff_residual`).
-/

public section

namespace Papers.arxiv_2603_10837

open Matrix
open scoped Papers.arxiv_2603_10837

/-! ### Section 4.3: Galois connection, images, and Boolean matrix residual -/

/-- Lower adjoint `F_H : 2^[r] → 2^[n]` taking `ξ` to the union of supports of rows `j ∈ ξ`. -/
def galoisLower {r n : ℕ} (H : Matrix (Fin r) (Fin n) BoolSemifield)
    (ξ : Finset (Fin r)) : Finset (Fin n) :=
  ξ.biUnion (fun j ↦ boolVecSupport (H j))

/-- Vector form of `F_H : ({0,1}^r) → ({0,1}^n)`, given by Boolean matrix multiplication
`x ↦ x * H`. -/
def galoisLowerVec {r n : ℕ} (H : Matrix (Fin r) (Fin n) BoolSemifield)
    (x : Fin r → BoolSemifield) : Fin n → BoolSemifield :=
  Matrix.vecMul x H

/-- Upper adjoint `G_H : 2^[n] → 2^[r]` taking `ξ` to `{j | supp(H_j) ⊆ ξ}`. -/
def galoisUpper {r n : ℕ} (H : Matrix (Fin r) (Fin n) BoolSemifield)
    (ξ : Finset (Fin n)) : Finset (Fin r) :=
  Finset.univ.filter (fun j ↦ boolVecSupport (H j) ⊆ ξ)

/-- Vector form of `G_H : ({0,1}^n) → ({0,1}^r)`, sending `x` to `j ↦ ∏ i, x_i^{H_{ji}}`. -/
def galoisUpperVec {r n : ℕ} (H : Matrix (Fin r) (Fin n) BoolSemifield)
    (x : Fin n → BoolSemifield) : Fin r → BoolSemifield :=
  fun j ↦ ∏ i : Fin n, if H j i = 1 then x i else 1

theorem galoisLower_def {r n : ℕ} (H : Matrix (Fin r) (Fin n) BoolSemifield)
    (ξ : Finset (Fin r)) : galoisLower H ξ = ξ.biUnion (fun j ↦ boolVecSupport (H j)) := by
  rw [galoisLower]

theorem galoisLowerVec_def {r n : ℕ} (H : Matrix (Fin r) (Fin n) BoolSemifield)
    (x : Fin r → BoolSemifield) : galoisLowerVec H x = Matrix.vecMul x H := by
  rw [galoisLowerVec]

theorem galoisUpper_def {r n : ℕ} (H : Matrix (Fin r) (Fin n) BoolSemifield)
    (ξ : Finset (Fin n)) :
    galoisUpper H ξ = Finset.univ.filter (fun j ↦ boolVecSupport (H j) ⊆ ξ) := by
  rw [galoisUpper]

theorem galoisUpperVec_def {r n : ℕ} (H : Matrix (Fin r) (Fin n) BoolSemifield)
    (x : Fin n → BoolSemifield) :
    galoisUpperVec H x = fun j ↦ ∏ i : Fin n, if H j i = 1 then x i else 1 := by
  ext j; rw [galoisUpperVec]

@[simp] theorem mem_galoisLower_iff {r n : ℕ} {H : Matrix (Fin r) (Fin n) BoolSemifield}
    {ξ : Finset (Fin r)} {i : Fin n} :
    i ∈ galoisLower H ξ ↔ ∃ j ∈ ξ, H j i = 1 := by
  simp [galoisLower]

@[simp] theorem mem_galoisUpper_iff {r n : ℕ} {H : Matrix (Fin r) (Fin n) BoolSemifield}
    {ξ : Finset (Fin n)} {j : Fin r} :
    j ∈ galoisUpper H ξ ↔ boolVecSupport (H j) ⊆ ξ := by
  simp [galoisUpper]

theorem mem_galoisUpper_iff_forall {r n : ℕ} {H : Matrix (Fin r) (Fin n) BoolSemifield}
    {ξ : Finset (Fin n)} {j : Fin r} :
    j ∈ galoisUpper H ξ ↔ ∀ i : Fin n, H j i = 1 → i ∈ ξ := by
  simp [galoisUpper, Finset.subset_iff]

theorem galoisLowerVec_apply {r n : ℕ} (H : Matrix (Fin r) (Fin n) BoolSemifield)
    (x : Fin r → BoolSemifield) (i : Fin n) :
    galoisLowerVec H x i = ∑ j : Fin r, x j * H j i := by
  rw [galoisLowerVec, Matrix.vecMul, dotProduct]

theorem galoisUpperVec_apply {r n : ℕ} (H : Matrix (Fin r) (Fin n) BoolSemifield)
    (x : Fin n → BoolSemifield) (j : Fin r) :
    galoisUpperVec H x j = ∏ i : Fin n, if H j i = 1 then x i else 1 := by
  rw [galoisUpperVec]

@[simp] theorem boolVecSupport_galoisLowerVec {r n : ℕ}
    (H : Matrix (Fin r) (Fin n) BoolSemifield) (x : Fin r → BoolSemifield) :
    boolVecSupport (galoisLowerVec H x) = galoisLower H (boolVecSupport x) := by
  ext i
  simp [galoisLowerVec_apply, boolSemifield_sum_eq_one_iff, boolSemifield_mul_eq_one_iff]

theorem boolVecOrderIsoFinset_galoisLowerVec {r n : ℕ}
    (H : Matrix (Fin r) (Fin n) BoolSemifield) (x : Fin r → BoolSemifield) :
    boolVecOrderIsoFinset n (galoisLowerVec H x) = galoisLower H (boolVecOrderIsoFinset r x) := by
  simp

theorem codewordBoolVec_galoisLower {r n : ℕ} (H : Matrix (Fin r) (Fin n) BoolSemifield)
    (ξ : Finset (Fin r)) :
    codewordBoolVec (galoisLower H ξ) = galoisLowerVec H (codewordBoolVec ξ) := by
  rw [← codewordBoolVec_boolVecSupport (galoisLowerVec H (codewordBoolVec ξ)),
    boolVecSupport_galoisLowerVec, boolVecSupport_codewordBoolVec]

@[simp] theorem boolVecSupport_galoisUpperVec {r n : ℕ}
    (H : Matrix (Fin r) (Fin n) BoolSemifield) (x : Fin n → BoolSemifield) :
    boolVecSupport (galoisUpperVec H x) = galoisUpper H (boolVecSupport x) := by
  ext j
  simp only [mem_boolVecSupport_iff, galoisUpperVec_apply, boolSemifield_prod_eq_one_iff,
    Finset.mem_univ, true_implies, mem_galoisUpper_iff_forall]
  refine forall_congr' fun i ↦ ?_
  split_ifs with h
  · exact ⟨fun hx _ ↦ hx, fun hx ↦ hx h⟩
  · exact ⟨fun _ h1 ↦ absurd h1 h, fun _ ↦ rfl⟩

theorem boolVecOrderIsoFinset_galoisUpperVec {r n : ℕ}
    (H : Matrix (Fin r) (Fin n) BoolSemifield) (x : Fin n → BoolSemifield) :
    boolVecOrderIsoFinset r (galoisUpperVec H x) = galoisUpper H (boolVecOrderIsoFinset n x) := by
  simp

theorem codewordBoolVec_galoisUpper {r n : ℕ} (H : Matrix (Fin r) (Fin n) BoolSemifield)
    (ξ : Finset (Fin n)) :
    codewordBoolVec (galoisUpper H ξ) = galoisUpperVec H (codewordBoolVec ξ) := by
  rw [← codewordBoolVec_boolVecSupport (galoisUpperVec H (codewordBoolVec ξ)),
    boolVecSupport_galoisUpperVec, boolVecSupport_codewordBoolVec]

theorem galoisLower_repMatrixOfTuple_canonical {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (f : CodeMorphism C D) (d : D) :
    galoisLower (repMatrixOfTuple (fun j ↦ codeRoot (f.preimage (simpleTrunk D j)))) d.1 =
      canonicalAdjoint f d := by
  rw [galoisLower_def, canonicalAdjoint_def]
  refine Finset.biUnion_congr rfl fun j _ ↦ ?_
  rw [boolVecSupport_repMatrixOfTuple_row]

theorem galoisUpper_repMatrixOfTuple_eq {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    {f : CodeMorphism C D} {t : Fin r → Finset (Fin n)} (ht : IsRepresentative f t) (c : C) :
    galoisUpper (repMatrixOfTuple t) c.1 = (f c).1 := by
  rw [galoisUpper_def, isRepresentative_apply_eq ht c]
  ext j
  simp

/-- `(galoisLower H, galoisUpper H)` is a Galois connection on subsets of coordinates. -/
theorem galoisConnection_galoisLower_galoisUpper {r n : ℕ}
    (H : Matrix (Fin r) (Fin n) BoolSemifield) :
    GaloisConnection (galoisLower H) (galoisUpper H) := by
  intro α σ
  simp only [Finset.subset_iff, mem_galoisLower_iff, mem_galoisUpper_iff_forall]
  exact ⟨fun h j hj i hi ↦ h ⟨j, hj, hi⟩, fun h _ ⟨j, hj, hi⟩ ↦ h hj _ hi⟩

/-- `(galoisLowerVec H, galoisUpperVec H)` is a Galois connection on binary vectors. -/
theorem galoisConnection_galoisLowerVec_galoisUpperVec {r n : ℕ}
    (H : Matrix (Fin r) (Fin n) BoolSemifield) :
    GaloisConnection (galoisLowerVec H) (galoisUpperVec H) := by
  intro x y
  rw [boolVec_le_iff_support_subset, boolVec_le_iff_support_subset,
    boolVecSupport_galoisLowerVec, boolVecSupport_galoisUpperVec]
  exact galoisConnection_galoisLower_galoisUpper H (boolVecSupport x) (boolVecSupport y)

/-- Matrix-complement formula `G_H(x) = ¬((¬x) * Hᵀ)` for the upper adjoint. -/
theorem galoisUpperVec_eq_compl_vecMul_transpose {r n : ℕ}
    (H : Matrix (Fin r) (Fin n) BoolSemifield) (x : Fin n → BoolSemifield) :
    galoisUpperVec H x = (Matrix.vecMul (xᶜ) Hᵀ)ᶜ := by
  ext j
  simp only [Pi.compl_apply, galoisUpperVec_apply, Matrix.vecMul, dotProduct,
    Matrix.transpose_apply]
  have hiff : (∏ i : Fin n, if H j i = 1 then x i else 1) = 1 ↔
      (∑ i : Fin n, (x i)ᶜ * H j i)ᶜ = 1 := by
    rw [boolSemifield_prod_eq_one_iff, boolSemifield_compl_eq_one_iff,
      Finset.sum_eq_zero_iff_of_isZeroSumFree]
    simp only [Finset.mem_univ, true_implies]
    refine forall_congr' fun i ↦ ?_
    rcases BoolSemifield.eq_zero_or_eq_one (H j i) with hH | hH <;>
      rcases BoolSemifield.eq_zero_or_eq_one (x i) with hx | hx <;>
      simp [hH, hx]
  rcases BoolSemifield.eq_zero_or_eq_one (∏ i : Fin n, if H j i = 1 then x i else 1) with
    h0 | h1 <;>
    rcases BoolSemifield.eq_zero_or_eq_one ((∑ i : Fin n, (x i)ᶜ * H j i)ᶜ) with k0 | k1
  · rw [h0, k0]
  · exfalso; have h1' := hiff.mpr k1; rw [h0] at h1'; exact boolSemifield_zero_ne_one h1'
  · exfalso; have k1' := hiff.mp h1; rw [k0] at k1'; exact boolSemifield_zero_ne_one k1'
  · rw [h1, k1]

theorem galoisLower_union {r n : ℕ} (H : Matrix (Fin r) (Fin n) BoolSemifield)
    (α β : Finset (Fin r)) :
    galoisLower H (α ∪ β) = galoisLower H α ∪ galoisLower H β := by
  ext i; simp only [mem_galoisLower_iff, Finset.mem_union]
  exact ⟨fun ⟨j, hj, h⟩ ↦ hj.elim (fun ha ↦ Or.inl ⟨j, ha, h⟩) (fun hb ↦ Or.inr ⟨j, hb, h⟩),
    fun h ↦ h.elim (fun ⟨j, ha, h⟩ ↦ ⟨j, Or.inl ha, h⟩) (fun ⟨j, hb, h⟩ ↦ ⟨j, Or.inr hb, h⟩)⟩

theorem galoisUpper_inter {r n : ℕ} (H : Matrix (Fin r) (Fin n) BoolSemifield)
    (σ τ : Finset (Fin n)) :
    galoisUpper H (σ ∩ τ) = galoisUpper H σ ∩ galoisUpper H τ := by
  ext j; simp [Finset.subset_inter_iff]

theorem isUnionComplete_image_galoisLower {r n : ℕ}
    (H : Matrix (Fin r) (Fin n) BoolSemifield) :
    IsUnionComplete (Finset.univ.image (galoisLower H)) := by
  rw [isUnionComplete_iff]
  intro σ hσ τ hτ
  obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hσ
  obtain ⟨β, _, rfl⟩ := Finset.mem_image.mp hτ
  exact Finset.mem_image.mpr ⟨α ∪ β, Finset.mem_univ _, galoisLower_union H α β⟩

theorem isIntersectionComplete_image_galoisUpper {r n : ℕ}
    (H : Matrix (Fin r) (Fin n) BoolSemifield) :
    IsIntersectionComplete (Finset.univ.image (galoisUpper H)) := by
  rw [isIntersectionComplete_iff]
  intro σ hσ τ hτ
  obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hσ
  obtain ⟨β, _, rfl⟩ := Finset.mem_image.mp hτ
  exact Finset.mem_image.mpr ⟨α ∩ β, Finset.mem_univ _, galoisUpper_inter H α β⟩

/-- Image of `galoisLower H` equals `insert ∅ (unionCompletion (matrixCode H))`. -/
theorem image_galoisLower {r n : ℕ} (H : Matrix (Fin r) (Fin n) BoolSemifield) :
    Finset.univ.image (galoisLower H) = insert ∅ (unionCompletion (matrixCode H)) := by
  ext σ
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    mem_unionCompletion_iff]
  constructor
  · rintro ⟨ξ, rfl⟩
    by_cases hne : ξ.Nonempty
    · refine Or.inr ⟨ξ.image (fun j ↦ boolVecSupport (H j)), ?_, hne.image _, ?_⟩
      · intro s hs
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
        exact mem_matrixCode_iff.mpr ⟨j, rfl⟩
      · ext i; simp [galoisLower]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact Or.inl (by simp [galoisLower])
  · rintro (rfl | ⟨S, hS, hne, rfl⟩)
    · exact ⟨∅, by simp [galoisLower]⟩
    · let ξ : Finset (Fin r) := Finset.univ.filter (fun j ↦ boolVecSupport (H j) ∈ S)
      refine ⟨ξ, ?_⟩
      ext i
      simp only [mem_galoisLower_iff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, id_eq, ξ]
      constructor
      · rintro ⟨j, hjS, hij⟩
        exact ⟨boolVecSupport (H j), hjS, (mem_boolVecSupport_iff _ _).mpr hij⟩
      · rintro ⟨s, hsS, his⟩
        obtain ⟨j, rfl⟩ := mem_matrixCode_iff.mp (hS hsS)
        exact ⟨j, hsS, (mem_boolVecSupport_iff _ _).mp his⟩

/-- Image of `galoisUpper H` equals `insert univ (intersectionCompletion (matrixCode ¬Hᵀ))`. -/
theorem image_galoisUpper {r n : ℕ} (H : Matrix (Fin r) (Fin n) BoolSemifield) :
    Finset.univ.image (galoisUpper H) =
      insert Finset.univ (intersectionCompletion (matrixCode (fun i j ↦ (Hᵀ i j)ᶜ))) := by
  let K : Matrix (Fin n) (Fin r) BoolSemifield := fun i j ↦ (Hᵀ i j)ᶜ
  ext τ
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    mem_intersectionCompletion_iff]
  constructor
  · rintro ⟨ξ, rfl⟩
    let T : Finset (Fin n) := Finset.univ \ ξ
    by_cases hT : T.Nonempty
    · refine Or.inr ⟨T.image (fun i ↦ boolVecSupport (K i)), ?_, hT.image _, ?_⟩
      · intro s hs
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
        exact mem_matrixCode_iff.mpr ⟨i, rfl⟩
      · ext j
        simp only [mem_codeRoot_iff, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ,
          true_and, mem_galoisUpper_iff_forall, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂, mem_boolVecSupport_iff, Matrix.transpose_apply,
          boolSemifield_compl_eq_one_iff, K, T]
        refine ⟨fun h i hi ↦ ?_, fun h i hin ↦ ?_⟩
        · by_contra hni
          exact boolSemifield_zero_ne_one (h i hni ▸ hi)
        · rcases BoolSemifield.eq_zero_or_eq_one (H j i) with h0 | h1
          · exact h0
          · exact absurd (h i h1) hin
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hT
      have hξ : ξ = Finset.univ := Finset.Subset.antisymm (Finset.subset_univ _) hT
      exact Or.inl (by ext j; simp [hξ])
  · rintro (rfl | ⟨S, hS, hne, rfl⟩)
    · exact ⟨Finset.univ, by ext j; simp⟩
    · let T : Finset (Fin n) := Finset.univ.filter (fun i ↦ boolVecSupport (K i) ∈ S)
      refine ⟨Finset.univ \ T, ?_⟩
      ext j
      simp only [mem_galoisUpper_iff_forall, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_filter, mem_codeRoot_iff, T]
      constructor
      · intro h s hsS
        obtain ⟨i, rfl⟩ := mem_matrixCode_iff.mp (hS hsS)
        rw [mem_boolVecSupport_iff]
        rcases BoolSemifield.eq_zero_or_eq_one (K i j) with h0 | h1
        · exfalso
          have hH1 : H j i = 1 := by
            simpa [K, Matrix.transpose_apply, boolSemifield_compl_eq_zero_iff] using h0
          exact h i hH1 hsS
        · exact h1
      · intro h i hH1 hiS
        have hj : j ∈ boolVecSupport (K i) := h _ hiS
        rw [mem_boolVecSupport_iff] at hj
        simp only [K, Matrix.transpose_apply, boolSemifield_compl_eq_one_iff] at hj
        exact boolSemifield_zero_ne_one (hj.symm.trans hH1)

/-- When `H` has a zero row, the image of `galoisLower H` equals
`unionCompletion (matrixCode H)`. -/
theorem image_galoisLower_eq_unionCompletion {r n : ℕ}
    (H : Matrix (Fin r) (Fin n) BoolSemifield)
    (hrow : ∃ row : Fin r, boolVecSupport (H row) = ∅) :
    Finset.univ.image (galoisLower H) = unionCompletion (matrixCode H) := by
  rw [image_galoisLower, Finset.insert_eq_of_mem]
  obtain ⟨row, h0⟩ := hrow
  exact subset_unionCompletion (matrixCode H) (mem_matrixCode_iff.mpr ⟨row, h0⟩)

/-- When `H` has a zero column, the image of `galoisUpper H` equals
`intersectionCompletion (matrixCode ¬Hᵀ)`. -/
theorem image_galoisUpper_eq_intersectionCompletion {r n : ℕ}
    (H : Matrix (Fin r) (Fin n) BoolSemifield)
    (hcol : ∃ col : Fin n, ∀ row : Fin r, H row col = 0) :
    Finset.univ.image (galoisUpper H) =
      intersectionCompletion (matrixCode (fun i j ↦ (Hᵀ i j)ᶜ)) := by
  rw [image_galoisUpper, Finset.insert_eq_of_mem]
  obtain ⟨col, h0⟩ := hcol
  refine subset_intersectionCompletion _ (mem_matrixCode_iff.mpr ⟨col, ?_⟩)
  ext j; simp [h0 j]

/-! #### Erratum #2 witnesses on `exampleMatH` -/

theorem empty_notMem_unionCompletion_exampleMatH :
    (∅ : Finset (Fin 4)) ∉ unionCompletion (matrixCode exampleMatH) := by
  rw [mem_unionCompletion_iff]
  rintro ⟨S, hS, ⟨s, hs⟩, hem⟩
  obtain ⟨row, rfl⟩ := mem_matrixCode_iff.mp (hS hs)
  have hne : (boolVecSupport (exampleMatH row)).Nonempty := by
    fin_cases row
    · exact ⟨0, by simp [mem_boolVecSupport_iff]⟩
    · exact ⟨1, by simp [mem_boolVecSupport_iff]⟩
    · exact ⟨2, by simp [mem_boolVecSupport_iff]⟩
  obtain ⟨x, hx⟩ := hne
  have hmem : x ∈ S.biUnion id := Finset.mem_biUnion.mpr ⟨boolVecSupport (exampleMatH row), hs, hx⟩
  rw [hem] at hmem
  exact Finset.notMem_empty _ hmem

theorem empty_mem_image_galoisLower_exampleMatH :
    (∅ : Finset (Fin 4)) ∈ Finset.univ.image (galoisLower exampleMatH) :=
  Finset.mem_image.mpr ⟨∅, Finset.mem_univ _, by simp [galoisLower]⟩

theorem univ_notMem_intersectionCompletion_exampleMatH :
    (Finset.univ : Finset (Fin 3)) ∉
      intersectionCompletion (matrixCode (fun i j ↦ (exampleMatHᵀ i j)ᶜ)) := by
  rw [mem_intersectionCompletion_iff]
  rintro ⟨S, hS, ⟨s, hs⟩, huniv⟩
  obtain ⟨col, rfl⟩ := mem_matrixCode_iff.mp (hS hs)
  have hmiss : ∃ row : Fin 3, exampleMatH row col = 1 := by
    fin_cases col
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2, by simp⟩
  obtain ⟨row, hrow⟩ := hmiss
  have hin : row ∈ (Finset.univ : Finset (Fin 3)) := Finset.mem_univ row
  rw [← huniv, mem_codeRoot_iff] at hin
  have hmem := hin _ hs
  rw [mem_boolVecSupport_iff, Matrix.transpose_apply, boolSemifield_compl_eq_one_iff] at hmem
  exact boolSemifield_zero_ne_one (hmem.symm.trans hrow)

theorem univ_mem_image_galoisUpper_exampleMatH :
    (Finset.univ : Finset (Fin 3)) ∈ Finset.univ.image (galoisUpper exampleMatH) :=
  Finset.mem_image.mpr ⟨Finset.univ, Finset.mem_univ _, by ext; simp⟩

/-! #### Residual and Remark 4.8 (`rmk:residual`, Luce 1952 Theorem 5.2) -/

/-- Scoped entrywise partial order on `BoolSemifield`-valued matrices. -/
scoped instance instPartialOrderMatrixBoolSemifield {m n : Type*} :
    PartialOrder (Matrix m n BoolSemifield) where
  le A B := ∀ i j, A i j ≤ B i j
  lt A B := (∀ i j, A i j ≤ B i j) ∧ ¬ (∀ i j, B i j ≤ A i j)
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ hab hbc i j := le_trans (hab i j) (hbc i j)
  le_antisymm _ _ hab hba := Matrix.ext fun i j ↦ le_antisymm (hab i j) (hba i j)
  lt_iff_le_not_ge _ _ := Iff.rfl

theorem boolMatrix_le_iff {m n : Type*} {A B : Matrix m n BoolSemifield} :
    A ≤ B ↔ ∀ i j, A i j ≤ B i j := Iff.rfl

/-- Right Boolean matrix residual `B : A = ¬((¬B) * Aᵀ)`. -/
def boolMatrixResidual {m r n : ℕ} (B : Matrix (Fin m) (Fin n) BoolSemifield)
    (A : Matrix (Fin r) (Fin n) BoolSemifield) : Matrix (Fin m) (Fin r) BoolSemifield :=
  fun i j ↦ ((Matrix.vecMul ((B i)ᶜ) Aᵀ) j)ᶜ

theorem boolMatrixResidual_def {m r n : ℕ} (B : Matrix (Fin m) (Fin n) BoolSemifield)
    (A : Matrix (Fin r) (Fin n) BoolSemifield) :
    boolMatrixResidual B A = fun i j ↦ ((Matrix.vecMul ((B i)ᶜ) Aᵀ) j)ᶜ := by
  ext i j; rw [boolMatrixResidual]

theorem boolMatrixResidual_apply {m r n : ℕ} (B : Matrix (Fin m) (Fin n) BoolSemifield)
    (A : Matrix (Fin r) (Fin n) BoolSemifield) (i : Fin m) (j : Fin r) :
    boolMatrixResidual B A i j = ((Matrix.vecMul ((B i)ᶜ) Aᵀ) j)ᶜ := by
  rw [boolMatrixResidual]

theorem galoisUpperVec_eq_residual_row {m r n : ℕ}
    (Cmat : Matrix (Fin m) (Fin n) BoolSemifield) (H : Matrix (Fin r) (Fin n) BoolSemifield)
    (i : Fin m) :
    galoisUpperVec H (Cmat i) = boolMatrixResidual Cmat H i := by
  rw [galoisUpperVec_eq_compl_vecMul_transpose]
  ext j
  rw [Pi.compl_apply, boolMatrixResidual_apply]

private theorem boolSemifield_le_iff_eq_one {a b : BoolSemifield} : a ≤ b ↔ (a = 1 → b = 1) := by
  simp only [boolSemifield_le_iff_toBool, boolSemifield_val_eq_true_iff]

/-- Right Boolean matrix residual adjunction `V * H ≤ Cmat ↔ V ≤ Cmat : H` (Luce, 1952). -/
theorem mul_le_iff_le_boolMatrixResidual {m r n : ℕ}
    {V : Matrix (Fin m) (Fin r) BoolSemifield} {H : Matrix (Fin r) (Fin n) BoolSemifield}
    {Cmat : Matrix (Fin m) (Fin n) BoolSemifield} :
    V * H ≤ Cmat ↔ V ≤ boolMatrixResidual Cmat H := by
  have hrow : ∀ i : Fin m, (Matrix.vecMul (V i) H ≤ Cmat i) ↔
      V i ≤ galoisUpperVec H (Cmat i) := fun i ↦
    galoisConnection_galoisLowerVec_galoisUpperVec H (V i) (Cmat i)
  simp only [boolMatrix_le_iff, galoisUpperVec_eq_residual_row] at hrow ⊢
  constructor
  · intro h i j
    have h' : ∀ k : Fin n, Matrix.vecMul (V i) H k ≤ Cmat i k := fun k ↦ by
      simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using h i k
    exact (hrow i).mp h' j
  · intro h i k
    have h' : Matrix.vecMul (V i) H k ≤ Cmat i k := (hrow i).mpr (fun j ↦ h i j) k
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using h'

/-! ### Section 5.1: Factorizations giving morphisms -/

/-- Galois fixed-point identity `F_H(G_H(F_H(ξ))) = F_H(ξ)` on coordinate subsets. -/
theorem galoisLower_galoisUpper_galoisLower {r n : ℕ}
    (H : Matrix (Fin r) (Fin n) BoolSemifield) (ξ : Finset (Fin r)) :
    galoisLower H (galoisUpper H (galoisLower H ξ)) = galoisLower H ξ :=
  (galoisConnection_galoisLower_galoisUpper H).l_u_l_eq_l ξ

/-- Galois fixed-point identity `((x * H) : H) * H = x * H` on binary vectors. -/
theorem galoisLowerVec_galoisUpperVec_galoisLowerVec {r n : ℕ}
    (H : Matrix (Fin r) (Fin n) BoolSemifield) (x : Fin r → BoolSemifield) :
    galoisLowerVec H (galoisUpperVec H (galoisLowerVec H x)) = galoisLowerVec H x :=
  (galoisConnection_galoisLowerVec_galoisUpperVec H).l_u_l_eq_l x

/-- If `Cmat` represents `im F_H` and `V` has rows `G_H(Cmat_i)`, then `Cmat = V * H`. -/
theorem factorization_of_image_galoisLower {m r n : ℕ}
    {Cmat : Matrix (Fin m) (Fin n) BoolSemifield} {V : Matrix (Fin m) (Fin r) BoolSemifield}
    {H : Matrix (Fin r) (Fin n) BoolSemifield}
    (hC : RepresentsCode Cmat (Finset.univ.image (galoisLower H)))
    (hV : ∀ row : Fin m, V row = galoisUpperVec H (Cmat row)) :
    Cmat = V * H := by
  ext row i
  have hmem : boolVecSupport (Cmat row) ∈ Finset.univ.image (galoisLower H) := by
    rw [← representsCode_iff.mp hC]
    exact mem_matrixCode_iff.mpr ⟨row, rfl⟩
  obtain ⟨ξ, _, hξ⟩ := Finset.mem_image.mp hmem
  have hCeq : Cmat row = galoisLowerVec H (codewordBoolVec ξ) := by
    rw [← codewordBoolVec_galoisLower, hξ, codewordBoolVec_boolVecSupport]
  have hVH : (V * H) row = galoisLowerVec H (V row) := by
    ext k; simp [galoisLowerVec_apply, Matrix.mul_apply]
  rw [hVH, hV row, hCeq, galoisLowerVec_galoisUpperVec_galoisLowerVec]

/-! #### Example 5.3 -/

/-- First `7 × 3` Boolean factor `V` of `exampleMat1` with `H`-maximal rows. -/
def exampleMatV₁ : Matrix (Fin 7) (Fin 3) BoolSemifield :=
  Matrix.of ![
    ![0, 0, 0],
    ![1, 0, 0],
    ![0, 1, 0],
    ![0, 0, 1],
    ![1, 1, 0],
    ![0, 1, 1],
    ![1, 1, 1]
  ]

theorem exampleMatV₁_def :
    exampleMatV₁ = Matrix.of ![
      ![0, 0, 0],
      ![1, 0, 0],
      ![0, 1, 0],
      ![0, 0, 1],
      ![1, 1, 0],
      ![0, 1, 1],
      ![1, 1, 1]
    ] := by
  rw [exampleMatV₁]

@[simp] theorem exampleMatV₁_apply (i : Fin 7) (j : Fin 3) :
    exampleMatV₁ i j =
      (![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1],
        ![1, 1, 0], ![0, 1, 1], ![1, 1, 1]] : Fin 7 → Fin 3 → BoolSemifield) i j := by
  rw [exampleMatV₁]; rfl

/-- Second `7 × 3` Boolean factor `V'` of `exampleMat1` differing at entry `(6, 1)`. -/
def exampleMatV₂ : Matrix (Fin 7) (Fin 3) BoolSemifield :=
  Matrix.of ![
    ![0, 0, 0],
    ![1, 0, 0],
    ![0, 1, 0],
    ![0, 0, 1],
    ![1, 1, 0],
    ![0, 1, 1],
    ![1, 0, 1]
  ]

theorem exampleMatV₂_def :
    exampleMatV₂ = Matrix.of ![
      ![0, 0, 0],
      ![1, 0, 0],
      ![0, 1, 0],
      ![0, 0, 1],
      ![1, 1, 0],
      ![0, 1, 1],
      ![1, 0, 1]
    ] := by
  rw [exampleMatV₂]

@[simp] theorem exampleMatV₂_apply (i : Fin 7) (j : Fin 3) :
    exampleMatV₂ i j =
      (![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1],
        ![1, 1, 0], ![0, 1, 1], ![1, 0, 1]] : Fin 7 → Fin 3 → BoolSemifield) i j := by
  rw [exampleMatV₂]; rfl

theorem exampleMat1_eq_V₁_mul_H : exampleMat1 = exampleMatV₁ * exampleMatH := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three]

theorem exampleMat1_eq_V₂_mul_H : exampleMat1 = exampleMatV₂ * exampleMatH := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three]

theorem representsCode_exampleMatV₁ : RepresentsCode exampleMatV₁ exampleCodeV := by
  rw [representsCode_iff, matrixCode_def]
  ext c
  have hrow : ∀ r : Fin 7, boolVecSupport (exampleMatV₁ r) =
      ![∅, {0}, {1}, {2}, {0, 1}, {1, 2}, {0, 1, 2}] r := by
    intro r; ext i; rw [mem_boolVecSupport_iff]
    fin_cases r <;> fin_cases i <;> simp
  simp only [Finset.mem_image, Finset.mem_univ, true_and, hrow, Fin.exists_fin_succ, Fin.isValue,
    IsEmpty.exists_iff, or_false, Matrix.cons_val_zero, Matrix.cons_val_succ]
  rw [mem_exampleCodeV_iff]
  tauto

/-- `V` is `H`-maximal when `V = (V * H) : H`. -/
def IsHMaximal {m r n : ℕ} (V : Matrix (Fin m) (Fin r) BoolSemifield)
    (H : Matrix (Fin r) (Fin n) BoolSemifield) : Prop :=
  V = boolMatrixResidual (V * H) H

theorem isHMaximal_iff {m r n : ℕ} {V : Matrix (Fin m) (Fin r) BoolSemifield}
    {H : Matrix (Fin r) (Fin n) BoolSemifield} :
    IsHMaximal V H ↔ V = boolMatrixResidual (V * H) H := by
  rw [IsHMaximal]

theorem row_eq_galoisUpperVec_of_isHMaximal {m r n : ℕ}
    {Cmat : Matrix (Fin m) (Fin n) BoolSemifield} {V : Matrix (Fin m) (Fin r) BoolSemifield}
    {H : Matrix (Fin r) (Fin n) BoolSemifield} (hprod : Cmat = V * H) (hmax : IsHMaximal V H)
    (row : Fin m) :
    V row = galoisUpperVec H (Cmat row) := by
  rw [galoisUpperVec_eq_residual_row, hprod]
  exact congrFun (isHMaximal_iff.mp hmax) row

/-- An `H`-maximal factorization `Cmat = V * H` induces a morphism of codes
`matrixCode Cmat → matrixCode V` sending each row of `Cmat` to the corresponding row of `V`. -/
theorem exists_morphism_of_isHMaximal {m r n : ℕ}
    {Cmat : Matrix (Fin m) (Fin n) BoolSemifield} {V : Matrix (Fin m) (Fin r) BoolSemifield}
    {H : Matrix (Fin r) (Fin n) BoolSemifield} (hprod : Cmat = V * H) (hmax : IsHMaximal V H) :
    ∃ f : CodeMorphism (matrixCode Cmat) (matrixCode V),
      ∀ row : Fin m,
        (f ⟨boolVecSupport (Cmat row), mem_matrixCode_iff.mpr ⟨row, rfl⟩⟩).1 =
          boolVecSupport (V row) := by
  have hmem : ∀ c ∈ matrixCode Cmat,
      Finset.univ.filter (fun j ↦ boolVecSupport (H j) ⊆ c) ∈ matrixCode V := by
    intro c hc
    obtain ⟨row, rfl⟩ := mem_matrixCode_iff.mp hc
    have hfilt : Finset.univ.filter (fun j ↦ boolVecSupport (H j) ⊆ boolVecSupport (Cmat row)) =
        boolVecSupport (V row) := by
      change galoisUpper H (boolVecSupport (Cmat row)) = boolVecSupport (V row)
      rw [← boolVecSupport_galoisUpperVec, ← row_eq_galoisUpperVec_of_isHMaximal hprod hmax row]
    rw [hfilt]
    exact mem_matrixCode_iff.mpr ⟨row, rfl⟩
  refine ⟨morphismOfTuple (matrixCode Cmat) (matrixCode V) (fun j ↦ boolVecSupport (H j)) hmem,
    fun row ↦ ?_⟩
  rw [morphismOfTuple_apply]
  change galoisUpper H (boolVecSupport (Cmat row)) = boolVecSupport (V row)
  rw [← boolVecSupport_galoisUpperVec, ← row_eq_galoisUpperVec_of_isHMaximal hprod hmax row]

theorem isHMaximal_exampleMatV₁ : IsHMaximal exampleMatV₁ exampleMatH := by
  rw [isHMaximal_iff]
  ext i j
  rw [boolMatrixResidual_apply, Matrix.vecMul, dotProduct]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three]

theorem exists_morphism_exampleMat1_exampleMatV₁ :
    ∃ f : CodeMorphism (matrixCode exampleMat1) (matrixCode exampleMatV₁),
      ∀ r : Fin 7,
        (f ⟨boolVecSupport (exampleMat1 r), mem_matrixCode_iff.mpr ⟨r, rfl⟩⟩).1 =
          boolVecSupport (exampleMatV₁ r) :=
  exists_morphism_of_isHMaximal exampleMat1_eq_V₁_mul_H isHMaximal_exampleMatV₁

theorem not_exists_morphism_exampleMat1_exampleMatV₂ :
    ¬ ∃ f : CodeMorphism (matrixCode exampleMat1) (matrixCode exampleMatV₂),
      ∀ r : Fin 7,
        (f ⟨boolVecSupport (exampleMat1 r), mem_matrixCode_iff.mpr ⟨r, rfl⟩⟩).1 =
          boolVecSupport (exampleMatV₂ r) := by
  rintro ⟨f, hf⟩
  have htr : IsTrunk (matrixCode exampleMat1)
      (f.preimage (simpleTrunk (matrixCode exampleMatV₂) 1)) :=
    f.preimage_simpleTrunk_isTrunk 1
  have h2 : boolVecSupport (exampleMat1 2) ∈
      f.preimage (simpleTrunk (matrixCode exampleMatV₂) 1) := by
    rw [CodeMorphism.mem_preimage_iff]
    refine ⟨mem_matrixCode_iff.mpr ⟨2, rfl⟩, mem_simpleTrunk_iff.mpr ⟨?_, ?_⟩⟩
    · rw [hf 2]; exact mem_matrixCode_iff.mpr ⟨2, rfl⟩
    · rw [hf 2]; simp [mem_boolVecSupport_iff]
  obtain ⟨τ, hτ⟩ := htr.exists_eq_trunk_of_nonempty ⟨_, h2⟩
  have h2τ : τ ⊆ boolVecSupport (exampleMat1 2) := by
    rw [hτ, mem_trunk_iff] at h2
    exact h2.2
  have hsub26 : boolVecSupport (exampleMat1 2) ⊆ boolVecSupport (exampleMat1 6) := by
    intro i hi
    rw [mem_boolVecSupport_iff] at hi ⊢
    fin_cases i <;> simp_all
  have h6mem : boolVecSupport (exampleMat1 6) ∈
      f.preimage (simpleTrunk (matrixCode exampleMatV₂) 1) := by
    rw [hτ, mem_trunk_iff]
    exact ⟨mem_matrixCode_iff.mpr ⟨6, rfl⟩, h2τ.trans hsub26⟩
  rw [CodeMorphism.mem_preimage_iff] at h6mem
  obtain ⟨hc6, h6⟩ := h6mem
  have h6eq : (f ⟨boolVecSupport (exampleMat1 6), hc6⟩).1 = boolVecSupport (exampleMatV₂ 6) := hf 6
  rw [mem_simpleTrunk_iff, h6eq, mem_boolVecSupport_iff] at h6
  simp at h6

private theorem boolMatrix_mul_mono_left {m r n : ℕ}
    {A B : Matrix (Fin m) (Fin r) BoolSemifield} (H : Matrix (Fin r) (Fin n) BoolSemifield)
    (h : A ≤ B) : A * H ≤ B * H := by
  rw [boolMatrix_le_iff] at h ⊢
  intro i k
  rw [boolSemifield_le_iff_eq_one]
  intro h1
  rw [Matrix.mul_apply, boolSemifield_sum_eq_one_iff] at h1
  obtain ⟨j, _, hj⟩ := h1
  rw [boolSemifield_mul_eq_one_iff] at hj
  rw [Matrix.mul_apply, boolSemifield_sum_eq_one_iff]
  refine ⟨j, Finset.mem_univ j, (boolSemifield_mul_eq_one_iff _ _).mpr ⟨?_, hj.2⟩⟩
  exact boolSemifield_le_iff_eq_one.mp (h i j) hj.1

/-- Boolean matrix equation `Cmat = V * H` has a solution `V` iff `V = Cmat : H` is a
solution (Plemmons, 1971). -/
theorem exists_boolMatrix_mul_eq_iff_residual {m r n : ℕ}
    (Cmat : Matrix (Fin m) (Fin n) BoolSemifield) (H : Matrix (Fin r) (Fin n) BoolSemifield) :
    (∃ V : Matrix (Fin m) (Fin r) BoolSemifield, Cmat = V * H) ↔
      Cmat = boolMatrixResidual Cmat H * H := by
  refine ⟨?_, fun h ↦ ⟨boolMatrixResidual Cmat H, h⟩⟩
  rintro ⟨V, rfl⟩
  have hle : V ≤ boolMatrixResidual (V * H) H := mul_le_iff_le_boolMatrixResidual.mp le_rfl
  have h1 : V * H ≤ boolMatrixResidual (V * H) H * H := boolMatrix_mul_mono_left H hle
  have h2 : boolMatrixResidual (V * H) H * H ≤ V * H := mul_le_iff_le_boolMatrixResidual.mpr le_rfl
  exact le_antisymm h1 h2

end Papers.arxiv_2603_10837
