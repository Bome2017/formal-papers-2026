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

public import Papers.arxiv_2604_16105.HigherOrderCodes
public import Papers.arxiv_2604_16105.FibreWiseDecoding

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Higher-Order Weights, Proposition 6.1, and Fibre-Wise Decoders (Algorithms $5^{[j]}$ and 6)

This module continues `Papers/arxiv_2604_16105/HigherOrderCodes.lean`, formalizing the weights,
slices, fibres, Proposition 6.1 (lines 1551–1570), and Subsection 6.1 (`\label{subsec:ordermfibre}`,
lines 1575–1615) of Eimear Byrne, Alain Couvreur, and Lucien François, *"Decoding Algorithms for
Tensor Codes"* (`arXiv:2604.16105v1`):

1. **Weights, Slices, Fibres, and Proposition 6.1 (lines 1551–1570)**:
   - Coordinate insertion/deletion (`skipCoord`, `insertCoord`, `deleteCoord`,
     `insertDeleteEquiv`).
   - $(m+1)$-fibre space and weight `higherEntrySpan`, `higherFibreWeight`
     ($w_{\mathrm{fs}_{m+1}}$), and `higherFibreWeight_tensorHigherToArrayEquiv`.
   - $j$-slices `higherSlice`, slice space `higherSliceSpace`, slice weight `higherSliceWeight`
     ($w_{\mathrm{ss}_j}$), $j$-fibres `higherFibre`, and minimum tensor-rank distance
     `minHigherTensorRankDist`.
   - Proposition 6.1: every $j$-slice of $C \in \mathcal{C}_\alpha(\mathcal{S})$ lies in
     $\mathcal{C}_\alpha(\mathcal{S}^{\hat{j}})$ (`higherSlice_mem_evalMultiRothCode`),
     slice tensor-rank monotonicity (`arrayTensorRank_higherSlice_le`), and minimum distance
     monotonicity (`minHigherTensorRankDist_omitCoordSupport_le`).

2. **Fibre-Wise Decoders (Algorithms $5^{[j]}$ and 6) and Proposition 6.3 (lines 1575–1615)**:
   - Every $j$-fibre of $C \in \mathcal{C}_\alpha(\mathcal{S})$ lies in
     $\mathscr{G}_{\max(\pi_j(\mathcal{S}))+1}(\alpha)$
     (`higherFibre_mem_gabidulinCode_of_mem_evalMultiRothCode`).
   - Rectangular support `boxSupport`, fibre characterization `mem_evalMultiRothCode_box_iff`, and
     canonical tensor-product isomorphism `evalMultiRothCodeBoxEquivPiTensor` via
     `PiTensorProduct.lift`.
   - Algorithm $5^{[j]}$ (`alg6HigherDirDec`) with
     soundness Eq (20) (`alg6HigherDirDec_add_eq`), succession correctable error sets
     `correctableErrsSuccession`, Proposition 6.3
     (`correctableErrsSuccession_subset_append_singleton`,
     `mem_correctableErrsSuccession_two_of_exists_subset`,
     `mem_correctableErrsSuccession_two_of_sInf_le`), and Algorithm 6 (`alg7HigherMultiDirDec`).

## Main declarations

- `Papers.arxiv_2604_16105.skipCoord`, `Papers.arxiv_2604_16105.insertCoord`,
  `Papers.arxiv_2604_16105.deleteCoord`, `Papers.arxiv_2604_16105.insertDeleteEquiv`
- `Papers.arxiv_2604_16105.higherEntrySpan`, `Papers.arxiv_2604_16105.higherFibreWeight`,
  `Papers.arxiv_2604_16105.higherSlice`, `Papers.arxiv_2604_16105.higherSliceSpace`,
  `Papers.arxiv_2604_16105.higherSliceWeight`, `Papers.arxiv_2604_16105.higherFibre`,
  `Papers.arxiv_2604_16105.minHigherTensorRankDist`,
  `Papers.arxiv_2604_16105.omitCoordSupport`,
  `Papers.arxiv_2604_16105.higherSlice_mem_evalMultiRothCode`,
  `Papers.arxiv_2604_16105.arrayTensorRank_higherSlice_le`,
  `Papers.arxiv_2604_16105.minHigherTensorRankDist_omitCoordSupport_le`
- `Papers.arxiv_2604_16105.boxSupport`,
  `Papers.arxiv_2604_16105.mem_evalMultiRothCode_box_iff`,
  `Papers.arxiv_2604_16105.evalMultiRothCodeBoxEquivPiTensor`,
  `Papers.arxiv_2604_16105.alg6HigherDirDec`,
  `Papers.arxiv_2604_16105.alg6HigherDirDec_add_eq`,
  `Papers.arxiv_2604_16105.correctableErrsSuccession`,
  `Papers.arxiv_2604_16105.mem_correctableErrsSuccession_two_of_exists_subset`,
  `Papers.arxiv_2604_16105.mem_correctableErrsSuccession_two_of_sInf_le`,
  `Papers.arxiv_2604_16105.alg7HigherMultiDirDec`,
  `Papers.arxiv_2604_16105.correctableErrsSuccession_prefix_subset_alg7`

## Source correspondence

- Section 6 intro (`\label{sec:Generalisation}`, lines 1551–1570): weights, slices, fibres, and
  Proposition 6.1.
- Subsection 6.1 (`\label{subsec:ordermfibre}`, lines 1575–1615): fibre characterization,
  `evalMultiRothCodeBoxEquivPiTensor`, Algorithm $5^{[j]}$,
  Equation (20), Proposition 6.3, Equation (21), and Algorithm 6.

## Formalization Notes

None (minor index typos at lines 1593–1598 and 1601 — `(\mathbb{F}_q^n)^{\otimes n}` and
misindexed $j_1$-fibre notation — are silently corrected).
-/

public section

open scoped BigOperators TensorProduct

namespace Papers.arxiv_2604_16105

/-! ### Coordinate Operations, Higher-Order Weights, Slices, Fibres, and Proposition 6.1 -/

section HigherWeightsSlicesFibres

section CoordinateOps

/-- Skip coordinate $j \in \mathrm{Fin}\,m$, embedding $\mathrm{Fin}\,(m - 1) \hookrightarrow
\mathrm{Fin}\,m$. -/
def skipCoord {m : ℕ} (j : Fin m) (k : Fin (m - 1)) : Fin m :=
  if h : k.1 < j.1 then ⟨k.1, Nat.lt_trans h j.isLt⟩
  else ⟨k.1 + 1, by have hk := k.isLt; omega⟩

lemma skipCoord_lt {m : ℕ} {j : Fin m} {k : Fin (m - 1)} (h : k.1 < j.1) :
    skipCoord j k = ⟨k.1, Nat.lt_trans h j.isLt⟩ := by
  simp [skipCoord, h]

lemma skipCoord_ge {m : ℕ} {j : Fin m} {k : Fin (m - 1)} (h : j.1 ≤ k.1) :
    skipCoord j k = ⟨k.1 + 1, by have := k.isLt; omega⟩ := by
  have hnot : ¬ k.1 < j.1 := Nat.not_lt.mpr h
  simp [skipCoord, hnot]

lemma skipCoord_ne {m : ℕ} (j : Fin m) (k : Fin (m - 1)) : skipCoord j k ≠ j := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [skipCoord] at hv
  split_ifs at hv <;> simp at hv <;> omega

lemma skipCoord_injective {m : ℕ} (j : Fin m) : Function.Injective (skipCoord j) := by
  intro a b h
  have hv := congrArg Fin.val h
  dsimp only [skipCoord] at hv
  split_ifs at hv <;> simp at hv <;> exact Fin.ext (by omega)

lemma exists_skipCoord_of_ne {m : ℕ} {j k : Fin m} (hk : k ≠ j) :
    ∃ a : Fin (m - 1), skipCoord j a = k := by
  have hne : k.1 ≠ j.1 := fun h ↦ hk (Fin.ext h)
  by_cases hlt : k.1 < j.1
  · have ha : k.1 < m - 1 := by have hj := j.isLt; omega
    refine ⟨⟨k.1, ha⟩, Fin.ext ?_⟩
    simp [skipCoord, hlt]
  · have ha : k.1 - 1 < m - 1 := by have hklt := k.isLt; have hj := j.isLt; omega
    refine ⟨⟨k.1 - 1, ha⟩, Fin.ext ?_⟩
    have hnot : ¬ k.1 - 1 < j.1 := by omega
    simp only [skipCoord, hnot, ↓reduceDIte]
    omega

/-- Insert value $x$ at coordinate $j \in \mathrm{Fin}\,m$ into $p : \mathrm{Fin}\,(m - 1) \to
\alpha$. -/
def insertCoord {m : ℕ} {α : Type*} (j : Fin m) (x : α) (p : Fin (m - 1) → α) : Fin m → α :=
  fun k ↦
    if hk : k.1 < j.1 then p ⟨k.1, by have hj := j.isLt; omega⟩
    else if hkj : k = j then x
    else p ⟨k.1 - 1, by have hklt := k.isLt; have hj := j.isLt; omega⟩

/-- Delete coordinate $j \in \mathrm{Fin}\,m$ from $i : \mathrm{Fin}\,m \to \alpha$. -/
def deleteCoord {m : ℕ} {α : Type*} (j : Fin m) (i : Fin m → α) : Fin (m - 1) → α :=
  fun k ↦ i (skipCoord j k)

@[simp, grind =] lemma deleteCoord_apply {m : ℕ} {α : Type*} (j : Fin m) (i : Fin m → α)
    (k : Fin (m - 1)) : deleteCoord j i k = i (skipCoord j k) := by rfl

@[simp, grind =] lemma insertCoord_self {m : ℕ} {α : Type*} (j : Fin m) (x : α)
    (p : Fin (m - 1) → α) : insertCoord j x p j = x := by
  simp [insertCoord]

@[simp, grind =] lemma insertCoord_skipCoord {m : ℕ} {α : Type*} (j : Fin m) (x : α)
    (p : Fin (m - 1) → α) (a : Fin (m - 1)) :
    insertCoord j x p (skipCoord j a) = p a := by
  dsimp only [insertCoord, skipCoord]
  by_cases ha : a.1 < j.1
  · simp [ha]
  · have hge : ¬ (⟨a.1 + 1, by have hk := a.isLt; omega⟩ : Fin m).1 < j.1 := by simp; omega
    have hne : (⟨a.1 + 1, by have hk := a.isLt; omega⟩ : Fin m) ≠ j := by
      intro heq
      have := congrArg Fin.val heq
      simp at this
      omega
    simp [ha, hge, hne]

@[simp, grind =] lemma deleteCoord_insertCoord {m : ℕ} {α : Type*} (j : Fin m) (x : α)
    (p : Fin (m - 1) → α) : deleteCoord j (insertCoord j x p) = p := by
  ext a
  exact insertCoord_skipCoord j x p a

@[simp, grind =] lemma insertCoord_deleteCoord {m : ℕ} {α : Type*} (j : Fin m)
    (i : Fin m → α) : insertCoord j (i j) (deleteCoord j i) = i := by
  ext k
  by_cases hkj : k = j
  · subst hkj; simp
  · obtain ⟨a, rfl⟩ := exists_skipCoord_of_ne hkj
    rw [insertCoord_skipCoord, deleteCoord_apply]

lemma insertCoord_deleteCoord_update {m : ℕ} {α : Type*} (j : Fin m) (x : α) (i : Fin m → α) :
    insertCoord j x (deleteCoord j i) = Function.update i j x := by
  ext k
  by_cases hkj : k = j
  · subst hkj; simp
  · obtain ⟨a, rfl⟩ := exists_skipCoord_of_ne hkj
    rw [insertCoord_skipCoord, deleteCoord_apply, Function.update_of_ne hkj]

lemma insertCoord_injective {m : ℕ} {α : Type*} (j : Fin m) :
    Function.Injective (fun p : α × (Fin (m - 1) → α) ↦ insertCoord j p.1 p.2) := by
  rintro ⟨x₁, p₁⟩ ⟨x₂, p₂⟩ h
  have hx : x₁ = x₂ := by simpa using congrFun h j
  have hp : p₁ = p₂ := by simpa using congrArg (deleteCoord j) h
  exact Prod.ext hx hp

/-- Splitting equivalence $(\alpha \times (\mathrm{Fin}\,(m - 1) \to \alpha)) \simeq
(\mathrm{Fin}\,m \to \alpha)$ along coordinate $j$. -/
def insertDeleteEquiv {m : ℕ} (α : Type*) (j : Fin m) :
    α × (Fin (m - 1) → α) ≃ (Fin m → α) where
  toFun p := insertCoord j p.1 p.2
  invFun i := (i j, deleteCoord j i)
  left_inv p := by simp
  right_inv i := by simp

lemma prod_insertCoord {m : ℕ} {α R : Type*} [CommMonoid R] (j : Fin m) (x : α)
    (p : Fin (m - 1) → α) (g : Fin m → α → R) :
    (∏ k : Fin m, g k (insertCoord j x p k)) =
      g j x * ∏ a : Fin (m - 1), g (skipCoord j a) (p a) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ g k (insertCoord j x p k)) (Finset.mem_univ j),
    insertCoord_self]
  congr 1
  symm
  refine Finset.prod_bij (fun a _ ↦ skipCoord j a)
    (fun a _ ↦ Finset.mem_erase.mpr ⟨skipCoord_ne j a, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ skipCoord_injective j h)
    (fun k hk ↦ by
      obtain ⟨a, rfl⟩ := exists_skipCoord_of_ne (Finset.mem_erase.mp hk).1
      exact ⟨a, Finset.mem_univ _, rfl⟩)
    (fun a _ ↦ by rw [insertCoord_skipCoord])

lemma fintype_sum_insertCoord {m : ℕ} {α R : Type*} [Fintype α] [AddCommMonoid R]
    (j : Fin m) (f : (Fin m → α) → R) :
    (∑ i : Fin m → α, f i) = ∑ x : α, ∑ p : Fin (m - 1) → α, f (insertCoord j x p) := by
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp (insertDeleteEquiv α j) f).symm

end CoordinateOps

section WeightsAndProp6_1

section EntrySpanDefs

variable (F : Type*) [Field F] {L : Type*} [Field L] [Algebra F L]

/-- The $F$-subspace of $L$ spanned by all entries of $T \in L^{n^{\times m}}$ (line 1553). -/
def higherEntrySpan {m n : ℕ} (T : ArrayM m n L) : Submodule F L :=
  Submodule.span F (Set.range T)

theorem higherEntrySpan_def {m n : ℕ} (T : ArrayM m n L) :
    higherEntrySpan F T = Submodule.span F (Set.range T) := by rfl

/-- The $(m+1)$-fibre weight $w_{\mathrm{fs}_{m+1}}(T) = \dim_F \mathrm{Span}_F\{T[i]\}$
(line 1553). -/
noncomputable def higherFibreWeight {m n : ℕ} (T : ArrayM m n L) : ℕ :=
  Module.finrank F (higherEntrySpan F T)

theorem higherFibreWeight_def {m n : ℕ} (T : ArrayM m n L) :
    higherFibreWeight F T = Module.finrank F (higherEntrySpan F T) := by rfl

/-- The $(m+1)$-fibre space $\mathrm{fs}_{m+1}(\Gamma) \le F^n$ of $\Gamma \in
(F^n)^{\otimes (m+1)}$ (line 1553). -/
def higherTensorFibreSpace {m n : ℕ} (Γ : TensorHigher m n F) : Submodule F (Fin n → F) :=
  Submodule.span F (Set.range fun i : Fin m → Fin n ↦ fun k : Fin n ↦ Γ (Fin.snoc i k))

theorem higherFibreWeight_tensorHigherToArrayEquiv {m n : ℕ} (ω : Module.Basis (Fin n) F L)
    (Γ : TensorHigher m n F) :
    higherFibreWeight F (tensorHigherToArrayEquiv ω Γ) =
      Module.finrank F (higherTensorFibreSpace F Γ) := by
  have hmap : (higherTensorFibreSpace F Γ).map ω.equivFun.symm.toLinearMap =
      higherEntrySpan F (tensorHigherToArrayEquiv ω Γ) := by
    rw [higherTensorFibreSpace, higherEntrySpan_def, Submodule.map_span]
    refine congr_arg (Submodule.span F) ?_
    ext x
    simp only [Set.mem_image, Set.mem_range, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, by simp [ω.equivFun_symm_apply, tensorHigherToArrayEquiv_apply]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨fun k ↦ Γ (Fin.snoc i k), ⟨i, rfl⟩,
        by simp [ω.equivFun_symm_apply, tensorHigherToArrayEquiv_apply]⟩
  rw [higherFibreWeight_def, ← hmap]
  exact (ω.equivFun.symm.submoduleMap (higherTensorFibreSpace F Γ)).finrank_eq.symm

variable {F}

@[simp, grind =] lemma higherFibreWeight_zero {m n : ℕ} :
    higherFibreWeight F (0 : ArrayM m n L) = 0 := by
  have hbot : higherEntrySpan F (0 : ArrayM m n L) = ⊥ := by
    rw [higherEntrySpan_def, Submodule.span_eq_bot]; rintro _ ⟨_, rfl⟩; rfl
  rw [higherFibreWeight_def, hbot, finrank_bot]

@[simp, grind =] lemma higherFibreWeight_neg {m n : ℕ} (T : ArrayM m n L) :
    higherFibreWeight F (-T) = higherFibreWeight F T := by
  have h : ∀ M : ArrayM m n L, higherEntrySpan F (-M) ≤ higherEntrySpan F M := fun M ↦ by
    rw [higherEntrySpan_def, higherEntrySpan_def, Submodule.span_le]; rintro _ ⟨i, rfl⟩
    exact neg_mem (Submodule.subset_span ⟨i, rfl⟩)
  rw [higherFibreWeight_def, higherFibreWeight_def, le_antisymm (h T) (by simpa using h (-T))]

lemma higherFibreWeight_add_le {m n : ℕ} [FiniteDimensional F L] (T₁ T₂ : ArrayM m n L) :
    higherFibreWeight F (T₁ + T₂) ≤ higherFibreWeight F T₁ + higherFibreWeight F T₂ := by
  rw [higherFibreWeight_def, higherFibreWeight_def, higherFibreWeight_def]
  have hsub : higherEntrySpan F (T₁ + T₂) ≤ higherEntrySpan F T₁ ⊔ higherEntrySpan F T₂ := by
    rw [higherEntrySpan_def, higherEntrySpan_def, higherEntrySpan_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨i, rfl⟩) (Submodule.subset_span ⟨i, rfl⟩)
  have hle := Submodule.finrank_mono hsub
  have hsup :=
    Submodule.finrank_sup_add_finrank_inf_eq (higherEntrySpan F T₁) (higherEntrySpan F T₂)
  omega

lemma higherFibreWeight_eq_zero_iff {m n : ℕ} [FiniteDimensional F L] (T : ArrayM m n L) :
    higherFibreWeight F T = 0 ↔ T = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ higherFibreWeight_zero⟩
  rw [higherFibreWeight_def] at h
  have hbot : higherEntrySpan F T = ⊥ := Submodule.finrank_eq_zero.mp h
  ext i
  have hmem : T i ∈ higherEntrySpan F T := by
    rw [higherEntrySpan_def]; exact Submodule.subset_span ⟨i, rfl⟩
  rwa [hbot, Submodule.mem_bot] at hmem

end EntrySpanDefs

/-- The $x$-th $j$-slice $T[:, \dots, x, \dots, :] \in L^{n^{\times (m-1)}}$ (line 1555). -/
def higherSlice {m n : ℕ} {L : Type*} (j : Fin m) (T : ArrayM m n L) (x : Fin n) :
    ArrayM (m - 1) n L :=
  fun p ↦ T (insertCoord j x p)

@[simp, grind =] lemma higherSlice_apply {m n : ℕ} {L : Type*} (j : Fin m) (T : ArrayM m n L)
    (x : Fin n) (p : Fin (m - 1) → Fin n) :
    higherSlice j T x p = T (insertCoord j x p) := by rfl

lemma higherSlice_zero {m n : ℕ} {L : Type*} [Zero L] (j : Fin m) (x : Fin n) :
    higherSlice j (0 : ArrayM m n L) x = 0 := by rfl

lemma higherSlice_add {m n : ℕ} {L : Type*} [Add L] (j : Fin m) (T₁ T₂ : ArrayM m n L)
    (x : Fin n) : higherSlice j (T₁ + T₂) x = higherSlice j T₁ x + higherSlice j T₂ x := by rfl

lemma higherSlice_neg {m n : ℕ} {L : Type*} [Neg L] (j : Fin m) (T : ArrayM m n L) (x : Fin n) :
    higherSlice j (-T) x = -higherSlice j T x := by rfl

lemma higherSlice_sub {m n : ℕ} {L : Type*} [Sub L] (j : Fin m) (T₁ T₂ : ArrayM m n L)
    (x : Fin n) : higherSlice j (T₁ - T₂) x = higherSlice j T₁ x - higherSlice j T₂ x := by rfl

lemma higherSlice_smul {m n : ℕ} {L : Type*} {R : Type*} [SMul R L] (j : Fin m) (c : R)
    (T : ArrayM m n L) (x : Fin n) :
    higherSlice j (c • T) x = c • higherSlice j T x := by rfl

/-- The $j$-slice space of $T \in L^{n^{\times m}}$ over $F$ (line 1555). -/
def higherSliceSpace {m n : ℕ} (j : Fin m) (F : Type*) [Field F] {L : Type*} [Field L]
    [Algebra F L] (T : ArrayM m n L) : Submodule F (ArrayM (m - 1) n L) :=
  Submodule.span F (Set.range (higherSlice j T))

theorem higherSliceSpace_def {m n : ℕ} (j : Fin m) (F : Type*) [Field F] {L : Type*} [Field L]
    [Algebra F L] (T : ArrayM m n L) :
    higherSliceSpace j F T = Submodule.span F (Set.range (higherSlice j T)) := by rfl

/-- The $j$-slice space weight $w_{\mathrm{ss}_j}(T) = \dim_F \mathrm{ss}_j(T)$ (line 1555). -/
noncomputable def higherSliceWeight {m n : ℕ} (j : Fin m) (F : Type*) [Field F] {L : Type*}
    [Field L] [Algebra F L] (T : ArrayM m n L) : ℕ :=
  Module.finrank F (higherSliceSpace j F T)

theorem higherSliceWeight_def {m n : ℕ} (j : Fin m) (F : Type*) [Field F] {L : Type*} [Field L]
    [Algebra F L] (T : ArrayM m n L) :
    higherSliceWeight j F T = Module.finrank F (higherSliceSpace j F T) := by rfl

section SliceAndFibreProps

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

@[simp, grind =] lemma higherSliceWeight_zero {m n : ℕ} (j : Fin m) :
    higherSliceWeight j F (0 : ArrayM m n L) = 0 := by
  have hbot : higherSliceSpace j F (0 : ArrayM m n L) = ⊥ := by
    rw [higherSliceSpace_def, Submodule.span_eq_bot]; rintro _ ⟨_, rfl⟩; rfl
  rw [higherSliceWeight_def, hbot, finrank_bot]

@[simp, grind =] lemma higherSliceWeight_neg {m n : ℕ} (j : Fin m) (T : ArrayM m n L) :
    higherSliceWeight j F (-T) = higherSliceWeight j F T := by
  have h : ∀ M : ArrayM m n L, higherSliceSpace j F (-M) ≤ higherSliceSpace j F M := fun M ↦ by
    rw [higherSliceSpace_def, higherSliceSpace_def, Submodule.span_le]; rintro _ ⟨x, rfl⟩
    exact neg_mem (Submodule.subset_span ⟨x, rfl⟩)
  rw [higherSliceWeight_def, higherSliceWeight_def, le_antisymm (h T) (by simpa using h (-T))]

lemma higherSliceWeight_eq_zero_iff {m n : ℕ} [FiniteDimensional F L] (j : Fin m)
    (T : ArrayM m n L) : higherSliceWeight j F T = 0 ↔ T = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ higherSliceWeight_zero j⟩
  rw [higherSliceWeight_def] at h
  have hbot : higherSliceSpace j F T = ⊥ := Submodule.finrank_eq_zero.mp h
  ext i
  have hmem : higherSlice j T (i j) ∈ higherSliceSpace j F T := by
    rw [higherSliceSpace_def]; exact Submodule.subset_span ⟨i j, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  have := congr_fun hmem (deleteCoord j i)
  simpa using this

/-- The $j$-fibre of $T \in L^{n^{\times m}}$ at $p : \mathrm{Fin}\,(m - 1) \to \mathrm{Fin}\,n$
(line 1554). -/
def higherFibre {m n : ℕ} {L : Type*} (j : Fin m) (T : ArrayM m n L)
    (p : Fin (m - 1) → Fin n) : Fin n → L :=
  fun x ↦ T (insertCoord j x p)

@[simp, grind =] lemma higherFibre_apply {m n : ℕ} {L : Type*} (j : Fin m) (T : ArrayM m n L)
    (p : Fin (m - 1) → Fin n) (x : Fin n) :
    higherFibre j T p x = T (insertCoord j x p) := by rfl

lemma higherFibre_zero {m n : ℕ} {L : Type*} [Zero L] (j : Fin m) (p : Fin (m - 1) → Fin n) :
    higherFibre j (0 : ArrayM m n L) p = 0 := by rfl

lemma higherFibre_add {m n : ℕ} {L : Type*} [Add L] (j : Fin m) (T₁ T₂ : ArrayM m n L)
    (p : Fin (m - 1) → Fin n) :
    higherFibre j (T₁ + T₂) p = higherFibre j T₁ p + higherFibre j T₂ p := by rfl

lemma higherFibre_neg {m n : ℕ} {L : Type*} [Neg L] (j : Fin m) (T : ArrayM m n L)
    (p : Fin (m - 1) → Fin n) :
    higherFibre j (-T) p = -higherFibre j T p := by rfl

lemma higherFibre_sub {m n : ℕ} {L : Type*} [Sub L] (j : Fin m) (T₁ T₂ : ArrayM m n L)
    (p : Fin (m - 1) → Fin n) :
    higherFibre j (T₁ - T₂) p = higherFibre j T₁ p - higherFibre j T₂ p := by rfl

lemma vecRankWeight_higherFibre_le_higherSliceWeight {m n : ℕ} [FiniteDimensional F L]
    (j : Fin m) (T : ArrayM m n L) (p : Fin (m - 1) → Fin n) :
    vecRankWeight F (higherFibre j T p) ≤ higherSliceWeight j F T := by
  rw [vecRankWeight_def, higherSliceWeight_def]
  have hmap : Submodule.span F (Set.range (higherFibre j T p)) =
      (higherSliceSpace j F T).map (LinearMap.proj p) := by
    rw [higherSliceSpace_def, Submodule.map_span]
    refine congr_arg (Submodule.span F) ?_
    ext z; simp only [Set.mem_range, Set.mem_image]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨higherSlice j T x, ⟨x, rfl⟩, hx⟩,
      fun ⟨_, ⟨x, rfl⟩, hx⟩ ↦ ⟨x, hx⟩⟩
  rw [hmap]
  exact Submodule.finrank_map_le _ _

lemma vecRankWeight_higherFibre_le_higherFibreWeight {m n : ℕ} [FiniteDimensional F L]
    (j : Fin m) (T : ArrayM m n L) (p : Fin (m - 1) → Fin n) :
    vecRankWeight F (higherFibre j T p) ≤ higherFibreWeight F T := by
  rw [vecRankWeight_def, higherFibreWeight_def, higherEntrySpan_def]
  refine Submodule.finrank_mono (Submodule.span_mono ?_)
  rintro _ ⟨x, rfl⟩
  exact ⟨insertCoord j x p, rfl⟩

variable (F) in
/-- Higher-order tensor-rank distance
$d_{\mathrm{trank}}(T_1, T_2) = \mathrm{trank}_F(T_1 - T_2)$. -/
noncomputable def higherTensorRankDist {m n : ℕ} (T₁ T₂ : ArrayM m n L) : ℕ :=
  arrayTensorRank F (T₁ - T₂)

variable (F) in
/-- Minimum tensor-rank distance $d_{\mathrm{trank}}(\mathcal{C})$ of a higher-order tensor code
$\mathcal{C} \le L^{n^{\times m}}$. -/
noncomputable def minHigherTensorRankDist {m n : ℕ} (C : Submodule L (ArrayM m n L)) : ℕ :=
  sInf {d : ℕ | ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ higherTensorRankDist F A B = d}

theorem minHigherTensorRankDist_def {m n : ℕ} (C : Submodule L (ArrayM m n L)) :
    minHigherTensorRankDist F C =
      sInf {d : ℕ | ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ higherTensorRankDist F A B = d} := by rfl

lemma le_minHigherTensorRankDist_iff {m n : ℕ} (C : Submodule L (ArrayM m n L))
    (hC : ∃ A ∈ C, A ≠ 0) (d : ℕ) :
    d ≤ minHigherTensorRankDist F C ↔ ∀ A ∈ C, A ≠ 0 → d ≤ arrayTensorRank F A := by
  rcases hC with ⟨A₀, hA₀, hA₀_ne⟩
  have hne : {k : ℕ | ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ higherTensorRankDist F A B = k}.Nonempty :=
    ⟨higherTensorRankDist F A₀ 0, A₀, hA₀, 0, C.zero_mem, hA₀_ne, rfl⟩
  rw [minHigherTensorRankDist_def, le_csInf_iff' hne]
  constructor
  · intro h A hA hAne
    exact h (arrayTensorRank F A)
      ⟨A, hA, 0, C.zero_mem, hAne, by simp [higherTensorRankDist]⟩
  · intro h _ ⟨A, hA, B, hB, hAB, hd⟩
    rw [← hd]
    simpa [higherTensorRankDist] using h (A - B) (C.sub_mem hA hB) (sub_ne_zero.mpr hAB)

lemma minHigherTensorRankDist_le_of_mem {m n : ℕ} (C : Submodule L (ArrayM m n L))
    {A : ArrayM m n L} (hA : A ∈ C) (hAne : A ≠ 0) :
    minHigherTensorRankDist F C ≤ arrayTensorRank F A :=
  Nat.sInf_le ⟨A, hA, 0, C.zero_mem, hAne, by simp [higherTensorRankDist]⟩

/-- Support projection $\mathcal{S}^{\hat{j}} = \{(s_1, \dots, s_{j-1}, s_{j+1}, \dots, s_m) \mid
s \in \mathcal{S}\}$ (Proposition 6.1, line 1559). -/
def omitCoordSupport {m n : ℕ} (j : Fin m) (S : Finset (Fin m → Fin n)) :
    Finset (Fin (m - 1) → Fin n) :=
  S.image (deleteCoord j)

@[simp, grind =] lemma mem_omitCoordSupport {m n : ℕ} (j : Fin m) (S : Finset (Fin m → Fin n))
    (p : Fin (m - 1) → Fin n) :
    p ∈ omitCoordSupport j S ↔ ∃ s ∈ S, deleteCoord j s = p := Finset.mem_image

lemma omitCoordSupport_nonempty {m n : ℕ} (j : Fin m) {S : Finset (Fin m → Fin n)}
    (hS : S.Nonempty) : (omitCoordSupport j S).Nonempty :=
  hS.image (deleteCoord j)

/-- **Proposition 6.1 (part 1, line 1559)**: Any $j$-slice of a codeword
$C \in \mathcal{C}_\alpha(\mathcal{S})$ belongs to $\mathcal{C}_\alpha(\mathcal{S}^{\hat{j}})$. -/
theorem higherSlice_mem_evalMultiRothCode {m n : ℕ} [NeZero n] [Fintype F]
    (α : Module.Basis (Fin n) F L) (j : Fin m) (S : Finset (Fin m → Fin n)) {C : ArrayM m n L}
    (hC : C ∈ evalMultiRothCode α S) (x : Fin n) :
    higherSlice j C x ∈ evalMultiRothCode α (omitCoordSupport j S) := by
  classical
  rw [evalMultiRothCode_eq_map_isoI2Higher, Submodule.mem_map] at hC
  obtain ⟨K, hK, hKC⟩ := hC
  let K' : ArrayM (m - 1) n L := fun r' ↦
    ∑ ℓ : Fin n, K (insertCoord j ℓ r') * α x ^ (Fintype.card F ^ ℓ.val)
  have hK' : K' ∈ supportedArraySubmodule L (omitCoordSupport j S) := by
    rw [mem_supportedArraySubmodule] at hK ⊢
    intro r'' hr''
    refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
    have hnot : insertCoord j ℓ r'' ∉ S := fun hs ↦
      hr'' ((mem_omitCoordSupport j S r'').mpr ⟨insertCoord j ℓ r'', hs, by simp⟩)
    rw [hK _ hnot, zero_mul]
  have heq : isoI2Higher α K' = higherSlice j C x := by
    rw [← hKC]
    ext p
    change _ = higherSlice j (isoI2Higher α K) x p
    rw [higherSlice_apply, isoI2Higher_apply, isoI2Higher_apply, fintype_sum_insertCoord j]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r'' _ ↦ ?_
    simp_rw [K', Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [prod_insertCoord j x p (fun k a ↦ α a ^ (Fintype.card F ^ (insertCoord j ℓ r'' k).val)),
      insertCoord_self]
    have hprod : (∏ a : Fin (m - 1),
          α (p a) ^ (Fintype.card F ^ (insertCoord j ℓ r'' (skipCoord j a)).val)) =
        ∏ a : Fin (m - 1), α (p a) ^ (Fintype.card F ^ (r'' a).val) :=
      Finset.prod_congr rfl fun a _ ↦ by rw [insertCoord_skipCoord]
    rw [hprod]; ring
  rw [evalMultiRothCode_eq_map_isoI2Higher, Submodule.mem_map]
  exact ⟨K', hK', heq⟩

/-- **Proposition 6.1 (part 2, line 1567)**: Every $j$-slice has tensor-rank at most the
tensor-rank of the ambient array: $\mathrm{trank}_F(T[:, \dots, x, \dots, :]) \le
\mathrm{trank}_F(T)$. -/
theorem arrayTensorRank_higherSlice_le {m n : ℕ} (j : Fin m) (T : ArrayM m n L) (x : Fin n) :
    arrayTensorRank F (higherSlice j T x) ≤ arrayTensorRank F T := by
  have hT := (hasArrayTensorRankLe_iff F T _).mp (hasArrayTensorRankLe_arrayTensorRank (F := F) T)
  rcases hT with ⟨u, γ, hT⟩
  refine arrayTensorRank_le_of_hasArrayTensorRankLe
    ((hasArrayTensorRankLe_iff F _ _).mpr
      ⟨fun r a ↦ u r (skipCoord j a), fun r ↦ u r j x • γ r, ?_⟩)
  ext p
  rw [higherSlice_apply]
  have hTp : T (insertCoord j x p) =
      ∑ r : Fin (arrayTensorRank F T), (∏ k : Fin m, u r k (insertCoord j x p k)) • γ r := by
    simpa using congr_fun hT (insertCoord j x p)
  rw [hTp]
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [prod_insertCoord j x p (fun k a ↦ u r k a), smul_smul, mul_comm]

/-- **Proposition 6.1 (part 3, line 1560)**: For any non-empty $\mathcal{S} \subseteq
\llbracket 0, n-1\rrbracket^m$ and $j \in \mathrm{Fin}\,m$,
$d_{\mathrm{trank}}(\mathcal{C}_\alpha(\mathcal{S}^{\hat{j}})) \le
d_{\mathrm{trank}}(\mathcal{C}_\alpha(\mathcal{S}))$. -/
theorem minHigherTensorRankDist_omitCoordSupport_le {m n : ℕ} [NeZero n] [Fintype F]
    (α : Module.Basis (Fin n) F L) (j : Fin m) {S : Finset (Fin m → Fin n)} (hS : S.Nonempty) :
    minHigherTensorRankDist F (evalMultiRothCode α (omitCoordSupport j S)) ≤
      minHigherTensorRankDist F (evalMultiRothCode α S) := by
  rw [le_minHigherTensorRankDist_iff (evalMultiRothCode α S)
    (exists_ne_zero_mem_evalMultiRothCode α hS)]
  intro C hC hCne
  obtain ⟨i, hi⟩ : ∃ i : Fin m → Fin n, C i ≠ 0 := by
    by_contra h; push Not at h; exact hCne (funext h)
  have hslice_mem := higherSlice_mem_evalMultiRothCode α j S hC (i j)
  have hslice_ne : higherSlice j C (i j) ≠ 0 := fun h0 ↦ by
    have := congr_fun h0 (deleteCoord j i)
    simp only [higherSlice_apply, insertCoord_deleteCoord, Pi.zero_apply] at this
    exact hi this
  exact le_trans (minHigherTensorRankDist_le_of_mem _ hslice_mem hslice_ne)
    (arrayTensorRank_higherSlice_le j C (i j))

end SliceAndFibreProps

end WeightsAndProp6_1

end HigherWeightsSlicesFibres

/-! ### Subsection 6.1: Fibre-Wise Decoders $5^{[j]}$, 6, and Proposition 6.3 -/

section HigherFibreWiseDecoding

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

/-- Maximum $j$-th coordinate $\max(\pi_j(\mathcal{S}))$. -/
def higherMaxProj {m n : ℕ} (j : Fin m) (S : Finset (Fin m → Fin n)) : ℕ :=
  S.sup (fun s ↦ (s j).val)

lemma higherMaxProj_def {m n : ℕ} (j : Fin m) (S : Finset (Fin m → Fin n)) :
    higherMaxProj j S = S.sup (fun s ↦ (s j).val) := by rfl

lemma coord_le_higherMaxProj {m n : ℕ} {j : Fin m} {S : Finset (Fin m → Fin n)}
    {s : Fin m → Fin n} (hs : s ∈ S) : (s j).val ≤ higherMaxProj j S :=
  Finset.le_sup (f := fun t : Fin m → Fin n ↦ (t j).val) hs

lemma higherMaxProj_lt {m n : ℕ} [NeZero n] (j : Fin m) (S : Finset (Fin m → Fin n)) :
    higherMaxProj j S < n := by
  rw [higherMaxProj_def, Finset.sup_lt_iff (NeZero.pos n)]
  intro s _
  exact (s j).isLt

omit [Field F] [Algebra F L] in
private lemma gabidulinCode_mono {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (α : Fin n → L) :
    gabidulinCode F k₁ α ≤ gabidulinCode F k₂ α := by
  intro c hc
  rw [mem_gabidulinCode] at hc ⊢
  rcases hc with ⟨v, hv⟩
  refine ⟨fun ℓ ↦ if h : ℓ.1 < k₁ then v ⟨ℓ.1, h⟩ else 0, fun j ↦ ?_⟩
  rw [evalLinearized_apply, ← hv j, evalLinearized_apply]
  have hsplit : (∑ ℓ : Fin k₂, (if h : ℓ.1 < k₁ then v ⟨ℓ.1, h⟩ else 0) *
      α j ^ (Fintype.card F ^ ℓ.val)) =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin k₂ ↦ ℓ.1 < k₁),
        (if h : ℓ.1 < k₁ then v ⟨ℓ.1, h⟩ else 0) * α j ^ (Fintype.card F ^ ℓ.val) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun ℓ _ hnot ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    simp [hnot]
  rw [hsplit]
  symm
  refine Finset.sum_bij (fun ℓ _ ↦ ⟨ℓ.1, lt_of_lt_of_le ℓ.isLt hk⟩)
    (fun ℓ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ℓ.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun ℓ hℓ ↦ ⟨⟨ℓ.1, (Finset.mem_filter.mp hℓ).2⟩, Finset.mem_univ _, rfl⟩)
    (fun ℓ _ ↦ by
      split_ifs with h
      · rfl
      · exact False.elim (h ℓ.isLt))

/-- **Subsection 6.1 (line 1576)**: Every $j$-fibre of $C \in \mathcal{C}_\alpha(\mathcal{S})$
belongs to $\mathscr{G}_{\max(\pi_j(\mathcal{S})) + 1}(\alpha)$. -/
theorem higherFibre_mem_gabidulinCode_of_mem_evalMultiRothCode {m n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (j : Fin m) (S : Finset (Fin m → Fin n))
    {C : ArrayM m n L} (hC : C ∈ evalMultiRothCode α S) (p : Fin (m - 1) → Fin n) :
    higherFibre j C p ∈ gabidulinCode F (higherMaxProj j S + 1) α := by
  rw [evalMultiRothCode_eq_map_isoI2Higher, Submodule.mem_map] at hC
  obtain ⟨K, hK, hKC⟩ := hC
  rw [mem_supportedArraySubmodule] at hK
  rw [mem_gabidulinCode]
  let W : Fin n → L := fun ℓ ↦ ∑ r' : Fin (m - 1) → Fin n,
    K (insertCoord j ℓ r') * ∏ a : Fin (m - 1), α (p a) ^ (Fintype.card F ^ (r' a).val)
  have hmax_lt : higherMaxProj j S + 1 ≤ n := Nat.succ_le_of_lt (higherMaxProj_lt j S)
  refine ⟨fun ℓ : Fin (higherMaxProj j S + 1) ↦ W ⟨ℓ.1, lt_of_lt_of_le ℓ.isLt hmax_lt⟩, fun x ↦ ?_⟩
  rw [evalLinearized_apply, ← hKC]
  change _ = higherFibre j (isoI2Higher α K) p x
  rw [higherFibre_apply, isoI2Higher_apply, fintype_sum_insertCoord j]
  have hreorg :
      (∑ ℓ : Fin n, ∑ r' : Fin (m - 1) → Fin n,
        K (insertCoord j ℓ r') *
          ∏ k : Fin m, α (insertCoord j x p k) ^ (Fintype.card F ^ (insertCoord j ℓ r' k).val)) =
      ∑ ℓ : Fin n, W ℓ * α x ^ (Fintype.card F ^ ℓ.val) := by
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp only [W, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r' _ ↦ ?_
    rw [prod_insertCoord j x p (fun k a ↦ α a ^ (Fintype.card F ^ (insertCoord j ℓ r' k).val)),
      insertCoord_self]
    have hprod : (∏ a : Fin (m - 1),
        α (p a) ^ (Fintype.card F ^ (insertCoord j ℓ r' (skipCoord j a)).val)) =
        ∏ a : Fin (m - 1), α (p a) ^ (Fintype.card F ^ (r' a).val) :=
      Finset.prod_congr rfl fun a _ ↦ by rw [insertCoord_skipCoord]
    rw [hprod]; ring
  rw [hreorg]
  have hsplit : (∑ ℓ : Fin n, W ℓ * α x ^ (Fintype.card F ^ ℓ.val)) =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin n ↦ ℓ.1 < higherMaxProj j S + 1),
        W ℓ * α x ^ (Fintype.card F ^ ℓ.val) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun ℓ _ hnot ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    have hW0 : W ℓ = 0 := by
      refine Finset.sum_eq_zero fun r' _ ↦ ?_
      have hnotS : insertCoord j ℓ r' ∉ S := fun hs ↦ by
        have hle := coord_le_higherMaxProj hs (j := j)
        rw [insertCoord_self] at hle
        omega
      rw [hK _ hnotS, zero_mul]
    rw [hW0, zero_mul]
  rw [hsplit]
  symm
  refine Finset.sum_bij (fun (ℓ : Fin n) hℓ ↦ ⟨ℓ.1, (Finset.mem_filter.mp hℓ).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun ℓ _ ↦ ⟨⟨ℓ.1, lt_of_lt_of_le ℓ.isLt hmax_lt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ℓ.isLt⟩, rfl⟩)
    (fun ℓ _ ↦ rfl)

/-- Rectangular box support $\prod_{j=1}^m \llbracket 0, \mu_j \rrbracket \subseteq
\mathrm{Fin}\,m \to \mathrm{Fin}\,n$ (line 1576). -/
def boxSupport {m n : ℕ} (μ : Fin m → ℕ) : Finset (Fin m → Fin n) :=
  Fintype.piFinset fun j ↦ finIic (μ j)

theorem boxSupport_def {m n : ℕ} (μ : Fin m → ℕ) :
    boxSupport (n := n) μ = Fintype.piFinset fun j ↦ finIic (μ j) := by rfl

@[simp, grind =] lemma mem_boxSupport {m n : ℕ} (μ : Fin m → ℕ) (r : Fin m → Fin n) :
    r ∈ boxSupport μ ↔ ∀ j : Fin m, (r j).val ≤ μ j := by
  simp [boxSupport]

lemma card_boxSupport {m n : ℕ} {μ : Fin m → ℕ} (hμ : ∀ j, μ j < n) :
    (boxSupport (n := n) μ).card = ∏ j : Fin m, (μ j + 1) := by
  rw [boxSupport_def, Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun j _ ↦ card_finIic (hμ j)

lemma higherMaxProj_boxSupport_le {m n : ℕ} (j : Fin m) (μ : Fin m → ℕ) :
    higherMaxProj j (boxSupport (n := n) μ) ≤ μ j := by
  rw [higherMaxProj_def, Finset.sup_le_iff]
  intro s hs
  exact (mem_boxSupport μ s).mp hs j

lemma higherMaxProj_boxSupport {m n : ℕ} {μ : Fin m → ℕ} (hμ : ∀ j, μ j < n) (j : Fin m) :
    higherMaxProj j (boxSupport (n := n) μ) = μ j := by
  refine le_antisymm (higherMaxProj_boxSupport_le j μ) ?_
  let s₀ : Fin m → Fin n := fun k ↦ ⟨μ k, hμ k⟩
  have hs₀ : s₀ ∈ boxSupport μ := (mem_boxSupport μ s₀).mpr fun _ ↦ le_rfl
  exact coord_le_higherMaxProj hs₀

/-- Product-code characterization (line 1576): for $\forall j, \mu_j < n$, an array $C$ belongs
to $\mathcal{C}_\alpha(\prod_{j=1}^m \llbracket 0, \mu_j \rrbracket)$ if and only if every
$j$-fibre belongs to $\mathscr{G}_{\mu_j + 1}(\alpha)$ for all $j \in \mathrm{Fin}\,m$. -/
theorem mem_evalMultiRothCode_box_iff {m n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    {μ : Fin m → ℕ} (hμ : ∀ j, μ j < n) (C : ArrayM m n L) :
    C ∈ evalMultiRothCode α (boxSupport μ) ↔
      ∀ (j : Fin m) (p : Fin (m - 1) → Fin n), higherFibre j C p ∈ gabidulinCode F (μ j + 1) α := by
  constructor
  · intro hC j p
    simpa [higherMaxProj_boxSupport hμ j] using
      higherFibre_mem_gabidulinCode_of_mem_evalMultiRothCode α j (boxSupport μ) hC p
  · intro hfib
    rw [mem_evalMultiRothCode_iff_symm_isoI2Higher]
    intro r hr
    rw [mem_boxSupport] at hr
    push Not at hr
    rcases hr with ⟨j, hj⟩
    rw [isoI2Higher_symm_apply, fintype_sum_insertCoord j]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hfactor :
        (∑ x : Fin n, C (insertCoord j x p) *
          ∏ k : Fin m, (dualBasis α (insertCoord j x p k)) ^ (Fintype.card F ^ (r k).val)) =
        (∏ a : Fin (m - 1),
          (dualBasis α (p a)) ^ (Fintype.card F ^ (r (skipCoord j a)).val)) *
          ∑ x : Fin n, higherFibre j C p x *
            (dualBasis α x) ^ (Fintype.card F ^ (r j).val) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [prod_insertCoord j x p (fun k a ↦ (dualBasis α a) ^ (Fintype.card F ^ (r k).val))]
      simp only [higherFibre_apply]
      ring
    rw [hfactor]
    have hzero : (∑ x : Fin n,
        higherFibre j C p x * (dualBasis α x) ^ (Fintype.card F ^ (r j).val)) = 0 := by
      obtain ⟨v, hv⟩ := (mem_gabidulinCode (μ j + 1) α _).mp (hfib j p)
      simp_rw [← hv, evalLinearized_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
      have hsum :
          (∑ x : Fin n, v ℓ * α x ^ (Fintype.card F ^ ℓ.val) *
            (dualBasis α x) ^ (Fintype.card F ^ (r j).val)) =
          v ℓ * ∑ x : Fin n, α x ^ (Fintype.card F ^ ℓ.val) *
            (dualBasis α x) ^ (Fintype.card F ^ (r j).val) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hsum, sum_mooreMatrix_mul_dualBasis α ⟨ℓ.val, lt_of_lt_of_le ℓ.isLt (hμ j)⟩ (r j)]
      have hne : (⟨ℓ.val, lt_of_lt_of_le ℓ.isLt (hμ j)⟩ : Fin n) ≠ r j := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [hne]
    rw [hzero, mul_zero]

private lemma mem_evalMultiRothCode_pi_prod {m n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    {μ : Fin m → ℕ} (hμ : ∀ j, μ j < n) (u : ∀ j : Fin m, gabidulinCode F (μ j + 1) α) :
    (fun i : Fin m → Fin n ↦ ∏ j : Fin m, (u j).1 (i j)) ∈ evalMultiRothCode α (boxSupport μ) := by
  rw [mem_evalMultiRothCode_box_iff α hμ]
  intro j p
  have hfib : higherFibre j (fun i : Fin m → Fin n ↦ ∏ k : Fin m, (u k).1 (i k)) p =
      (∏ a : Fin (m - 1), (u (skipCoord j a)).1 (p a)) • (u j).1 := by
    ext x
    rw [higherFibre_apply, Pi.smul_apply, smul_eq_mul,
      prod_insertCoord j x p (fun k a ↦ (u k).1 a)]
    ring
  rw [hfib]
  exact Submodule.smul_mem _ _ (u j).2

private noncomputable def piTensorToEvalMultiRothCode {m n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) {μ : Fin m → ℕ} (hμ : ∀ j, μ j < n) :
    (⨂[L] j : Fin m, gabidulinCode F (μ j + 1) α) →ₗ[L]
      evalMultiRothCode α (boxSupport μ) :=
  PiTensorProduct.lift
    { toFun := fun u ↦ ⟨fun i ↦ ∏ j : Fin m, (u j).1 (i j),
        mem_evalMultiRothCode_pi_prod α hμ u⟩
      map_update_add' := fun u j v w ↦ by
        classical
        ext i
        simp only [Submodule.coe_add, Pi.add_apply]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          Function.update_self, Function.update_self, Function.update_self,
          Submodule.coe_add, Pi.add_apply]
        have h1 : ∏ k ∈ Finset.univ.erase j, (Function.update u j (v + w) k).1 (i k) =
            ∏ k ∈ Finset.univ.erase j, (u k).1 (i k) :=
          Finset.prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        have h2 : ∏ k ∈ Finset.univ.erase j, (Function.update u j v k).1 (i k) =
            ∏ k ∈ Finset.univ.erase j, (u k).1 (i k) :=
          Finset.prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        have h3 : ∏ k ∈ Finset.univ.erase j, (Function.update u j w k).1 (i k) =
            ∏ k ∈ Finset.univ.erase j, (u k).1 (i k) :=
          Finset.prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        rw [h1, h2, h3, add_mul]
      map_update_smul' := fun u j c v ↦ by
        classical
        ext i
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          Function.update_self, Function.update_self, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
        have h1 : ∏ k ∈ Finset.univ.erase j, (Function.update u j (c • v) k).1 (i k) =
            ∏ k ∈ Finset.univ.erase j, (u k).1 (i k) :=
          Finset.prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        have h2 : ∏ k ∈ Finset.univ.erase j, (Function.update u j v k).1 (i k) =
            ∏ k ∈ Finset.univ.erase j, (u k).1 (i k) :=
          Finset.prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        rw [h1, h2, mul_assoc] }

private lemma piTensorToEvalMultiRothCode_tprod {m n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) {μ : Fin m → ℕ} (hμ : ∀ j, μ j < n)
    (u : ∀ j : Fin m, gabidulinCode F (μ j + 1) α) :
    (piTensorToEvalMultiRothCode α hμ (⨂ₜ[L] j, u j) : ArrayM m n L) =
      fun i ↦ ∏ j : Fin m, (u j).1 (i j) := by
  rw [piTensorToEvalMultiRothCode, PiTensorProduct.lift.tprod]
  rfl

private lemma piTensorToEvalMultiRothCode_bijective {m n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) {μ : Fin m → ℕ} (hμ : ∀ j, μ j < n) :
    Function.Bijective (piTensorToEvalMultiRothCode α hμ) := by
  classical
  have _ : ∀ j : Fin m, Module.Finite L (gabidulinCode F (μ j + 1) α) := fun _ ↦ inferInstance
  have _ : Module.Finite L (⨂[L] j : Fin m, gabidulinCode F (μ j + 1) α) :=
    Module.Finite.of_basis
      (Basis.piTensorProduct fun j : Fin m ↦ Module.finBasis L (gabidulinCode F (μ j + 1) α))
  have hdim : Module.finrank L (⨂[L] j : Fin m, gabidulinCode F (μ j + 1) α) =
      Module.finrank L (evalMultiRothCode α (boxSupport μ)) := by
    rw [PiTensorProduct.finrank_piTensorProduct, finrank_evalMultiRothCode, card_boxSupport hμ]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact finrank_gabidulinCode (Nat.succ_le_of_lt (hμ j)) α
  have hsurj : Function.Surjective (piTensorToEvalMultiRothCode α hμ) := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    rintro ⟨C, hC⟩ _
    rw [evalMultiRothCode_eq_map_isoI2Higher, Submodule.mem_map] at hC
    rcases hC with ⟨K, hK, hKC⟩
    rw [mem_supportedArraySubmodule] at hK
    have hKsum : K = ∑ r ∈ boxSupport μ, K r • Pi.single (M := fun _ ↦ L) r 1 := by
      ext r'
      rw [Finset.sum_apply]
      by_cases hr' : r' ∈ boxSupport μ
      · rw [Finset.sum_eq_single r']
        · simp
        · intro r _ hne
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [Pi.single_eq_of_ne hne.symm, mul_zero]
        · intro hnot; exact (hnot hr').elim
      · rw [hK r' hr']
        symm
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hne : r' ≠ r := fun h ↦ hr' (h ▸ hr)
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [Pi.single_eq_of_ne hne, mul_zero]
    have hterm : ∀ r ∈ boxSupport μ,
        ∃ z : ⨂[L] j : Fin m, gabidulinCode F (μ j + 1) α,
          (piTensorToEvalMultiRothCode α hμ z : ArrayM m n L) =
            isoI2Higher α (Pi.single (M := fun _ ↦ L) r 1) := by
      intro r hr
      rw [mem_boxSupport] at hr
      let u : ∀ j : Fin m, gabidulinCode F (μ j + 1) α := fun j ↦
        ⟨gabidulinEncodeLinearMap (F := F) (μ j + 1) α
          (Pi.single ⟨(r j).val, Nat.lt_succ_of_le (hr j)⟩ 1), LinearMap.mem_range_self _ _⟩
      refine ⟨⨂ₜ[L] j, u j, ?_⟩
      ext i
      rw [piTensorToEvalMultiRothCode_tprod, isoI2Higher_apply]
      have hu : ∀ j : Fin m, (u j).1 (i j) = α (i j) ^ (Fintype.card F ^ (r j).val) := fun j ↦ by
        simp only [u, gabidulinEncodeLinearMap_apply, evalLinearized_apply]
        rw [Finset.sum_eq_single ⟨(r j).val, Nat.lt_succ_of_le (hr j)⟩]
        · simp
        · intro b _ hb; simp [Pi.single_eq_of_ne hb]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      simp_rw [hu]
      symm
      rw [Finset.sum_eq_single r]
      · simp
      · intro r' _ hne
        rw [Pi.single_eq_of_ne hne, zero_mul]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    choose z hz using fun r : ↥(boxSupport μ) ↦ hterm r.1 r.2
    refine ⟨∑ r : ↥(boxSupport μ), K r.1 • z r, ?_⟩
    apply Subtype.ext
    change (piTensorToEvalMultiRothCode α hμ _ : ArrayM m n L) = C
    rw [← hKC]
    change _ = isoI2Higher α K
    rw [map_sum, Submodule.coe_sum]
    conv_rhs => rw [hKsum, map_sum, ← Finset.sum_coe_sort (boxSupport μ)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_smul, SetLike.val_smul, hz r, map_smul]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := piTensorToEvalMultiRothCode α hμ)).mpr hsurj, hsurj⟩

/-- **Subsection 6.1 (line 1576)**: For $\forall j, \mu_j < n$, canonical $L$-linear isomorphism
$\mathcal{C}_\alpha\left(\prod_{j=1}^m \llbracket 0, \mu_j \rrbracket\right) \simeqₗ[L]
\bigotimes_{j=1}^m \mathscr{G}_{\mu_j + 1}(\alpha)$ constructed via `PiTensorProduct.lift`. -/
noncomputable def evalMultiRothCodeBoxEquivPiTensor {m n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) {μ : Fin m → ℕ} (hμ : ∀ j, μ j < n) :
    evalMultiRothCode α (boxSupport μ) ≃ₗ[L] (⨂[L] j : Fin m, gabidulinCode F (μ j + 1) α) :=
  (LinearEquiv.ofBijective (piTensorToEvalMultiRothCode α hμ)
    (piTensorToEvalMultiRothCode_bijective α hμ)).symm

@[simp] theorem evalMultiRothCodeBoxEquivPiTensor_symm_tprod {m n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) {μ : Fin m → ℕ} (hμ : ∀ j, μ j < n)
    (u : ∀ j : Fin m, gabidulinCode F (μ j + 1) α) :
    ((evalMultiRothCodeBoxEquivPiTensor α hμ).symm (⨂ₜ[L] j, u j) : ArrayM m n L) =
      fun i ↦ ∏ j : Fin m, (u j).1 (i j) := by
  rw [evalMultiRothCodeBoxEquivPiTensor, LinearEquiv.symm_symm]
  exact piTensorToEvalMultiRothCode_tprod α hμ u

/-- **Algorithm $5^{[j]}$ (`\label{alg:fibrewisegeneralonedirr}`, lines 1583–1588)**:
One-direction higher-order fibre-wise decoder applying `gabDec` at dimension $\mu_j + 1$ along
every $j$-fibre. -/
noncomputable def alg6HigherDirDec {m n : ℕ} (α : Module.Basis (Fin n) F L) (μ : Fin m → ℕ)
    (j : Fin m) (R : ArrayM m n L) : ArrayM m n L :=
  fun i ↦ gabDec (higherFibre j R (deleteCoord j i)) (μ j + 1) α (i j)

theorem alg6HigherDirDec_def {m n : ℕ} (α : Module.Basis (Fin n) F L) (μ : Fin m → ℕ)
    (j : Fin m) (R : ArrayM m n L) :
    alg6HigherDirDec α μ j R =
      fun i ↦ gabDec (higherFibre j R (deleteCoord j i)) (μ j + 1) α (i j) := by rfl

@[simp] lemma alg6HigherDirDec_apply {m n : ℕ} (α : Module.Basis (Fin n) F L) (μ : Fin m → ℕ)
    (j : Fin m) (R : ArrayM m n L) (i : Fin m → Fin n) :
    alg6HigherDirDec α μ j R i =
      gabDec (higherFibre j R (deleteCoord j i)) (μ j + 1) α (i j) := by rfl

@[simp] lemma higherFibre_alg6HigherDirDec {m n : ℕ} (α : Module.Basis (Fin n) F L)
    (μ : Fin m → ℕ) (j : Fin m) (R : ArrayM m n L) (p : Fin (m - 1) → Fin n) :
    higherFibre j (alg6HigherDirDec α μ j R) p = gabDec (higherFibre j R p) (μ j + 1) α := by
  ext x
  simp [alg6HigherDirDec_apply]

theorem alg6HigherDirDec_eq_self {m n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (μ : Fin m → ℕ) (j : Fin m) {C : ArrayM m n L}
    (hC : C ∈ evalMultiRothCode α (boxSupport μ)) :
    alg6HigherDirDec α μ j C = C := by
  ext i
  have hfib : higherFibre j C (deleteCoord j i) ∈ gabidulinCode F (μ j + 1) α :=
    gabidulinCode_mono (Nat.succ_le_succ (higherMaxProj_boxSupport_le j μ)) α
      (higherFibre_mem_gabidulinCode_of_mem_evalMultiRothCode α j (boxSupport μ) hC _)
  rw [alg6HigherDirDec_apply, gabDec_eq_self hfib]
  simp [higherFibre_apply]

/-- **Equation (20) (`\label{eq:ordermfibrewisecriterion}`, line 1580)**:
Algorithm $5^{[j]}$ recovers $C \in \mathcal{C}_\alpha(\prod_k \llbracket 0, \mu_k \rrbracket)$
from $C + E$ whenever every $j$-fibre of $E$ has $F$-rank weight at most
$\lfloor \frac{n - \mu_j - 1}{2} \rfloor$. -/
theorem alg6HigherDirDec_add_eq {m n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (μ : Fin m → ℕ) (j : Fin m) {C E : ArrayM m n L}
    (hC : C ∈ evalMultiRothCode α (boxSupport μ))
    (hE : ∀ p : Fin (m - 1) → Fin n,
      vecRankWeight F (higherFibre j E p) ≤ (n - μ j - 1) / 2) :
    alg6HigherDirDec α μ j (C + E) = C := by
  ext i
  have hfib : higherFibre j C (deleteCoord j i) ∈ gabidulinCode F (μ j + 1) α :=
    gabidulinCode_mono (Nat.succ_le_succ (higherMaxProj_boxSupport_le j μ)) α
      (higherFibre_mem_gabidulinCode_of_mem_evalMultiRothCode α j (boxSupport μ) hC _)
  have he : vecRankWeight F (higherFibre j E (deleteCoord j i)) ≤ (n - (μ j + 1)) / 2 := by
    rw [← Nat.sub_sub]
    exact hE (deleteCoord j i)
  rw [alg6HigherDirDec_apply, higherFibre_add, gabDec_add_eq hfib he]
  simp [higherFibre_apply]

/-- Set $\mathcal{K}_{(j_1, \dots, j_t)}$ of errors correctable by successively applying
Algorithm $5^{[j_1]}, \dots, 5^{[j_t]}$ (Proposition 6.3, line 1594). -/
def correctableErrsSuccession {m n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (μ : Fin m → ℕ) (seq : List (Fin m)) : Set (ArrayM m n L) :=
  {E : ArrayM m n L | ∀ C ∈ evalMultiRothCode α (boxSupport μ),
    seq.foldl (fun acc j ↦ alg6HigherDirDec α μ j acc) (C + E) = C}

@[simp, grind =] lemma mem_correctableErrsSuccession {m n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (μ : Fin m → ℕ) (seq : List (Fin m)) (E : ArrayM m n L) :
    E ∈ correctableErrsSuccession α μ seq ↔
      ∀ C ∈ evalMultiRothCode α (boxSupport μ),
        seq.foldl (fun acc j ↦ alg6HigherDirDec α μ j acc) (C + E) = C := Iff.rfl

/-- **Proposition 6.3 (part 1, line 1597)**: $\mathcal{K}_{(j_1, \dots, j_t)} \subseteq
\mathcal{K}_{(j_1, \dots, j_t, j^*)}$. -/
theorem correctableErrsSuccession_subset_append_singleton {m n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (μ : Fin m → ℕ) (seq : List (Fin m)) (jStar : Fin m) :
    correctableErrsSuccession α μ seq ⊆ correctableErrsSuccession α μ (seq ++ [jStar]) := by
  intro E hE C hC
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hE C hC,
    alg6HigherDirDec_eq_self α μ jStar hC]

theorem correctableErrsSuccession_subset_append {m n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (μ : Fin m → ℕ) (seq₁ seq₂ : List (Fin m)) :
    correctableErrsSuccession α μ seq₁ ⊆ correctableErrsSuccession α μ (seq₁ ++ seq₂) := by
  induction seq₂ using List.reverseRecOn with
  | nil => simp
  | append_singleton ys y ih =>
    rw [← List.append_assoc]
    exact ih.trans (correctableErrsSuccession_subset_append_singleton α μ (seq₁ ++ ys) y)

/-- $j_1$-fibre of $T$ at fixed coordinate $j_2 \mapsto x_2$ and remaining coordinates $p$. -/
def fibreTwoFixed {m n : ℕ} {L : Type*} (j₁ j₂ : Fin m) (T : ArrayM m n L)
    (p : Fin m → Fin n) (x₂ : Fin n) : Fin n → L :=
  fun x₁ ↦ T (Function.update (Function.update p j₂ x₂) j₁ x₁)

lemma fibreTwoFixed_def {m n : ℕ} {L : Type*} (j₁ j₂ : Fin m) (T : ArrayM m n L)
    (p : Fin m → Fin n) (x₂ : Fin n) :
    fibreTwoFixed j₁ j₂ T p x₂ =
      fun x₁ ↦ T (Function.update (Function.update p j₂ x₂) j₁ x₁) := by rfl

/-- **Proposition 6.3 (part 2, Eq (21), lines 1598–1603)**:
If $j_1 \ne j_2$, $\mu_k < n$ for all $k$, and for every fixing of the remaining $m - 2$
coordinates there exists $I_{j_2} \subseteq \llbracket 0, n-1\rrbracket$ of cardinality
$\lceil \frac{n + \mu_{j_2} + 1}{2} \rceil = \lfloor \frac{n + \mu_{j_2} + 2}{2} \rfloor$
on which every $j_1$-fibre of $E$ has $F$-rank weight at most
$\lfloor \frac{n - \mu_{j_1} - 1}{2} \rfloor$, then $E \in \mathcal{K}_{(j_1, j_2)}$. -/
theorem mem_correctableErrsSuccession_two_of_exists_subset {m n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) {μ : Fin m → ℕ} (hμ : ∀ k, μ k < n)
    {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂) {E : ArrayM m n L}
    (hE : ∀ p : Fin m → Fin n, ∃ I : Finset (Fin n),
      I.card = (n + μ j₂ + 2) / 2 ∧
        ∀ x₂ ∈ I, vecRankWeight F (fibreTwoFixed j₁ j₂ E p x₂) ≤ (n - μ j₁ - 1) / 2) :
    E ∈ correctableErrsSuccession α μ [j₁, j₂] := by
  classical
  intro C hC
  simp only [List.foldl_cons, List.foldl_nil]
  let tildeC : ArrayM m n L := alg6HigherDirDec α μ j₁ (C + E)
  ext i
  rw [alg6HigherDirDec_apply]
  have hfibC : higherFibre j₂ C (deleteCoord j₂ i) ∈ gabidulinCode F (μ j₂ + 1) α :=
    (mem_evalMultiRothCode_box_iff α hμ C).mp hC j₂ (deleteCoord j₂ i)
  let p₀ : Fin m → Fin n := insertCoord j₂ 0 (deleteCoord j₂ i)
  obtain ⟨I, hIcard, hIrank⟩ := hE p₀
  have hham : hammingNorm
      (higherFibre j₂ tildeC (deleteCoord j₂ i) - higherFibre j₂ C (deleteCoord j₂ i)) ≤
      n - (n + μ j₂ + 2) / 2 := by
    rw [hammingNorm]
    have hsub : Finset.univ.filter (fun x₂ : Fin n ↦
        (higherFibre j₂ tildeC (deleteCoord j₂ i) -
          higherFibre j₂ C (deleteCoord j₂ i)) x₂ ≠ 0) ⊆ Finset.univ \ I := by
      intro x₂ hx₂
      rw [Finset.mem_filter] at hx₂
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hx₂I ↦ hx₂.2 ?_⟩
      let i₂ : Fin m → Fin n := insertCoord j₂ x₂ (deleteCoord j₂ i)
      have hi₂_eq : Function.update p₀ j₂ x₂ = i₂ := by
        ext k
        by_cases hk : k = j₂
        · subst hk; simp [i₂]
        · obtain ⟨a, rfl⟩ := exists_skipCoord_of_ne hk
          simp [p₀, i₂, Function.update_of_ne hk]
      have hfibE : higherFibre j₁ E (deleteCoord j₁ i₂) = fibreTwoFixed j₁ j₂ E p₀ x₂ := by
        ext x₁
        rw [higherFibre_apply, fibreTwoFixed_def, hi₂_eq, insertCoord_deleteCoord_update]
      have hfibC₁ : higherFibre j₁ C (deleteCoord j₁ i₂) ∈ gabidulinCode F (μ j₁ + 1) α :=
        (mem_evalMultiRothCode_box_iff α hμ C).mp hC j₁ (deleteCoord j₁ i₂)
      have he₁ : vecRankWeight F (higherFibre j₁ E (deleteCoord j₁ i₂)) ≤ (n - (μ j₁ + 1)) / 2 := by
        rw [hfibE, ← Nat.sub_sub]
        exact hIrank x₂ hx₂I
      have hdec := gabDec_add_eq hfibC₁ he₁
      have hval := congr_fun hdec (i₂ j₁)
      have htilde : higherFibre j₂ tildeC (deleteCoord j₂ i) x₂ = tildeC i₂ := rfl
      have hCval : higherFibre j₂ C (deleteCoord j₂ i) x₂ = C i₂ := rfl
      have ht2 : tildeC i₂ =
          gabDec (higherFibre j₁ (C + E) (deleteCoord j₁ i₂)) (μ j₁ + 1) α (i₂ j₁) := by
        simp [tildeC, alg6HigherDirDec_apply]
      rw [Pi.sub_apply, htilde, hCval, ht2, higherFibre_add, hval]
      simp [higherFibre_apply]
    calc (Finset.univ.filter _).card ≤ (Finset.univ \ I).card := Finset.card_le_card hsub
      _ = n - (n + μ j₂ + 2) / 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ,
            Fintype.card_fin, hIcard]
  have harith : n - (n + μ j₂ + 2) / 2 = (n - (μ j₂ + 1)) / 2 := by
    have := hμ j₂; omega
  have hrank : vecRankWeight F
      (higherFibre j₂ tildeC (deleteCoord j₂ i) - higherFibre j₂ C (deleteCoord j₂ i)) ≤
      (n - (μ j₂ + 1)) / 2 :=
    (vecRankWeight_le_hammingNorm _).trans (hham.trans_eq harith)
  have hsum : higherFibre j₂ tildeC (deleteCoord j₂ i) =
      higherFibre j₂ C (deleteCoord j₂ i) +
      (higherFibre j₂ tildeC (deleteCoord j₂ i) - higherFibre j₂ C (deleteCoord j₂ i)) := by abel
  have hdec := gabDec_add_eq hfibC hrank
  rw [← hsum] at hdec
  have hval := congr_fun hdec (i j₂)
  simpa [higherFibre_apply] using hval

/-- Min-max `sInf` form of **Proposition 6.3 (part 2, Eq (21))**. -/
theorem mem_correctableErrsSuccession_two_of_sInf_le {m n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) {μ : Fin m → ℕ} (hμ : ∀ k, μ k < n)
    {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂) {E : ArrayM m n L}
    (hE : ∀ p : Fin m → Fin n,
      sInf {w : ℕ | ∃ I : Finset (Fin n), I.card = (n + μ j₂ + 2) / 2 ∧
        I.sup (fun x₂ ↦ vecRankWeight F (fibreTwoFixed j₁ j₂ E p x₂)) = w} ≤
        (n - μ j₁ - 1) / 2) :
    E ∈ correctableErrsSuccession α μ [j₁, j₂] := by
  refine mem_correctableErrsSuccession_two_of_exists_subset α hμ hne fun p ↦ ?_
  have hκ : (n + μ j₂ + 2) / 2 ≤ (Finset.univ : Finset (Fin n)).card := by
    have := hμ j₂
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨I₀, _, hI₀⟩ := Finset.exists_subset_card_eq hκ
  have hne_set : {w : ℕ | ∃ I : Finset (Fin n), I.card = (n + μ j₂ + 2) / 2 ∧
      I.sup (fun x₂ ↦ vecRankWeight F (fibreTwoFixed j₁ j₂ E p x₂)) = w}.Nonempty :=
    ⟨I₀.sup (fun x₂ ↦ vecRankWeight F (fibreTwoFixed j₁ j₂ E p x₂)), I₀, hI₀, rfl⟩
  obtain ⟨I, hIcard, hIsup⟩ := Nat.sInf_mem hne_set
  have hp := hE p
  refine ⟨I, hIcard, fun x₂ hx₂ ↦ ?_⟩
  have hle : vecRankWeight F (fibreTwoFixed j₁ j₂ E p x₂) ≤
      I.sup (fun y ↦ vecRankWeight F (fibreTwoFixed j₁ j₂ E p y)) :=
    Finset.le_sup (f := fun y ↦ vecRankWeight F (fibreTwoFixed j₁ j₂ E p y)) hx₂
  omega

/-- **Algorithm 6 (`\label{alg:fibrewisegeneralmultidirr}`, lines 1610–1615)**:
Multi-directional fibre-wise decoder applying Algorithm $5^{[1]}, \dots, 5^{[m]}$ sequentially. -/
noncomputable def alg7HigherMultiDirDec {m n : ℕ} (α : Module.Basis (Fin n) F L)
    (μ : Fin m → ℕ) (R : ArrayM m n L) : ArrayM m n L :=
  (List.ofFn (fun j : Fin m ↦ j)).foldl (fun acc j ↦ alg6HigherDirDec α μ j acc) R

theorem alg7HigherMultiDirDec_def {m n : ℕ} (α : Module.Basis (Fin n) F L)
    (μ : Fin m → ℕ) (R : ArrayM m n L) :
    alg7HigherMultiDirDec α μ R =
      (List.ofFn (fun j : Fin m ↦ j)).foldl (fun acc j ↦ alg6HigherDirDec α μ j acc) R := by rfl

/-- Any error in $\mathcal{K}_{\mathrm{seq}}$ for a prefix `seq` of $[0, \dots, m - 1]$
(in particular $\mathcal{K}_{[0]}$ when $m \ge 1$, or $\mathcal{K}_{[0, 1]}$ when $m \ge 2$)
is corrected by Algorithm 6. -/
theorem correctableErrsSuccession_prefix_subset_alg7 {m n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (μ : Fin m → ℕ) {seq : List (Fin m)}
    (hpref : seq <+: List.ofFn (fun j : Fin m ↦ j)) :
    correctableErrsSuccession α μ seq ⊆
      {E : ArrayM m n L | ∀ C ∈ evalMultiRothCode α (boxSupport μ),
        alg7HigherMultiDirDec α μ (C + E) = C} := by
  rcases hpref with ⟨tail, htail⟩
  intro E hE C hC
  rw [alg7HigherMultiDirDec_def, ← htail]
  exact correctableErrsSuccession_subset_append α μ seq tail hE C hC

theorem alg7HigherMultiDirDec_eq_of_first_coord {m n : ℕ} [NeZero m] [NeZero n]
    (α : Module.Basis (Fin n) F L) (μ : Fin m → ℕ) {C E : ArrayM m n L}
    (hC : C ∈ evalMultiRothCode α (boxSupport μ))
    (hE : ∀ p : Fin (m - 1) → Fin n,
      vecRankWeight F (higherFibre 0 E p) ≤ (n - μ 0 - 1) / 2) :
    alg7HigherMultiDirDec α μ (C + E) = C := by
  have hpref : ([0] : List (Fin m)) <+: List.ofFn (fun j : Fin m ↦ j) := by
    have hm : m = (m - 1) + 1 := (Nat.sub_add_cancel (NeZero.pos m)).symm
    refine ⟨List.ofFn (fun j : Fin (m - 1) ↦ ⟨j.1 + 1, by omega⟩), ?_⟩
    apply List.ext_getElem
    · simp; omega
    · intro k hk1 hk2
      rcases k with _ | k
      · simp
      · simp only [List.cons_append, List.getElem_cons_succ, List.getElem_ofFn]
        ext; simp
  refine correctableErrsSuccession_prefix_subset_alg7 α μ hpref ?_ C hC
  intro C' hC'
  simpa using alg6HigherDirDec_add_eq α μ 0 hC' hE

end HigherFibreWiseDecoding

end Papers.arxiv_2604_16105
