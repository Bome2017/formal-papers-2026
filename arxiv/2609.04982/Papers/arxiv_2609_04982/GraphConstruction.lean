module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nelson Martins-Ferreira, "From Matrices to
   Morphisms II: Examples of Computational Categories in MATLAB and Octave", arXiv:2609.04982,
   https://arxiv.org/abs/2609.04982v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Real.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Images
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackCone
public import Mathlib.Order.PiLex
public import Papers.arxiv_2609_04982.IdxLimits
public import Papers.arxiv_2609_04982.MatrixCategories

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Image Factorizations and the Graph Construction

Formalizes Section 6.1 ("Image Factorizations") and Section 7 ("The Graph Construction") of Nelson
Martins-Ferreira, *From Matrices to Morphisms II: Examples of Computational Categories in MATLAB
and Octave* (`arXiv:2609.04982v1`, `matrix2morphismII.tex`, lines 1082–1151 and 1243–1422).

## Main declarations

* Section 6.1 (`Rows`): `rows_mono_iff_injective`, `rows_epi_iff_surjective`, `rowsImageObj`,
  `rowsImgQ`, `rowsImgSection`, `rowsImgMonoFactorisation`, `rowsImgIsImage`.
* Section 6.1 (`n → ℍ[ℝ]`): `quatToMatrix`, `matrixToQuat`, `quatImgCard`, `quatSortedRows`,
  `quatSortedImage`, `quatImgQ`, `quatImgR`, `quatImgMonoFactorisation`, `quatImgIsImage`.
* Section 7 (graph construction): `graphVertexCount`, `graphVertexMatrix`, `graphVertices`,
  `graphSource`, `graphRepEdge`, `graphSourceMonoFactorisation`, `graphSourceIsImage`,
  `graphTargetMask`, `graphEdgeCount`, `graphEdgeIncl`, `graphPartialTarget`,
  `graphPullbackTarget`, `graphPullbackCone`, `graphPullbackIsLimit`, `graphPullbackConeFintype`,
  `graphPullbackIsLimitFintype`, `graphSrcMap`, `graphTgtMap`, `graphSrcHom`, `graphTgtHom`,
  `graphAdjMatrix`, `graphAdjBool`, `graphCVal`, `graphEdgesMatrix`.
* Section 7 (3-cycle example): `cycle3Source`, `cycle3Target`, `cycle3_vertexCount`,
  `cycle3_vertices`, `cycle3_targetMask`, `cycle3_edgeCount`, `cycle3_edgeIncl`, `cycle3_srcMap`,
  `cycle3_tgtMap`, `cycle3_adjMatrix`.

## Source correspondence

`matrix2morphismII.tex`, Section 6.1 (lines 1082–1151) and
Section 7 (lines 1243–1422).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04982

open CategoryTheory CategoryTheory.Limits FintypeCat
open scoped Matrix Quaternion

universe u

/-! ### Section 6.1: Image Factorizations in `Rows` -/

section RowsImageFactorization
variable {α : Type u} [LinearOrder α]

/-- Monomorphisms in `RowsObj α` are precisely injective indexing vectors. -/
theorem rows_mono_iff_injective {A B : RowsObj α} (m : A ⟶ B) :
    Mono m ↔ Function.Injective m := by
  refine ⟨fun hm x y hxy => ?_,
    fun hinj => ⟨fun {_} _ _ hcomp => funext fun c => hinj (congrFun hcomp c)⟩⟩
  let C : RowsObj α := {
    m := 1, k := B.k, A := Matrix.of fun _ c => B.A (m x) c
    hLex := fun _ _ hij => absurd hij (by omega)
  }
  have hcomp : ((fun _ => x) : C ⟶ A) ≫ m = ((fun _ => y) : C ⟶ A) ≫ m := funext fun _ => hxy
  exact congrFun ((cancel_mono m).mp hcomp) 0

/-- Epimorphisms in `RowsObj α` (for nontrivial `α`) are precisely surjective indexing vectors. -/
theorem rows_epi_iff_surjective [Nontrivial α] {A B : RowsObj α} (e : A ⟶ B) :
    Epi e ↔ Function.Surjective e := by
  constructor
  · intro he y; by_contra hy
    obtain ⟨a, b, hab⟩ := exists_pair_ne α
    have hlt : min a b < max a b := by
      rcases lt_or_gt_of_ne hab with h | h
      · simp [min_eq_left h.le, max_eq_right h.le, h]
      · simp [min_eq_right h.le, max_eq_left h.le, h]
    let C : RowsObj α := {
      m := 2, k := 1, A := Matrix.of fun i _ => if i = 0 then min a b else max a b
      hLex := fun i j hij => by
        fin_cases i <;> fin_cases j
        all_goals first
          | exact absurd hij (by decide)
          | exact ⟨0, fun c hc => absurd hc (not_lt_of_ge (Fin.zero_le c)), by simpa using hlt⟩
    }
    let g₁ : B ⟶ C := fun _ => (0 : Fin 2)
    let g₂ : B ⟶ C := fun w => if w = y then (1 : Fin 2) else 0
    have hcomp : e ≫ g₁ = e ≫ g₂ := funext fun x => by
      have hne : e x ≠ y := fun h => hy ⟨x, h⟩
      simp [RowsObj.comp_apply, g₁, g₂, hne]
    have hEq := congrFun ((cancel_epi e).mp hcomp) y
    simp [g₁, g₂] at hEq
  · intro hsurj
    refine ⟨fun {_} _ _ hcomp => funext fun b => ?_⟩
    obtain ⟨a, rfl⟩ := hsurj b; exact congrFun hcomp a

/-- Canonical sorted image object `Q` of `f : A ⟶ B` in `RowsObj α` (`[Q, r, q] = unique(B(f, :),
'rows')`). Selecting rows of `B.A` at `findIdx` preserves strict lexicographical order. -/
@[expose] def rowsImageObj {A B : RowsObj α} (f : A ⟶ B) : RowsObj α where
  m := imgCount (idxMkHom f)
  k := B.k
  A := Matrix.of fun j c => B.A (findIdx (imgMask (idxMkHom f)) j) c
  hLex _ _ hij := B.hLex _ _ (findIdx_strictMono (imgMask (idxMkHom f)) hij)

/-- Canonical surjection `q : A ⟶ rowsImageObj f` from `[Q, r, q] = unique(B(f, :), 'rows')`. -/
def rowsImgQ {A B : RowsObj α} (f : A ⟶ B) : A ⟶ rowsImageObj f := idxMkFun (imgQ (idxMkHom f))

/-- Canonical section `r : rowsImageObj f ⟶ A` selecting the first representative per fibre. -/
def rowsImgSection {A B : RowsObj α} (f : A ⟶ B) : rowsImageObj f ⟶ A :=
  idxMkFun (imgSection (idxMkHom f))

/-- `rowsImgSection f ≫ f` is the strictly increasing index inclusion `findIdx`. -/
theorem rowsImgSection_comp_apply {A B : RowsObj α} (f : A ⟶ B) (j : Fin (rowsImageObj f).m) :
    (rowsImgSection f ≫ f) j = findIdx (imgMask (idxMkHom f)) j := by
  let j' : Fin (imgCount (idxMkHom f)) := j
  have h := congrArg (fun u => idxMkFun u j') (imgSection_comp_eq_findHom (idxMkHom f))
  rw [idxMkFun_comp, idxMkFun_idxMkHom, idxMkFun_findHom] at h; exact h

/-- Each row of `rowsImageObj f` equals the corresponding row `B.A (f (r j))` in the image. -/
theorem rowsImageObj_row {A B : RowsObj α} (f : A ⟶ B) (j : Fin (rowsImageObj f).m) :
    (rowsImageObj f).A j = B.A ((rowsImgSection f ≫ f) j) :=
  funext fun c => congrArg (fun idx => B.A idx c) (rowsImgSection_comp_apply f j).symm

/-- Section identity `rowsImgSection f ≫ rowsImgQ f = 𝟙 (rowsImageObj f)`. -/
theorem rowsImgSection_comp_rowsImgQ {A B : RowsObj α} (f : A ⟶ B) :
    rowsImgSection f ≫ rowsImgQ f = 𝟙 (rowsImageObj f) := by
  funext j
  let j' : Fin (imgCount (idxMkHom f)) := j
  have h := congrArg (fun u => idxMkFun u j') (imgSection_comp_imgQ (idxMkHom f))
  rw [idxMkFun_comp, idxMkFun_id] at h; exact h

theorem rowsImgQ_surjective {A B : RowsObj α} (f : A ⟶ B) : Function.Surjective (rowsImgQ f) :=
  fun j => ⟨rowsImgSection f j, congrFun (rowsImgSection_comp_rowsImgQ f) j⟩

/-- `rowsImgQ f` is a split epimorphism in `RowsObj α` with section `rowsImgSection f`. -/
def rowsImgQSplitEpi {A B : RowsObj α} (f : A ⟶ B) : SplitEpi (rowsImgQ f) where
  section_ := rowsImgSection f
  id := rowsImgSection_comp_rowsImgQ f

theorem rowsImgSection_comp_injective {A B : RowsObj α} (f : A ⟶ B) :
    Function.Injective (rowsImgSection f ≫ f) := fun _ _ hj => by
  rw [rowsImgSection_comp_apply, rowsImgSection_comp_apply] at hj
  exact findIdx_injective (imgMask (idxMkHom f)) hj

theorem mono_rowsImgSection_comp {A B : RowsObj α} (f : A ⟶ B) : Mono (rowsImgSection f ≫ f) :=
  (rows_mono_iff_injective _).mpr (rowsImgSection_comp_injective f)

/-- Image factorization identity `rowsImgQ f ≫ (rowsImgSection f ≫ f) = f`. -/
theorem rowsImgQ_comp_rowsImgSection_comp {A B : RowsObj α} (f : A ⟶ B) :
    rowsImgQ f ≫ (rowsImgSection f ≫ f) = f := by
  funext i
  have h := congrArg (fun u => idxMkFun u i) (imgQ_comp_imgSection_comp (idxMkHom f))
  rw [idxMkFun_comp, idxMkFun_comp, idxMkFun_idxMkHom, idxMkFun_idxMkHom] at h; exact h

/-- The rows of `rowsImageObj f` are precisely the distinct rows in the image of `f`. -/
theorem rowsImageObj_range {A B : RowsObj α} (f : A ⟶ B) :
    Set.range (rowsImageObj f).A = Set.range (RowsObj.rowAction f) := by
  ext row; constructor
  · rintro ⟨j, rfl⟩
    exact ⟨rowsImgSection f j, funext fun (c : Fin B.k) => by
      rw [RowsObj.rowAction_apply]; exact congrFun (rowsImageObj_row f j).symm c⟩
  · rintro ⟨i, rfl⟩
    exact ⟨rowsImgQ f i, funext fun (c : Fin B.k) => by
      rw [RowsObj.rowAction_apply]
      exact (congrFun (rowsImageObj_row f (rowsImgQ f i)) c).trans <|
        congrArg (fun idx => B.A idx c) (congrFun (rowsImgQ_comp_rowsImgSection_comp f) i)⟩

/-- Canonical `(split epimorphism)`–`monomorphism` factorization of `f` in `RowsObj α`. -/
@[expose] def rowsImgMonoFactorisation {A B : RowsObj α} (f : A ⟶ B) : MonoFactorisation f where
  I := rowsImageObj f
  m := rowsImgSection f ≫ f
  m_mono := mono_rowsImgSection_comp f
  e := rowsImgQ f
  fac := rowsImgQ_comp_rowsImgSection_comp f

/-- Universal property of `rowsImgMonoFactorisation f` as a categorical image in `RowsObj α`. -/
def rowsImgIsImage {A B : RowsObj α} (f : A ⟶ B) : IsImage (rowsImgMonoFactorisation f) where
  lift F' := rowsImgSection f ≫ F'.e
  lift_fac F' := by
    change (rowsImgSection f ≫ F'.e) ≫ F'.m = rowsImgSection f ≫ f
    rw [Category.assoc, F'.fac]

end RowsImageFactorization

/-! ### Section 6.1 (cont.): Geometric Image Factorization in `n → ℍ[ℝ]` -/

section QuatImageFactorization

/-- Pack a map `F : Fin n → ℍ[ℝ]` as an `n × 4` real matrix via `Quaternion.equivTuple ℝ`. -/
def quatToMatrix {n : ℕ} (F : Fin n → ℍ[ℝ]) : Matrix (Fin n) (Fin 4) ℝ :=
  Matrix.of fun i c => Quaternion.equivTuple ℝ (F i) c

/-- Unpack an `n × 4` real matrix into a map `Fin n → ℍ[ℝ]`. -/
def matrixToQuat {n : ℕ} (M : Matrix (Fin n) (Fin 4) ℝ) : Fin n → ℍ[ℝ] :=
  fun i => (Quaternion.equivTuple ℝ).symm (M i)

@[simp] theorem quatToMatrix_apply {n : ℕ} (F : Fin n → ℍ[ℝ]) (i : Fin n) (c : Fin 4) :
    quatToMatrix F i c = Quaternion.equivTuple ℝ (F i) c := by rfl
@[simp] theorem matrixToQuat_apply {n : ℕ} (M : Matrix (Fin n) (Fin 4) ℝ) (i : Fin n) :
    matrixToQuat M i = (Quaternion.equivTuple ℝ).symm (M i) := by rfl
@[simp] theorem matrixToQuat_quatToMatrix {n : ℕ} (F : Fin n → ℍ[ℝ]) :
    matrixToQuat (quatToMatrix F) = F :=
  funext fun i => (Quaternion.equivTuple ℝ).symm_apply_apply (F i)
@[simp] theorem quatToMatrix_matrixToQuat {n : ℕ} (M : Matrix (Fin n) (Fin 4) ℝ) :
    quatToMatrix (matrixToQuat M) = M :=
  Matrix.ext fun i c => congrFun ((Quaternion.equivTuple ℝ).apply_symm_apply (M i)) c

/-- The finite set of distinct 4-tuples (in lex order) occurring in `F : Fin n → ℍ[ℝ]`. -/
noncomputable def quatImgFinset {n : ℕ} (F : Fin n → ℍ[ℝ]) : Finset (Lex (Fin 4 → ℝ)) := by
  classical
  exact Finset.univ.image (fun i : Fin n => toLex (Quaternion.equivTuple ℝ (F i)))

theorem mem_quatImgFinset_iff {n : ℕ} (F : Fin n → ℍ[ℝ]) (x : Lex (Fin 4 → ℝ)) :
    x ∈ quatImgFinset F ↔ ∃ i : Fin n, toLex (Quaternion.equivTuple ℝ (F i)) = x := by
  classical
  simp [quatImgFinset]

/-- Number of distinct quaternionic rows assumed by `F : Fin n → ℍ[ℝ]` (`size(V, 1)`). -/
noncomputable abbrev quatImgCard {n : ℕ} (F : Fin n → ℍ[ℝ]) : ℕ := (quatImgFinset F).card

/-- Lexicographically sorted `quatImgCard F × 4` matrix of distinct rows of `F` in `RowsObj ℝ`. -/
@[expose] noncomputable def quatSortedRows {n : ℕ} (F : Fin n → ℍ[ℝ]) : RowsObj ℝ where
  m := quatImgCard F
  k := 4
  A := Matrix.of fun j c => ofLex ((quatImgFinset F).orderIsoOfFin rfl j).val c
  hLex _ _ hij := ((quatImgFinset F).orderIsoOfFin rfl).strictMono hij

/-- Sorted distinct quaternionic values `V : Fin (quatImgCard F) → ℍ[ℝ]` from `unique`. -/
noncomputable def quatSortedImage {n : ℕ} (F : Fin n → ℍ[ℝ]) : Fin (quatImgCard F) → ℍ[ℝ] :=
  fun j => (Quaternion.equivTuple ℝ).symm (ofLex ((quatImgFinset F).orderIsoOfFin rfl j).val)

/-- Canonical surjection `q : Fin n → Fin (quatImgCard F)` from `unique(F, 'rows')`. -/
noncomputable def quatImgQ {n : ℕ} (F : Fin n → ℍ[ℝ]) : Fin n → Fin (quatImgCard F) :=
  fun i => ((quatImgFinset F).orderIsoOfFin rfl).symm
    ⟨toLex (Quaternion.equivTuple ℝ (F i)), (mem_quatImgFinset_iff F _).mpr ⟨i, rfl⟩⟩

private theorem quatSortedImage_mem_range {n : ℕ} (F : Fin n → ℍ[ℝ])
    (j : Fin (quatImgCard F)) : ∃ i : Fin n, F i = quatSortedImage F j := by
  obtain ⟨i, hi⟩ :=
    (mem_quatImgFinset_iff F _).mp ((quatImgFinset F).orderIsoOfFin rfl j).property
  refine ⟨i, (Quaternion.equivTuple ℝ).injective ?_⟩
  rw [quatSortedImage, Equiv.apply_symm_apply, ← hi]; rfl

/-- Canonical section `r : Fin (quatImgCard F) → Fin n` selecting the first occurrence of each
distinct quaternionic row in `F`. -/
noncomputable def quatImgR {n : ℕ} (F : Fin n → ℍ[ℝ]) : Fin (quatImgCard F) → Fin n := by
  classical
  exact fun j =>
    Fin.find (fun i : Fin n => F i = quatSortedImage F j) (quatSortedImage_mem_range F j)

@[simp] theorem quatToMatrix_quatSortedImage {n : ℕ} (F : Fin n → ℍ[ℝ]) :
    quatToMatrix (quatSortedImage F) = (quatSortedRows F).A :=
  Matrix.ext fun j c => by rw [quatToMatrix_apply, quatSortedImage, Equiv.apply_symm_apply]; rfl

/-- `quatSortedImage F` is injective (its 4-column matrix has strictly increasing rows). -/
theorem quatSortedImage_injective {n : ℕ} (F : Fin n → ℍ[ℝ]) :
    Function.Injective (quatSortedImage F) := fun _ _ hj => by
  have h := congrArg (Quaternion.equivTuple ℝ) hj
  rw [quatSortedImage, quatSortedImage, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  exact (quatSortedRows F).rows_injective h

/-- Factorization identity `V (q i) = F i` (`F = V(q, :)`). -/
@[simp] theorem quatSortedImage_comp_quatImgQ {n : ℕ} (F : Fin n → ℍ[ℝ]) (i : Fin n) :
    quatSortedImage F (quatImgQ F i) = F i := by
  apply (Quaternion.equivTuple ℝ).injective
  rw [quatSortedImage, Equiv.apply_symm_apply, quatImgQ]
  exact congrArg (fun x => ofLex x.val) <| ((quatImgFinset F).orderIsoOfFin rfl).apply_symm_apply
    ⟨toLex (Quaternion.equivTuple ℝ (F i)), (mem_quatImgFinset_iff F _).mpr ⟨i, rfl⟩⟩

theorem quatSortedImage_comp_quatImgQ_eq {n : ℕ} (F : Fin n → ℍ[ℝ]) :
    quatSortedImage F ∘ quatImgQ F = F := funext (quatSortedImage_comp_quatImgQ F)

theorem quatImgR_spec {n : ℕ} (F : Fin n → ℍ[ℝ]) (j : Fin (quatImgCard F)) :
    F (quatImgR F j) = quatSortedImage F j := by
  classical
  exact Fin.find_spec (p := fun i : Fin n => F i = quatSortedImage F j)
    (quatSortedImage_mem_range F j)

theorem quatImgR_min {n : ℕ} (F : Fin n → ℍ[ℝ]) (j : Fin (quatImgCard F)) {i : Fin n}
    (hi : F i = quatSortedImage F j) : quatImgR F j ≤ i := by
  classical
  exact le_of_not_gt fun hlt => Fin.find_min (quatSortedImage_mem_range F j) hlt hi

@[simp] theorem quatImgQ_comp_quatImgR {n : ℕ} (F : Fin n → ℍ[ℝ]) (j : Fin (quatImgCard F)) :
    quatImgQ F (quatImgR F j) = j :=
  quatSortedImage_injective F ((quatSortedImage_comp_quatImgQ F _).trans (quatImgR_spec F j))

theorem quatImgQ_comp_quatImgR_eq {n : ℕ} (F : Fin n → ℍ[ℝ]) :
    quatImgQ F ∘ quatImgR F = id := funext (quatImgQ_comp_quatImgR F)

theorem quatImgQ_surjective {n : ℕ} (F : Fin n → ℍ[ℝ]) : Function.Surjective (quatImgQ F) :=
  fun j => ⟨quatImgR F j, quatImgQ_comp_quatImgR F j⟩

theorem quatSortedImage_range {n : ℕ} (F : Fin n → ℍ[ℝ]) :
    Set.range (quatSortedImage F) = Set.range F :=
  Set.ext fun _ => ⟨fun ⟨j, hj⟩ => ⟨quatImgR F j, hj ▸ quatImgR_spec F j⟩,
    fun ⟨i, hi⟩ => ⟨quatImgQ F i, hi ▸ quatSortedImage_comp_quatImgQ F i⟩⟩

/-- Categorical `MonoFactorisation` of `↾F : Fin n ⟶ ℍ[ℝ]` in `Type 0`. -/
@[expose] noncomputable def quatImgMonoFactorisation {n : ℕ} (F : Fin n → ℍ[ℝ]) :
    MonoFactorisation (↾F : Fin n ⟶ ℍ[ℝ]) where
  I := Fin (quatImgCard F)
  m := ↾(quatSortedImage F)
  m_mono := (ofHom_mono_iff_injective (quatSortedImage F)).mpr (quatSortedImage_injective F)
  e := ↾(quatImgQ F)
  fac := ConcreteCategory.hom_ext _ _ fun i => quatSortedImage_comp_quatImgQ F i

/-- Universal property showing `quatImgMonoFactorisation F` is a categorical image in `Type 0`. -/
noncomputable def quatImgIsImage {n : ℕ} (F : Fin n → ℍ[ℝ]) :
    IsImage (quatImgMonoFactorisation F) where
  lift F' := ↾(quatImgR F) ≫ F'.e
  lift_fac F' := by
    change (↾(quatImgR F) ≫ F'.e) ≫ F'.m = ↾(quatSortedImage F)
    rw [Category.assoc, F'.fac]
    exact ConcreteCategory.hom_ext _ _ fun j => quatImgR_spec F j

end QuatImageFactorization

/-! ### Section 7: The Graph Construction -/

section GraphConstruction
variable {nE : ℕ} (source target : Fin nE → ℍ[ℝ])

/-! #### Step 1: Vertex Extraction (`[V, e_, d] = unique(source, 'rows')`) -/

/-- Number of distinct source vertices `nV` (`size(V, 1)`). -/
noncomputable abbrev graphVertexCount : ℕ := quatImgCard source
/-- Sorted `nV × 4` matrix of distinct source vertices in `RowsObj ℝ`. -/
noncomputable abbrev graphVertexMatrix : RowsObj ℝ := quatSortedRows source
/-- Canonical vertex injection `V : Fin nV → ℍ[ℝ]` from `[V, e_, d] = unique(source, 'rows')`. -/
noncomputable abbrev graphVertices : Fin (graphVertexCount source) → ℍ[ℝ] :=
  quatSortedImage source
/-- Edge source assignment `d : Fin nE → Fin nV` from `[V, e_, d] = unique(source, 'rows')`. -/
noncomputable abbrev graphSource : Fin nE → Fin (graphVertexCount source) := quatImgQ source
/-- Representative edge section `e_ : Fin nV → Fin nE` from `[V, e_, d] = unique(source, 'rows')`.
-/
noncomputable abbrev graphRepEdge : Fin (graphVertexCount source) → Fin nE := quatImgR source

theorem graphVertices_injective : Function.Injective (graphVertices source) :=
  quatSortedImage_injective source
theorem graphVertices_comp_graphSource : graphVertices source ∘ graphSource source = source :=
  quatSortedImage_comp_quatImgQ_eq source
theorem graphSource_comp_graphRepEdge : graphSource source ∘ graphRepEdge source = id :=
  quatImgQ_comp_quatImgR_eq source
theorem graphSource_surjective : Function.Surjective (graphSource source) :=
  quatImgQ_surjective source

/-- Image factorization of `source : Fin nE → ℍ[ℝ]` in `Type 0`. -/
noncomputable abbrev graphSourceMonoFactorisation :
    MonoFactorisation (↾source : Fin nE ⟶ ℍ[ℝ]) := quatImgMonoFactorisation source
/-- Universal property of the Step 1 image factorization in `Type 0`. -/
noncomputable abbrev graphSourceIsImage :
    IsImage (graphSourceMonoFactorisation source) := quatImgIsImage source

/-! #### Step 2: Target Pullback Along `V` (`[k, c] = ismember(target, V, 'rows')`) -/

/-- Logical mask `k : Fin nE → Bool` recording whether `target i` belongs to `V`. -/
noncomputable def graphTargetMask : Fin nE → Bool := by
  classical
  exact fun i => decide (target i ∈ Set.range (graphVertices source))

@[simp] theorem graphTargetMask_eq_true_iff (i : Fin nE) :
    graphTargetMask source target i = true ↔ target i ∈ Set.range (graphVertices source) := by
  classical
  simp [graphTargetMask]

theorem graphTargetMask_eq_true_iff_mem_source (i : Fin nE) :
    graphTargetMask source target i = true ↔ target i ∈ Set.range source := by
  rw [graphTargetMask_eq_true_iff, quatSortedImage_range]

/-- Number of retained edges `nE' = |{i : Fin nE | k i = true}|`. -/
noncomputable abbrev graphEdgeCount : ℕ := countTrue (graphTargetMask source target)
/-- Inclusion of retained edges `π₁ = find(k) : Fin nE' → Fin nE`. -/
noncomputable def graphEdgeIncl : Fin (graphEdgeCount source target) → Fin nE :=
  findIdx (graphTargetMask source target)

theorem graphEdgeIncl_strictMono : StrictMono (graphEdgeIncl source target) :=
  findIdx_strictMono (graphTargetMask source target)
theorem graphEdgeIncl_injective : Function.Injective (graphEdgeIncl source target) :=
  findIdx_injective (graphTargetMask source target)
theorem graphTargetMask_graphEdgeIncl (e : Fin (graphEdgeCount source target)) :
    graphTargetMask source target (graphEdgeIncl source target e) = true :=
  findIdx_mem (graphTargetMask source target) e

/-- Partial target vertex index `c : Fin nE → Fin nV` from `[k, c] = ismember(target, V, 'rows')`.
For edges with `k i = true`, `c i` is the unique vertex index with `V (c i) = target i`. -/
noncomputable def graphPartialTarget : Fin nE → Fin (graphVertexCount source) := by
  classical
  exact fun i =>
    if hi : graphTargetMask source target i = true then
      Fin.find (fun v => graphVertices source v = target i)
        ((graphTargetMask_eq_true_iff source target i).mp hi)
    else graphSource source i

/-- For every retained edge (`k i = true`), `V (c i) = target i`. -/
theorem graphVertices_graphPartialTarget {i : Fin nE}
    (hi : graphTargetMask source target i = true) :
    graphVertices source (graphPartialTarget source target i) = target i := by
  classical
  simp only [graphPartialTarget, hi, ↓reduceDIte]
  exact Fin.find_spec (p := fun v => graphVertices source v = target i)
    ((graphTargetMask_eq_true_iff source target i).mp hi)

theorem graphPartialTarget_eq_of_eq {i : Fin nE} {v : Fin (graphVertexCount source)}
    (hv : graphVertices source v = target i) : graphPartialTarget source target i = v :=
  graphVertices_injective source <|
    (graphVertices_graphPartialTarget source target
      ((graphTargetMask_eq_true_iff source target i).mpr ⟨v, hv⟩)).trans hv.symm

/-- Second pullback projection `π₂ = c(k) : Fin nE' → Fin nV`. -/
noncomputable def graphPullbackTarget :
    Fin (graphEdgeCount source target) → Fin (graphVertexCount source) :=
  graphPartialTarget source target ∘ graphEdgeIncl source target

theorem graphPullback_comm_apply (e : Fin (graphEdgeCount source target)) :
    target (graphEdgeIncl source target e) =
      graphVertices source (graphPullbackTarget source target e) :=
  (graphVertices_graphPartialTarget source target
    (graphTargetMask_graphEdgeIncl source target e)).symm

theorem graphPullback_comm :
    target ∘ graphEdgeIncl source target =
      graphVertices source ∘ graphPullbackTarget source target :=
  funext (graphPullback_comm_apply source target)

theorem graphPullback_hom_comm :
    (↾(graphEdgeIncl source target) : Fin (graphEdgeCount source target) ⟶ Fin nE) ≫
        (↾target : Fin nE ⟶ ℍ[ℝ]) =
      (↾(graphPullbackTarget source target) :
          Fin (graphEdgeCount source target) ⟶ Fin (graphVertexCount source)) ≫
        (↾(graphVertices source) : Fin (graphVertexCount source) ⟶ ℍ[ℝ]) :=
  ConcreteCategory.hom_ext _ _ fun e => graphPullback_comm_apply source target e

/-- Pullback cone for `target : Fin nE → ℍ[ℝ]` along `V : Fin nV → ℍ[ℝ]` in `Type 0`. -/
@[expose] noncomputable def graphPullbackCone :
    PullbackCone (↾target : Fin nE ⟶ ℍ[ℝ])
      (↾(graphVertices source) : Fin (graphVertexCount source) ⟶ ℍ[ℝ]) :=
  PullbackCone.mk (↾(graphEdgeIncl source target)) (↾(graphPullbackTarget source target))
    (graphPullback_hom_comm source target)

private theorem graphTargetMask_of_cone
    (s : PullbackCone (↾target : Fin nE ⟶ ℍ[ℝ])
      (↾(graphVertices source) : Fin (graphVertexCount source) ⟶ ℍ[ℝ]))
    (w : s.pt) : graphTargetMask source target (s.fst w) = true :=
  (graphTargetMask_eq_true_iff source target _).mpr
    ⟨s.snd w, (ConcreteCategory.congr_hom s.condition w).symm⟩

/-- Universal property: `(Fin nE', π₁, π₂)` is the categorical pullback of `target` along `V`
in `Type 0`. -/
noncomputable def graphPullbackIsLimit : IsLimit (graphPullbackCone source target) := by
  have hfst : ∀ s : PullbackCone (↾target : Fin nE ⟶ ℍ[ℝ])
      (↾(graphVertices source) : Fin (graphVertexCount source) ⟶ ℍ[ℝ]),
      (↾(fun w : s.pt => cumsumIdxOfTrue (graphTargetMask_of_cone source target s w)) :
          s.pt ⟶ Fin (graphEdgeCount source target)) ≫
        ↾(graphEdgeIncl source target) = s.fst := fun s =>
    ConcreteCategory.hom_ext _ _ fun w =>
      findIdx_cumsumIdxOfTrue (graphTargetMask_of_cone source target s w)
  have _ : Mono (↾(graphVertices source) : Fin (graphVertexCount source) ⟶ ℍ[ℝ]) :=
    (ofHom_mono_iff_injective _).mpr (graphVertices_injective source)
  have _ : Mono (↾(graphEdgeIncl source target) :
      Fin (graphEdgeCount source target) ⟶ Fin nE) :=
    (ofHom_mono_iff_injective _).mpr (graphEdgeIncl_injective source target)
  exact PullbackCone.IsLimit.mk (graphPullback_hom_comm source target)
    (fun s => ↾fun w => cumsumIdxOfTrue (graphTargetMask_of_cone source target s w)) hfst
    (fun s => (cancel_mono (↾(graphVertices source))).mp <| by
      rw [Category.assoc, ← graphPullback_hom_comm source target, ← Category.assoc, hfst s,
        s.condition])
    (fun s _ hl _ => (cancel_mono (↾(graphEdgeIncl source target))).mp (hl.trans (hfst s).symm))

/-- Finite ambient quaternionic carrier `range(source) ∪ range(target)`. -/
noncomputable def graphAmbientFinset : Finset ℍ[ℝ] := by
  classical
  exact Finset.univ.image source ∪ Finset.univ.image target

/-- The finite ambient point set of `(source, target)` as an object of `FintypeCat`. -/
@[expose] noncomputable def graphAmbientObj : FintypeCat :=
  ⟨{q : ℍ[ℝ] // q ∈ graphAmbientFinset source target}, Finite.of_fintype _⟩

/-- Target map restricted to the finite ambient point set in `FintypeCat`. -/
noncomputable def graphTargetFintype : FintypeCat.of (Fin nE) ⟶ graphAmbientObj source target :=
  FintypeCat.homMk fun i => ⟨target i, by
    classical
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩

/-- Vertex inclusion restricted to the finite ambient point set in `FintypeCat`. -/
noncomputable def graphVerticesFintype :
    FintypeCat.of (Fin (graphVertexCount source)) ⟶ graphAmbientObj source target :=
  FintypeCat.homMk fun v => ⟨graphVertices source v, by
    classical
    exact Finset.mem_union_left _ <|
      Finset.mem_image.mpr ⟨graphRepEdge source v, Finset.mem_univ _, quatImgR_spec source v⟩⟩

theorem graphPullback_fintype_comm :
    FintypeCat.homMk (X := FintypeCat.of (Fin (graphEdgeCount source target)))
        (Y := FintypeCat.of (Fin nE)) (graphEdgeIncl source target) ≫
        graphTargetFintype source target =
      FintypeCat.homMk (X := FintypeCat.of (Fin (graphEdgeCount source target)))
        (Y := FintypeCat.of (Fin (graphVertexCount source))) (graphPullbackTarget source target) ≫
        graphVerticesFintype source target :=
  FintypeCat.hom_ext _ _ fun e => Subtype.ext (graphPullback_comm_apply source target e)

/-- Corresponding `PullbackCone` inside `FintypeCat`. -/
@[expose] noncomputable def graphPullbackConeFintype :
    PullbackCone (graphTargetFintype source target) (graphVerticesFintype source target) :=
  PullbackCone.mk
    (FintypeCat.homMk (X := FintypeCat.of (Fin (graphEdgeCount source target)))
      (Y := FintypeCat.of (Fin nE)) (graphEdgeIncl source target))
    (FintypeCat.homMk (X := FintypeCat.of (Fin (graphEdgeCount source target)))
      (Y := FintypeCat.of (Fin (graphVertexCount source))) (graphPullbackTarget source target))
    (graphPullback_fintype_comm source target)

private theorem graphTargetMask_of_fintypeCone
    (s : PullbackCone (graphTargetFintype source target) (graphVerticesFintype source target))
    (w : s.pt) : graphTargetMask source target (s.fst w) = true :=
  (graphTargetMask_eq_true_iff source target _).mpr
    ⟨s.snd w, (congrArg (fun f => (f w).val) s.condition).symm⟩

/-- Universal property of the graph pullback cone in `FintypeCat`. -/
noncomputable def graphPullbackIsLimitFintype :
    IsLimit (graphPullbackConeFintype source target) :=
  PullbackCone.IsLimit.mk (graphPullback_fintype_comm source target)
    (fun s => FintypeCat.homMk fun w =>
      cumsumIdxOfTrue (graphTargetMask_of_fintypeCone source target s w))
    (fun s => FintypeCat.hom_ext _ _ fun w =>
      findIdx_cumsumIdxOfTrue (graphTargetMask_of_fintypeCone source target s w))
    (fun s => FintypeCat.hom_ext _ _ fun w => graphVertices_injective source <| by
      let idx := cumsumIdxOfTrue (graphTargetMask_of_fintypeCone source target s w)
      have hfst : graphEdgeIncl source target idx = s.fst w :=
        findIdx_cumsumIdxOfTrue (graphTargetMask_of_fintypeCone source target s w)
      change graphVertices source (graphPullbackTarget source target idx) =
        graphVertices source (s.snd w)
      rw [← graphPullback_comm_apply source target idx, hfst]
      exact congrArg (fun f => (f w).val) s.condition)
    (fun s m hl _ => FintypeCat.hom_ext _ _ fun w => graphEdgeIncl_injective source target <|
      (ConcreteCategory.congr_hom hl w).trans
        (findIdx_cumsumIdxOfTrue (graphTargetMask_of_fintypeCone source target s w)).symm)

/-! #### Step 3: Internal Graph `s, t : nE' ⇉ nV`, `Adj`, and `Edges` -/

/-- Source map `s = d(k) : Fin nE' → Fin nV` of the extracted internal graph. -/
noncomputable def graphSrcMap :
    Fin (graphEdgeCount source target) → Fin (graphVertexCount source) :=
  graphSource source ∘ graphEdgeIncl source target
/-- Target map `t = c(k) : Fin nE' → Fin nV` of the extracted internal graph. -/
noncomputable abbrev graphTgtMap :
    Fin (graphEdgeCount source target) → Fin (graphVertexCount source) :=
  graphPullbackTarget source target
/-- Source morphism `s : nE' ⟶ nV` in `Idx`. -/
noncomputable def graphSrcHom :
    Idx.mk (graphEdgeCount source target) ⟶ Idx.mk (graphVertexCount source) :=
  idxMkHom (graphSrcMap source target)
/-- Target morphism `t : nE' ⟶ nV` in `Idx`. -/
noncomputable def graphTgtHom :
    Idx.mk (graphEdgeCount source target) ⟶ Idx.mk (graphVertexCount source) :=
  idxMkHom (graphTgtMap source target)

theorem graphSrcMap_apply (e : Fin (graphEdgeCount source target)) :
    graphSrcMap source target e = graphSource source (graphEdgeIncl source target e) := by rfl

/-- Geometric consistency of the internal graph `(s, t)` with `(source, target)`. -/
theorem graphSrc_graphTgt_compat (e : Fin (graphEdgeCount source target)) :
    graphVertices source (graphSrcMap source target e) =
        source (graphEdgeIncl source target e) ∧
      graphVertices source (graphTgtMap source target e) =
        target (graphEdgeIncl source target e) :=
  ⟨quatSortedImage_comp_quatImgQ source (graphEdgeIncl source target e),
    (graphPullback_comm_apply source target e).symm⟩

/-- Sparse adjacency matrix `Adj = sparse(s, t, E(k))`, summing 1-based original edge labels
`(π₁ e).1 + 1` over all retained edges from `u` to `v`. -/
noncomputable def graphAdjMatrix :
    Matrix (Fin (graphVertexCount source)) (Fin (graphVertexCount source)) ℕ :=
  Matrix.of fun u v =>
    ∑ e : Fin (graphEdgeCount source target),
      if graphSrcMap source target e = u ∧ graphTgtMap source target e = v then
        (graphEdgeIncl source target e).1 + 1
      else 0

/-- Boolean adjacency matrix recording whether at least one retained edge connects `u` to `v`. -/
noncomputable def graphAdjBool :
    Matrix (Fin (graphVertexCount source)) (Fin (graphVertexCount source)) Bool :=
  Matrix.of fun u v =>
    decide (∃ e : Fin (graphEdgeCount source target),
      graphSrcMap source target e = u ∧ graphTgtMap source target e = v)

theorem graphAdjMatrix_apply (u v : Fin (graphVertexCount source)) :
    graphAdjMatrix source target u v =
      ∑ e : Fin (graphEdgeCount source target),
        if graphSrcMap source target e = u ∧ graphTgtMap source target e = v then
          (graphEdgeIncl source target e).1 + 1
        else 0 := by rfl

/-- `Adj(u, v) > 0` iff there is a retained edge from `u` to `v`. -/
theorem graphAdjMatrix_pos_iff (u v : Fin (graphVertexCount source)) :
    0 < graphAdjMatrix source target u v ↔
      ∃ e : Fin (graphEdgeCount source target),
        graphSrcMap source target e = u ∧ graphTgtMap source target e = v := by
  rw [graphAdjMatrix_apply, Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  exact ⟨fun ⟨e, _, he⟩ => by
      by_cases h : graphSrcMap source target e = u ∧ graphTgtMap source target e = v
      · exact ⟨e, h⟩
      · simp [h] at he,
    fun ⟨e, he⟩ => ⟨e, Finset.mem_univ e, by simp [he]⟩⟩

theorem graphAdjMatrix_pos_iff_bool (u v : Fin (graphVertexCount source)) :
    0 < graphAdjMatrix source target u v ↔ graphAdjBool source target u v = true := by
  rw [graphAdjMatrix_pos_iff]; simp [graphAdjBool]

/-- When `(s, t)` has no parallel edges, `Adj(s e, t e)` equals the 1-based original edge label
`(π₁ e).1 + 1`. -/
theorem graphAdjMatrix_eq_of_simple
    (hsimple : Function.Injective (fun e => (graphSrcMap source target e,
      graphTgtMap source target e)))
    (e : Fin (graphEdgeCount source target)) :
    graphAdjMatrix source target (graphSrcMap source target e) (graphTgtMap source target e) =
      (graphEdgeIncl source target e).1 + 1 := by
  rw [graphAdjMatrix_apply, Finset.sum_eq_single e]
  · simp
  · intro e' _ hne
    have hnot : ¬ (graphSrcMap source target e' = graphSrcMap source target e ∧
        graphTgtMap source target e' = graphTgtMap source target e) :=
      fun ⟨h1, h2⟩ => hne (hsimple (Prod.ext h1 h2))
    simp [hnot]
  · intro h; exact absurd (Finset.mem_univ e) h

/-- Edge-classification vector `cval : Fin nE → ℤ` matching
`cval(k) = 1; cval(~k) = -1; cval(e_) = 2`: representative edges in `range e_` receive `2`
(overwriting `1`/`-1`), other kept edges receive `1`, and other discarded edges receive `-1`. -/
noncomputable def graphCVal : Fin nE → ℤ := by
  classical
  exact fun i =>
    if i ∈ Set.range (graphRepEdge source) then 2
    else if graphTargetMask source target i = true then 1
    else -1

theorem graphCVal_ne_zero (i : Fin nE) : graphCVal source target i ≠ 0 := by
  classical
  unfold graphCVal; split_ifs <;> norm_num

theorem graphCVal_eq_two_iff (i : Fin nE) :
    graphCVal source target i = 2 ↔ i ∈ Set.range (graphRepEdge source) := by
  classical
  unfold graphCVal
  by_cases h1 : i ∈ Set.range (graphRepEdge source)
  · simp [h1]
  · by_cases h2 : graphTargetMask source target i = true <;> simp [h1, h2]

theorem graphCVal_eq_one_iff (i : Fin nE) :
    graphCVal source target i = 1 ↔
      i ∉ Set.range (graphRepEdge source) ∧ graphTargetMask source target i = true := by
  classical
  unfold graphCVal
  by_cases h1 : i ∈ Set.range (graphRepEdge source)
  · simp [h1]
  · by_cases h2 : graphTargetMask source target i = true <;> simp [h1, h2]

theorem graphCVal_eq_neg_one_iff (i : Fin nE) :
    graphCVal source target i = -1 ↔
      i ∉ Set.range (graphRepEdge source) ∧ graphTargetMask source target i = false := by
  classical
  unfold graphCVal
  by_cases h1 : i ∈ Set.range (graphRepEdge source)
  · simp [h1]
  · by_cases h2 : graphTargetMask source target i = true
    · simp [h1, h2]
    · simp [h1, Bool.eq_false_iff.mpr h2]

/-- Auxiliary incidence/history matrix `Edges = sparse(d, E, cval)`. -/
noncomputable def graphEdgesMatrix : Matrix (Fin (graphVertexCount source)) (Fin nE) ℤ :=
  Matrix.of fun v i => if graphSource source i = v then graphCVal source target i else 0

/-- Exact reconstruction of `d = graphSource source` from the nonzero pattern of `Edges`. -/
theorem graphEdgesMatrix_ne_zero_iff (v : Fin (graphVertexCount source)) (i : Fin nE) :
    graphEdgesMatrix source target v i ≠ 0 ↔ graphSource source i = v := by
  change (if graphSource source i = v then graphCVal source target i else 0) ≠ 0 ↔ _
  by_cases h : graphSource source i = v <;> simp [h, graphCVal_ne_zero]

@[simp] theorem graphEdgesMatrix_at_source (i : Fin nE) :
    graphEdgesMatrix source target (graphSource source i) i = graphCVal source target i := by
  change (if graphSource source i = graphSource source i then _ else _) = _; simp

/-- When every representative edge is retained (`k (e_ v) = true`), `k` is reconstructed from
`cval` via `k i = true ↔ cval i = 1 ∨ cval i = 2`. -/
theorem graphTargetMask_iff_cval_pos
    (hrep : ∀ v : Fin (graphVertexCount source),
      graphTargetMask source target (graphRepEdge source v) = true) (i : Fin nE) :
    graphTargetMask source target i = true ↔
      graphCVal source target i = 1 ∨ graphCVal source target i = 2 := by
  rw [graphCVal_eq_one_iff, graphCVal_eq_two_iff]
  refine ⟨fun hk => ?_, fun h => h.elim (fun ⟨_, hk⟩ => hk) (fun ⟨v, hv⟩ => hv ▸ hrep v)⟩
  by_cases hr : i ∈ Set.range (graphRepEdge source)
  · exact Or.inr hr
  · exact Or.inl ⟨hr, hk⟩

end GraphConstruction

/-! #### Step 4: Concrete 3-Cycle Quaternionic Example (`matrix2morphismII.tex:1263–1278`) -/

section Cycle3Example

/-- Source map for the 3-cycle quaternionic example: `[1,0,0,0; 0,1,0,0; 0,0,1,0]`. -/
def cycle3Source : Fin 3 → ℍ[ℝ] := ![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩]
/-- Target map for the 3-cycle quaternionic example: `[0,1,0,0; 0,0,1,0; 1,0,0,0]`. -/
def cycle3Target : Fin 3 → ℍ[ℝ] := ![⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨1, 0, 0, 0⟩]

private def cycle3Lex0 : Lex (Fin 4 → ℝ) := toLex ![(0 : ℝ), 0, 1, 0]
private def cycle3Lex1 : Lex (Fin 4 → ℝ) := toLex ![(0 : ℝ), 1, 0, 0]
private def cycle3Lex2 : Lex (Fin 4 → ℝ) := toLex ![(1 : ℝ), 0, 0, 0]

private theorem cycle3Lex0_lt_1 : cycle3Lex0 < cycle3Lex1 :=
  ⟨(1 : Fin 4), fun c hc => by
    fin_cases c
    · rfl
    all_goals exact absurd hc (by decide),
    by norm_num [cycle3Lex0, cycle3Lex1]⟩

private theorem cycle3Lex1_lt_2 : cycle3Lex1 < cycle3Lex2 :=
  ⟨(0 : Fin 4), fun c hc => absurd hc (not_lt_of_ge (Fin.zero_le c)),
    by norm_num [cycle3Lex1, cycle3Lex2]⟩

private theorem cycle3_finset_eq :
    quatImgFinset cycle3Source = {cycle3Lex0, cycle3Lex1, cycle3Lex2} := by
  ext x; rw [mem_quatImgFinset_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  · rintro (rfl | rfl | rfl)
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩

/-- The 3-cycle example has `nV = 3` distinct quaternionic vertices. -/
theorem cycle3_vertexCount : graphVertexCount cycle3Source = 3 := by
  change (quatImgFinset cycle3Source).card = 3
  rw [cycle3_finset_eq]
  have h01 : cycle3Lex0 ≠ cycle3Lex1 := ne_of_lt cycle3Lex0_lt_1
  have h02 : cycle3Lex0 ≠ cycle3Lex2 := ne_of_lt (lt_trans cycle3Lex0_lt_1 cycle3Lex1_lt_2)
  have h12 : cycle3Lex1 ≠ cycle3Lex2 := ne_of_lt cycle3Lex1_lt_2
  rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
    Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]

private theorem cycle3_sorted_lex_eq (j : Fin 3) :
    ((quatImgFinset cycle3Source).orderIsoOfFin cycle3_vertexCount j).val =
      ![cycle3Lex0, cycle3Lex1, cycle3Lex2] j := by
  let g : Fin 3 → Lex (Fin 4 → ℝ) := ![cycle3Lex0, cycle3Lex1, cycle3Lex2]
  have hg : StrictMono g := by
    intro a b hab; fin_cases a <;> fin_cases b
    all_goals first
      | exact absurd hab (by decide) | exact cycle3Lex0_lt_1
      | exact lt_trans cycle3Lex0_lt_1 cycle3Lex1_lt_2 | exact cycle3Lex1_lt_2
  let f : Fin 3 → quatImgFinset cycle3Source := fun j =>
    ⟨g j, by rw [cycle3_finset_eq]; fin_cases j <;> simp [g]⟩
  have hf_surj : Function.Surjective f := fun ⟨x, hx⟩ => by
    rw [cycle3_finset_eq] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨0, rfl⟩
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨1, rfl⟩
      · exact ⟨2, Subtype.ext (Finset.mem_singleton.mp hx).symm⟩
  let gIso : Fin 3 ≃o quatImgFinset cycle3Source :=
    { toEquiv := Equiv.ofBijective f ⟨fun _ _ h => hg.injective (congrArg Subtype.val h), hf_surj⟩
      map_rel_iff' := hg.le_iff_le }
  exact congrArg (fun e : Fin 3 ≃o quatImgFinset cycle3Source => (e j).val)
    (Subsingleton.elim ((quatImgFinset cycle3Source).orderIsoOfFin cycle3_vertexCount) gIso)

/-- Explicit sorted vertices of the 3-cycle: `(0,0,1,0)`, `(0,1,0,0)`, `(1,0,0,0)`. -/
theorem cycle3_vertices (j : Fin 3) :
    graphVertices cycle3Source (j.cast cycle3_vertexCount.symm) =
      ![(⟨0, 0, 1, 0⟩ : ℍ[ℝ]), ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0⟩] j := by
  apply (Quaternion.equivTuple ℝ).injective
  have hcast :
      ((quatImgFinset cycle3Source).orderIsoOfFin rfl (j.cast cycle3_vertexCount.symm)).val =
      ((quatImgFinset cycle3Source).orderIsoOfFin cycle3_vertexCount j).val := by
    have hord : (Fin.castOrderIso cycle3_vertexCount.symm).trans
        ((quatImgFinset cycle3Source).orderIsoOfFin rfl) =
      (quatImgFinset cycle3Source).orderIsoOfFin cycle3_vertexCount := Subsingleton.elim _ _
    exact congrArg (fun e : Fin 3 ≃o quatImgFinset cycle3Source => (e j).val) hord
  have hrow : Quaternion.equivTuple ℝ
      (graphVertices cycle3Source (j.cast cycle3_vertexCount.symm)) =
      ofLex ((quatImgFinset cycle3Source).orderIsoOfFin rfl
        (j.cast cycle3_vertexCount.symm)).val := Equiv.apply_symm_apply _ _
  rw [hrow, hcast, cycle3_sorted_lex_eq j]; fin_cases j <;> rfl

/-- All 3 edges of the 3-cycle have targets in `V` (`∀ i, k i = true`). -/
theorem cycle3_targetMask (i : Fin 3) : graphTargetMask cycle3Source cycle3Target i = true := by
  rw [graphTargetMask_eq_true_iff_mem_source]
  fin_cases i
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨0, rfl⟩

/-- All 3 edges are retained: `nE' = 3`. -/
theorem cycle3_edgeCount : graphEdgeCount cycle3Source cycle3Target = 3 := by
  change countTrue (graphTargetMask cycle3Source cycle3Target) = 3
  rw [countTrue_def]
  have hfilt : Finset.univ.filter (fun i : Fin 3 =>
      graphTargetMask cycle3Source cycle3Target i = true) = Finset.univ := by
    ext i; simp [cycle3_targetMask i]
  rw [hfilt, Finset.card_fin]

/-- Edge inclusion `π₁` is the identity on `Fin 3`. -/
theorem cycle3_edgeIncl (e : Fin 3) :
    graphEdgeIncl cycle3Source cycle3Target (e.cast cycle3_edgeCount.symm) = e := by
  let f : Fin 3 → Fin 3 :=
    fun x => graphEdgeIncl cycle3Source cycle3Target (x.cast cycle3_edgeCount.symm)
  have hf : StrictMono f := fun _ _ hab => graphEdgeIncl_strictMono cycle3Source cycle3Target hab
  let iso : Fin 3 ≃o Fin 3 :=
    { toEquiv := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf.injective)
      map_rel_iff' := hf.le_iff_le }
  exact congrArg (fun g : Fin 3 ≃o Fin 3 => g e) (Subsingleton.elim iso (OrderIso.refl (Fin 3)))

/-- Source indexing vector of the 3-cycle in lex vertex order: `s = ![2, 1, 0]`. -/
theorem cycle3_srcMap (e : Fin 3) :
    (graphSrcMap cycle3Source cycle3Target (e.cast cycle3_edgeCount.symm)).cast
      cycle3_vertexCount = ![(2 : Fin 3), 1, 0] e := by
  apply Fin.ext
  have h1 : graphVertices cycle3Source (graphSrcMap cycle3Source cycle3Target
      (e.cast cycle3_edgeCount.symm)) = cycle3Source e := by
    rw [graphSrcMap_apply, cycle3_edgeIncl]; exact quatSortedImage_comp_quatImgQ cycle3Source e
  have h2 : graphVertices cycle3Source
      ((![(2 : Fin 3), 1, 0] e).cast cycle3_vertexCount.symm) = cycle3Source e := by
    rw [cycle3_vertices]; fin_cases e <;> rfl
  simpa using congrArg Fin.val (graphVertices_injective cycle3Source (h1.trans h2.symm))

/-- Target indexing vector of the 3-cycle in lex vertex order: `t = ![1, 0, 2]`. -/
theorem cycle3_tgtMap (e : Fin 3) :
    (graphTgtMap cycle3Source cycle3Target (e.cast cycle3_edgeCount.symm)).cast
      cycle3_vertexCount = ![(1 : Fin 3), 0, 2] e := by
  apply Fin.ext
  have h1 : graphVertices cycle3Source (graphTgtMap cycle3Source cycle3Target
      (e.cast cycle3_edgeCount.symm)) = cycle3Target e := by
    rw [← graphPullback_comm_apply, cycle3_edgeIncl]
  have h2 : graphVertices cycle3Source
      ((![(1 : Fin 3), 0, 2] e).cast cycle3_vertexCount.symm) = cycle3Target e := by
    rw [cycle3_vertices]; fin_cases e <;> rfl
  simpa using congrArg Fin.val (graphVertices_injective cycle3Source (h1.trans h2.symm))

private theorem fin_cast_eq_iff {a b : ℕ} (h : a = b) (x : Fin a) (y : Fin b) :
    x = y.cast h.symm ↔ x.cast h = y :=
  ⟨fun hx => Fin.ext (by simpa using congrArg Fin.val hx),
   fun hx => Fin.ext (by simpa using congrArg Fin.val hx)⟩

/-- The adjacency matrix of the 3-cycle example is `!![0, 0, 3; 2, 0, 0; 0, 1, 0]` (entries are
the 1-based original edge indices `1, 2, 3` along the directed 3-cycle `2 → 1 → 0 → 2`). -/
theorem cycle3_adjMatrix (u v : Fin 3) :
    graphAdjMatrix cycle3Source cycle3Target
        (u.cast cycle3_vertexCount.symm) (v.cast cycle3_vertexCount.symm) =
      (!![0, 0, 3; 2, 0, 0; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℕ) u v := by
  rw [graphAdjMatrix_apply]
  have hsum :
      ∑ e : Fin (graphEdgeCount cycle3Source cycle3Target),
        (if graphSrcMap cycle3Source cycle3Target e = u.cast cycle3_vertexCount.symm ∧
            graphTgtMap cycle3Source cycle3Target e = v.cast cycle3_vertexCount.symm then
          (graphEdgeIncl cycle3Source cycle3Target e).1 + 1 else 0) =
      ∑ e : Fin 3,
        (if ![(2 : Fin 3), 1, 0] e = u ∧ ![(1 : Fin 3), 0, 2] e = v then e.1 + 1 else 0) := by
    refine Fintype.sum_equiv (finCongr cycle3_edgeCount) _ _ fun e => ?_
    have he : (e.cast cycle3_edgeCount).cast cycle3_edgeCount.symm = e := Fin.ext rfl
    have hs := cycle3_srcMap (e.cast cycle3_edgeCount)
    have ht := cycle3_tgtMap (e.cast cycle3_edgeCount)
    have hi := cycle3_edgeIncl (e.cast cycle3_edgeCount)
    rw [he] at hs ht hi
    simp only [finCongr_apply, fin_cast_eq_iff cycle3_vertexCount, hs, ht, hi]
  rw [hsum, Fin.sum_univ_three]; fin_cases u <;> fin_cases v <;> decide

end Cycle3Example

end Papers.arxiv_2609_04982
