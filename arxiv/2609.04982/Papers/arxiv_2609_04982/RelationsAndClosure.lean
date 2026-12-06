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

public import Mathlib.Basic.Rel
public import Mathlib.CategoryTheory.Category.RelCat
public import Mathlib.CategoryTheory.Limits.Shapes.SplitCoequalizer
public import Mathlib.Logic.Relation
public import Papers.arxiv_2609_04982.IdxLimits
public import Papers.arxiv_2609_04982.MatrixCategories

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Relations, Spans, Transitive Closure, and Split Coequalizers

Formalizes Section 6.2 ("Graphs and relations"), the Appendix A sparse-matrix example, and
Appendix B ("Split coequalizers of reflexive pairs") of `arXiv:2609.04982v1`:

## Main declarations

* `RelIdxObj`, `RelIdxHom`, `hComp`, `hId`, `boolToNatMat`, `hComp_eq_decide_mul_ne_zero`,
  `hComp_toRelCatHom`, `hComp_assoc`, `hId_hComp`, `hComp_hId`, `hCompHom`, `hCompHom_comp`.
* `SpanIdxObj`, `SpanIdxHom`, `findFunctor`, `sparseFunctor`, `findFunctor_comp_sparseFunctor_obj`,
  `findFunctorCompSparseIso`, `SimpleSpanIdxObj`, `relEquivSimpleSpan`, `multiEdgeSpan_not_iso`,
  `appendixA_sparse_example`.
* `transGen_eq_sup_comp`, `transGen_least_fixed_point`, `relStep`, `relSquare`,
  `relStep_iterate_eq_true_iff`, `relStep_eq_relSquare_of_refl`,
  `relStep_iterate_eq_relSquare_iterate_of_refl`.
* `pairRel`, `eqvClosure`, `rstBaseMat`, `eqvClosure_iff_reflTransGen`,
  `eqvClosure_iff_relSquare_iterate`, `repMax`, `repMax_eq_iff_max_eqv`, `repMax_eq_max_triu`,
  `repMax_idem`, `repMax_comp_eq`, `repMax_comp_d_ne_repMax_counterexample`, `coeqMask`,
  `coeqIncl`, `coeqProj`, `coeqIncl_comp_coeqProj`, `coeqProj_comp_coeqIncl`,
  `coeqProj_condition`, `coeqSplitCoequalizer`, `coeqIsColimit`, `coeqSplitCoequalizerOfSection`,
  `coeqSplitCoequalizerOfPairRel`.

## Source correspondence

* Section 6.2: `matrix2morphismII.tex`, lines 1153–1241.
* Appendix A ("Sparse Matrices"): `matrix2morphismII.tex`, lines 1807–1817.
* Appendix B: `matrix2morphismII.tex`, lines 2137–2268.

## Formalization notes

* `matrix2morphismII.tex`, line 2184 claims `td = tc = t` for a reflexive pair `(d, c)`. For
  `E = n = 2` with `d = c = s = ![1, 0]` (`d` surjective, reflexive with section `s`),
  `repMax d c = id`, so `repMax d c ∘ d = ![1, 0] ≠ repMax d c`
  (`repMax_comp_d_ne_repMax_counterexample`). The repaired claims `repMax_comp_eq`, `repMax_idem`,
  `coeqSplitCoequalizer`, and `coeqIsColimit` hold for every parallel pair `(d, c)`.
-/

public section

namespace Papers.arxiv_2609_04982

open CategoryTheory CategoryTheory.Limits FintypeCat

/-! ### Section 1: The Category `Rel` (`RelIdxObj`) and Horizontal Composition -/

/-- Objects of `Rel` (Section 6.2): finite `n × m` Boolean matrices representing binary relations
between `Fin n` and `Fin m`. -/
structure RelIdxObj : Type where
  /-- Number of rows (domain size). -/
  n : ℕ
  /-- Number of columns (codomain size). -/
  m : ℕ
  /-- Logical adjacency matrix `R : Fin n → Fin m → Bool`. -/
  mat : Fin n → Fin m → Bool

/-- Morphisms in `Rel`: pairs `(f, g)` preserving related pairs (`R(i,j) = 1 → S(f(i),g(j)) = 1`).
-/
abbrev RelIdxHom (R S : RelIdxObj) : Type :=
  { fg : (Fin R.n → Fin S.n) × (Fin R.m → Fin S.m) //
    ∀ i j, R.mat i j = true → S.mat (fg.1 i) (fg.2 j) = true }

namespace RelIdxObj

/-- Interpret a `RelIdxObj` as a Mathlib `SetRel (Fin R.n) (Fin R.m)`. -/
def toSetRel (R : RelIdxObj) : SetRel (Fin R.n) (Fin R.m) := { p | R.mat p.1 p.2 = true }
theorem toSetRel_mem_iff (R : RelIdxObj) (i : Fin R.n) (j : Fin R.m) :
    (i, j) ∈ R.toSetRel ↔ R.mat i j = true := by rfl

/-- Interpret a `RelIdxObj` as a morphism in `CategoryTheory.RelCat.{0}`. -/
def toRelCatHom (R : RelIdxObj) : RelCat.Hom (Fin R.n) (Fin R.m) := RelCat.Hom.ofRel R.toSetRel
theorem toRelCatHom_rel (R : RelIdxObj) : R.toRelCatHom.rel = R.toSetRel := by rfl
theorem eq_of_mat_eq {n m : ℕ} {mat₁ mat₂ : Fin n → Fin m → Bool} (h : mat₁ = mat₂) :
    RelIdxObj.mk n m mat₁ = RelIdxObj.mk n m mat₂ := congrArg (RelIdxObj.mk n m) h

instance instCategory : Category.{0, 0} RelIdxObj where
  Hom := RelIdxHom
  id _ := ⟨(id, id), fun _ _ h ↦ h⟩
  comp φ ψ := ⟨(ψ.val.1 ∘ φ.val.1, ψ.val.2 ∘ φ.val.2),
    fun i j h ↦ ψ.property _ _ (φ.property i j h)⟩
  id_comp _ := rfl; comp_id _ := rfl; assoc _ _ _ := rfl

theorem hom_ext {R S : RelIdxObj} {φ ψ : R ⟶ S}
    (h₁ : φ.val.1 = ψ.val.1) (h₂ : φ.val.2 = ψ.val.2) : φ = ψ := Subtype.ext (Prod.ext h₁ h₂)
@[simp] theorem id_val_fst (R : RelIdxObj) : (𝟙 R : R ⟶ R).val.1 = id := rfl
@[simp] theorem id_val_snd (R : RelIdxObj) : (𝟙 R : R ⟶ R).val.2 = id := rfl
@[simp] theorem comp_val_fst {R S T : RelIdxObj} (φ : R ⟶ S) (ψ : S ⟶ T) :
    (φ ≫ ψ).val.1 = ψ.val.1 ∘ φ.val.1 := rfl
@[simp] theorem comp_val_snd {R S T : RelIdxObj} (φ : R ⟶ S) (ψ : S ⟶ T) :
    (φ ≫ ψ).val.2 = ψ.val.2 ∘ φ.val.2 := rfl

end RelIdxObj

section HorizontalComposition
variable {n m p q : ℕ}

/-- Horizontal relational composition `S ★ R = logical(R * S)` on finite Boolean matrices. -/
def hComp (R : Fin n → Fin m → Bool) (S : Fin m → Fin p → Bool) : Fin n → Fin p → Bool :=
  fun i k ↦ decide (∃ j : Fin m, R i j = true ∧ S j k = true)
theorem hComp_def (R : Fin n → Fin m → Bool) (S : Fin m → Fin p → Bool) (i : Fin n) (k : Fin p) :
    hComp R S i k = decide (∃ j : Fin m, R i j = true ∧ S j k = true) := by rfl
@[simp] theorem hComp_eq_true_iff (R : Fin n → Fin m → Bool) (S : Fin m → Fin p → Bool)
    (i : Fin n) (k : Fin p) :
    hComp R S i k = true ↔ ∃ j : Fin m, R i j = true ∧ S j k = true := by simp [hComp_def]

/-- Horizontal identity relation `I_n : Fin n → Fin n → Bool`. -/
def hId (n : ℕ) : Fin n → Fin n → Bool := fun i j ↦ decide (i = j)
theorem hId_def (n : ℕ) (i j : Fin n) : hId n i j = decide (i = j) := by rfl
@[simp] theorem hId_eq_true_iff (n : ℕ) (i j : Fin n) : hId n i j = true ↔ i = j := by
  simp [hId_def]

/-- Lift a Boolean matrix to a `{0, 1}`-valued matrix over `ℕ`. -/
def boolToNatMat (R : Fin n → Fin m → Bool) : Matrix (Fin n) (Fin m) ℕ :=
  fun i j ↦ if R i j then 1 else 0
theorem boolToNatMat_apply (R : Fin n → Fin m → Bool) (i : Fin n) (j : Fin m) :
    boolToNatMat R i j = if R i j then 1 else 0 := by rfl

/-- Equivalence between `hComp R S` and Boolean matrix multiplication `logical(R * S)` over `ℕ`. -/
theorem hComp_eq_decide_mul_ne_zero (R : Fin n → Fin m → Bool) (S : Fin m → Fin p → Bool)
    (i : Fin n) (k : Fin p) :
    hComp R S i k = decide ((boolToNatMat R * boolToNatMat S) i k ≠ 0) := by
  rw [hComp_def]; apply decide_eq_decide.mpr
  rw [Matrix.mul_apply, ne_eq, Finset.sum_eq_zero_iff]; push Not
  refine ⟨fun ⟨j, hR, hS⟩ ↦ ⟨j, Finset.mem_univ j, by simp [boolToNatMat_apply, hR, hS]⟩,
    fun ⟨j, _, hne⟩ ↦ ⟨j, ?_, ?_⟩⟩ <;> by_contra h <;> simp [boolToNatMat_apply, h] at hne

/-- `hComp` agrees with morphism composition in Mathlib's `CategoryTheory.RelCat`. -/
theorem hComp_toRelCatHom (R : Fin n → Fin m → Bool) (S : Fin m → Fin p → Bool) :
    (RelIdxObj.mk n p (hComp R S)).toRelCatHom =
      CategoryStruct.comp (obj := RelCat.{0})
        (RelIdxObj.mk n m R).toRelCatHom (RelIdxObj.mk m p S).toRelCatHom := by
  apply RelCat.Hom.ext; ext ⟨i, k⟩; exact hComp_eq_true_iff R S i k
/-- `hId` agrees with the identity morphism in `CategoryTheory.RelCat`. -/
theorem hId_toRelCatHom (n : ℕ) :
    (RelIdxObj.mk n n (hId n)).toRelCatHom = CategoryStruct.id (obj := RelCat.{0}) (Fin n) := by
  apply RelCat.Hom.ext; ext ⟨i, j⟩; exact hId_eq_true_iff n i j
/-- Associativity of horizontal relational composition. -/
theorem hComp_assoc (R : Fin n → Fin m → Bool) (S : Fin m → Fin p → Bool)
    (T : Fin p → Fin q → Bool) : hComp (hComp R S) T = hComp R (hComp S T) := by
  funext i l; apply Bool.eq_iff_iff.mpr; simp only [hComp_eq_true_iff]
  exact ⟨fun ⟨k, ⟨j, hR, hS⟩, hT⟩ ↦ ⟨j, hR, k, hS, hT⟩,
    fun ⟨j, hR, k, hS, hT⟩ ↦ ⟨k, ⟨j, hR, hS⟩, hT⟩⟩
/-- Left identity law for horizontal relational composition. -/
theorem hId_hComp (R : Fin n → Fin m → Bool) : hComp (hId n) R = R := by
  funext i j; apply Bool.eq_iff_iff.mpr
  simp only [hComp_eq_true_iff, hId_eq_true_iff, exists_eq_left']
/-- Right identity law for horizontal relational composition. -/
theorem hComp_hId (R : Fin n → Fin m → Bool) : hComp R (hId m) = R := by
  funext i j; apply Bool.eq_iff_iff.mpr
  simp only [hComp_eq_true_iff, hId_eq_true_iff, exists_eq_right]

/-- Horizontal composition of `RelIdxObj` morphisms sharing the middle map. -/
def hCompHom {n' m' p' : ℕ} {R : Fin n → Fin m → Bool} {S : Fin m → Fin p → Bool}
    {R' : Fin n' → Fin m' → Bool} {S' : Fin m' → Fin p' → Bool}
    (φ : RelIdxObj.mk n m R ⟶ RelIdxObj.mk n' m' R')
    (ψ : RelIdxObj.mk m p S ⟶ RelIdxObj.mk m' p' S') (hmid : φ.val.2 = ψ.val.1) :
    RelIdxObj.mk n p (hComp R S) ⟶ RelIdxObj.mk n' p' (hComp R' S') :=
  ⟨(φ.val.1, ψ.val.2), fun i k h ↦ by
    obtain ⟨j, hR, hS⟩ := (hComp_eq_true_iff R S i k).mp h
    exact (hComp_eq_true_iff R' S' _ _).mpr
      ⟨ψ.val.1 j, hmid ▸ φ.property i j hR, ψ.property j k hS⟩⟩
/-- Horizontal composition preserves identity morphisms in `RelIdxObj`. -/
theorem hCompHom_id (R : Fin n → Fin m → Bool) (S : Fin m → Fin p → Bool) :
    hCompHom (𝟙 (RelIdxObj.mk n m R)) (𝟙 (RelIdxObj.mk m p S)) rfl =
      𝟙 (RelIdxObj.mk n p (hComp R S)) := RelIdxObj.hom_ext rfl rfl
/-- Middle-four interchange law between vertical (`≫`) and horizontal (`hCompHom`) composition. -/
theorem hCompHom_comp {n₁ m₁ p₁ n₂ m₂ p₂ n₃ m₃ p₃ : ℕ}
    {R₁ : Fin n₁ → Fin m₁ → Bool} {S₁ : Fin m₁ → Fin p₁ → Bool}
    {R₂ : Fin n₂ → Fin m₂ → Bool} {S₂ : Fin m₂ → Fin p₂ → Bool}
    {R₃ : Fin n₃ → Fin m₃ → Bool} {S₃ : Fin m₃ → Fin p₃ → Bool}
    (φ₁ : RelIdxObj.mk n₁ m₁ R₁ ⟶ RelIdxObj.mk n₂ m₂ R₂)
    (ψ₁ : RelIdxObj.mk m₁ p₁ S₁ ⟶ RelIdxObj.mk m₂ p₂ S₂) (h₁ : φ₁.val.2 = ψ₁.val.1)
    (φ₂ : RelIdxObj.mk n₂ m₂ R₂ ⟶ RelIdxObj.mk n₃ m₃ R₃)
    (ψ₂ : RelIdxObj.mk m₂ p₂ S₂ ⟶ RelIdxObj.mk m₃ p₃ S₃) (h₂ : φ₂.val.2 = ψ₂.val.1) :
    hCompHom (φ₁ ≫ φ₂) (ψ₁ ≫ ψ₂) (by simp [h₁, h₂]) =
      hCompHom φ₁ ψ₁ h₁ ≫ hCompHom φ₂ ψ₂ h₂ := RelIdxObj.hom_ext rfl rfl

end HorizontalComposition

/-! ### Section 2: `Span` (`SpanIdxObj`), `find`/`sparse` Functors, and Simple Spans -/

/-- Objects of `Span` (Section 6.2): pairs of indexing vectors `d : E → n` and `c : E → m`. -/
structure SpanIdxObj : Type where
  /-- Left codomain size `n`. -/
  n : ℕ
  /-- Right codomain size `m`. -/
  m : ℕ
  /-- Edge-set size `E`. -/
  E : ℕ
  /-- Domain map `d : Fin E → Fin n`. -/
  d : Fin E → Fin n
  /-- Codomain map `c : Fin E → Fin m`. -/
  c : Fin E → Fin m

/-- Morphisms in `Span`: triples `(f, g, h)` commuting with `d` and `c`. -/
@[ext]
structure SpanIdxHom (A B : SpanIdxObj) : Type where
  /-- Left base map `Fin A.n → Fin B.n`. -/
  f : Fin A.n → Fin B.n
  /-- Right base map `Fin A.m → Fin B.m`. -/
  g : Fin A.m → Fin B.m
  /-- Edge map `Fin A.E → Fin B.E`. -/
  h : Fin A.E → Fin B.E
  /-- Compatibility with `d`: `B.d ∘ h = f ∘ A.d`. -/
  hd : B.d ∘ h = f ∘ A.d
  /-- Compatibility with `c`: `B.c ∘ h = g ∘ A.c`. -/
  hc : B.c ∘ h = g ∘ A.c

namespace SpanIdxObj
instance instCategory : Category.{0, 0} SpanIdxObj where
  Hom := SpanIdxHom
  id _ := ⟨id, id, id, rfl, rfl⟩
  comp φ ψ := ⟨ψ.f ∘ φ.f, ψ.g ∘ φ.g, ψ.h ∘ φ.h,
    by rw [← Function.comp_assoc, ψ.hd, Function.comp_assoc, φ.hd, Function.comp_assoc],
    by rw [← Function.comp_assoc, ψ.hc, Function.comp_assoc, φ.hc, Function.comp_assoc]⟩
  id_comp _ := rfl; comp_id _ := rfl; assoc _ _ _ := rfl
@[simp] theorem id_f (A : SpanIdxObj) : (𝟙 A : A ⟶ A).f = id := rfl
@[simp] theorem id_g (A : SpanIdxObj) : (𝟙 A : A ⟶ A).g = id := rfl
@[simp] theorem id_h (A : SpanIdxObj) : (𝟙 A : A ⟶ A).h = id := rfl
@[simp] theorem comp_f {A B C : SpanIdxObj} (φ : A ⟶ B) (ψ : B ⟶ C) :
    (φ ≫ ψ).f = ψ.f ∘ φ.f := rfl
@[simp] theorem comp_g {A B C : SpanIdxObj} (φ : A ⟶ B) (ψ : B ⟶ C) :
    (φ ≫ ψ).g = ψ.g ∘ φ.g := rfl
@[simp] theorem comp_h {A B C : SpanIdxObj} (φ : A ⟶ B) (ψ : B ⟶ C) :
    (φ ≫ ψ).h = ψ.h ∘ φ.h := rfl
end SpanIdxObj

section FindSparseFunctors

private def pairToLin {n m : ℕ} (i : Fin n) (j : Fin m) : Fin (n * m) :=
  (finProdFinEquiv (j, i)).cast (Nat.mul_comm m n)
private theorem ind2subLeft_pairToLin {n m : ℕ} (i : Fin n) (j : Fin m) :
    idxMkFun (ind2subLeft n m) (pairToLin i j) = i := Fin.ext <| by
  rw [idxMkFun_ind2subLeft_val]; change (i.val + n * j.val) % n = i.val
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
private theorem ind2subRight_pairToLin {n m : ℕ} (i : Fin n) (j : Fin m) :
    idxMkFun (ind2subRight n m) (pairToLin i j) = j := Fin.ext <| by
  rw [idxMkFun_ind2subRight_val]; change (i.val + n * j.val) / n = j.val
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt i.isLt), Nat.div_eq_of_lt i.isLt, Nat.zero_add]
private theorem pairToLin_ind2sub {n m : ℕ} (p : Fin (n * m)) :
    pairToLin (idxMkFun (ind2subLeft n m) p) (idxMkFun (ind2subRight n m) p) = p := Fin.ext <| by
  change (idxMkFun (ind2subLeft n m) p).val + n * (idxMkFun (ind2subRight n m) p).val = p.val
  rw [idxMkFun_ind2subLeft_val, idxMkFun_ind2subRight_val]; exact Nat.mod_add_div p.val n

/-- Column-major Boolean mask of a `RelIdxObj` on `Fin (R.n * R.m)` (`R(:)` in MATLAB/Octave). -/
def relMask (R : RelIdxObj) : Fin (R.n * R.m) → Bool :=
  fun p ↦ R.mat (idxMkFun (ind2subLeft R.n R.m) p) (idxMkFun (ind2subRight R.n R.m) p)
theorem relMask_def (R : RelIdxObj) (p : Fin (R.n * R.m)) :
    relMask R p =
      R.mat (idxMkFun (ind2subLeft R.n R.m) p) (idxMkFun (ind2subRight R.n R.m) p) := by rfl
private theorem relMask_pairToLin (R : RelIdxObj) (i : Fin R.n) (j : Fin R.m) :
    relMask R (pairToLin i j) = R.mat i j := by
  rw [relMask_def, ind2subLeft_pairToLin, ind2subRight_pairToLin]

/-- The number of edges produced by `find(R)` equals `nnz(R)`. -/
theorem countTrue_relMask_eq_nnz (R : RelIdxObj) :
    countTrue (relMask R) =
      (Finset.univ.filter (fun p : Fin R.n × Fin R.m ↦ R.mat p.1 p.2 = true)).card := by
  rw [countTrue_def]
  refine Finset.card_bij
    (fun p _ ↦ (idxMkFun (ind2subLeft R.n R.m) p, idxMkFun (ind2subRight R.n R.m) p))
    (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
    (fun p₁ _ p₂ _ h ↦ ?_)
    (fun ⟨i, j⟩ hij ↦ ⟨pairToLin i j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [relMask_pairToLin]; exact (Finset.mem_filter.mp hij).2⟩,
      Prod.ext (ind2subLeft_pairToLin i j) (ind2subRight_pairToLin i j)⟩)
  rw [← pairToLin_ind2sub p₁, ← pairToLin_ind2sub p₂]
  exact congrArg₂ pairToLin (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Object action of `[d, c] = find(R)` (`matrix2morphismII.tex`, line 1157). -/
@[expose] def findSpanObj (R : RelIdxObj) : SpanIdxObj where
  n := R.n; m := R.m; E := countTrue (relMask R)
  d e := idxMkFun (ind2subLeft R.n R.m) (findIdx (relMask R) e)
  c e := idxMkFun (ind2subRight R.n R.m) (findIdx (relMask R) e)
theorem findSpanObj_mat (R : RelIdxObj) (e : Fin (findSpanObj R).E) :
    R.mat ((findSpanObj R).d e) ((findSpanObj R).c e) = true := findIdx_mem (relMask R) e
/-- The edge map `e ↦ (d e, c e)` of `find(R)` is injective (no parallel edges). -/
theorem findSpanObj_pair_injective (R : RelIdxObj) :
    Function.Injective (fun e ↦ ((findSpanObj R).d e, (findSpanObj R).c e)) := by
  intro e₁ e₂ h; apply findIdx_injective (relMask R)
  rw [← pairToLin_ind2sub (findIdx (relMask R) e₁),
    ← pairToLin_ind2sub (findIdx (relMask R) e₂)]
  exact congrArg₂ pairToLin (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Morphism action of `findFunctor : RelIdxObj ⥤ SpanIdxObj`. -/
def findSpanMap {R S : RelIdxObj} (φ : R ⟶ S) : findSpanObj R ⟶ findSpanObj S where
  f := φ.val.1; g := φ.val.2
  h e := cumsumIdxOfTrue (k := relMask S)
    (i := pairToLin (φ.val.1 ((findSpanObj R).d e)) (φ.val.2 ((findSpanObj R).c e)))
    (by rw [relMask_pairToLin]; exact φ.property _ _ (findSpanObj_mat R e))
  hd := funext fun e ↦ by
    change idxMkFun (ind2subLeft S.n S.m) (findIdx (relMask S) (cumsumIdxOfTrue _)) = _
    rw [findIdx_cumsumIdxOfTrue, ind2subLeft_pairToLin]; rfl
  hc := funext fun e ↦ by
    change idxMkFun (ind2subRight S.n S.m) (findIdx (relMask S) (cumsumIdxOfTrue _)) = _
    rw [findIdx_cumsumIdxOfTrue, ind2subRight_pairToLin]; rfl
@[simp] theorem findSpanMap_f {R S : RelIdxObj} (φ : R ⟶ S) : (findSpanMap φ).f = φ.val.1 := by rfl
@[simp] theorem findSpanMap_g {R S : RelIdxObj} (φ : R ⟶ S) : (findSpanMap φ).g = φ.val.2 := by rfl

/-- The functor `find : Rel ⥤ Span` enumerating nonzero entries of a logical matrix. -/
@[expose] def findFunctor : RelIdxObj ⥤ SpanIdxObj where
  obj := findSpanObj
  map := findSpanMap
  map_id R := SpanIdxHom.ext (findSpanMap_f (𝟙 R)) (findSpanMap_g (𝟙 R)) <| funext fun e ↦ by
    apply findSpanObj_pair_injective R
    have hd := congrFun (findSpanMap (𝟙 R)).hd e
    have hc := congrFun (findSpanMap (𝟙 R)).hc e
    simp only [findSpanMap_f, findSpanMap_g, RelIdxObj.id_val_fst, RelIdxObj.id_val_snd] at hd hc
    exact Prod.ext hd hc
  map_comp {R S T} φ ψ := SpanIdxHom.ext (by simp; rfl) (by simp; rfl) <| funext fun e ↦ by
    apply findSpanObj_pair_injective T
    have hd₁ := congrFun (findSpanMap (φ ≫ ψ)).hd e
    have hc₁ := congrFun (findSpanMap (φ ≫ ψ)).hc e
    have hd₂ := congrFun (findSpanMap φ ≫ findSpanMap ψ).hd e
    have hc₂ := congrFun (findSpanMap φ ≫ findSpanMap ψ).hc e
    simp only [findSpanMap_f, findSpanMap_g, SpanIdxObj.comp_f, SpanIdxObj.comp_g,
      RelIdxObj.comp_val_fst, RelIdxObj.comp_val_snd] at hd₁ hc₁ hd₂ hc₂
    exact Prod.ext (hd₁.trans hd₂.symm) (hc₁.trans hc₂.symm)
@[simp] theorem findFunctor_obj (R : RelIdxObj) : findFunctor.obj R = findSpanObj R := rfl

/-- The functor `sparse : Span ⥤ Rel` sending `(d, c)` to `sparse(d, c, true, n, m)`. -/
@[expose] def sparseFunctor : SpanIdxObj ⥤ RelIdxObj where
  obj A := ⟨A.n, A.m, fun i j ↦ decide (∃ e : Fin A.E, A.d e = i ∧ A.c e = j)⟩
  map φ := ⟨(φ.f, φ.g), fun i j h ↦ by
    obtain ⟨e, hd, hc⟩ := of_decide_eq_true h
    exact decide_eq_true ⟨φ.h e,
      (congrFun φ.hd e).trans (congrArg φ.f hd), (congrFun φ.hc e).trans (congrArg φ.g hc)⟩⟩
  map_id _ := rfl; map_comp _ _ := rfl
theorem sparseFunctor_obj_mat (A : SpanIdxObj) (i : Fin A.n) (j : Fin A.m) :
    (sparseFunctor.obj A).mat i j = decide (∃ e : Fin A.E, A.d e = i ∧ A.c e = j) := rfl
@[simp] theorem sparseFunctor_obj_mat_eq_true_iff (A : SpanIdxObj) (i : Fin A.n) (j : Fin A.m) :
    (sparseFunctor.obj A).mat i j = true ↔ ∃ e : Fin A.E, A.d e = i ∧ A.c e = j := by
  rw [sparseFunctor_obj_mat, decide_eq_true_eq]

/-- Entrywise identity `sparse(find(R))(i, j) = R(i, j)`. -/
theorem findFunctor_comp_sparseFunctor_mat (R : RelIdxObj) (i : Fin R.n) (j : Fin R.m) :
    (sparseFunctor.obj (findFunctor.obj R)).mat i j = R.mat i j := by
  apply Bool.eq_iff_iff.mpr; rw [sparseFunctor_obj_mat_eq_true_iff (findFunctor.obj R) i j]
  refine ⟨fun ⟨e, hd, hc⟩ ↦ hd ▸ hc ▸ findSpanObj_mat R e, fun h ↦ ?_⟩
  have hp : relMask R (pairToLin i j) = true := by rw [relMask_pairToLin]; exact h
  refine ⟨cumsumIdxOfTrue hp, ?_, ?_⟩
  · change idxMkFun (ind2subLeft R.n R.m) (findIdx (relMask R) (cumsumIdxOfTrue hp)) = i
    rw [findIdx_cumsumIdxOfTrue, ind2subLeft_pairToLin]
  · change idxMkFun (ind2subRight R.n R.m) (findIdx (relMask R) (cumsumIdxOfTrue hp)) = j
    rw [findIdx_cumsumIdxOfTrue, ind2subRight_pairToLin]
/-- On objects, `sparse(find(R)) = R`. -/
theorem findFunctor_comp_sparseFunctor_obj (R : RelIdxObj) :
    sparseFunctor.obj (findFunctor.obj R) = R :=
  RelIdxObj.eq_of_mat_eq (funext₂ (findFunctor_comp_sparseFunctor_mat R))
/-- Natural isomorphism `findFunctor ⋙ sparseFunctor ≅ 𝟭 RelIdxObj`. -/
def findFunctorCompSparseIso : findFunctor ⋙ sparseFunctor ≅ 𝟭 RelIdxObj :=
  NatIso.ofComponents
    (fun R ↦
      { hom := ⟨(id, id), fun i j h ↦ (findFunctor_comp_sparseFunctor_mat R i j) ▸ h⟩
        inv := ⟨(id, id), fun i j h ↦ (findFunctor_comp_sparseFunctor_mat R i j).symm ▸ h⟩
        hom_inv_id := rfl, inv_hom_id := rfl })
    (fun _ ↦ RelIdxObj.hom_ext (by simp [findFunctor, sparseFunctor]; rfl)
      (by simp [findFunctor, sparseFunctor]; rfl))

/-- Full subcategory of `SpanIdxObj` on simple spans (no parallel edges). -/
structure SimpleSpanIdxObj : Type where
  /-- Underlying span in `SpanIdxObj`. -/
  toSpan : SpanIdxObj
  /-- Injectivity of `e ↦ (d e, c e)`. -/
  hSimple : Function.Injective (fun e : Fin toSpan.E ↦ (toSpan.d e, toSpan.c e))

namespace SimpleSpanIdxObj
instance instCategory : Category.{0, 0} SimpleSpanIdxObj where
  Hom A B := SpanIdxHom A.toSpan B.toSpan
  id _ := ⟨id, id, id, rfl, rfl⟩
  comp φ ψ := ⟨ψ.f ∘ φ.f, ψ.g ∘ φ.g, ψ.h ∘ φ.h,
    by rw [← Function.comp_assoc, ψ.hd, Function.comp_assoc, φ.hd, Function.comp_assoc],
    by rw [← Function.comp_assoc, ψ.hc, Function.comp_assoc, φ.hc, Function.comp_assoc]⟩
  id_comp _ := rfl; comp_id _ := rfl; assoc _ _ _ := rfl
@[simp] theorem comp_f {A B C : SimpleSpanIdxObj} (φ : A ⟶ B) (ψ : B ⟶ C) :
    (φ ≫ ψ).f = ψ.f ∘ φ.f := rfl
@[simp] theorem comp_g {A B C : SimpleSpanIdxObj} (φ : A ⟶ B) (ψ : B ⟶ C) :
    (φ ≫ ψ).g = ψ.g ∘ φ.g := rfl
theorem hom_ext_fg {A B : SimpleSpanIdxObj} {φ ψ : A ⟶ B}
    (hf : φ.f = ψ.f) (hg : φ.g = ψ.g) : φ = ψ := by
  apply SpanIdxHom.ext hf hg; funext e; apply B.hSimple
  exact Prod.ext
    ((congrFun φ.hd e).trans ((congrFun hf _).trans (congrFun ψ.hd e).symm))
    ((congrFun φ.hc e).trans ((congrFun hg _).trans (congrFun ψ.hc e).symm))
end SimpleSpanIdxObj

/-- `findFunctor` lands in `SimpleSpanIdxObj`. -/
@[expose] def findSimpleFunctor : RelIdxObj ⥤ SimpleSpanIdxObj where
  obj R := ⟨findFunctor.obj R, findSpanObj_pair_injective R⟩
  map φ := findFunctor.map φ; map_id R := findFunctor.map_id R
  map_comp φ ψ := findFunctor.map_comp φ ψ
/-- Restriction of `sparseFunctor` to `SimpleSpanIdxObj`. -/
@[expose] def sparseSimpleFunctor : SimpleSpanIdxObj ⥤ RelIdxObj where
  obj A := sparseFunctor.obj A.toSpan; map φ := sparseFunctor.map φ
  map_id _ := rfl; map_comp _ _ := rfl

private theorem sparse_find_exists (A : SimpleSpanIdxObj)
    (e : Fin (findSpanObj (sparseFunctor.obj A.toSpan)).E) :
    ∃ e' : Fin A.toSpan.E,
      A.toSpan.d e' = (findSpanObj (sparseFunctor.obj A.toSpan)).d e ∧
      A.toSpan.c e' = (findSpanObj (sparseFunctor.obj A.toSpan)).c e :=
  (sparseFunctor_obj_mat_eq_true_iff A.toSpan _ _).mp
    (findSpanObj_mat (sparseFunctor.obj A.toSpan) e)

private noncomputable def simpleSpanUnitComponent (A : SimpleSpanIdxObj) :
    findSimpleFunctor.obj (sparseSimpleFunctor.obj A) ≅ A :=
  let R := sparseFunctor.obj A.toSpan
  { hom := ⟨id, id, fun e ↦ Classical.choose (sparse_find_exists A e),
      funext fun e ↦ (Classical.choose_spec (sparse_find_exists A e)).1,
      funext fun e ↦ (Classical.choose_spec (sparse_find_exists A e)).2⟩
    inv := ⟨id, id,
      fun e' ↦ cumsumIdxOfTrue (k := relMask R)
        (i := pairToLin (n := R.n) (m := R.m) (A.toSpan.d e') (A.toSpan.c e'))
        ((relMask_pairToLin R (A.toSpan.d e') (A.toSpan.c e')).trans
          ((sparseFunctor_obj_mat_eq_true_iff A.toSpan _ _).mpr ⟨e', rfl, rfl⟩)),
      funext fun e' ↦ by
        change idxMkFun (ind2subLeft R.n R.m) (findIdx (relMask R) (cumsumIdxOfTrue _)) = _
        rw [findIdx_cumsumIdxOfTrue]; exact ind2subLeft_pairToLin (A.toSpan.d e') (A.toSpan.c e'),
      funext fun e' ↦ by
        change idxMkFun (ind2subRight R.n R.m) (findIdx (relMask R) (cumsumIdxOfTrue _)) = _
        rw [findIdx_cumsumIdxOfTrue]; exact ind2subRight_pairToLin (A.toSpan.d e') (A.toSpan.c e')⟩
    hom_inv_id := SimpleSpanIdxObj.hom_ext_fg rfl rfl
    inv_hom_id := SimpleSpanIdxObj.hom_ext_fg rfl rfl }

/-- `find` and `sparse` form an equivalence of categories `RelIdxObj ≌ SimpleSpanIdxObj`. -/
noncomputable def relEquivSimpleSpan : RelIdxObj ≌ SimpleSpanIdxObj :=
  CategoryTheory.Equivalence.mk findSimpleFunctor sparseSimpleFunctor
    findFunctorCompSparseIso.symm
    (NatIso.ofComponents simpleSpanUnitComponent fun _ ↦ SimpleSpanIdxObj.hom_ext_fg
      (by simp [findSimpleFunctor, sparseSimpleFunctor, findFunctor, sparseFunctor,
        simpleSpanUnitComponent]; rfl)
      (by simp [findSimpleFunctor, sparseSimpleFunctor, findFunctor, sparseFunctor,
        simpleSpanUnitComponent]; rfl))

/-- A 2-edge parallel span on `(0, 0)` demonstrating that `sparse` merges parallel edges. -/
@[expose] def multiEdgeSpan : SpanIdxObj where n := 1; m := 1; E := 2; d _ := 0; c _ := 0
/-- `find(sparse(multiEdgeSpan))` has `1` edge whereas `multiEdgeSpan` has `2` edges. -/
theorem multiEdgeSpan_not_iso :
    IsEmpty (findFunctor.obj (sparseFunctor.obj multiEdgeSpan) ≅ multiEdgeSpan) := by
  refine ⟨fun e ↦ ?_⟩
  have hE : (findFunctor.obj (sparseFunctor.obj multiEdgeSpan)).E = 1 := by
    rw [findFunctor_obj]; change countTrue (relMask (sparseFunctor.obj multiEdgeSpan)) = 1
    rw [countTrue_relMask_eq_nnz]; decide
  have hcard : Fintype.card (Fin (findFunctor.obj (sparseFunctor.obj multiEdgeSpan)).E) =
      Fintype.card (Fin multiEdgeSpan.E) :=
    Fintype.card_congr ⟨e.hom.h, e.inv.h,
      congrFun (congrArg SpanIdxHom.h e.hom_inv_id),
      congrFun (congrArg SpanIdxHom.h e.inv_hom_id)⟩
  simp only [Fintype.card_fin, hE] at hcard; exact absurd hcard (by decide)

/-- Appendix A sparse-matrix example (`matrix2morphismII.tex`, lines 1807–1817):
`full(sparse([1;3], [2;1], [1;1], 3, 3))` in 0-based `Fin 3` equals `!![0, 1, 0; 0, 0, 0; 1, 0, 0]`.
-/
theorem appendixA_sparse_example :
    boolToNatMat (sparseFunctor.obj ⟨3, 3, 2, ![(0 : Fin 3), 2], ![(1 : Fin 3), 0]⟩).mat =
      (!![0, 1, 0; 0, 0, 0; 1, 0, 0] : Matrix (Fin 3) (Fin 3) ℕ) := by
  change boolToNatMat (fun i j : Fin 3 ↦
    decide (∃ e : Fin 2, ![(0 : Fin 3), 2] e = i ∧ ![(1 : Fin 3), 0] e = j)) = _
  ext i j; rw [boolToNatMat_apply]; fin_cases i <;> fin_cases j <;> decide

end FindSparseFunctors

/-! ### Section 3: Transitive Closure Fixed Point and Iterative Squaring -/

section TransitiveClosure

/-- `Relation.TransGen R` is a fixed point of `T ↦ T ∪ (T ∘ T)`. -/
theorem transGen_eq_sup_comp {α : Type*} (R : α → α → Prop) :
    Relation.TransGen R =
      fun a c ↦ Relation.TransGen R a c ∨ ∃ b, Relation.TransGen R a b ∧ Relation.TransGen R b c :=
  funext₂ fun _ _ ↦ propext ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, hab, hbc⟩ ↦ hab.trans hbc⟩

/-- `Relation.TransGen R` is the least pre-fixed point of `T ↦ T ∪ (T ∘ T)` above `R`. -/
theorem transGen_least_fixed_point {α : Type*} (R T : α → α → Prop)
    (hRT : ∀ a b, R a b → T a b) (hfix : ∀ a c, (T a c ∨ ∃ b, T a b ∧ T b c) → T a c) :
    ∀ a b, Relation.TransGen R a b → T a b := fun _ _ h ↦ by
  induction h with
  | single hR => exact hRT _ _ hR
  | tail _ hR ih => exact hfix _ _ (Or.inr ⟨_, ih, hRT _ _ hR⟩)

variable {n : ℕ}

/-- One iterative-squaring step `Tnew = T | logical(T * T)` (`matrix2morphismII.tex:1182`). -/
def relStep (T : Fin n → Fin n → Bool) : Fin n → Fin n → Bool := fun i j ↦ T i j || hComp T T i j
/-- Pure squaring step `Tnew = logical(T * T)` (`matrix2morphismII.tex:1193`). -/
def relSquare (T : Fin n → Fin n → Bool) : Fin n → Fin n → Bool := hComp T T
theorem relStep_def (T : Fin n → Fin n → Bool) (i j : Fin n) :
    relStep T i j = (T i j || hComp T T i j) := by rfl
theorem relSquare_def (T : Fin n → Fin n → Bool) (i j : Fin n) :
    relSquare T i j = hComp T T i j := by rfl
@[simp] theorem relStep_eq_true_iff (T : Fin n → Fin n → Bool) (i j : Fin n) :
    relStep T i j = true ↔ T i j = true ∨ ∃ x : Fin n, T i x = true ∧ T x j = true := by
  simp [relStep_def]
@[simp] theorem relSquare_eq_true_iff (T : Fin n → Fin n → Bool) (i j : Fin n) :
    relSquare T i j = true ↔ ∃ x : Fin n, T i x = true ∧ T x j = true := hComp_eq_true_iff T T i j

private def relPathLen (R : Fin n → Fin n → Bool) : ℕ → Fin n → Fin n → Prop
  | 0, i, j => R i j = true
  | m + 1, i, j => ∃ x : Fin n, R i x = true ∧ relPathLen R m x j

private theorem relPathLen_trans {R : Fin n → Fin n → Bool} :
    ∀ {m₁ m₂ : ℕ} {i x j : Fin n},
      relPathLen R m₁ i x → relPathLen R m₂ x j → relPathLen R (m₁ + m₂ + 1) i j
  | 0, _, _, _, _, h1, h2 => by simpa [Nat.zero_add] using ⟨_, h1, h2⟩
  | m₁ + 1, m₂, _, _, _, ⟨y, hiy, hyx⟩, h2 => by
    rw [show m₁ + 1 + m₂ + 1 = (m₁ + m₂ + 1) + 1 by omega]
    exact ⟨y, hiy, relPathLen_trans hyx h2⟩

private theorem relPathLen_split {R : Fin n → Fin n → Bool} :
    ∀ {m₁ m₂ : ℕ} {i j : Fin n},
      relPathLen R (m₁ + m₂ + 1) i j → ∃ x : Fin n, relPathLen R m₁ i x ∧ relPathLen R m₂ x j
  | 0, m₂, i, j, h => by simpa [Nat.zero_add, relPathLen] using h
  | m₁ + 1, m₂, _, _, h => by
    rw [show m₁ + 1 + m₂ + 1 = (m₁ + m₂ + 1) + 1 by omega] at h
    obtain ⟨y, hiy, hyj⟩ := h; obtain ⟨x, hyx, hxj⟩ := relPathLen_split hyj
    exact ⟨x, ⟨y, hiy, hyx⟩, hxj⟩

private theorem relStep_iterate_iff_relPathLen (R : Fin n → Fin n → Bool) :
    ∀ (k : ℕ) (i j : Fin n), (relStep^[k] R) i j = true ↔ ∃ m < 2 ^ k, relPathLen R m i j
  | 0, i, j => by
    simp only [Function.iterate_zero, id_eq, pow_zero, Nat.lt_one_iff, exists_eq_left, relPathLen]
  | k + 1, i, j => by
    rw [Function.iterate_succ_apply', relStep_eq_true_iff]
    constructor
    · rintro (h | ⟨x, hx1, hx2⟩)
      · obtain ⟨m, hm, hp⟩ := (relStep_iterate_iff_relPathLen R k i j).mp h
        exact ⟨m, lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (Nat.le_succ k)), hp⟩
      · obtain ⟨m₁, hm₁, hp₁⟩ := (relStep_iterate_iff_relPathLen R k i x).mp hx1
        obtain ⟨m₂, hm₂, hp₂⟩ := (relStep_iterate_iff_relPathLen R k x j).mp hx2
        refine ⟨m₁ + m₂ + 1, ?_, relPathLen_trans hp₁ hp₂⟩; rw [Nat.pow_succ]; omega
    · rintro ⟨m, hm, hp⟩
      by_cases hlt : m < 2 ^ k
      · exact Or.inl ((relStep_iterate_iff_relPathLen R k i j).mpr ⟨m, hlt, hp⟩)
      · have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
        rw [show m = (2 ^ k - 1) + (m - 2 ^ k) + 1 by omega] at hp
        obtain ⟨x, hp₁, hp₂⟩ := relPathLen_split hp
        have h2 : m - 2 ^ k < 2 ^ k := by rw [Nat.pow_succ] at hm; omega
        exact Or.inr ⟨x, (relStep_iterate_iff_relPathLen R k i x).mpr ⟨2 ^ k - 1, by omega, hp₁⟩,
          (relStep_iterate_iff_relPathLen R k x j).mpr ⟨m - 2 ^ k, h2, hp₂⟩⟩

private theorem relPathLen_iff_exists_vec (R : Fin n → Fin n → Bool) :
    ∀ {m : ℕ} {i j : Fin n}, relPathLen R m i j ↔
      ∃ v : Fin (m + 2) → Fin n, v 0 = i ∧ v (Fin.last (m + 1)) = j ∧
        ∀ t : Fin (m + 1), R (v t.castSucc) (v t.succ) = true
  | 0, i, j =>
    ⟨fun h ↦ ⟨![i, j], rfl, rfl, fun t ↦ by fin_cases t; exact h⟩,
     fun ⟨v, h0, h1, hstep⟩ ↦ by
       have h := hstep 0
       rwa [show (0 : Fin 1).castSucc = 0 from rfl,
         show (0 : Fin 1).succ = Fin.last 1 from rfl, h0, h1] at h⟩
  | m + 1, i, j =>
    ⟨fun ⟨x, hix, hxj⟩ ↦ by
       obtain ⟨v, hv0, hv1, hvstep⟩ := (relPathLen_iff_exists_vec R).mp hxj
       refine ⟨Fin.cons i v, rfl, hv1, fun t ↦ Fin.cases ?_ (fun s ↦ hvstep s) t⟩
       simpa [hv0] using hix,
     fun ⟨v, h0, h1, hstep⟩ ↦ ⟨v 1, by simpa [h0] using hstep 0,
       (relPathLen_iff_exists_vec R).mpr ⟨fun s ↦ v s.succ, rfl, h1, fun t ↦ hstep t.succ⟩⟩⟩

private theorem relPathLen_shorten {R : Fin n → Fin n → Bool} :
    ∀ m : ℕ, ∀ {i j : Fin n}, relPathLen R m i j → ∃ m' < n, relPathLen R m' i j := by
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro i j hp; by_cases hlt : m < n
    · exact ⟨m, hlt, hp⟩
    · obtain ⟨v, hv0, hv1, hvstep⟩ := (relPathLen_iff_exists_vec R).mp hp
      have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by
        simp only [Fintype.card_fin]; omega
      obtain ⟨a, b, hne, hab⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun t : Fin (n + 1) ↦ v ⟨t.val, by omega⟩) hcard
      wlog hlt_ab : a < b generalizing a b
      · exact this b a hne.symm hab.symm (lt_of_le_of_ne (not_lt.mp hlt_ab) hne.symm)
      let d := b.val - a.val; let m' := m - d
      have hd_pos : 0 < d := Nat.sub_pos_of_lt hlt_ab
      let v' : Fin (m' + 2) → Fin n := fun t ↦
        if ht : t.val ≤ a.val then v ⟨t.val, by omega⟩ else v ⟨t.val + d, by omega⟩
      have hv'1 : v' (Fin.last (m' + 1)) = j := by
        have hgt : ¬ (m' + 1 ≤ a.val) := by omega
        have heq : (⟨m' + 1 + d, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) :=
          Fin.ext (by simp [Fin.val_last, m', d]; omega)
        simp only [v', Fin.val_last, hgt, ↓reduceDIte, heq, hv1]
      have hv'step : ∀ t : Fin (m' + 1), R (v' t.castSucc) (v' t.succ) = true := fun t ↦ by
        by_cases ht1 : t.val < a.val
        · have h1 : t.val ≤ a.val := Nat.le_of_lt ht1; have h2 : t.val + 1 ≤ a.val := ht1
          simp only [v', Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte]
          exact hvstep ⟨t.val, by omega⟩
        · by_cases ht2 : t.val = a.val
          · have h1 : t.val ≤ a.val := le_of_eq ht2; have h2 : ¬ (t.val + 1 ≤ a.val) := by omega
            simp only [v', Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte]
            rw [show v ⟨t.val, by omega⟩ = v ⟨b.val, by omega⟩ from
                (congrArg v (Fin.ext ht2)).trans hab,
              show (⟨t.val + 1 + d, by omega⟩ : Fin (m + 2)) = ⟨b.val + 1, by omega⟩ from
                Fin.ext (by dsimp only [d]; omega)]
            exact hvstep ⟨b.val, by omega⟩
          · have h1 : ¬ (t.val ≤ a.val) := by omega
            have h2 : ¬ (t.val + 1 ≤ a.val) := by omega
            simp only [v', Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte]
            rw [show (⟨t.val + 1 + d, by omega⟩ : Fin (m + 2)) = ⟨t.val + d + 1, by omega⟩ from
              Fin.ext (by dsimp only; omega)]
            exact hvstep ⟨t.val + d, by omega⟩
      exact ih m' (by omega)
        ((relPathLen_iff_exists_vec R).mpr ⟨v', by simp [v', hv0], hv'1, hv'step⟩)

private theorem transGen_iff_exists_relPathLen (R : Fin n → Fin n → Bool) (i j : Fin n) :
    Relation.TransGen (fun a b ↦ R a b = true) i j ↔ ∃ m : ℕ, relPathLen R m i j := by
  constructor
  · intro h; induction h with
    | single hR => exact ⟨0, hR⟩
    | tail _ hR ih => obtain ⟨m, hm⟩ := ih; exact ⟨m + 0 + 1, relPathLen_trans hm hR⟩
  · rintro ⟨m, hm⟩; induction m generalizing i with
    | zero => exact Relation.TransGen.single hm
    | succ m ih => obtain ⟨x, hix, hxj⟩ := hm; exact Relation.TransGen.head hix (ih x hxj)

/-- Iterative squaring reaches `Relation.TransGen` once `2 ^ k ≥ n`. -/
theorem relStep_iterate_eq_true_iff (R : Fin n → Fin n → Bool) {k : ℕ} (hk : n ≤ 2 ^ k)
    (i j : Fin n) :
    (relStep^[k] R) i j = true ↔ Relation.TransGen (fun a b ↦ R a b = true) i j := by
  rw [relStep_iterate_iff_relPathLen, transGen_iff_exists_relPathLen]
  refine ⟨fun ⟨m, _, hm⟩ ↦ ⟨m, hm⟩, fun ⟨m, hm⟩ ↦ ?_⟩
  obtain ⟨m', hm'lt, hm'⟩ := relPathLen_shorten m hm
  exact ⟨m', lt_of_lt_of_le hm'lt hk, hm'⟩

/-- Reflexivity is preserved by every iteration of `relStep`. -/
theorem relStep_iterate_refl (R : Fin n → Fin n → Bool) (hRefl : ∀ i, R i i = true) :
    ∀ k i, (relStep^[k] R) i i = true
  | 0, i => hRefl i
  | k + 1, i => by
    rw [Function.iterate_succ_apply', relStep_eq_true_iff]
    exact Or.inl (relStep_iterate_refl R hRefl k i)

/-- For reflexive `T`, `T ⊆ T^2` and hence `T | logical(T * T) = logical(T * T)`. -/
theorem relStep_eq_relSquare_of_refl (T : Fin n → Fin n → Bool) (hRefl : ∀ i, T i i = true) :
    relStep T = relSquare T := by
  funext i j; apply Bool.eq_iff_iff.mpr; rw [relStep_eq_true_iff, relSquare_eq_true_iff]
  exact ⟨fun h ↦ h.elim (fun hij ↦ ⟨i, hRefl i, hij⟩) id, Or.inr⟩

/-- For reflexive `R`, iterating `relStep` coincides with iterating `relSquare`. -/
theorem relStep_iterate_eq_relSquare_iterate_of_refl (R : Fin n → Fin n → Bool)
    (hRefl : ∀ i, R i i = true) : ∀ k, relStep^[k] R = relSquare^[k] R
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      relStep_eq_relSquare_of_refl _ (relStep_iterate_refl R hRefl k),
      relStep_iterate_eq_relSquare_iterate_of_refl R hRefl k]

end TransitiveClosure

/-! ### Section 4: Equivalence Closure and Split Coequalizers via Maximal Representatives -/

section EquivalenceClosureAndCoequalizer
variable {E n : ℕ}

/-- Generating relation `pairRel d c i j ↔ ∃ e, d e = i ∧ c e = j` of `d, c : Fin E → Fin n`. -/
abbrev pairRel (d c : Fin E → Fin n) (i j : Fin n) : Prop := ∃ e : Fin E, d e = i ∧ c e = j

/-- Equivalence closure `Relation.EqvGen (pairRel d c)` generated by `(d, c)`. -/
@[expose] def eqvClosure (d c : Fin E → Fin n) : Fin n → Fin n → Prop :=
  Relation.EqvGen (pairRel d c)

/-- Reflexive–symmetric base matrix `R ∪ R⁻¹ ∪ I` (`R + R' + eye(n)`) for `(d, c)`. -/
def rstBaseMat (d c : Fin E → Fin n) : Fin n → Fin n → Bool :=
  fun i j ↦ decide (i = j ∨ pairRel d c i j ∨ pairRel d c j i)
theorem rstBaseMat_def (d c : Fin E → Fin n) (i j : Fin n) :
    rstBaseMat d c i j = decide (i = j ∨ pairRel d c i j ∨ pairRel d c j i) := by rfl
theorem rstBaseMat_refl (d c : Fin E → Fin n) (i : Fin n) : rstBaseMat d c i i = true := by
  rw [rstBaseMat_def]; exact decide_eq_true (Or.inl rfl)

/-- `rstBaseMat d c` equals `R ∪ R⁻¹ ∪ I` where `R = sparse(c, d, true, n, n)`. -/
theorem rstBaseMat_eq_sparse_union (d c : Fin E → Fin n) (i j : Fin n) :
    rstBaseMat d c i j =
      ((sparseFunctor.obj ⟨n, n, E, c, d⟩).mat i j ||
        (sparseFunctor.obj ⟨n, n, E, c, d⟩).mat j i || hId n i j) := by
  apply Bool.eq_iff_iff.mpr
  rw [rstBaseMat_def, sparseFunctor_obj_mat, sparseFunctor_obj_mat, hId_def]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  exact ⟨fun h ↦ h.elim Or.inr fun h12 ↦
      h12.elim (fun ⟨e, hd, hc⟩ ↦ Or.inl (Or.inr ⟨e, hc, hd⟩))
        (fun ⟨e, hd, hc⟩ ↦ Or.inl (Or.inl ⟨e, hc, hd⟩)),
    fun h ↦ h.elim (fun h12 ↦ h12.elim (fun ⟨e, hc, hd⟩ ↦ Or.inr (Or.inr ⟨e, hd, hc⟩))
      (fun ⟨e, hc, hd⟩ ↦ Or.inr (Or.inl ⟨e, hd, hc⟩))) Or.inl⟩

private theorem reflTransGen_symm {α : Type*} {r : α → α → Prop}
    (hsym : ∀ a b, r a b → r b a) {a b : α} (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single (hsym _ _ hstep)).trans ih

/-- Equivalence closure agrees with `(R ∪ R⁻¹ ∪ I)*`. -/
theorem eqvClosure_iff_reflTransGen (d c : Fin E → Fin n) (i j : Fin n) :
    eqvClosure d c i j ↔
      Relation.ReflTransGen (fun a b ↦ a = b ∨ pairRel d c a b ∨ pairRel d c b a) i j := by
  constructor
  · intro h; induction h with
    | rel _ _ hrel => exact Relation.ReflTransGen.single (Or.inr (Or.inl hrel))
    | refl _ => exact Relation.ReflTransGen.refl
    | symm _ _ _ ih =>
      exact reflTransGen_symm (fun _ _ h ↦ h.elim (fun h0 ↦ Or.inl h0.symm) fun h12 ↦
        h12.elim (fun h1 ↦ Or.inr (Or.inr h1)) (fun h2 ↦ Or.inr (Or.inl h2))) ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h; induction h with
    | refl => exact Relation.EqvGen.refl _
    | tail _ hstep ih =>
      rcases hstep with rfl | hfwd | hbwd
      · exact ih
      · exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hfwd)
      · exact Relation.EqvGen.trans _ _ _ ih
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hbwd))

/-- Equivalence closure is computed by `relSquare^[k] (rstBaseMat d c)` for `2 ^ k ≥ n`. -/
theorem eqvClosure_iff_relSquare_iterate (d c : Fin E → Fin n) {k : ℕ} (hk : n ≤ 2 ^ k)
    (i j : Fin n) : (relSquare^[k] (rstBaseMat d c)) i j = true ↔ eqvClosure d c i j := by
  rw [← relStep_iterate_eq_relSquare_iterate_of_refl _ (rstBaseMat_refl d c) k,
    relStep_iterate_eq_true_iff _ hk, eqvClosure_iff_reflTransGen]
  constructor
  · intro h; induction h with
    | single hbase =>
      rw [rstBaseMat_def] at hbase; exact Relation.ReflTransGen.single (of_decide_eq_true hbase)
    | tail _ hbase ih =>
      rw [rstBaseMat_def] at hbase; exact ih.tail (of_decide_eq_true hbase)
  · intro h; induction h with
    | refl => exact Relation.TransGen.single (rstBaseMat_refl d c i)
    | tail _ hstep ih => exact ih.tail (by rw [rstBaseMat_def]; exact decide_eq_true hstep)

/-- Boolean equivalence-closure matrix `T = (R ∪ R⁻¹ ∪ I)*` computed via `n` squaring steps. -/
def eqvClosureBool (d c : Fin E → Fin n) : Fin n → Fin n → Bool := relSquare^[n] (rstBaseMat d c)
theorem eqvClosureBool_eq_true_iff (d c : Fin E → Fin n) (i j : Fin n) :
    eqvClosureBool d c i j = true ↔ eqvClosure d c i j :=
  eqvClosure_iff_relSquare_iterate d c (Nat.le_of_lt Nat.lt_two_pow_self) i j

private def eqvClassFinset (d c : Fin E → Fin n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j ↦ eqvClosureBool d c i j = true)
private theorem mem_eqvClassFinset_iff (d c : Fin E → Fin n) (i j : Fin n) :
    j ∈ eqvClassFinset d c i ↔ eqvClosure d c i j := by
  simp [eqvClassFinset, eqvClosureBool_eq_true_iff]
private theorem eqvClassFinset_nonempty (d c : Fin E → Fin n) (i : Fin n) :
    (eqvClassFinset d c i).Nonempty :=
  ⟨i, (mem_eqvClassFinset_iff d c i i).mpr (Relation.EqvGen.refl i)⟩

/-- Canonical maximal representative `t(i) = max {j | eqvClosure d c i j}` realizing
`[p1, p2] = find(triu(T)); t(p1) = p2` (`matrix2morphismII.tex`, lines 1231–1232, 2170–2171). -/
def repMax (d c : Fin E → Fin n) (i : Fin n) : Fin n :=
  (eqvClassFinset d c i).max' (eqvClassFinset_nonempty d c i)

/-- Characterization of `repMax d c i` as the largest element of the equivalence class of `i`. -/
theorem repMax_eq_iff_max_eqv (d c : Fin E → Fin n) (i j : Fin n) :
    j = repMax d c i ↔ eqvClosure d c i j ∧ ∀ k : Fin n, eqvClosure d c i k → k ≤ j :=
  ⟨fun h ↦ h ▸ ⟨(mem_eqvClassFinset_iff d c i _).mp (Finset.max'_mem _ _),
      fun k hk ↦ Finset.le_max' _ k ((mem_eqvClassFinset_iff d c i k).mpr hk)⟩,
   fun ⟨hij, hmax⟩ ↦ le_antisymm (Finset.le_max' _ j ((mem_eqvClassFinset_iff d c i j).mpr hij))
      (hmax _ ((mem_eqvClassFinset_iff d c i _).mp (Finset.max'_mem _ _)))⟩

/-- `repMax d c i` equals the maximum of `{j ≥ i | T(i, j) = 1}`, matching `find(triu(T))`. -/
theorem repMax_eq_max_triu (d c : Fin E → Fin n) (i : Fin n) :
    repMax d c i =
      (Finset.univ.filter (fun j : Fin n ↦ i ≤ j ∧ eqvClosureBool d c i j = true)).max'
        ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, le_rfl, (eqvClosureBool_eq_true_iff d c i i).mpr
            (Relation.EqvGen.refl i)⟩⟩ := by
  have hrep := (repMax_eq_iff_max_eqv d c i (repMax d c i)).mp rfl
  refine le_antisymm (Finset.le_max' _ (repMax d c i)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrep.2 i (Relation.EqvGen.refl i),
        (eqvClosureBool_eq_true_iff d c i _).mpr hrep.1⟩))
    (Finset.max'_le _ _ _ fun j hj ↦
      hrep.2 j ((eqvClosureBool_eq_true_iff d c i j).mp (Finset.mem_filter.mp hj).2.2))

theorem eqvClosure_self_repMax (d c : Fin E → Fin n) (i : Fin n) :
    eqvClosure d c i (repMax d c i) := ((repMax_eq_iff_max_eqv d c i (repMax d c i)).mp rfl).1

theorem repMax_eq_of_eqvClosure (d c : Fin E → Fin n) {i j : Fin n} (h : eqvClosure d c i j) :
    repMax d c i = repMax d c j := by
  have hi := (repMax_eq_iff_max_eqv d c i (repMax d c i)).mp rfl
  exact (repMax_eq_iff_max_eqv d c j (repMax d c i)).mpr
    ⟨Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) hi.1,
     fun k hk ↦ hi.2 k (Relation.EqvGen.trans _ _ _ h hk)⟩

/-- Idempotence `t ∘ t = t` of the maximal-representative endomorphism `repMax d c`. -/
theorem repMax_idem (d c : Fin E → Fin n) (i : Fin n) : repMax d c (repMax d c i) = repMax d c i :=
  (repMax_eq_of_eqvClosure d c (eqvClosure_self_repMax d c i)).symm

/-- Coequalizer identity `t ∘ d = t ∘ c` for `repMax d c`. -/
theorem repMax_comp_eq (d c : Fin E → Fin n) : repMax d c ∘ d = repMax d c ∘ c :=
  funext fun e ↦ repMax_eq_of_eqvClosure d c (Relation.EqvGen.rel _ _ ⟨e, rfl, rfl⟩)

/-- Counterexample (`matrix2morphismII.tex`, line 2184): `t ∘ d = t ∘ c = t` fails even
for a reflexive pair `(d, c)` with `E = n = 2`, surjective `d`, and common section `s`
(`d = c = s = ![1, 0]` on `Fin 2`), where `repMax d c = id` so `repMax d c ∘ d ≠ repMax d c`. -/
theorem repMax_comp_d_ne_repMax_counterexample :
    ∃ (d c s : Fin 2 → Fin 2), d ∘ s = id ∧ c ∘ s = id ∧ Function.Surjective d ∧
      repMax d c ∘ d = repMax d c ∘ c ∧ repMax d c ∘ d ≠ repMax d c := by
  let swap : Fin 2 → Fin 2 := ![(1 : Fin 2), 0]
  have hswap : swap ∘ swap = id := funext fun i ↦ by fin_cases i <;> rfl
  have hrep : ∀ i : Fin 2, repMax swap swap i = i := fun i ↦
    ((repMax_eq_iff_max_eqv swap swap i i).mpr ⟨Relation.EqvGen.refl i, fun k hk ↦ by
      have heq : i = k := by
        induction hk with
        | rel _ _ hrel => obtain ⟨e, rfl, rfl⟩ := hrel; rfl
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      exact le_of_eq heq.symm⟩).symm
  refine ⟨swap, swap, swap, hswap, hswap, fun y ↦ ⟨swap y, congrFun hswap y⟩,
    repMax_comp_eq swap swap, fun h ↦ ?_⟩
  have h0 := congrFun h 0; simp only [Function.comp_apply, hrep] at h0; exact absurd h0 (by decide)

/-- Fixed-point mask `r = (t(i) == i)` selecting canonical representatives (`line 2205`). -/
def coeqMask (d c : Fin E → Fin n) : Fin n → Bool := fun i ↦ decide (repMax d c i = i)
theorem coeqMask_def (d c : Fin E → Fin n) (i : Fin n) :
    coeqMask d c i = decide (repMax d c i = i) := by rfl
@[simp] theorem coeqMask_eq_true_iff (d c : Fin E → Fin n) (i : Fin n) :
    coeqMask d c i = true ↔ repMax d c i = i := by simp [coeqMask_def]
@[simp] theorem coeqMask_repMax (d c : Fin E → Fin n) (i : Fin n) :
    coeqMask d c (repMax d c i) = true := (coeqMask_eq_true_iff d c _).mpr (repMax_idem d c i)

/-- Cardinality `Q` of the quotient object (number of equivalence classes). -/
abbrev coeqCount (d c : Fin E → Fin n) : ℕ := countTrue (coeqMask d c)
theorem coeqCount_pos (d c : Fin E → Fin n) (hn : 0 < n) : 0 < coeqCount d c :=
  (countTrue_pos_iff (coeqMask d c)).mpr ⟨repMax d c ⟨0, hn⟩, coeqMask_repMax d c ⟨0, hn⟩⟩

/-- Canonical inclusion `e = find(r) : mk Q ⟶ mk n` of the quotient representatives. -/
def coeqIncl (d c : Fin E → Fin n) : Idx.mk (coeqCount d c) ⟶ Idx.mk n := findHom (coeqMask d c)
/-- Canonical quotient map `q = (cumsum(r))(t) : mk n ⟶ mk Q` (valid for all `n : ℕ`). -/
def coeqProj (d c : Fin E → Fin n) : Idx.mk n ⟶ Idx.mk (coeqCount d c) :=
  idxMkHom (fun i ↦ cumsumIdxOfTrue (coeqMask_repMax d c i))
theorem coeqIncl_def (d c : Fin E → Fin n) : coeqIncl d c = findHom (coeqMask d c) := by rfl
theorem coeqProj_def (d c : Fin E → Fin n) :
    coeqProj d c = idxMkHom (fun i ↦ cumsumIdxOfTrue (coeqMask_repMax d c i)) := by rfl
/-- For `0 < n`, `coeqProj d c` is `(cumsumIdx (coeqMask d c) _) ∘ repMax d c`. -/
theorem coeqProj_eq_cumsumIdx (d c : Fin E → Fin n) (hn : 0 < n) :
    coeqProj d c = idxMkHom (fun i ↦ cumsumIdx (coeqMask d c) (coeqCount_pos d c hn)
      (repMax d c i)) := idxMkHom_ext fun i ↦ by
  rw [coeqProj_def, idxMkFun_idxMkHom, idxMkFun_idxMkHom]
  exact cumsumIdxOfTrue_eq_cumsumIdx (coeqCount_pos d c hn) (coeqMask_repMax d c i)
/-- Section identity `e ≫ q = 𝟙 Q` (`q ∘ e = 1_Q`, `matrix2morphismII.tex`, line 2253). -/
theorem coeqIncl_comp_coeqProj (d c : Fin E → Fin n) :
    coeqIncl d c ≫ coeqProj d c = 𝟙 (Idx.mk (coeqCount d c)) := by
  apply idxMkHom_ext; intro j
  have hfix : repMax d c (findIdx (coeqMask d c) j) = findIdx (coeqMask d c) j :=
    (coeqMask_eq_true_iff d c _).mp (findIdx_mem (coeqMask d c) j)
  apply Fin.ext
  rw [coeqIncl_def, coeqProj_def, idxMkFun_comp, idxMkFun_findHom, idxMkFun_idxMkHom,
    cumsumIdxOfTrue_val, idxMkFun_id, hfix, cumsumBool_findIdx]; omega
/-- Factorization identity `q ≫ e = t` (`isequal(t(:), find(r)(q))`, lines 2209, 2247). -/
theorem coeqProj_comp_coeqIncl (d c : Fin E → Fin n) :
    coeqProj d c ≫ coeqIncl d c = idxMkHom (repMax d c) := idxMkHom_ext fun i ↦ by
  rw [coeqProj_def, coeqIncl_def, idxMkFun_comp, idxMkFun_idxMkHom, idxMkFun_findHom,
    idxMkFun_idxMkHom]
  exact findIdx_cumsumIdxOfTrue (coeqMask_repMax d c i)
/-- Coequalizer condition `d ≫ q = c ≫ q` (`q ∘ d = q ∘ c`). -/
theorem coeqProj_condition (d c : Fin E → Fin n) :
    idxMkHom d ≫ coeqProj d c = idxMkHom c ≫ coeqProj d c := idxMkHom_ext fun e ↦ Fin.ext <| by
  have hrep : repMax d c (d e) = repMax d c (c e) := congrFun (repMax_comp_eq d c) e
  rw [coeqProj_def, idxMkFun_comp, idxMkFun_comp, idxMkFun_idxMkHom, idxMkFun_idxMkHom,
    idxMkFun_idxMkHom, idxMkFun_idxMkHom, cumsumIdxOfTrue_val, cumsumIdxOfTrue_val, hrep]

/-- `coeqProj d c` is a split coequalizer of the idempotent pair `(repMax d c, 𝟙 _)`. -/
def coeqSplitCoequalizer (d c : Fin E → Fin n) :
    IsSplitCoequalizer (idxMkHom (repMax d c)) (𝟙 (Idx.mk n)) (coeqProj d c) where
  rightSection := coeqIncl d c; leftSection := 𝟙 (Idx.mk n)
  condition := idxMkHom_ext fun i ↦ Fin.ext <| by
    rw [coeqProj_def, idxMkFun_comp, idxMkFun_comp, idxMkFun_idxMkHom, idxMkFun_id,
      idxMkFun_idxMkHom, idxMkFun_idxMkHom, cumsumIdxOfTrue_val, cumsumIdxOfTrue_val,
      repMax_idem d c i]
  rightSection_π := coeqIncl_comp_coeqProj d c
  leftSection_bottom := Category.id_comp _
  leftSection_top := (Category.id_comp _).trans (coeqProj_comp_coeqIncl d c).symm

private theorem toFun_comp_idxMkHom {m : ℕ} {Z : Idx} (f : Fin m → Fin n)
    (g : Idx.mk n ⟶ Z) (i : Fin m) :
    Idx.toFun (X := Idx.mk m) (idxMkHom f ≫ g) i = Idx.toFun (X := Idx.mk n) g (f i) := by
  change (g (idxMkHom f (ULift.up i))).down = (g (ULift.up (f i))).down; rw [idxMkHom_def]; rfl

/-- Universal property: `coeqProj d c` is the categorical coequalizer of `(idxMkHom d, idxMkHom c)`
in `Idx` (`FintypeCat.Skeleton.{0}`). -/
def coeqIsColimit (d c : Fin E → Fin n) :
    IsColimit (Cofork.ofπ (coeqProj d c) (coeqProj_condition d c)) :=
  Cofork.IsColimit.mk _ (fun s ↦ coeqIncl d c ≫ s.π)
    (fun s ↦ by
      have heqv : ∀ {i j : Fin n}, eqvClosure d c i j →
          Idx.toFun (X := Idx.mk n) s.π i = Idx.toFun (X := Idx.mk n) s.π j := by
        intro i j hij; induction hij with
        | rel _ _ hrel =>
          obtain ⟨e, rfl, rfl⟩ := hrel
          have h := congrArg (fun u ↦ Idx.toFun (X := Idx.mk E) u e) s.condition
          exact (toFun_comp_idxMkHom d s.π e).symm.trans (h.trans (toFun_comp_idxMkHom c s.π e))
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      change (coeqProj d c) ≫ (coeqIncl d c ≫ s.π) = s.π
      rw [← Category.assoc, coeqProj_comp_coeqIncl]; apply Idx.hom_ext; intro i
      exact (toFun_comp_idxMkHom (repMax d c) s.π i).trans
        (heqv (Relation.EqvGen.symm _ _ (eqvClosure_self_repMax d c i))))
    (fun s m hm ↦ by
      change coeqProj d c ≫ m = s.π at hm
      calc m = 𝟙 (Idx.mk (coeqCount d c)) ≫ m := (Category.id_comp m).symm
        _ = (coeqIncl d c ≫ coeqProj d c) ≫ m := by rw [coeqIncl_comp_coeqProj]
        _ = coeqIncl d c ≫ (coeqProj d c ≫ m) := Category.assoc _ _ _
        _ = coeqIncl d c ≫ s.π := by rw [hm])

/-- When `(d, c)` admits a section `s : Fin n → Fin E` with `c ∘ s = id` and `d ∘ s = repMax d c`,
`(d, c, coeqProj d c)` itself forms a split coequalizer in `Idx`. -/
def coeqSplitCoequalizerOfSection (d c : Fin E → Fin n) (s : Fin n → Fin E)
    (hc : ∀ i : Fin n, c (s i) = i) (hd : ∀ i : Fin n, d (s i) = repMax d c i) :
    IsSplitCoequalizer (idxMkHom d) (idxMkHom c) (coeqProj d c) where
  rightSection := coeqIncl d c; leftSection := idxMkHom s
  condition := coeqProj_condition d c; rightSection_π := coeqIncl_comp_coeqProj d c
  leftSection_bottom := idxMkHom_ext fun i ↦ by
    rw [idxMkFun_comp, idxMkFun_idxMkHom, idxMkFun_idxMkHom, idxMkFun_id]; exact hc i
  leftSection_top := (idxMkHom_ext fun i ↦ by
    rw [idxMkFun_comp, idxMkFun_idxMkHom, idxMkFun_idxMkHom, idxMkFun_idxMkHom]; exact hd i).trans
      (coeqProj_comp_coeqIncl d c).symm

/-- Whenever `∀ i, pairRel d c (repMax d c i) i`, `(d, c, coeqProj d c)` itself forms a split
coequalizer in `Idx`. -/
def coeqSplitCoequalizerOfPairRel (d c : Fin E → Fin n)
    (hrep : ∀ i : Fin n, pairRel d c (repMax d c i) i) :
    IsSplitCoequalizer (idxMkHom d) (idxMkHom c) (coeqProj d c) :=
  coeqSplitCoequalizerOfSection d c
    (fun i ↦ Fin.find (fun e : Fin E ↦ d e = repMax d c i ∧ c e = i) (hrep i))
    (fun i ↦ (Fin.find_spec (p := fun e : Fin E ↦ d e = repMax d c i ∧ c e = i) (hrep i)).2)
    (fun i ↦ (Fin.find_spec (p := fun e : Fin E ↦ d e = repMax d c i ∧ c e = i) (hrep i)).1)

end EquivalenceClosureAndCoequalizer

end Papers.arxiv_2609_04982
