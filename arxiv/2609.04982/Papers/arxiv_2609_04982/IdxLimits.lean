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

public import Mathlib.CategoryTheory.FintypeCat
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Mathlib.CategoryTheory.Limits.Shapes.Images
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Limits, Colimits, and Factorizations in `Idx`

Finite-index categorical constructions of `Idx` on Mathlib's `FintypeCat.Skeleton.{0}`:
subobject/quotient primitives (`find`, `cumsum`, `ismember`), binary products via column-major
`ind2sub`/`sub2ind`, binary coproducts via concatenation, general and monomorphism pullbacks,
equalizers via `find`/`cumsum` (with the 6-element example), and split-epi/mono image
factorizations via `unique`.

## Main declarations

* `idxHom`, `idxFun`, `idxMkHom`, `idxMkFun`, `mono_iff_injective`, `epi_iff_surjective`.
* `countTrue`, `findIdx`, `findHom`, `cumsumBool`, `cumsumIdx`, `cumsumSurj`, `ismemberMask`,
  `ismemberLookup`, `exists_comp_eq_iff_range_subset`.
* `ind2subLeft`, `ind2subRight`, `sub2ind`, `idxBinaryFanIsLimit`.
* `coprodInl`, `coprodInr`, `coprodDesc`, `idxBinaryCofanIsColimit`.
* `pullbackFst`, `pullbackSnd`, `idxPullbackIsLimit`, `monoPullbackFst`, `monoPullbackSnd`,
  `idxMonoPullbackIsLimit`.
* `eqIncl`, `eqCumsum`, `eqLift`, `idxEqualizerIsLimit`, `eqExample_fac`.
* `imgCount`, `imgQ`, `imgSection`, `imgMonoFactorisation`, `imgIsImage`.

## Source correspondence

Appendix B ("Limits, Colimits, and Factorizations in `Idx`", excluding coequalizers) of
`arXiv:2609.04982v1` (`matrix2morphismII.tex`, lines 1821–2136).
-/

public section

namespace Papers.arxiv_2609_04982

open CategoryTheory CategoryTheory.Limits FintypeCat

/-! ### Section 1: Morphism Bridges and Subobject / Quotient Primitives -/

section Bridges

variable {X Y Z : Skeleton.{0}} {n m k : ℕ}

/-- Construct a morphism in `FintypeCat.Skeleton.{0}` from a function between index sets. -/
def idxHom (f : Fin X.len → Fin Y.len) : X ⟶ Y := fun x ↦ ULift.up (f x.down)
/-- Evaluate a morphism in `FintypeCat.Skeleton.{0}` on an index in `Fin X.len`. -/
def idxFun (f : X ⟶ Y) (i : Fin X.len) : Fin Y.len := (f (ULift.up i)).down
/-- Construct a morphism `Skeleton.mk n ⟶ Skeleton.mk m` from `Fin n → Fin m`. -/
def idxMkHom (f : Fin n → Fin m) : Skeleton.mk.{0} n ⟶ Skeleton.mk.{0} m :=
  fun x ↦ ULift.up (f x.down)
/-- Evaluate a morphism `Skeleton.mk n ⟶ Skeleton.mk m` as a function `Fin n → Fin m`. -/
def idxMkFun (f : Skeleton.mk.{0} n ⟶ Skeleton.mk.{0} m) (i : Fin n) : Fin m :=
  (f (ULift.up i)).down
/-- Construct a morphism `Z ⟶ Skeleton.mk n` from a function `Fin Z.len → Fin n`. -/
def idxOfFin (f : Fin Z.len → Fin n) : Z ⟶ Skeleton.mk.{0} n := fun z ↦ ULift.up (f z.down)
/-- Evaluate a morphism `Z ⟶ Skeleton.mk n` directly into `Fin n`. -/
def idxToFin (f : Z ⟶ Skeleton.mk.{0} n) (z : Fin Z.len) : Fin n := (f (ULift.up z)).down

theorem idxHom_def (f : Fin X.len → Fin Y.len) : idxHom f = fun x ↦ ULift.up (f x.down) := by rfl
theorem idxFun_def (f : X ⟶ Y) (i : Fin X.len) : idxFun f i = (f (ULift.up i)).down := by rfl
theorem idxMkHom_def (f : Fin n → Fin m) : idxMkHom f = fun x ↦ ULift.up (f x.down) := by rfl
theorem idxMkFun_def (f : Skeleton.mk.{0} n ⟶ Skeleton.mk.{0} m) (i : Fin n) :
    idxMkFun f i = (f (ULift.up i)).down := by rfl
@[simp] theorem idxFun_idxHom (f : Fin X.len → Fin Y.len) (i : Fin X.len) :
    idxFun (idxHom f) i = f i := by rfl
@[simp] theorem idxHom_idxFun (f : X ⟶ Y) : idxHom (idxFun f) = f := by funext ⟨_⟩; rfl
@[simp] theorem idxFun_id (X : Skeleton.{0}) (i : Fin X.len) : idxFun (𝟙 X) i = i := by rfl
@[simp] theorem idxFun_comp (f : X ⟶ Y) (g : Y ⟶ Z) (i : Fin X.len) :
    idxFun (f ≫ g) i = idxFun g (idxFun f i) := by rfl
@[simp] theorem idxMkFun_idxMkHom (f : Fin n → Fin m) (i : Fin n) :
    idxMkFun (idxMkHom f) i = f i := by rfl
@[simp] theorem idxMkHom_idxMkFun (f : Skeleton.mk.{0} n ⟶ Skeleton.mk.{0} m) :
    idxMkHom (idxMkFun f) = f := by funext ⟨_⟩; rfl
@[simp] theorem idxMkFun_id (n : ℕ) (i : Fin n) : idxMkFun (𝟙 (Skeleton.mk.{0} n)) i = i := by rfl
@[simp] theorem idxMkFun_comp (f : Skeleton.mk.{0} n ⟶ Skeleton.mk.{0} m)
    (g : Skeleton.mk.{0} m ⟶ Skeleton.mk.{0} k) (i : Fin n) :
    idxMkFun (f ≫ g) i = idxMkFun g (idxMkFun f i) := by rfl
@[simp] theorem idxToFin_idxOfFin (f : Fin Z.len → Fin n) (z : Fin Z.len) :
    idxToFin (idxOfFin f) z = f z := by rfl
@[simp] theorem idxToFin_comp_mk (f : Z ⟶ Skeleton.mk.{0} n)
    (g : Skeleton.mk.{0} n ⟶ Skeleton.mk.{0} m) (z : Fin Z.len) :
    idxToFin (f ≫ g) z = idxMkFun g (idxToFin f z) := by rfl

/-- Extensionality for morphisms in `FintypeCat.Skeleton.{0}`. -/
theorem idxHom_ext {f g : X ⟶ Y} (h : ∀ i : Fin X.len, idxFun f i = idxFun g i) : f = g := by
  funext ⟨i⟩; exact congrArg ULift.up (h i)
/-- Extensionality for morphisms `Skeleton.mk n ⟶ Skeleton.mk m`. -/
theorem idxMkHom_ext {f g : Skeleton.mk.{0} n ⟶ Skeleton.mk.{0} m}
    (h : ∀ i : Fin n, idxMkFun f i = idxMkFun g i) : f = g := by
  funext ⟨i⟩; exact congrArg ULift.up (h i)
/-- Extensionality for morphisms `Z ⟶ Skeleton.mk n`. -/
theorem idxToFin_ext {f g : Z ⟶ Skeleton.mk.{0} n}
    (h : ∀ z : Fin Z.len, idxToFin f z = idxToFin g z) : f = g := by
  funext ⟨z⟩; exact congrArg ULift.up (h z)

/-- Monomorphisms in `FintypeCat.Skeleton.{0}` are precisely injective indexing vectors. -/
theorem mono_iff_injective (m : X ⟶ Y) : Mono m ↔ Function.Injective (idxFun m) := by
  constructor
  · intro _ x₁ x₂ hx
    let g₁ : Skeleton.mk.{0} 1 ⟶ X := idxHom (fun _ ↦ x₁)
    let g₂ : Skeleton.mk.{0} 1 ⟶ X := idxHom (fun _ ↦ x₂)
    exact congrArg (fun h ↦ idxFun h (0 : Fin 1))
      ((cancel_mono m).mp (idxHom_ext (f := g₁ ≫ m) (g := g₂ ≫ m) fun _ ↦ hx))
  · intro hinj
    refine ⟨fun {W} g₁ g₂ hcomp ↦ idxHom_ext fun w ↦ hinj ?_⟩
    simpa only [idxFun_comp] using congrArg (fun h ↦ idxFun h w) hcomp

/-- Epimorphisms in `FintypeCat.Skeleton.{0}` are precisely surjective indexing vectors. -/
theorem epi_iff_surjective (e : X ⟶ Y) : Epi e ↔ Function.Surjective (idxFun e) := by
  constructor
  · intro _ y; by_contra hy
    let g₁ : Y ⟶ Skeleton.mk.{0} 2 := idxOfFin (fun _ ↦ (0 : Fin 2))
    let g₂ : Y ⟶ Skeleton.mk.{0} 2 := idxOfFin (fun z ↦ if z = y then (1 : Fin 2) else 0)
    have hcomp : e ≫ g₁ = e ≫ g₂ := idxToFin_ext fun x ↦ by
      have hne : idxFun e x ≠ y := fun hx ↦ hy ⟨x, hx⟩
      change idxToFin g₁ (idxFun e x) = idxToFin g₂ (idxFun e x); simp [g₁, g₂, hne]
    have hEq := congrArg (fun h ↦ idxToFin h y) ((cancel_epi e).mp hcomp)
    simp [g₁, g₂] at hEq
  · intro hsurj
    refine ⟨fun {W} g₁ g₂ hcomp ↦ idxHom_ext fun y ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hsurj y
    simpa only [idxFun_comp] using congrArg (fun h ↦ idxFun h x) hcomp

end Bridges

section SubobjectQuotient

variable {n : ℕ}

/-- Count of `true` entries in a logical mask `k : Fin n → Bool`. -/
def countTrue (k : Fin n → Bool) : ℕ := (Finset.univ.filter (fun i ↦ k i = true)).card
theorem countTrue_def (k : Fin n → Bool) :
    countTrue k = (Finset.univ.filter (fun i ↦ k i = true)).card := by rfl
theorem countTrue_le (k : Fin n → Bool) : countTrue k ≤ n :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)
theorem countTrue_pos_iff (k : Fin n → Bool) : 0 < countTrue k ↔ ∃ i : Fin n, k i = true := by
  simp [countTrue_def, Finset.card_pos, Finset.Nonempty]
theorem countTrue_eq_zero_iff (k : Fin n → Bool) : countTrue k = 0 ↔ ∀ i : Fin n, k i = false := by
  simp [countTrue_def, Finset.filter_eq_empty_iff]

/-- Order-preserving enumeration of `{i : Fin n | k i = true}` (Octave `find(k)`). -/
def findIdx (k : Fin n → Bool) : Fin (countTrue k) → Fin n :=
  fun j ↦ ((Finset.univ.filter (fun i ↦ k i = true)).orderIsoOfFin (countTrue_def k).symm j).val
theorem findIdx_def (k : Fin n → Bool) (j : Fin (countTrue k)) : findIdx k j =
    ((Finset.univ.filter (fun i ↦ k i = true)).orderIsoOfFin (countTrue_def k).symm j).val := by
  rfl
theorem findIdx_mem (k : Fin n → Bool) (j : Fin (countTrue k)) : k (findIdx k j) = true :=
  (Finset.mem_filter.mp
    ((Finset.univ.filter (fun i ↦ k i = true)).orderIsoOfFin (countTrue_def k).symm j).property).2
/-- `findIdx k` is strictly monotone, hence injective. -/
theorem findIdx_strictMono (k : Fin n → Bool) : StrictMono (findIdx k) :=
  fun _ _ hab ↦ ((Finset.univ.filter (fun i ↦ k i = true)).orderIsoOfFin
    (countTrue_def k).symm).strictMono hab
theorem findIdx_injective (k : Fin n → Bool) : Function.Injective (findIdx k) :=
  (findIdx_strictMono k).injective

/-- The range of `findIdx k` consists precisely of those `i` with `k i = true`. -/
theorem mem_range_findIdx_iff (k : Fin n → Bool) (i : Fin n) :
    i ∈ Set.range (findIdx k) ↔ k i = true := by
  refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ findIdx_mem k j, fun hi ↦ ?_⟩
  let s := Finset.univ.filter (fun x ↦ k x = true)
  have hmem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  refine ⟨(s.orderIsoOfFin (countTrue_def k).symm).symm ⟨i, hmem⟩, ?_⟩
  rw [findIdx_def]
  exact congrArg Subtype.val ((s.orderIsoOfFin (countTrue_def k).symm).apply_symm_apply ⟨i, hmem⟩)

/-- Subobject inclusion morphism in `FintypeCat.Skeleton.{0}` associated to a logical mask `k`. -/
def findHom (k : Fin n → Bool) : Skeleton.mk.{0} (countTrue k) ⟶ Skeleton.mk.{0} n :=
  idxMkHom (findIdx k)
theorem findHom_def (k : Fin n → Bool) : findHom k = idxMkHom (findIdx k) := by rfl
@[simp] theorem idxMkFun_findHom (k : Fin n → Bool) (j : Fin (countTrue k)) :
    idxMkFun (findHom k) j = findIdx k j := by rfl
/-- `findHom k` is a monomorphism in `FintypeCat.Skeleton.{0}`. -/
theorem mono_findHom (k : Fin n → Bool) : Mono (findHom k) :=
  (mono_iff_injective (findHom k)).mpr (findIdx_injective k)

/-- Prefix count of `true` entries of `k` up to and including `i` (Octave `cumsum(k)`). -/
def cumsumBool (k : Fin n → Bool) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun j : Fin n ↦ j ≤ i ∧ k j = true)).card
theorem cumsumBool_def (k : Fin n → Bool) (i : Fin n) :
    cumsumBool k i = (Finset.univ.filter (fun j : Fin n ↦ j ≤ i ∧ k j = true)).card := by rfl
theorem cumsumBool_le_countTrue (k : Fin n → Bool) (i : Fin n) : cumsumBool k i ≤ countTrue k :=
  Finset.card_le_card fun _ hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.2
theorem cumsumBool_mono (k : Fin n → Bool) : Monotone (cumsumBool k) :=
  fun _ _ hab ↦ Finset.card_le_card fun _ hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨le_trans hj.1 hab, hj.2⟩
theorem cumsumBool_pos_of_true {k : Fin n → Bool} {i : Fin n} (hi : k i = true) :
    0 < cumsumBool k i := by
  rw [cumsumBool_def, Finset.card_pos]
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl, hi⟩⟩

private theorem card_fin_le_eq {m : ℕ} (j : Fin m) :
    (Finset.univ.filter (fun r : Fin m ↦ r ≤ j)).card = j.val + 1 := by
  have hbij : (Finset.univ.filter (fun r : Fin m ↦ r ≤ j)).card =
      (Finset.univ : Finset (Fin (j.val + 1))).card :=
    Finset.card_bij
      (fun (r : Fin m) (hr : r ∈ Finset.univ.filter (fun r : Fin m ↦ r ≤ j)) ↦
        (⟨r.val, Nat.lt_succ_of_le (Finset.mem_filter.mp hr).2⟩ : Fin (j.val + 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ hab ↦ Fin.ext (congrArg (Fin.val (n := j.val + 1)) hab))
      (fun b _ ↦ ⟨⟨b.val, Nat.lt_of_lt_of_le b.isLt (Nat.succ_le_of_lt j.isLt)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ b.isLt⟩, Fin.ext rfl⟩)
  rw [hbij, Finset.card_fin]

/-- At the `j`-th selected index `findIdx k j`, the prefix count equals `j + 1`. -/
@[simp] theorem cumsumBool_findIdx (k : Fin n → Bool) (j : Fin (countTrue k)) :
    cumsumBool k (findIdx k j) = j.val + 1 := by
  let s : Finset (Fin n) := Finset.univ.filter (fun x ↦ x ≤ findIdx k j ∧ k x = true)
  let t : Finset (Fin (countTrue k)) := Finset.univ.filter (fun r ↦ r ≤ j)
  have hst : s = t.image (findIdx k) := by
    ext x; simp only [s, t, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ⟨hxle, hkx⟩ ↦ let ⟨r, hr⟩ := (mem_range_findIdx_iff k x).mpr hkx
        ⟨r, (findIdx_strictMono k).le_iff_le.mp (hr.symm ▸ hxle), hr⟩,
      fun ⟨r, hrle, hr⟩ ↦ hr ▸ ⟨(findIdx_strictMono k).monotone hrle, findIdx_mem k r⟩⟩
  calc cumsumBool k (findIdx k j) = s.card := rfl
    _ = (t.image (findIdx k)).card := by rw [hst]
    _ = t.card := Finset.card_image_of_injective t (findIdx_injective k)
    _ = j.val + 1 := card_fin_le_eq j

private theorem le_castSucc_of_le_succ_ne {i : Fin n} {j : Fin (n + 1)}
    (hle : j ≤ i.succ) (hne : j ≠ i.succ) : j ≤ i.castSucc := by
  have h1 : j.val ≤ i.val + 1 := by simpa [Fin.le_def, Fin.val_succ] using hle
  have h2 : j.val ≠ i.val + 1 := fun h ↦ hne (Fin.ext (by simpa [Fin.val_succ] using h))
  exact Fin.le_def.mpr (by simp only [Fin.val_castSucc]; omega)

/-- When `k i.succ = false`, `cumsumBool k` is unchanged at `i.succ`. -/
theorem cumsumBool_succ_of_false {k : Fin (n + 1) → Bool} {i : Fin n} (hi : k i.succ = false) :
    cumsumBool k i.succ = cumsumBool k i.castSucc := by
  rw [cumsumBool_def, cumsumBool_def]; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨hle, hkj⟩ ↦ ⟨le_castSucc_of_le_succ_ne hle
      (fun h ↦ by rw [h, hi] at hkj; exact Bool.noConfusion hkj), hkj⟩,
    fun ⟨hle, hkj⟩ ↦ ⟨le_trans hle (Fin.le_def.mpr (Nat.le_succ i.val)), hkj⟩⟩

/-- When `k i.succ = true`, `cumsumBool k` increases by `1` at `i.succ`. -/
theorem cumsumBool_succ_of_true {k : Fin (n + 1) → Bool} {i : Fin n} (hi : k i.succ = true) :
    cumsumBool k i.succ = cumsumBool k i.castSucc + 1 := by
  let s₀ : Finset (Fin (n + 1)) := Finset.univ.filter (fun j ↦ j ≤ i.castSucc ∧ k j = true)
  let s₁ : Finset (Fin (n + 1)) := Finset.univ.filter (fun j ↦ j ≤ i.succ ∧ k j = true)
  have hnot : i.succ ∉ s₀ := by
    simp only [s₀, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.val_succ,
      Fin.val_castSucc]; omega
  have hEq : s₁ = insert i.succ s₀ := by
    ext j; simp only [s₁, s₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun ⟨hle, hkj⟩ ↦ if hji : j = i.succ then Or.inl hji
        else Or.inr ⟨le_castSucc_of_le_succ_ne hle hji, hkj⟩,
      fun h ↦ h.elim (by rintro rfl; exact ⟨le_rfl, hi⟩)
        (fun ⟨hle, hkj⟩ ↦ ⟨le_trans hle (Fin.le_def.mpr (Nat.le_succ i.val)), hkj⟩)⟩
  calc cumsumBool k i.succ = s₁.card := rfl
    _ = (insert i.succ s₀).card := by rw [hEq]
    _ = s₀.card + 1 := Finset.card_insert_of_notMem hnot

/-- Zero-based index computed from `cumsumBool k`, clamped to `0` when `cumsumBool k i = 0`. -/
def cumsumIdx (k : Fin n → Bool) (hk : 0 < countTrue k) (i : Fin n) : Fin (countTrue k) :=
  ⟨cumsumBool k i - 1, by have := cumsumBool_le_countTrue k i; omega⟩

theorem cumsumIdx_def (k : Fin n → Bool) (hk : 0 < countTrue k) (i : Fin n) :
    cumsumIdx k hk i = ⟨cumsumBool k i - 1, by have := cumsumBool_le_countTrue k i; omega⟩ := by
  rfl
@[simp] theorem cumsumIdx_val (k : Fin n → Bool) (hk : 0 < countTrue k) (i : Fin n) :
    (cumsumIdx k hk i).val = cumsumBool k i - 1 := by rfl
@[simp] theorem cumsumIdx_findIdx (k : Fin n → Bool) (hk : 0 < countTrue k)
    (j : Fin (countTrue k)) : cumsumIdx k hk (findIdx k j) = j := Fin.ext (by simp)

/-- On positions where `k i = true`, `findIdx k (cumsumIdx k hk i) = i`. -/
theorem findIdx_cumsumIdx_of_true {k : Fin n → Bool} (hk : 0 < countTrue k)
    {i : Fin n} (hi : k i = true) : findIdx k (cumsumIdx k hk i) = i := by
  obtain ⟨j, rfl⟩ := (mem_range_findIdx_iff k i).mpr hi; rw [cumsumIdx_findIdx]

theorem cumsumIdx_mono (k : Fin n → Bool) (hk : 0 < countTrue k) : Monotone (cumsumIdx k hk) :=
  fun _ _ hab ↦ Fin.le_def.mpr (Nat.sub_le_sub_right (cumsumBool_mono k hab) 1)

theorem cumsumIdx_surjective (k : Fin n → Bool) (hk : 0 < countTrue k) :
    Function.Surjective (cumsumIdx k hk) := fun j ↦ ⟨findIdx k j, cumsumIdx_findIdx k hk j⟩

/-- At `k i.succ = false`, `cumsumIdx` collapses `i.succ` to `i.castSucc`. -/
theorem cumsumIdx_succ_of_false {k : Fin (n + 1) → Bool} (hk : 0 < countTrue k)
    {i : Fin n} (hi : k i.succ = false) : cumsumIdx k hk i.succ = cumsumIdx k hk i.castSucc :=
  Fin.ext (by simp [cumsumBool_succ_of_false hi])

/-- When `k 0 = true` and `k i.succ = true`, `cumsumIdx` increments the class value by `1`. -/
theorem cumsumIdx_succ_of_true {k : Fin (n + 1) → Bool} (hk : 0 < countTrue k)
    (h0 : k 0 = true) {i : Fin n} (hi : k i.succ = true) :
    (cumsumIdx k hk i.succ).val = (cumsumIdx k hk i.castSucc).val + 1 := by
  have hpos : 0 < cumsumBool k i.castSucc :=
    lt_of_lt_of_le (cumsumBool_pos_of_true h0) (cumsumBool_mono k (Fin.zero_le _))
  simp only [cumsumIdx_val, cumsumBool_succ_of_true hi]; omega

/-- Pointwise index in `Fin (countTrue k)` for an index `i` with `k i = true`. -/
def cumsumIdxOfTrue {k : Fin n → Bool} {i : Fin n} (hi : k i = true) : Fin (countTrue k) :=
  cumsumIdx k ((countTrue_pos_iff k).mpr ⟨i, hi⟩) i

@[simp] theorem cumsumIdxOfTrue_val {k : Fin n → Bool} {i : Fin n} (hi : k i = true) :
    (cumsumIdxOfTrue hi).val = cumsumBool k i - 1 := by rfl
theorem cumsumIdxOfTrue_eq_cumsumIdx {k : Fin n → Bool} (hk : 0 < countTrue k)
    {i : Fin n} (hi : k i = true) : cumsumIdxOfTrue hi = cumsumIdx k hk i := Fin.ext rfl
@[simp] theorem findIdx_cumsumIdxOfTrue {k : Fin n → Bool} {i : Fin n} (hi : k i = true) :
    findIdx k (cumsumIdxOfTrue hi) = i := findIdx_cumsumIdx_of_true _ hi

/-- Monotone surjection `q = cumsum([1; k(:)])` (0-based) associated to `k : Fin n → Bool`. -/
def cumsumSurj (k : Fin n → Bool) : Fin (n + 1) → Fin (countTrue k + 1) :=
  Fin.cases 0 (fun i ↦ ⟨cumsumBool k i, Nat.lt_succ_of_le (cumsumBool_le_countTrue k i)⟩)

theorem cumsumSurj_def (k : Fin n → Bool) : cumsumSurj k =
    Fin.cases 0 (fun i ↦ ⟨cumsumBool k i, Nat.lt_succ_of_le (cumsumBool_le_countTrue k i)⟩) := by
  rfl
@[simp] theorem cumsumSurj_zero (k : Fin n → Bool) : cumsumSurj k 0 = 0 := by rfl
@[simp] theorem cumsumSurj_succ (k : Fin n → Bool) (i : Fin n) :
    cumsumSurj k i.succ = ⟨cumsumBool k i, Nat.lt_succ_of_le (cumsumBool_le_countTrue k i)⟩ := by
  rfl

/-- `cumsumSurj k` is monotone. -/
theorem cumsumSurj_mono (k : Fin n → Bool) : Monotone (cumsumSurj k) := by
  intro a b
  refine Fin.cases (fun _ ↦ Fin.zero_le _) (fun i ↦ ?_) a
  refine Fin.cases (fun hab ↦ (Nat.not_lt_zero i.val (Fin.le_def.mp hab)).elim) (fun j hab ↦ ?_) b
  exact Fin.le_def.mpr
    (cumsumBool_mono k (Fin.le_def.mpr (Nat.le_of_succ_le_succ (Fin.le_def.mp hab))))

/-- `cumsumSurj k` is surjective and therefore defines an epimorphism. -/
theorem cumsumSurj_surjective (k : Fin n → Bool) : Function.Surjective (cumsumSurj k) :=
  fun y ↦ Fin.cases ⟨0, rfl⟩ (fun j ↦ ⟨(findIdx k j).succ, Fin.ext (by simp)⟩) y

theorem epi_cumsumSurj (k : Fin n → Bool) : Epi (idxMkHom (cumsumSurj k)) :=
  (epi_iff_surjective _).mpr (cumsumSurj_surjective k)

/-- Whenever `k i = false`, `cumsumSurj k` collapses `i.succ` to `i.castSucc`. -/
theorem cumsumSurj_succ_of_false {k : Fin n → Bool} {i : Fin n} (hi : k i = false) :
    cumsumSurj k i.succ = cumsumSurj k i.castSucc := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    refine Fin.cases (fun h0 ↦ Fin.ext ?_) (fun j hj ↦ Fin.ext ?_) i hi
    · change (cumsumSurj k (0 : Fin (m + 1)).succ).val = (cumsumSurj k 0).val
      rw [cumsumSurj_succ, cumsumSurj_zero]; dsimp only
      rw [cumsumBool_def, Fin.val_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hx; rw [Fin.le_zero_iff.mp hx.1, h0] at hx; exact Bool.noConfusion hx.2
    · have hcast : j.succ.castSucc = j.castSucc.succ := rfl
      rw [hcast, cumsumSurj_succ, cumsumSurj_succ]; exact cumsumBool_succ_of_false hj

/-- Whenever `k i = true`, `cumsumSurj k` creates a new quotient value `+ 1` at `i.succ`. -/
theorem cumsumSurj_succ_of_true {k : Fin n → Bool} {i : Fin n} (hi : k i = true) :
    (cumsumSurj k i.succ).val = (cumsumSurj k i.castSucc).val + 1 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    refine Fin.cases (fun h0 ↦ ?_) (fun j hj ↦ ?_) i hi
    · change (cumsumSurj k (0 : Fin (m + 1)).succ).val = (cumsumSurj k 0).val + 1
      rw [cumsumSurj_succ, cumsumSurj_zero]; dsimp only
      rw [cumsumBool_def, Fin.val_zero]
      have hEq : Finset.univ.filter (fun x : Fin (m + 1) ↦ x ≤ 0 ∧ k x = true) = {0} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hx ↦ Fin.le_zero_iff.mp hx.1, by rintro rfl; exact ⟨le_rfl, h0⟩⟩
      rw [hEq, Finset.card_singleton]
    · have hcast : j.succ.castSucc = j.castSucc.succ := rfl
      rw [hcast, cumsumSurj_succ, cumsumSurj_succ]; exact cumsumBool_succ_of_true hj

section Ismember

variable {nA nB nC : ℕ}
  (u : Skeleton.mk.{0} nA ⟶ Skeleton.mk.{0} nC) (v : Skeleton.mk.{0} nB ⟶ Skeleton.mk.{0} nC)

/-- Logical membership mask for `[k, p] = ismember(u, v)` on `Fin nA`. -/
def ismemberMask : Fin nA → Bool := fun i ↦ decide (∃ j : Fin nB, idxMkFun v j = idxMkFun u i)

theorem ismemberMask_def (i : Fin nA) :
    ismemberMask u v i = decide (∃ j : Fin nB, idxMkFun v j = idxMkFun u i) := by rfl

@[simp] theorem ismemberMask_eq_true_iff (i : Fin nA) :
    ismemberMask u v i = true ↔ idxMkFun u i ∈ Set.range (idxMkFun v) := by
  simp [ismemberMask_def, Set.mem_range]

/-- First matching index `j : Fin nB` with `v j = u i` (`p` in `[k, p] = ismember(u, v)`). -/
def ismemberLookup (i : Fin nA) (hi : ismemberMask u v i = true) : Fin nB :=
  Fin.find (fun j : Fin nB ↦ idxMkFun v j = idxMkFun u i)
    ((ismemberMask_eq_true_iff u v i).mp hi)

@[simp] theorem idxMkFun_ismemberLookup (i : Fin nA) (hi : ismemberMask u v i = true) :
    idxMkFun v (ismemberLookup u v i hi) = idxMkFun u i :=
  Fin.find_spec (p := fun j : Fin nB ↦ idxMkFun v j = idxMkFun u i)
    ((ismemberMask_eq_true_iff u v i).mp hi)

end Ismember

/-- `ismember` factorization test: `f` factors through `m` iff `range f ⊆ range m`. -/
theorem exists_comp_eq_iff_range_subset {Z X Y : Skeleton.{0}} (f : Z ⟶ Y) (m : X ⟶ Y) :
    (∃ h : Z ⟶ X, h ≫ m = f) ↔ Set.range (idxFun f) ⊆ Set.range (idxFun m) := by
  constructor
  · rintro ⟨h, rfl⟩ _ ⟨z, rfl⟩; exact ⟨idxFun h z, rfl⟩
  · intro hsub
    refine ⟨idxHom (fun z ↦ Fin.find (fun j : Fin X.len ↦ idxFun m j = idxFun f z) (hsub ⟨z, rfl⟩)),
      idxHom_ext fun z ↦ ?_⟩
    rw [idxFun_comp, idxFun_idxHom]
    exact Fin.find_spec (p := fun j : Fin X.len ↦ idxFun m j = idxFun f z) (hsub ⟨z, rfl⟩)

/-- Unique factorization through a monomorphism `m` iff `range f ⊆ range m`. -/
theorem existsUnique_comp_eq_iff_range_subset {Z X Y : Skeleton.{0}}
    (f : Z ⟶ Y) (m : X ⟶ Y) [Mono m] :
    (∃! h : Z ⟶ X, h ≫ m = f) ↔ Set.range (idxFun f) ⊆ Set.range (idxFun m) := by
  constructor
  · rintro ⟨h, hh, _⟩; exact (exists_comp_eq_iff_range_subset f m).mp ⟨h, hh⟩
  · intro hsub
    obtain ⟨h, hh⟩ := (exists_comp_eq_iff_range_subset f m).mpr hsub
    exact ⟨h, hh, fun _ hh' ↦ (cancel_mono m).mp (hh'.trans hh.symm)⟩

end SubobjectQuotient

/-! ### Section 2: Binary Products (`ind2sub` and `sub2ind`) -/

section Products

variable {Z : Skeleton.{0}} {n₁ n₂ : ℕ}

/-- First projection `π₁ : mk (n₁ * n₂) ⟶ mk n₁` via column-major `ind2sub([n₁, n₂], ·)`
(`p ↦ p % n₁` in 0-based `Fin`). -/
def ind2subLeft (n₁ n₂ : ℕ) : Skeleton.mk.{0} (n₁ * n₂) ⟶ Skeleton.mk.{0} n₁ :=
  idxMkHom (fun p : Fin (n₁ * n₂) ↦ (finProdFinEquiv.symm (p.cast (Nat.mul_comm n₁ n₂))).2)

/-- Second projection `π₂ : mk (n₁ * n₂) ⟶ mk n₂` via column-major `ind2sub([n₁, n₂], ·)`
(`p ↦ p / n₁` in 0-based `Fin`). -/
def ind2subRight (n₁ n₂ : ℕ) : Skeleton.mk.{0} (n₁ * n₂) ⟶ Skeleton.mk.{0} n₂ :=
  idxMkHom (fun p : Fin (n₁ * n₂) ↦ (finProdFinEquiv.symm (p.cast (Nat.mul_comm n₁ n₂))).1)

/-- Column-major product pairing `⟨f, g⟩ : Z ⟶ mk (n₁ * n₂)` via `sub2ind([n₁, n₂], f, g)`
(`z ↦ f z + n₁ * g z` in 0-based `Fin`). -/
def sub2ind (f : Z ⟶ Skeleton.mk.{0} n₁) (g : Z ⟶ Skeleton.mk.{0} n₂) :
    Z ⟶ Skeleton.mk.{0} (n₁ * n₂) :=
  idxOfFin (fun z : Fin Z.len ↦
    (finProdFinEquiv (idxToFin g z, idxToFin f z)).cast (Nat.mul_comm n₂ n₁))

theorem ind2subLeft_def (n₁ n₂ : ℕ) : ind2subLeft n₁ n₂ =
    idxMkHom (fun p : Fin (n₁ * n₂) ↦ (finProdFinEquiv.symm (p.cast (Nat.mul_comm n₁ n₂))).2) := by
  rfl
theorem ind2subRight_def (n₁ n₂ : ℕ) : ind2subRight n₁ n₂ =
    idxMkHom (fun p : Fin (n₁ * n₂) ↦ (finProdFinEquiv.symm (p.cast (Nat.mul_comm n₁ n₂))).1) := by
  rfl
theorem sub2ind_def (f : Z ⟶ Skeleton.mk.{0} n₁) (g : Z ⟶ Skeleton.mk.{0} n₂) : sub2ind f g =
    idxOfFin (fun z : Fin Z.len ↦
      (finProdFinEquiv (idxToFin g z, idxToFin f z)).cast (Nat.mul_comm n₂ n₁)) := by rfl
@[simp] theorem idxMkFun_ind2subLeft_val (n₁ n₂ : ℕ) (p : Fin (n₁ * n₂)) :
    (idxMkFun (ind2subLeft n₁ n₂) p).val = p.val % n₁ := by rfl
@[simp] theorem idxMkFun_ind2subRight_val (n₁ n₂ : ℕ) (p : Fin (n₁ * n₂)) :
    (idxMkFun (ind2subRight n₁ n₂) p).val = p.val / n₁ := by rfl
@[simp] theorem idxToFin_sub2ind_val (f : Z ⟶ Skeleton.mk.{0} n₁) (g : Z ⟶ Skeleton.mk.{0} n₂)
    (z : Fin Z.len) :
    (idxToFin (sub2ind f g) z).val = (idxToFin f z).val + n₁ * (idxToFin g z).val := by rfl

/-- `π₁ ∘ sub2ind(f, g) = f`. -/
theorem sub2ind_comp_left (f : Z ⟶ Skeleton.mk.{0} n₁) (g : Z ⟶ Skeleton.mk.{0} n₂) :
    sub2ind f g ≫ ind2subLeft n₁ n₂ = f :=
  idxToFin_ext fun z ↦ Fin.ext <| by
    rw [idxToFin_comp_mk, idxMkFun_ind2subLeft_val, idxToFin_sub2ind_val,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (idxToFin f z).isLt]

/-- `π₂ ∘ sub2ind(f, g) = g`. -/
theorem sub2ind_comp_right (f : Z ⟶ Skeleton.mk.{0} n₁) (g : Z ⟶ Skeleton.mk.{0} n₂) :
    sub2ind f g ≫ ind2subRight n₁ n₂ = g :=
  idxToFin_ext fun z ↦ Fin.ext <| by
    have hpos : 0 < n₁ := by have := (idxToFin f z).isLt; omega
    rw [idxToFin_comp_mk, idxMkFun_ind2subRight_val, idxToFin_sub2ind_val,
      Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (idxToFin f z).isLt, Nat.zero_add]

/-- Uniqueness of the `sub2ind` product pairing morphism. -/
theorem sub2ind_unique {f : Z ⟶ Skeleton.mk.{0} n₁} {g : Z ⟶ Skeleton.mk.{0} n₂}
    {h : Z ⟶ Skeleton.mk.{0} (n₁ * n₂)}
    (hl : h ≫ ind2subLeft n₁ n₂ = f) (hr : h ≫ ind2subRight n₁ n₂ = g) : h = sub2ind f g := by
  apply idxToFin_ext; intro z; apply Fin.ext
  have h1 : idxMkFun (ind2subLeft n₁ n₂) (idxToFin h z) = idxToFin f z := by
    simpa only [idxToFin_comp_mk] using congrArg (fun u ↦ idxToFin u z) hl
  have h2 : idxMkFun (ind2subRight n₁ n₂) (idxToFin h z) = idxToFin g z := by
    simpa only [idxToFin_comp_mk] using congrArg (fun u ↦ idxToFin u z) hr
  rw [idxToFin_sub2ind_val, ← h1, ← h2, idxMkFun_ind2subLeft_val, idxMkFun_ind2subRight_val]
  exact (Nat.mod_add_div (idxToFin h z).val n₁).symm

/-- Universal property of binary products in `FintypeCat.Skeleton.{0}` via `ind2sub`/`sub2ind`. -/
def idxBinaryFanIsLimit (n₁ n₂ : ℕ) :
    IsLimit (BinaryFan.mk (ind2subLeft n₁ n₂) (ind2subRight n₁ n₂)) :=
  BinaryFan.isLimitMk (fun s ↦ sub2ind s.fst s.snd)
    (fun s ↦ sub2ind_comp_left s.fst s.snd) (fun s ↦ sub2ind_comp_right s.fst s.snd)
    (fun _ _ hl hr ↦ sub2ind_unique hl hr)

end Products

/-! ### Section 3: Binary Coproducts (Vector Concatenation) -/

section Coproducts

variable {B : Skeleton.{0}} {n₁ n₂ : ℕ}

/-- Left coproduct injection `ι₁ : mk n₁ ⟶ mk (n₁ + n₂)`. -/
def coprodInl (n₁ n₂ : ℕ) : Skeleton.mk.{0} n₁ ⟶ Skeleton.mk.{0} (n₁ + n₂) :=
  idxMkHom (Fin.castAdd n₂)

/-- Right coproduct injection `ι₂ : mk n₂ ⟶ mk (n₁ + n₂)`. -/
def coprodInr (n₁ n₂ : ℕ) : Skeleton.mk.{0} n₂ ⟶ Skeleton.mk.{0} (n₁ + n₂) :=
  idxMkHom (Fin.natAdd n₁)

/-- Coproduct copairing `[f; g] : mk (n₁ + n₂) ⟶ B` by vector concatenation. -/
def coprodDesc (f : Skeleton.mk.{0} n₁ ⟶ B) (g : Skeleton.mk.{0} n₂ ⟶ B) :
    Skeleton.mk.{0} (n₁ + n₂) ⟶ B :=
  idxHom (X := Skeleton.mk.{0} (n₁ + n₂))
    (Fin.addCases (fun i : Fin n₁ ↦ idxFun f i) (fun j : Fin n₂ ↦ idxFun g j))

theorem coprodInl_def (n₁ n₂ : ℕ) : coprodInl n₁ n₂ = idxMkHom (Fin.castAdd n₂) := by rfl
theorem coprodInr_def (n₁ n₂ : ℕ) : coprodInr n₁ n₂ = idxMkHom (Fin.natAdd n₁) := by rfl
theorem coprodDesc_def (f : Skeleton.mk.{0} n₁ ⟶ B) (g : Skeleton.mk.{0} n₂ ⟶ B) :
    coprodDesc f g = idxHom (X := Skeleton.mk.{0} (n₁ + n₂))
      (Fin.addCases (fun i : Fin n₁ ↦ idxFun f i) (fun j : Fin n₂ ↦ idxFun g j)) := by rfl
@[simp] theorem idxMkFun_coprodInl (n₁ n₂ : ℕ) (i : Fin n₁) :
    idxMkFun (coprodInl n₁ n₂) i = Fin.castAdd n₂ i := by rfl
@[simp] theorem idxMkFun_coprodInr (n₁ n₂ : ℕ) (j : Fin n₂) :
    idxMkFun (coprodInr n₁ n₂) j = Fin.natAdd n₁ j := by rfl
@[simp] theorem idxFun_coprodDesc_castAdd (f : Skeleton.mk.{0} n₁ ⟶ B)
    (g : Skeleton.mk.{0} n₂ ⟶ B) (i : Fin n₁) :
    idxFun (coprodDesc f g) (Fin.castAdd n₂ i) = idxFun f i := by
  change Fin.addCases (fun i : Fin n₁ ↦ idxFun f i) (fun j : Fin n₂ ↦ idxFun g j)
    (Fin.castAdd n₂ i) = idxFun f i
  exact Fin.addCases_left i
@[simp] theorem idxFun_coprodDesc_natAdd (f : Skeleton.mk.{0} n₁ ⟶ B)
    (g : Skeleton.mk.{0} n₂ ⟶ B) (j : Fin n₂) :
    idxFun (coprodDesc f g) (Fin.natAdd n₁ j) = idxFun g j := by
  change Fin.addCases (fun i : Fin n₁ ↦ idxFun f i) (fun j : Fin n₂ ↦ idxFun g j)
    (Fin.natAdd n₁ j) = idxFun g j
  exact Fin.addCases_right j

/-- `ι₁ ≫ coprodDesc f g = f`. -/
theorem coprodInl_comp_desc (f : Skeleton.mk.{0} n₁ ⟶ B) (g : Skeleton.mk.{0} n₂ ⟶ B) :
    coprodInl n₁ n₂ ≫ coprodDesc f g = f := idxHom_ext fun i ↦ idxFun_coprodDesc_castAdd f g i

/-- `ι₂ ≫ coprodDesc f g = g`. -/
theorem coprodInr_comp_desc (f : Skeleton.mk.{0} n₁ ⟶ B) (g : Skeleton.mk.{0} n₂ ⟶ B) :
    coprodInr n₁ n₂ ≫ coprodDesc f g = g := idxHom_ext fun j ↦ idxFun_coprodDesc_natAdd f g j

/-- Uniqueness of the coproduct copairing morphism. -/
theorem coprodDesc_unique {f : Skeleton.mk.{0} n₁ ⟶ B} {g : Skeleton.mk.{0} n₂ ⟶ B}
    {h : Skeleton.mk.{0} (n₁ + n₂) ⟶ B}
    (hl : coprodInl n₁ n₂ ≫ h = f) (hr : coprodInr n₁ n₂ ≫ h = g) : h = coprodDesc f g := by
  apply idxHom_ext; intro x
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x
  · rw [idxFun_coprodDesc_castAdd]; exact congrArg (fun u ↦ idxFun u i) hl
  · rw [idxFun_coprodDesc_natAdd]; exact congrArg (fun u ↦ idxFun u j) hr

/-- Universal property of binary coproducts in `FintypeCat.Skeleton.{0}` by concatenation. -/
def idxBinaryCofanIsColimit (n₁ n₂ : ℕ) :
    IsColimit (BinaryCofan.mk (coprodInl n₁ n₂) (coprodInr n₁ n₂)) :=
  BinaryCofan.isColimitMk (fun s ↦ coprodDesc s.inl s.inr)
    (fun s ↦ coprodInl_comp_desc s.inl s.inr) (fun s ↦ coprodInr_comp_desc s.inl s.inr)
    (fun _ _ hl hr ↦ coprodDesc_unique hl hr)

end Coproducts

/-! ### Section 4: Pullbacks (General and Along Monomorphisms) -/

section Pullbacks

variable {Z : Skeleton.{0}} {nA nB nC : ℕ}
  (u : Skeleton.mk.{0} nA ⟶ Skeleton.mk.{0} nC) (v : Skeleton.mk.{0} nB ⟶ Skeleton.mk.{0} nC)

/-- Logical mask on `Fin (nA * nB)` selecting pairs `(i, j)` with `u i = v j`. -/
def pullbackMask : Fin (nA * nB) → Bool :=
  fun p ↦ decide (idxMkFun u (idxMkFun (ind2subLeft nA nB) p) =
    idxMkFun v (idxMkFun (ind2subRight nA nB) p))

theorem pullbackMask_def (p : Fin (nA * nB)) :
    pullbackMask u v p = decide (idxMkFun u (idxMkFun (ind2subLeft nA nB) p) =
      idxMkFun v (idxMkFun (ind2subRight nA nB) p)) := by rfl
@[simp] theorem pullbackMask_eq_true_iff (p : Fin (nA * nB)) :
    pullbackMask u v p = true ↔ idxMkFun u (idxMkFun (ind2subLeft nA nB) p) =
      idxMkFun v (idxMkFun (ind2subRight nA nB) p) := by simp [pullbackMask_def]

/-- First projection of the general pullback `π₁(find(k))`. -/
def pullbackFst : Skeleton.mk.{0} (countTrue (pullbackMask u v)) ⟶ Skeleton.mk.{0} nA :=
  findHom (pullbackMask u v) ≫ ind2subLeft nA nB

/-- Second projection of the general pullback `π₂(find(k))`. -/
def pullbackSnd : Skeleton.mk.{0} (countTrue (pullbackMask u v)) ⟶ Skeleton.mk.{0} nB :=
  findHom (pullbackMask u v) ≫ ind2subRight nA nB

theorem pullbackFst_def : pullbackFst u v = findHom (pullbackMask u v) ≫ ind2subLeft nA nB := by rfl
theorem pullbackSnd_def : pullbackSnd u v = findHom (pullbackMask u v) ≫ ind2subRight nA nB := by
  rfl

/-- Commutativity of the general pullback square. -/
theorem pullback_condition : pullbackFst u v ≫ u = pullbackSnd u v ≫ v := by
  apply idxMkHom_ext; intro r
  simpa only [pullbackFst_def, pullbackSnd_def, idxMkFun_comp, idxMkFun_findHom] using
    (pullbackMask_eq_true_iff u v (findIdx (pullbackMask u v) r)).mp (findIdx_mem _ r)

/-- First projection of the monomorphism pullback (`pi1 = find(k)` for `ismember(u, v)`). -/
def monoPullbackFst : Skeleton.mk.{0} (countTrue (ismemberMask u v)) ⟶ Skeleton.mk.{0} nA :=
  findHom (ismemberMask u v)

/-- Second projection of the monomorphism pullback (`pi2 = p(k)` for `ismember(u, v)`). -/
def monoPullbackSnd : Skeleton.mk.{0} (countTrue (ismemberMask u v)) ⟶ Skeleton.mk.{0} nB :=
  idxMkHom (fun r ↦ ismemberLookup u v (findIdx (ismemberMask u v) r)
    (findIdx_mem (ismemberMask u v) r))

theorem monoPullbackFst_def : monoPullbackFst u v = findHom (ismemberMask u v) := by rfl
theorem monoPullbackSnd_def : monoPullbackSnd u v = idxMkHom (fun r ↦ ismemberLookup u v
    (findIdx (ismemberMask u v) r) (findIdx_mem (ismemberMask u v) r)) := by rfl

/-- Commutativity of the `ismember` pullback square. -/
theorem monoPullback_condition : monoPullbackFst u v ≫ u = monoPullbackSnd u v ≫ v := by
  apply idxMkHom_ext; intro r
  rw [monoPullbackFst_def, monoPullbackSnd_def, idxMkFun_comp, idxMkFun_comp,
    idxMkFun_findHom, idxMkFun_idxMkHom]
  exact (idxMkFun_ismemberLookup u v (findIdx (ismemberMask u v) r) (findIdx_mem _ r)).symm

section PullbackLifts

variable {u v}

private theorem pullbackMask_sub2ind (f : Z ⟶ Skeleton.mk.{0} nA) (g : Z ⟶ Skeleton.mk.{0} nB)
    (w : f ≫ u = g ≫ v) (z : Fin Z.len) : pullbackMask u v (idxToFin (sub2ind f g) z) = true := by
  rw [pullbackMask_eq_true_iff]
  have h1 : idxMkFun (ind2subLeft nA nB) (idxToFin (sub2ind f g) z) = idxToFin f z := by
    simpa only [idxToFin_comp_mk] using congrArg (fun h ↦ idxToFin h z) (sub2ind_comp_left f g)
  have h2 : idxMkFun (ind2subRight nA nB) (idxToFin (sub2ind f g) z) = idxToFin g z := by
    simpa only [idxToFin_comp_mk] using congrArg (fun h ↦ idxToFin h z) (sub2ind_comp_right f g)
  rw [h1, h2]; simpa only [idxToFin_comp_mk] using congrArg (fun h ↦ idxToFin h z) w

/-- Mediating morphism into the general pullback cone. -/
def pullbackLift (f : Z ⟶ Skeleton.mk.{0} nA) (g : Z ⟶ Skeleton.mk.{0} nB) (w : f ≫ u = g ≫ v) :
    Z ⟶ Skeleton.mk.{0} (countTrue (pullbackMask u v)) :=
  idxOfFin (fun z ↦ cumsumIdxOfTrue (pullbackMask_sub2ind f g w z))

private theorem pullbackLift_comp_findHom (f : Z ⟶ Skeleton.mk.{0} nA) (g : Z ⟶ Skeleton.mk.{0} nB)
    (w : f ≫ u = g ≫ v) : pullbackLift f g w ≫ findHom (pullbackMask u v) = sub2ind f g :=
  idxToFin_ext fun z ↦ by
    rw [idxToFin_comp_mk, idxMkFun_findHom]
    exact findIdx_cumsumIdxOfTrue (pullbackMask_sub2ind f g w z)

private theorem ismemberMask_of_comm (f : Z ⟶ Skeleton.mk.{0} nA) (g : Z ⟶ Skeleton.mk.{0} nB)
    (w : f ≫ u = g ≫ v) (z : Fin Z.len) : ismemberMask u v (idxToFin f z) = true := by
  rw [ismemberMask_eq_true_iff]
  exact ⟨idxToFin g z, Eq.symm (by simpa only [idxToFin_comp_mk] using congrArg (idxToFin · z) w)⟩

/-- Mediating morphism into the `ismember` pullback cone along a monomorphism `v`. -/
def monoPullbackLift (f : Z ⟶ Skeleton.mk.{0} nA) (g : Z ⟶ Skeleton.mk.{0} nB)
    (w : f ≫ u = g ≫ v) : Z ⟶ Skeleton.mk.{0} (countTrue (ismemberMask u v)) :=
  idxOfFin (fun z ↦ cumsumIdxOfTrue (ismemberMask_of_comm f g w z))

end PullbackLifts

/-- Universal property of general pullbacks in `FintypeCat.Skeleton.{0}`. -/
def idxPullbackIsLimit :
    IsLimit (PullbackCone.mk (pullbackFst u v) (pullbackSnd u v) (pullback_condition u v)) :=
  PullbackCone.IsLimit.mk (pullback_condition u v)
    (fun s ↦ pullbackLift s.fst s.snd s.condition)
    (fun s ↦ by
      rw [pullbackFst_def, ← Category.assoc, pullbackLift_comp_findHom, sub2ind_comp_left])
    (fun s ↦ by
      rw [pullbackSnd_def, ← Category.assoc, pullbackLift_comp_findHom, sub2ind_comp_right])
    (fun s _ hl hr ↦ by
      have _ : Mono (findHom (pullbackMask u v)) := mono_findHom _
      apply (cancel_mono (findHom (pullbackMask u v))).mp
      rw [pullbackLift_comp_findHom]
      exact sub2ind_unique (by simpa only [pullbackFst_def, Category.assoc] using hl)
        (by simpa only [pullbackSnd_def, Category.assoc] using hr))

/-- Universal property of pullbacks along a monomorphism `v` via `ismember(u, v)`. -/
def idxMonoPullbackIsLimit [Mono v] :
    IsLimit (PullbackCone.mk (monoPullbackFst u v) (monoPullbackSnd u v)
      (monoPullback_condition u v)) := by
  have hfst : ∀ s : PullbackCone u v,
      monoPullbackLift s.fst s.snd s.condition ≫ monoPullbackFst u v = s.fst := fun s ↦
    idxToFin_ext fun z ↦ by
      rw [monoPullbackFst_def, idxToFin_comp_mk, idxMkFun_findHom]
      exact findIdx_cumsumIdxOfTrue (ismemberMask_of_comm s.fst s.snd s.condition z)
  exact PullbackCone.IsLimit.mk (monoPullback_condition u v)
    (fun s ↦ monoPullbackLift s.fst s.snd s.condition) hfst
    (fun s ↦ (cancel_mono v).mp <| by
      rw [Category.assoc, ← monoPullback_condition u v, ← Category.assoc, hfst s, s.condition])
    (fun s _ hl _ ↦ by
      have _ : Mono (monoPullbackFst u v) := mono_findHom (ismemberMask u v)
      exact (cancel_mono (monoPullbackFst u v)).mp (hl.trans (hfst s).symm))

end Pullbacks

/-! ### Section 5: Equalizers (`find` and `cumsum`) -/

section Equalizers

variable {Z : Skeleton.{0}} {nA nB : ℕ} (u v : Skeleton.mk.{0} nA ⟶ Skeleton.mk.{0} nB)

/-- Characteristic mask `k = (u == v)` for the equalizer of `u, v : mk nA ⟶ mk nB`. -/
def eqMask : Fin nA → Bool := fun i ↦ decide (idxMkFun u i = idxMkFun v i)

theorem eqMask_def (i : Fin nA) : eqMask u v i = decide (idxMkFun u i = idxMkFun v i) := by rfl
@[simp] theorem eqMask_eq_true_iff (i : Fin nA) :
    eqMask u v i = true ↔ idxMkFun u i = idxMkFun v i := by simp [eqMask_def]

/-- Equalizer inclusion `e = find(u == v)`. -/
def eqIncl : Skeleton.mk.{0} (countTrue (eqMask u v)) ⟶ Skeleton.mk.{0} nA := findHom (eqMask u v)

theorem eqIncl_def : eqIncl u v = findHom (eqMask u v) := by rfl

/-- `eqIncl u v` equalizes `u` and `v`. -/
theorem eqIncl_condition : eqIncl u v ≫ u = eqIncl u v ≫ v := by
  apply idxMkHom_ext; intro r
  simpa only [eqIncl_def, idxMkFun_comp, idxMkFun_findHom] using
    (eqMask_eq_true_iff u v (findIdx (eqMask u v) r)).mp (findIdx_mem _ r)

/-- Cumsum factorization map `p = cumsum(u == v)` when the equalizer is nonempty. -/
def eqCumsum (hk : 0 < countTrue (eqMask u v)) :
    Skeleton.mk.{0} nA ⟶ Skeleton.mk.{0} (countTrue (eqMask u v)) :=
  idxMkHom (cumsumIdx (eqMask u v) hk)

theorem eqCumsum_def (hk : 0 < countTrue (eqMask u v)) :
    eqCumsum u v hk = idxMkHom (cumsumIdx (eqMask u v) hk) := by rfl

section EqLifts

variable {u v}

private theorem eqMask_of_comm (f : Z ⟶ Skeleton.mk.{0} nA) (w : f ≫ u = f ≫ v) (z : Fin Z.len) :
    eqMask u v (idxToFin f z) = true := by
  rw [eqMask_eq_true_iff]
  simpa only [idxToFin_comp_mk] using congrArg (fun h ↦ idxToFin h z) w

/-- Mediating morphism into the equalizer fork (uniformly valid even when `countTrue = 0`). -/
def eqLift (f : Z ⟶ Skeleton.mk.{0} nA) (w : f ≫ u = f ≫ v) :
    Z ⟶ Skeleton.mk.{0} (countTrue (eqMask u v)) :=
  idxOfFin (fun z ↦ cumsumIdxOfTrue (eqMask_of_comm f w z))

/-- Whenever the equalizer is nonempty, `eqLift f w = f ≫ eqCumsum u v hk`. -/
theorem eqLift_eq_comp_eqCumsum (hk : 0 < countTrue (eqMask u v))
    (f : Z ⟶ Skeleton.mk.{0} nA) (w : f ≫ u = f ≫ v) : eqLift f w = f ≫ eqCumsum u v hk :=
  idxToFin_ext fun z ↦ by
    rw [idxToFin_comp_mk, eqCumsum_def, idxMkFun_idxMkHom]
    exact cumsumIdxOfTrue_eq_cumsumIdx hk (eqMask_of_comm f w z)

/-- Factorization identity `eqLift f w ≫ eqIncl u v = f`. -/
theorem eqLift_comp_eqIncl (f : Z ⟶ Skeleton.mk.{0} nA) (w : f ≫ u = f ≫ v) :
    eqLift f w ≫ eqIncl u v = f :=
  idxToFin_ext fun z ↦ by
    rw [eqIncl_def, idxToFin_comp_mk, idxMkFun_findHom]
    exact findIdx_cumsumIdxOfTrue (eqMask_of_comm f w z)

/-- Computational `cumsum` equalizer factorization `(f ≫ p) ≫ e = f` (`find(k)(p(f)) = f`). -/
theorem eqCumsum_fac (hk : 0 < countTrue (eqMask u v))
    (f : Z ⟶ Skeleton.mk.{0} nA) (w : f ≫ u = f ≫ v) :
    (f ≫ eqCumsum u v hk) ≫ eqIncl u v = f := by
  rw [← eqLift_eq_comp_eqCumsum hk f w, eqLift_comp_eqIncl]

/-- Uniqueness of the mediating morphism into the equalizer. -/
theorem eqLift_unique {f : Z ⟶ Skeleton.mk.{0} nA} (w : f ≫ u = f ≫ v)
    {h : Z ⟶ Skeleton.mk.{0} (countTrue (eqMask u v))} (hh : h ≫ eqIncl u v = f) :
    h = eqLift f w := by
  have _ : Mono (eqIncl u v) := mono_findHom (eqMask u v)
  exact (cancel_mono (eqIncl u v)).mp (hh.trans (eqLift_comp_eqIncl f w).symm)

end EqLifts

/-- Universal property of equalizers in `FintypeCat.Skeleton.{0}` via `find` and `cumsum`. -/
def idxEqualizerIsLimit : IsLimit (Fork.ofι (eqIncl u v) (eqIncl_condition u v)) :=
  Fork.IsLimit.mk _ (fun s ↦ eqLift s.ι s.condition)
    (fun s ↦ eqLift_comp_eqIncl s.ι s.condition) (fun s _ hh ↦ eqLift_unique s.condition hh)

/-- Concrete 6-element morphism `u = [0, 1, 2, 3, 4, 5]` (0-based for `[1 2 3 4 5 6]`). -/
def eqExampleU : Skeleton.mk.{0} 6 ⟶ Skeleton.mk.{0} 6 := idxMkHom ![(0 : Fin 6), 1, 2, 3, 4, 5]
/-- Concrete 6-element morphism `v = [1, 1, 1, 4, 4, 4]` (0-based for `[2 2 2 5 5 5]`). -/
def eqExampleV : Skeleton.mk.{0} 6 ⟶ Skeleton.mk.{0} 6 := idxMkHom ![(1 : Fin 6), 1, 1, 4, 4, 4]
/-- Concrete 5-element morphism `f = [1, 1, 4, 4, 1]` (0-based for `[2 2 5 5 2]`). -/
def eqExampleF : Skeleton.mk.{0} 5 ⟶ Skeleton.mk.{0} 6 := idxMkHom ![(1 : Fin 6), 1, 4, 4, 1]

/-- The equalizer of `eqExampleU` and `eqExampleV` has cardinality `2` (indices `1` and `4`). -/
theorem eqExample_countTrue : countTrue (eqMask eqExampleU eqExampleV) = 2 := by
  have hmask : eqMask eqExampleU eqExampleV = fun i : Fin 6 ↦
      decide ((![(0 : Fin 6), 1, 2, 3, 4, 5] i) = (![(1 : Fin 6), 1, 1, 4, 4, 4] i)) := by
    funext i; rw [eqMask_def]; rfl
  rw [countTrue_def, hmask]; decide

/-- `eqExampleF` equalizes `eqExampleU` and `eqExampleV`. -/
theorem eqExample_comm : eqExampleF ≫ eqExampleU = eqExampleF ≫ eqExampleV := by
  apply idxMkHom_ext
  decide

/-- Verification of `isequal(f, find(k)(p(f)))` on the concrete 6-element equalizer example. -/
theorem eqExample_fac :
    (eqExampleF ≫ eqCumsum eqExampleU eqExampleV
      (by rw [eqExample_countTrue]; exact Nat.zero_lt_two)) ≫
      eqIncl eqExampleU eqExampleV = eqExampleF :=
  eqCumsum_fac _ eqExampleF eqExample_comm

end Equalizers

/-! ### Section 6: Image Factorizations (`unique`) -/

section ImageFactorization

variable {nA nB : ℕ} (f : Skeleton.mk.{0} nA ⟶ Skeleton.mk.{0} nB)

/-- Logical mask on the codomain `Fin nB` marking the image of `f : mk nA ⟶ mk nB`. -/
def imgMask : Fin nB → Bool := fun y ↦ decide (∃ x : Fin nA, idxMkFun f x = y)

theorem imgMask_def (y : Fin nB) : imgMask f y = decide (∃ x : Fin nA, idxMkFun f x = y) := by rfl
@[simp] theorem imgMask_eq_true_iff (y : Fin nB) :
    imgMask f y = true ↔ y ∈ Set.range (idxMkFun f) := by simp [imgMask_def, Set.mem_range]
@[simp] theorem imgMask_apply (x : Fin nA) : imgMask f (idxMkFun f x) = true :=
  (imgMask_eq_true_iff f (idxMkFun f x)).mpr ⟨x, rfl⟩

/-- Size of the canonical image object `Q` for `f : mk nA ⟶ mk nB`. -/
abbrev imgCount : ℕ := countTrue (imgMask f)

/-- Canonical surjection `q : mk nA ⟶ mk (imgCount f)` from `[Q, r, q] = unique(f)`. -/
def imgQ : Skeleton.mk.{0} nA ⟶ Skeleton.mk.{0} (imgCount f) :=
  idxMkHom (fun x ↦ cumsumIdxOfTrue (imgMask_apply f x))

/-- Canonical section `r : mk (imgCount f) ⟶ mk nA` from `[Q, r, q] = unique(f)`, selecting the
first occurrence of each distinct value in sorted order. -/
def imgSection : Skeleton.mk.{0} (imgCount f) ⟶ Skeleton.mk.{0} nA :=
  idxMkHom (fun j ↦ Fin.find (fun x : Fin nA ↦ idxMkFun f x = findIdx (imgMask f) j)
    ((imgMask_eq_true_iff f (findIdx (imgMask f) j)).mp (findIdx_mem (imgMask f) j)))

theorem imgQ_def : imgQ f = idxMkHom (fun x ↦ cumsumIdxOfTrue (imgMask_apply f x)) := by rfl
theorem imgSection_def : imgSection f = idxMkHom (fun j ↦
    Fin.find (fun x : Fin nA ↦ idxMkFun f x = findIdx (imgMask f) j)
      ((imgMask_eq_true_iff f (findIdx (imgMask f) j)).mp (findIdx_mem (imgMask f) j))) := by rfl

/-- `imgSection f ≫ f` is the sorted image inclusion `findHom (imgMask f)`. -/
theorem imgSection_comp_eq_findHom : imgSection f ≫ f = findHom (imgMask f) :=
  idxMkHom_ext fun j ↦ by
    rw [idxMkFun_comp, imgSection_def, idxMkFun_idxMkHom, idxMkFun_findHom]
    exact Fin.find_spec (p := fun x : Fin nA ↦ idxMkFun f x = findIdx (imgMask f) j)
      ((imgMask_eq_true_iff f (findIdx (imgMask f) j)).mp (findIdx_mem (imgMask f) j))

/-- Section identity `imgSection f ≫ imgQ f = 𝟙 _` (`qr = 1_Q` in diagrammatic order). -/
theorem imgSection_comp_imgQ : imgSection f ≫ imgQ f = 𝟙 (Skeleton.mk.{0} (imgCount f)) := by
  apply idxMkHom_ext; intro j
  have hfj : idxMkFun f (idxMkFun (imgSection f) j) = findIdx (imgMask f) j := by
    simpa only [idxMkFun_comp, idxMkFun_findHom] using
      congrArg (fun h ↦ idxMkFun h j) (imgSection_comp_eq_findHom f)
  apply Fin.ext
  rw [idxMkFun_comp, imgQ_def, idxMkFun_idxMkHom, cumsumIdxOfTrue_val, idxMkFun_id, hfj,
    cumsumBool_findIdx]; omega

/-- `imgQ f` is a split epimorphism with section `imgSection f`. -/
def imgQSplitEpi : SplitEpi (imgQ f) where
  section_ := imgSection f
  id := imgSection_comp_imgQ f

/-- `imgSection f ≫ f` is a monomorphism in `FintypeCat.Skeleton.{0}`. -/
theorem mono_imgSection_comp : Mono (imgSection f ≫ f) := by
  rw [imgSection_comp_eq_findHom]; exact mono_findHom (imgMask f)

/-- Image factorization identity `imgQ f ≫ (imgSection f ≫ f) = f` (`f = (f(r)) q`). -/
theorem imgQ_comp_imgSection_comp : imgQ f ≫ (imgSection f ≫ f) = f := by
  rw [imgSection_comp_eq_findHom]
  apply idxMkHom_ext; intro x
  rw [idxMkFun_comp, imgQ_def, idxMkFun_idxMkHom, idxMkFun_findHom]
  exact findIdx_cumsumIdxOfTrue (imgMask_apply f x)

/-- Canonical `(split epimorphism)`–`monomorphism` factorization of `f` in
`FintypeCat.Skeleton.{0}`. -/
@[expose]
def imgMonoFactorisation : MonoFactorisation f where
  I := Skeleton.mk.{0} (imgCount f)
  m := imgSection f ≫ f
  m_mono := mono_imgSection_comp f
  e := imgQ f
  fac := imgQ_comp_imgSection_comp f

/-- Universal property showing `imgMonoFactorisation f` is a categorical image of `f`. -/
def imgIsImage : IsImage (imgMonoFactorisation f) where
  lift F' := imgSection f ≫ F'.e
  lift_fac F' := by
    change (imgSection f ≫ F'.e) ≫ F'.m = imgSection f ≫ f
    rw [Category.assoc, F'.fac]

end ImageFactorization

end Papers.arxiv_2609_04982
