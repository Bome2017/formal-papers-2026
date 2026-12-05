module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Azem Adibelli and István Tomon, "Ramsey
   theory of low-degree semialgebraic relations", arXiv:2602.18316 (v1),
   https://arxiv.org/abs/2602.18316v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18316.Defs

/-!
# Tuple Functions, Equivalence, Hypercubic Evaluation, and Partial Evaluations

This module formalizes Section 5.1 ("Functions defined on tuples") and the Section 4
tuple-equivalence and evaluation definitions for Azem Adibelli and István Tomon, *Ramsey theory
of low-degree semialgebraic relations* (`arXiv:2602.18316v1`), under standard Lean axioms.

## Main declarations

- **Coordinate deletion & independence**: `IndepOfCoord`, `deleteCoordEmb`, `deleteCoordEquiv`,
  `deleteCoord`, `indepOfCoord_comp_subTuple_of_notMem_range`, `indepOfCoord_comp_deleteCoord`,
  `indepOfCoord_comp_succAbove`, `indepOfCoord_iff_exists_comp_deleteCoord`.
- **Tuple-function equivalence (`ϕ ∼ ϕ'`)**: `TupleEquiv`, `tupleEquiv_iff_exists_orderEmb`,
  `TupleEquiv.refl`, `TupleEquiv.symm`, `TupleEquiv.trans`, `equivalence_tupleEquiv`,
  `TupleEquiv.comp_orderEmbedding`, `TupleEquiv.restrictTupleFun`,
  `tupleEquiv_sub_deleteCoord`, `tupleEquiv_sub_of_indepOfCoord`, `tupleEquiv_zero_iff`,
  `tupleEquiv_one_iff`, `tupleEquiv_two_iff`.
- **Hypercubic & partial evaluations (`ψ_ϕ`, `ψ_ϕ^{(k)}`)**: `singletonOrderEmb`,
  `pairOrderEmb`, `cubeCornerEmb`, `hypercubicEval`, `hypercubicEval_zero`, `hypercubicEval_one`,
  `hypercubicEval_two`, `sliceLeft`, `liftAboveEmb`, `partialCornerEmb`, `partialEval`,
  `partialEval_zero`, `partialEval_self`, `partialEval_append`, `partialEval_append_eq_sum`.
- **Properties (1)–(8) & Lemma 5.1**: `hypercubicEval_cons_pair`,
  `hypercubicEval_cons_pair_eq_sliceLeft` (1); `hypercubicEval_eq_zero_of_indepOfCoord` (2);
  `hypercubicEval_add`, `hypercubicEval_sub`, `hypercubicEval_neg`,
  `hypercubicEval_finset_sum` (3); `hypercubicEval_middle_add` (4);
  `hypercubicEval_eq_of_tupleEquiv` (5); `HasAdjPairs`, `adjPairNatEmb`, `adjPairEmb`,
  `hypercubicEval_fin_eq_sum_box`, `hypercubicEval_fin_eq_sum_adjPairs_attach`,
  `hypercubicEval_fin_eq_sum_adjPairs` (6); `partialEval_eq_zero_of_indepOfCoord` (7);
  `partialEval_step` (8); `boxTuples`, `boxTupleSum`, `boxTupleSum_eq_sum_pi`,
  `exists_hypercubicEval_eq_boxTupleSum` (Lemma 5.1).

## Source correspondence

- `semialgebraic.tex`:
  - Section 4 (lines 234–238): `tupleEquiv_two_iff`, `hypercubicEval_two`.
  - Section 5.1 (lines 336–354): `TupleEquiv`, `hypercubicEval`, `IndepOfCoord`, Properties (1)–(6).
  - Section 5.1, `\label{lemma:phi_construction}` (lines 357–381): `boxTuples`, `boxTupleSum`,
    `exists_hypercubicEval_eq_boxTupleSum`.
  - Section 5.1 (lines 383–392): `partialEval`, `partialEval_append`, Properties (7)–(8).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_18316

private lemma val_succAbove {n : ℕ} (p : Fin (n + 1)) (m : Fin n) :
    (p.succAbove m : ℕ) = if m.1 < p.1 then m.1 else m.1 + 1 := by
  by_cases h : m.1 < p.1
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h), Fin.val_castSucc]
    simp [h]
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using not_lt.mp h), Fin.val_succ]
    simp [h]

private lemma finTwo_eq_one_of_ne_zero {c : Fin 2} (hc : c ≠ 0) : c = 1 :=
  Fin.ext (by have := c.isLt; have := Fin.val_ne_of_ne hc; omega)

/-! ### Small ordered tuple constructors -/

section SmallTuples

/-- Construct the `1`-tuple `Fin 1 ↪o A` with sole entry `x`. -/
def singletonOrderEmb {A : Type*} [LinearOrder A] (x : A) : Fin 1 ↪o A :=
  OrderEmbedding.ofStrictMono (fun _ ↦ x) fun _ _ hij ↦ by omega

/-- Definitional unfolding of `singletonOrderEmb`. -/
theorem singletonOrderEmb_def {A : Type*} [LinearOrder A] (x : A) :
    singletonOrderEmb x =
      OrderEmbedding.ofStrictMono (fun _ ↦ x) (fun _ _ hij ↦ by omega) := by rfl

@[simp, grind =]
theorem singletonOrderEmb_apply {A : Type*} [LinearOrder A] (x : A) (i : Fin 1) :
    singletonOrderEmb x i = x := by rfl

/-- Construct the ordered `2`-tuple `(x, y) : Fin 2 ↪o A` from `hxy : x < y`. -/
def pairOrderEmb {A : Type*} [LinearOrder A] {x y : A} (hxy : x < y) : Fin 2 ↪o A :=
  OrderEmbedding.ofStrictMono (fun i ↦ if i = 0 then x else y) fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all

/-- Definitional unfolding of `pairOrderEmb`. -/
theorem pairOrderEmb_def {A : Type*} [LinearOrder A] {x y : A} (hxy : x < y) :
    (pairOrderEmb hxy : Fin 2 → A) = fun i ↦ if i = 0 then x else y := by rfl

@[simp, grind =]
theorem pairOrderEmb_zero {A : Type*} [LinearOrder A] {x y : A} (hxy : x < y) :
    pairOrderEmb hxy 0 = x := by rfl

@[simp, grind =]
theorem pairOrderEmb_one {A : Type*} [LinearOrder A] {x y : A} (hxy : x < y) :
    pairOrderEmb hxy 1 = y := by rfl

end SmallTuples

/-! ### Coordinate deletion and coordinate independence -/

section CoordIndependence

/-- A function `φ : (Fin D ↪o A) → ℝ` is independent of coordinate `i : Fin D` if `φ a = φ a'`
whenever `a` and `a'` agree on all coordinates `j ≠ i`. -/
def IndepOfCoord {A : Type*} [LinearOrder A] {D : ℕ} (φ : (Fin D ↪o A) → ℝ) (i : Fin D) : Prop :=
  ∀ ⦃a a' : Fin D ↪o A⦄, (∀ j : Fin D, j ≠ i → a j = a' j) → φ a = φ a'

/-- Definitional unfolding of `IndepOfCoord`. -/
theorem indepOfCoord_def {A : Type*} [LinearOrder A] {D : ℕ} (φ : (Fin D ↪o A) → ℝ)
    (i : Fin D) :
    IndepOfCoord φ i =
      (∀ ⦃a a' : Fin D ↪o A⦄, (∀ j : Fin D, j ≠ i → a j = a' j) → φ a = φ a') := by rfl

@[simp, grind =]
theorem indepOfCoord_iff {A : Type*} [LinearOrder A] {D : ℕ} {φ : (Fin D ↪o A) → ℝ}
    {i : Fin D} :
    IndepOfCoord φ i ↔
      ∀ ⦃a a' : Fin D ↪o A⦄, (∀ j : Fin D, j ≠ i → a j = a' j) → φ a = φ a' := Iff.rfl

/-- Precomposing along an order embedding `ι : B ↪o A` preserves coordinate independence. -/
theorem IndepOfCoord.comp_orderEmbedding {A B : Type*} [LinearOrder A] [LinearOrder B] {D : ℕ}
    {φ : (Fin D ↪o A) → ℝ} {i : Fin D} (hφ : IndepOfCoord φ i) (ι : B ↪o A) :
    IndepOfCoord (fun b : Fin D ↪o B ↦ φ (b.trans ι)) i :=
  fun _ _ hbb' ↦ hφ fun j hj ↦ congrArg ι (hbb' j hj)

/-- Restricting a coordinate-independent tuple function to `S : Finset A` preserves coordinate
independence. -/
theorem IndepOfCoord.restrictTupleFun {A : Type*} [LinearOrder A] {D : ℕ}
    {φ : (Fin D ↪o A) → ℝ} {i : Fin D} (hφ : IndepOfCoord φ i) (S : Finset A) :
    IndepOfCoord (restrictTupleFun φ S) i := by
  simpa only [restrictTupleFun_def] using hφ.comp_orderEmbedding (finsetSubtypeEmb S)

/-- Coordinate independence is closed under pointwise addition. -/
theorem IndepOfCoord.add {A : Type*} [LinearOrder A] {D : ℕ} {φ₁ φ₂ : (Fin D ↪o A) → ℝ}
    {i : Fin D} (h₁ : IndepOfCoord φ₁ i) (h₂ : IndepOfCoord φ₂ i) :
    IndepOfCoord (φ₁ + φ₂) i := fun _ _ ha ↦ by simp only [Pi.add_apply]; rw [h₁ ha, h₂ ha]

/-- Coordinate independence is closed under pointwise subtraction. -/
theorem IndepOfCoord.sub {A : Type*} [LinearOrder A] {D : ℕ} {φ₁ φ₂ : (Fin D ↪o A) → ℝ}
    {i : Fin D} (h₁ : IndepOfCoord φ₁ i) (h₂ : IndepOfCoord φ₂ i) :
    IndepOfCoord (φ₁ - φ₂) i := fun _ _ ha ↦ by simp only [Pi.sub_apply]; rw [h₁ ha, h₂ ha]

/-- Coordinate independence is closed under pointwise negation. -/
theorem IndepOfCoord.neg {A : Type*} [LinearOrder A] {D : ℕ} {φ : (Fin D ↪o A) → ℝ}
    {i : Fin D} (hφ : IndepOfCoord φ i) : IndepOfCoord (-φ) i :=
  fun _ _ ha ↦ by simp only [Pi.neg_apply]; rw [hφ ha]

/-- The canonical order embedding `Fin (D - 1) ↪o Fin D` omitting coordinate `i : Fin D`. -/
def deleteCoordEmb {D : ℕ} (i : Fin D) : Fin (D - 1) ↪o Fin D :=
  (Fin.succAboveOrderEmb (Fin.cast (Nat.sub_add_cancel (Fin.pos i)).symm i)).trans
    (Fin.castOrderIso (Nat.sub_add_cancel (Fin.pos i))).toOrderEmbedding

/-- Definitional unfolding of `deleteCoordEmb`. -/
theorem deleteCoordEmb_def {D : ℕ} (i : Fin D) :
    deleteCoordEmb i =
      (Fin.succAboveOrderEmb (Fin.cast (Nat.sub_add_cancel (Fin.pos i)).symm i)).trans
        (Fin.castOrderIso (Nat.sub_add_cancel (Fin.pos i))).toOrderEmbedding := by rfl

@[simp, grind =]
theorem deleteCoordEmb_apply {D : ℕ} (i : Fin D) (j : Fin (D - 1)) :
    (deleteCoordEmb i j : ℕ) = if j.1 < i.1 then j.1 else j.1 + 1 := by
  rw [deleteCoordEmb_def]
  simp only [RelEmbedding.coe_trans, Function.comp_apply, OrderIso.coe_toOrderEmbedding,
    Fin.castOrderIso_apply, Fin.val_cast, Fin.succAboveOrderEmb_apply]
  rw [val_succAbove, Fin.val_cast]

/-- Every image point of `deleteCoordEmb i` is distinct from `i`. -/
theorem deleteCoordEmb_ne {D : ℕ} (i : Fin D) (j : Fin (D - 1)) : deleteCoordEmb i j ≠ i := by
  intro h; have hv := congrArg Fin.val h; rw [deleteCoordEmb_apply] at hv; split_ifs at hv <;> omega

/-- The range of `deleteCoordEmb i` consists of all coordinates other than `i`. -/
theorem mem_range_deleteCoordEmb_iff {D : ℕ} (i k : Fin D) :
    k ∈ Set.range (deleteCoordEmb i) ↔ k ≠ i := by
  refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ deleteCoordEmb_ne i j, fun hne ↦ ?_⟩
  by_cases hlt : k.1 < i.1
  · refine ⟨⟨k.1, by omega⟩, Fin.ext ?_⟩; simp [hlt]
  · refine ⟨⟨k.1 - 1, by omega⟩, Fin.ext ?_⟩
    have hgt : i.1 < k.1 := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm (Fin.val_ne_of_ne hne))
    simp [show ¬ k.1 - 1 < i.1 by omega, show k.1 - 1 + 1 = k.1 by omega]

/-- For `D = d + 1`, `deleteCoordEmb i` equals `Fin.succAboveOrderEmb i`. -/
theorem deleteCoordEmb_succ {d : ℕ} (i : Fin (d + 1)) :
    deleteCoordEmb i = Fin.succAboveOrderEmb i := by
  ext j; rw [deleteCoordEmb_apply, Fin.succAboveOrderEmb_apply, val_succAbove]

/-- Bijection between `Fin D` and order embeddings `Fin (D - 1) ↪o Fin D` when `1 ≤ D`, sending
`i` to `deleteCoordEmb i`. -/
noncomputable def deleteCoordEquiv (D : ℕ) (hD : 1 ≤ D) : Fin D ≃ (Fin (D - 1) ↪o Fin D) :=
  Equiv.ofBijective deleteCoordEmb ⟨fun i₁ i₂ hEq ↦ by
    by_contra hne
    have hmem : i₁ ∈ Set.range (deleteCoordEmb i₂) := (mem_range_deleteCoordEmb_iff i₂ i₁).mpr hne
    rw [← hEq] at hmem; exact (mem_range_deleteCoordEmb_iff i₁ i₁).mp hmem rfl,
    fun J ↦ by
      have hcard : ((Finset.univ : Finset (Fin D)) \ Finset.univ.map J.toEmbedding).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, Finset.card_map, Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
      refine ⟨i, ?_⟩
      have hmap :
          Finset.univ.map J.toEmbedding = Finset.univ.map (deleteCoordEmb i).toEmbedding := by
        ext k; simp only [Finset.mem_map, Finset.mem_univ, true_and]
        have hmem : k ∈ Finset.univ \ Finset.univ.map J.toEmbedding ↔ k = i := by
          rw [hi, Finset.mem_singleton]
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_map, true_and] at hmem
        have hnot : (∃ x, J.toEmbedding x = k) ↔ k ≠ i := by simpa [not_not] using hmem.not
        rw [hnot]
        exact ⟨fun hne ↦ (mem_range_deleteCoordEmb_iff i k).mpr hne,
          fun ⟨x, hx⟩ ↦ hx ▸ deleteCoordEmb_ne i x⟩
      have hcardJ : (Finset.univ.map J.toEmbedding).card = D - 1 := by simp
      exact (Finset.orderEmbOfFin_unique' hcardJ fun x ↦ by rw [hmap]; simp).trans
        (Finset.orderEmbOfFin_unique' hcardJ fun x ↦ by simp).symm⟩

@[simp, grind =]
theorem deleteCoordEquiv_apply {D : ℕ} (hD : 1 ≤ D) (i : Fin D) :
    deleteCoordEquiv D hD i = deleteCoordEmb i := by rfl

/-- Delete coordinate `i : Fin D` from an ordered `D`-tuple `a : Fin D ↪o A`. -/
def deleteCoord {A : Type*} [LinearOrder A] {D : ℕ} (i : Fin D) (a : Fin D ↪o A) :
    Fin (D - 1) ↪o A := subTuple a (deleteCoordEmb i)

/-- Definitional unfolding of `deleteCoord`. -/
theorem deleteCoord_def {A : Type*} [LinearOrder A] {D : ℕ} (i : Fin D) (a : Fin D ↪o A) :
    deleteCoord i a = subTuple a (deleteCoordEmb i) := by rfl

@[simp, grind =]
theorem deleteCoord_apply {A : Type*} [LinearOrder A] {D : ℕ} (i : Fin D) (a : Fin D ↪o A)
    (j : Fin (D - 1)) : deleteCoord i a j = a (deleteCoordEmb i j) := by
  rw [deleteCoord_def, subTuple_apply]

/-- Any tuple function factoring through `subTuple · J` for an index embedding `J` whose range
misses coordinate `i` is independent of coordinate `i`. -/
theorem indepOfCoord_comp_subTuple_of_notMem_range {A : Type*} [LinearOrder A] {D k : ℕ}
    (J : Fin k ↪o Fin D) {i : Fin D} (hi : i ∉ Set.range J) (ξ : (Fin k ↪o A) → ℝ) :
    IndepOfCoord (fun a : Fin D ↪o A ↦ ξ (subTuple a J)) i := by
  intro a a' ha
  have hsub : subTuple a J = subTuple a' J := by
    ext j; rw [subTuple_apply, subTuple_apply]; exact ha (J j) fun hEq ↦ hi ⟨j, hEq⟩
  dsimp only; rw [hsub]

/-- Any function factoring through `deleteCoord i` is independent of coordinate `i`. -/
theorem indepOfCoord_comp_deleteCoord {A : Type*} [LinearOrder A] {D : ℕ} (i : Fin D)
    (ξ : (Fin (D - 1) ↪o A) → ℝ) :
    IndepOfCoord (fun a : Fin D ↪o A ↦ ξ (deleteCoord i a)) i := by
  simpa only [deleteCoord_def] using
    indepOfCoord_comp_subTuple_of_notMem_range (deleteCoordEmb i)
      (fun ⟨j, hj⟩ ↦ deleteCoordEmb_ne i j hj) ξ

/-- Any function factoring through `subTuple · (Fin.succAboveOrderEmb i)` is independent of
coordinate `i`. -/
theorem indepOfCoord_comp_succAbove {A : Type*} [LinearOrder A] {d : ℕ} (i : Fin (d + 1))
    (ξ : (Fin d ↪o A) → ℝ) :
    IndepOfCoord (fun a : Fin (d + 1) ↪o A ↦ ξ (subTuple a (Fin.succAboveOrderEmb i))) i :=
  indepOfCoord_comp_subTuple_of_notMem_range (Fin.succAboveOrderEmb i) (by simp) ξ

/-- A function `θ : (Fin D ↪o A) → ℝ` is independent of coordinate `i : Fin D` if and only if
it factors through `deleteCoord i`. -/
theorem indepOfCoord_iff_exists_comp_deleteCoord {A : Type*} [LinearOrder A] {D : ℕ}
    {θ : (Fin D ↪o A) → ℝ} {i : Fin D} :
    IndepOfCoord θ i ↔
      ∃ ξ : (Fin (D - 1) ↪o A) → ℝ, ∀ a : Fin D ↪o A, θ a = ξ (deleteCoord i a) := by
  refine ⟨fun hθ ↦ ?_, fun ⟨ξ, hξ⟩ a a' ha ↦ by
    rw [hξ a, hξ a']; exact indepOfCoord_comp_deleteCoord i ξ ha⟩
  classical
  refine ⟨fun b ↦ if h : ∃ a : Fin D ↪o A, deleteCoord i a = b then θ h.choose else 0, fun a ↦ ?_⟩
  have hex : ∃ a' : Fin D ↪o A, deleteCoord i a' = deleteCoord i a := ⟨a, rfl⟩
  dsimp only; simp only [hex, ↓reduceDIte]
  refine hθ fun j hj ↦ ?_
  obtain ⟨k, rfl⟩ := (mem_range_deleteCoordEmb_iff i j).mpr hj
  simpa [deleteCoord_apply] using (DFunLike.congr_fun hex.choose_spec k).symm

end CoordIndependence

/-! ### Equivalence relation `ϕ ∼ ϕ'` on tuple functions -/

section TupleEquivalence

/-- Equivalence relation `φ ∼ φ'` on functions `(Fin D ↪o A) → ℝ`: `φ` and `φ'` differ by a sum
of `D` functions each omitting one coordinate (`0` when `D = 0`). -/
def TupleEquiv {A : Type*} [LinearOrder A] {D : ℕ} (φ φ' : (Fin D ↪o A) → ℝ) : Prop :=
  ∃ ρ : Fin D → (Fin (D - 1) ↪o A) → ℝ,
    ∀ a : Fin D ↪o A, φ a = φ' a - ∑ i : Fin D, ρ i (deleteCoord i a)

/-- Definitional unfolding of `TupleEquiv`. -/
theorem tupleEquiv_def {A : Type*} [LinearOrder A] {D : ℕ} (φ φ' : (Fin D ↪o A) → ℝ) :
    TupleEquiv φ φ' =
      (∃ ρ : Fin D → (Fin (D - 1) ↪o A) → ℝ,
        ∀ a : Fin D ↪o A, φ a = φ' a - ∑ i : Fin D, ρ i (deleteCoord i a)) := by rfl

@[simp, grind =]
theorem tupleEquiv_iff {A : Type*} [LinearOrder A] {D : ℕ} {φ φ' : (Fin D ↪o A) → ℝ} :
    TupleEquiv φ φ' ↔
      ∃ ρ : Fin D → (Fin (D - 1) ↪o A) → ℝ,
        ∀ a : Fin D ↪o A, φ a = φ' a - ∑ i : Fin D, ρ i (deleteCoord i a) := Iff.rfl

/-- For `1 ≤ D`, `TupleEquiv φ φ'` matches the sum over all `(D - 1)`-element subsets
`J : Fin (D - 1) ↪o Fin D`. -/
theorem tupleEquiv_iff_exists_orderEmb {A : Type*} [LinearOrder A] {D : ℕ} (hD : 1 ≤ D)
    {φ φ' : (Fin D ↪o A) → ℝ} :
    TupleEquiv φ φ' ↔
      ∃ ρ : (Fin (D - 1) ↪o Fin D) → (Fin (D - 1) ↪o A) → ℝ,
        ∀ a : Fin D ↪o A, φ a = φ' a - ∑ J : Fin (D - 1) ↪o Fin D, ρ J (subTuple a J) := by
  rw [tupleEquiv_iff]
  refine ⟨fun ⟨ρ, hρ⟩ ↦ ⟨fun J b ↦ ρ ((deleteCoordEquiv D hD).symm J) b, fun a ↦ ?_⟩,
    fun ⟨ρ, hρ⟩ ↦ ⟨fun i b ↦ ρ (deleteCoordEmb i) b, fun a ↦ ?_⟩⟩
  · rw [hρ a]; congr 1; rw [← (deleteCoordEquiv D hD).sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [deleteCoord_def, ← deleteCoordEquiv_apply hD i]
    dsimp only; rw [Equiv.symm_apply_apply]
  · rw [hρ a]; congr 1; rw [← (deleteCoordEquiv D hD).sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [deleteCoord_def, deleteCoordEquiv_apply]

/-- Reflexivity of `TupleEquiv`. -/
theorem TupleEquiv.refl {A : Type*} [LinearOrder A] {D : ℕ} (φ : (Fin D ↪o A) → ℝ) :
    TupleEquiv φ φ := ⟨fun _ _ ↦ 0, fun a ↦ by simp⟩

/-- Symmetry of `TupleEquiv`. -/
theorem TupleEquiv.symm {A : Type*} [LinearOrder A] {D : ℕ} {φ φ' : (Fin D ↪o A) → ℝ}
    (h : TupleEquiv φ φ') : TupleEquiv φ' φ := by
  rcases h with ⟨ρ, hρ⟩; refine ⟨fun i b ↦ -ρ i b, fun a ↦ ?_⟩
  have ha := hρ a; simp only [Finset.sum_neg_distrib, sub_neg_eq_add]; linarith

/-- Transitivity of `TupleEquiv`. -/
theorem TupleEquiv.trans {A : Type*} [LinearOrder A] {D : ℕ} {φ φ' φ'' : (Fin D ↪o A) → ℝ}
    (h₁ : TupleEquiv φ φ') (h₂ : TupleEquiv φ' φ'') : TupleEquiv φ φ'' := by
  rcases h₁ with ⟨ρ₁, hρ₁⟩; rcases h₂ with ⟨ρ₂, hρ₂⟩
  refine ⟨fun i b ↦ ρ₁ i b + ρ₂ i b, fun a ↦ ?_⟩; rw [hρ₁ a, hρ₂ a, Finset.sum_add_distrib]; ring

/-- `TupleEquiv` is an equivalence relation on `(Fin D ↪o A) → ℝ`. -/
theorem equivalence_tupleEquiv {A : Type*} [LinearOrder A] {D : ℕ} :
    Equivalence (@TupleEquiv A _ D) := ⟨TupleEquiv.refl, TupleEquiv.symm, TupleEquiv.trans⟩

/-- Precomposing along an order embedding `ι : B ↪o A` preserves `TupleEquiv`. -/
theorem TupleEquiv.comp_orderEmbedding {A B : Type*} [LinearOrder A] [LinearOrder B] {D : ℕ}
    {φ φ' : (Fin D ↪o A) → ℝ} (h : TupleEquiv φ φ') (ι : B ↪o A) :
    TupleEquiv (fun b : Fin D ↪o B ↦ φ (b.trans ι)) (fun b : Fin D ↪o B ↦ φ' (b.trans ι)) := by
  rcases h with ⟨ρ, hρ⟩; refine ⟨fun i c ↦ ρ i (c.trans ι), fun b ↦ ?_⟩
  dsimp only; rw [hρ (b.trans ι)]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdel : deleteCoord i (b.trans ι) = (deleteCoord i b).trans ι := by
    ext j; simp [deleteCoord_apply]
  rw [hdel]

/-- Restricting tuple functions to `S : Finset A` preserves `TupleEquiv`. -/
theorem TupleEquiv.restrictTupleFun {A : Type*} [LinearOrder A] {D : ℕ}
    {φ φ' : (Fin D ↪o A) → ℝ} (h : TupleEquiv φ φ') (S : Finset A) :
    TupleEquiv (restrictTupleFun φ S) (restrictTupleFun φ' S) := by
  simpa only [restrictTupleFun_def] using h.comp_orderEmbedding (finsetSubtypeEmb S)

/-- Subtracting a function factoring through `deleteCoord i` stays in the same `TupleEquiv`
class. -/
theorem tupleEquiv_sub_deleteCoord {A : Type*} [LinearOrder A] {D : ℕ}
    (φ : (Fin D ↪o A) → ℝ) {θ : (Fin D ↪o A) → ℝ} (i : Fin D)
    (ξ : (Fin (D - 1) ↪o A) → ℝ) (hθ : ∀ a : Fin D ↪o A, θ a = ξ (deleteCoord i a)) :
    TupleEquiv (φ - θ) φ := by
  classical
  refine ⟨fun j b ↦ if j = i then ξ b else 0, fun a ↦ ?_⟩
  simp only [Pi.sub_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hθ a]

/-- Subtracting any function independent of coordinate `i` stays in the same `TupleEquiv`
class. -/
theorem tupleEquiv_sub_of_indepOfCoord {A : Type*} [LinearOrder A] {D : ℕ}
    (φ : (Fin D ↪o A) → ℝ) {θ : (Fin D ↪o A) → ℝ} {i : Fin D} (hθ : IndepOfCoord θ i) :
    TupleEquiv (φ - θ) φ := by
  obtain ⟨ξ, hξ⟩ := indepOfCoord_iff_exists_comp_deleteCoord.mp hθ
  exact tupleEquiv_sub_deleteCoord φ i ξ hξ

/-- At `D = 0`, `TupleEquiv φ φ'` holds if and only if `φ = φ'`. -/
theorem tupleEquiv_zero_iff {A : Type*} [LinearOrder A] {φ φ' : (Fin 0 ↪o A) → ℝ} :
    TupleEquiv φ φ' ↔ φ = φ' := by
  rw [tupleEquiv_iff]; refine ⟨fun ⟨_, hρ⟩ ↦ funext fun a ↦ by simpa using hρ a, ?_⟩
  rintro rfl; exact ⟨fun i ↦ Fin.elim0 i, fun a ↦ by simp⟩

/-- At `D = 1`, `TupleEquiv φ φ'` holds if and only if `φ` and `φ'` differ by a constant shift. -/
theorem tupleEquiv_one_iff {A : Type*} [LinearOrder A] {φ φ' : (Fin 1 ↪o A) → ℝ} :
    TupleEquiv φ φ' ↔ ∃ t : ℝ, ∀ a : Fin 1 ↪o A, φ a = φ' a - t := by
  rw [tupleEquiv_iff]
  refine ⟨fun ⟨ρ, hρ⟩ ↦ ⟨ρ 0 (OrderEmbedding.ofStrictMono Fin.elim0 fun i ↦ Fin.elim0 i),
    fun a ↦ ?_⟩, fun ⟨t, ht⟩ ↦ ⟨fun _ _ ↦ t, fun a ↦ by simpa using ht a⟩⟩
  have hsub : deleteCoord 0 a = OrderEmbedding.ofStrictMono Fin.elim0 fun i ↦ Fin.elim0 i := by
    ext i; exact Fin.elim0 i
  simpa [hsub] using hρ a

/-- At `D = 2`, `TupleEquiv φ φ'` matches the existence of unary shifts `ρ₀, ρ₁ : A → ℝ` with
`φ a = φ' a - ρ₀ (a 0) - ρ₁ (a 1)`. -/
theorem tupleEquiv_two_iff {A : Type*} [LinearOrder A] {φ φ' : (Fin 2 ↪o A) → ℝ} :
    TupleEquiv φ φ' ↔ ∃ ρ₀ ρ₁ : A → ℝ, ∀ a : Fin 2 ↪o A, φ a = φ' a - ρ₀ (a 0) - ρ₁ (a 1) := by
  rw [tupleEquiv_iff]
  have h00 : deleteCoordEmb (0 : Fin 2) 0 = 1 := Fin.ext (by rw [deleteCoordEmb_apply]; simp)
  have h10 : deleteCoordEmb (1 : Fin 2) 0 = 0 := Fin.ext (by rw [deleteCoordEmb_apply]; simp)
  refine ⟨fun ⟨ρ, hρ⟩ ↦
    ⟨fun x ↦ ρ 1 (singletonOrderEmb x), fun x ↦ ρ 0 (singletonOrderEmb x), fun a ↦ ?_⟩,
    fun ⟨ρ₀, ρ₁, hρ⟩ ↦ ⟨fun i b ↦ if i = 0 then ρ₁ (b 0) else ρ₀ (b 0), fun a ↦ ?_⟩⟩
  · have h0 : deleteCoord 0 a = singletonOrderEmb (a 1) := by
      ext i; rw [Fin.eq_zero i, deleteCoord_apply, singletonOrderEmb_apply, h00]
    have h1 : deleteCoord 1 a = singletonOrderEmb (a 0) := by
      ext i; rw [Fin.eq_zero i, deleteCoord_apply, singletonOrderEmb_apply, h10]
    have ha := hρ a; rw [Fin.sum_univ_two, h0, h1] at ha; linarith
  · have ha := hρ a; rw [Fin.sum_univ_two]
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simp only [↓reduceIte, hne, deleteCoord_apply, h00, h10]
    linarith

end TupleEquivalence

/-! ### Hypercubic evaluation `ψ_ϕ` and partial evaluations `ψ_ϕ^{(k)}` -/

section HypercubicEval

/-- Corner selector embedding `Fin D ↪o Fin (2 * D)` mapping `i` to `2 * i + 1 - ε i`. -/
def cubeCornerEmb {D : ℕ} (ε : Fin D → Fin 2) : Fin D ↪o Fin (2 * D) :=
  OrderEmbedding.ofStrictMono (fun i ↦ ⟨2 * i.1 + 1 - (ε i).1, by omega⟩) fun i j hij ↦ by
    change 2 * i.1 + 1 - (ε i).1 < 2 * j.1 + 1 - (ε j).1
    have hi := (ε i).isLt; have hj := (ε j).isLt; have hij' : i.1 < j.1 := hij; omega

/-- Definitional unfolding of `cubeCornerEmb`. -/
theorem cubeCornerEmb_def {D : ℕ} (ε : Fin D → Fin 2) :
    (cubeCornerEmb ε : Fin D → Fin (2 * D)) =
      fun i ↦ ⟨2 * i.1 + 1 - (ε i).1, by omega⟩ := by rfl

@[simp, grind =]
theorem cubeCornerEmb_apply {D : ℕ} (ε : Fin D → Fin 2) (i : Fin D) :
    (cubeCornerEmb ε i : ℕ) = 2 * i.1 + 1 - (ε i).1 := by rfl

/-- Hypercubic evaluation `ψ_φ : (Fin (2 * D) ↪o A) → ℝ` of `φ : (Fin D ↪o A) → ℝ`. -/
def hypercubicEval {A : Type*} [LinearOrder A] {D : ℕ} (φ : (Fin D ↪o A) → ℝ)
    (a : Fin (2 * D) ↪o A) : ℝ :=
  ∑ ε : Fin D → Fin 2, (-1 : ℝ) ^ (∑ i : Fin D, (ε i).1) * φ (subTuple a (cubeCornerEmb ε))

/-- Definitional unfolding of `hypercubicEval`. -/
theorem hypercubicEval_def {A : Type*} [LinearOrder A] {D : ℕ} (φ : (Fin D ↪o A) → ℝ)
    (a : Fin (2 * D) ↪o A) :
    hypercubicEval φ a =
      ∑ ε : Fin D → Fin 2,
        (-1 : ℝ) ^ (∑ i : Fin D, (ε i).1) * φ (subTuple a (cubeCornerEmb ε)) := by rfl

/-- At `D = 0`, `hypercubicEval φ a = φ a`. -/
@[simp]
theorem hypercubicEval_zero {A : Type*} [LinearOrder A] (φ : (Fin 0 ↪o A) → ℝ)
    (a : Fin (2 * 0) ↪o A) : hypercubicEval φ a = φ a := by
  rw [hypercubicEval_def]
  have hsub : ∀ ε : Fin 0 → Fin 2, subTuple a (cubeCornerEmb ε) = a :=
    fun ε ↦ by ext i; exact Fin.elim0 i
  simp [hsub]

/-- At `D = 1`, `hypercubicEval φ a = φ (a_1) - φ (a_0)`. -/
theorem hypercubicEval_one {A : Type*} [LinearOrder A] (φ : (Fin 1 ↪o A) → ℝ)
    (a : Fin (2 * 1) ↪o A) :
    hypercubicEval φ a = φ (singletonOrderEmb (a 1)) - φ (singletonOrderEmb (a 0)) := by
  rw [hypercubicEval_def, ← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp, Fin.sum_univ_two]
  have hmk : ∀ c : Fin 2, subTuple a (cubeCornerEmb ((Equiv.funUnique (Fin 1) (Fin 2)).symm c)) =
      singletonOrderEmb (a ⟨1 - c.1, by omega⟩) := fun c ↦ by
    ext i; rw [Fin.eq_zero i, subTuple_apply, singletonOrderEmb_apply]; congr 1
  rw [hmk 0, hmk 1]; simp [sub_eq_add_neg]

/-- At `D = 2`, `hypercubicEval φ (a, b, c, d) = φ(a, c) - φ(a, d) - φ(b, c) + φ(b, d)`. -/
theorem hypercubicEval_two {A : Type*} [LinearOrder A] (φ : (Fin 2 ↪o A) → ℝ)
    (a : Fin (2 * 2) ↪o A) :
    hypercubicEval φ a =
      φ (pairOrderEmb (a.strictMono (by decide : (0 : Fin 4) < 2))) -
      φ (pairOrderEmb (a.strictMono (by decide : (0 : Fin 4) < 3))) -
      φ (pairOrderEmb (a.strictMono (by decide : (1 : Fin 4) < 2))) +
      φ (pairOrderEmb (a.strictMono (by decide : (1 : Fin 4) < 3))) := by
  rw [hypercubicEval_def, ← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [finTwoArrowEquiv_symm_apply, Fin.sum_univ_two]
  have hmk : ∀ (c₀ c₁ : Fin 2) (h : a ⟨1 - c₀.1, by omega⟩ < a ⟨3 - c₁.1, by omega⟩),
      subTuple a (cubeCornerEmb ![c₀, c₁]) = pairOrderEmb h := fun c₀ c₁ h ↦ by
    ext i; fin_cases i
    · rw [subTuple_apply]
      change a (cubeCornerEmb ![c₀, c₁] 0) = pairOrderEmb h 0
      rw [pairOrderEmb_zero]; congr 1
    · rw [subTuple_apply]
      change a (cubeCornerEmb ![c₀, c₁] 1) = pairOrderEmb h 1
      rw [pairOrderEmb_one]; congr 1
  rw [hmk 0 0 (a.strictMono (by decide)), hmk 0 1 (a.strictMono (by decide)),
    hmk 1 0 (a.strictMono (by decide)), hmk 1 1 (a.strictMono (by decide))]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num; ring

/-- Naturality of `hypercubicEval` under precomposition by an order embedding `ι : B ↪o A`. -/
theorem hypercubicEval_comp_orderEmbedding {A B : Type*} [LinearOrder A] [LinearOrder B] {D : ℕ}
    (φ : (Fin D ↪o A) → ℝ) (ι : B ↪o A) (x : Fin (2 * D) ↪o B) :
    hypercubicEval (fun b : Fin D ↪o B ↦ φ (b.trans ι)) x = hypercubicEval φ (x.trans ι) := by
  rw [hypercubicEval_def, hypercubicEval_def]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  have hsub : (subTuple x (cubeCornerEmb ε)).trans ι = subTuple (x.trans ι) (cubeCornerEmb ε) := by
    ext i; simp
  rw [hsub]

/-- Compatibility of `hypercubicEval` with `restrictTupleFun`. -/
theorem hypercubicEval_restrictTupleFun {A : Type*} [LinearOrder A] {D : ℕ}
    (φ : (Fin D ↪o A) → ℝ) (S : Finset A) (x : Fin (2 * D) ↪o S) :
    hypercubicEval (restrictTupleFun φ S) x = hypercubicEval φ (x.trans (finsetSubtypeEmb S)) := by
  simpa only [restrictTupleFun_def] using
    hypercubicEval_comp_orderEmbedding φ (finsetSubtypeEmb S) x

/-- Curried slice `φ(a, ·)` fixing the first `k` coordinates of `φ : (Fin D ↪o A) → ℝ` at
`a : Fin k ↪o A` (`k ≤ D`). -/
def sliceLeft {A : Type*} [LinearOrder A] {D k : ℕ} (hk : k ≤ D) (φ : (Fin D ↪o A) → ℝ)
    (a : Fin k ↪o A) : (Fin (D - k) ↪o {y : A // ∀ i : Fin k, a i < y}) → ℝ :=
  fun b ↦ φ (subTuple (appendOrderEmb a (b.trans (OrderEmbedding.subtype _))
    fun i j ↦ show a i < (b.trans (OrderEmbedding.subtype _)) j from (b j).2 i)
    (Fin.castOrderIso (by omega)).toOrderEmbedding)

/-- Definitional unfolding of `sliceLeft`. -/
theorem sliceLeft_def {A : Type*} [LinearOrder A] {D k : ℕ} (hk : k ≤ D)
    (φ : (Fin D ↪o A) → ℝ) (a : Fin k ↪o A) :
    sliceLeft hk φ a = fun b ↦
      φ (subTuple (appendOrderEmb a (b.trans (OrderEmbedding.subtype _))
        fun i j ↦ show a i < (b.trans (OrderEmbedding.subtype _)) j from (b j).2 i)
        (Fin.castOrderIso (by omega)).toOrderEmbedding) := by rfl

@[simp, grind =]
theorem sliceLeft_apply {A : Type*} [LinearOrder A] {D k : ℕ} (hk : k ≤ D)
    (φ : (Fin D ↪o A) → ℝ) (a : Fin k ↪o A)
    (b : Fin (D - k) ↪o {y : A // ∀ i : Fin k, a i < y}) :
    sliceLeft hk φ a b =
      φ (subTuple (appendOrderEmb a (b.trans (OrderEmbedding.subtype _))
        fun i j ↦ show a i < (b.trans (OrderEmbedding.subtype _)) j from (b j).2 i)
        (Fin.castOrderIso (by omega)).toOrderEmbedding) := by rfl

/-- Lift `b : Fin m ↪o A` with entries strictly exceeding `a : Fin k ↪o A` into
`{y : A // ∀ i : Fin k, a i < y}`. -/
def liftAboveEmb {A : Type*} [LinearOrder A] {k m : ℕ} (a : Fin k ↪o A) (b : Fin m ↪o A)
    (hab : ∀ (i : Fin k) (j : Fin m), a i < b j) :
    Fin m ↪o {y : A // ∀ i : Fin k, a i < y} :=
  OrderEmbedding.ofStrictMono (fun j ↦ ⟨b j, fun i ↦ hab i j⟩) fun _ _ hlt ↦ b.strictMono hlt

/-- Definitional unfolding of `liftAboveEmb`. -/
theorem liftAboveEmb_def {A : Type*} [LinearOrder A] {k m : ℕ} (a : Fin k ↪o A) (b : Fin m ↪o A)
    (hab : ∀ (i : Fin k) (j : Fin m), a i < b j) :
    (liftAboveEmb a b hab : Fin m → {y : A // ∀ i : Fin k, a i < y}) =
      fun j ↦ ⟨b j, fun i ↦ hab i j⟩ := by rfl

@[simp, grind =]
theorem liftAboveEmb_apply {A : Type*} [LinearOrder A] {k m : ℕ} (a : Fin k ↪o A) (b : Fin m ↪o A)
    (hab : ∀ (i : Fin k) (j : Fin m), a i < b j) (j : Fin m) :
    liftAboveEmb a b hab j = ⟨b j, fun i ↦ hab i j⟩ := by rfl

/-- Partial hypercube corner embedding `Fin D ↪o Fin (2 * D - k)` for `k ≤ D`. -/
def partialCornerEmb {D k : ℕ} (hk : k ≤ D) (ε : Fin (D - k) → Fin 2) :
    Fin D ↪o Fin (2 * D - k) :=
  OrderEmbedding.ofStrictMono
    (fun j ↦ if hj : j.1 < k then ⟨j.1, by omega⟩
      else ⟨k + 2 * (j.1 - k) + 1 - (ε ⟨j.1 - k, by omega⟩).1, by omega⟩)
    (fun j₁ j₂ hlt ↦ by
      have hjlt : j₁.1 < j₂.1 := hlt
      by_cases h₁ : j₁.1 < k <;> by_cases h₂ : j₂.1 < k
      · simp [h₁, h₂, hjlt]
      · simp only [h₁, ↓reduceDIte, h₂]; have hε := (ε ⟨j₂.1 - k, by omega⟩).isLt
        change j₁.1 < k + 2 * (j₂.1 - k) + 1 - (ε _).1; omega
      · omega
      · simp only [h₁, ↓reduceDIte, h₂]
        have hε₁ := (ε ⟨j₁.1 - k, by omega⟩).isLt; have hε₂ := (ε ⟨j₂.1 - k, by omega⟩).isLt
        change k + 2 * (j₁.1 - k) + 1 - (ε _).1 < k + 2 * (j₂.1 - k) + 1 - (ε _).1; omega)

/-- Definitional unfolding of `partialCornerEmb`. -/
theorem partialCornerEmb_def {D k : ℕ} (hk : k ≤ D) (ε : Fin (D - k) → Fin 2) :
    (partialCornerEmb hk ε : Fin D → Fin (2 * D - k)) =
      fun j ↦ if hj : j.1 < k then ⟨j.1, by omega⟩
        else ⟨k + 2 * (j.1 - k) + 1 - (ε ⟨j.1 - k, by omega⟩).1, by omega⟩ := by rfl

@[simp, grind =]
theorem partialCornerEmb_apply_lt {D k : ℕ} (hk : k ≤ D) (ε : Fin (D - k) → Fin 2) {j : Fin D}
    (hjk : j.1 < k) : (partialCornerEmb hk ε j : ℕ) = j.1 := by
  rw [partialCornerEmb_def]; dsimp only; simp [hjk]

@[simp, grind =]
theorem partialCornerEmb_apply_ge {D k : ℕ} (hk : k ≤ D) (ε : Fin (D - k) → Fin 2) {j : Fin D}
    (hkj : k ≤ j.1) :
    (partialCornerEmb hk ε j : ℕ) = k + 2 * (j.1 - k) + 1 - (ε ⟨j.1 - k, by omega⟩).1 := by
  rw [partialCornerEmb_def]; dsimp only; simp [not_lt.mpr hkj]

/-- Partial evaluation `ψ_φ^{(k)} : (Fin (2 * D - k) ↪o A) → ℝ` for `k ≤ D`. -/
def partialEval {A : Type*} [LinearOrder A] {D : ℕ} (k : ℕ) (hk : k ≤ D)
    (φ : (Fin D ↪o A) → ℝ) (x : Fin (2 * D - k) ↪o A) : ℝ :=
  ∑ ε : Fin (D - k) → Fin 2,
    (-1 : ℝ) ^ (∑ i : Fin (D - k), (ε i).1) * φ (subTuple x (partialCornerEmb hk ε))

/-- Definitional unfolding of `partialEval`. -/
theorem partialEval_def {A : Type*} [LinearOrder A] {D : ℕ} (k : ℕ) (hk : k ≤ D)
    (φ : (Fin D ↪o A) → ℝ) (x : Fin (2 * D - k) ↪o A) :
    partialEval k hk φ x =
      ∑ ε : Fin (D - k) → Fin 2,
        (-1 : ℝ) ^ (∑ i : Fin (D - k), (ε i).1) * φ (subTuple x (partialCornerEmb hk ε)) := by rfl

/-- At `k = 0`, `partialEval 0` equals `hypercubicEval`. -/
@[simp]
theorem partialEval_zero {A : Type*} [LinearOrder A] {D : ℕ} (φ : (Fin D ↪o A) → ℝ)
    (x : Fin (2 * D - 0) ↪o A) : partialEval 0 (Nat.zero_le D) φ x = hypercubicEval φ x := by
  rw [partialEval_def, hypercubicEval_def]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  congr 2; ext j; rw [subTuple_apply, subTuple_apply]; congr 1; apply Fin.ext
  rw [partialCornerEmb_apply_ge (Nat.zero_le D) ε (Nat.zero_le j.1), cubeCornerEmb_apply]; simp

/-- At `k = D`, `partialEval D` evaluates `φ` directly. -/
theorem partialEval_self {A : Type*} [LinearOrder A] {D : ℕ} (φ : (Fin D ↪o A) → ℝ)
    (x : Fin (2 * D - D) ↪o A) :
    partialEval D le_rfl φ x =
      φ (subTuple x (Fin.castOrderIso (by omega : D = 2 * D - D)).toOrderEmbedding) := by
  rw [partialEval_def]
  have hss : Subsingleton (Fin (D - D) → Fin 2) := by rw [Nat.sub_self]; infer_instance
  let ε₀ : Fin (D - D) → Fin 2 := fun i ↦ Fin.elim0 (Fin.cast (Nat.sub_self D) i)
  rw [Fintype.sum_subsingleton _ ε₀]
  have hsum : (∑ i : Fin (D - D), (ε₀ i).1) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Fin.elim0 (Fin.cast (Nat.sub_self D) i)
  have hsub : subTuple x (partialCornerEmb le_rfl ε₀) =
      subTuple x (Fin.castOrderIso (by omega : D = 2 * D - D)).toOrderEmbedding := by
    ext j; rw [subTuple_apply, subTuple_apply]; congr 1; apply Fin.ext
    rw [partialCornerEmb_apply_lt le_rfl ε₀ j.isLt]; simp
  rw [hsum, pow_zero, one_mul, hsub]

/-- Concatenating `a : Fin k ↪o A` and `b : Fin (2 * (D - k)) ↪o A` relates `partialEval k hk φ`
to `hypercubicEval (sliceLeft hk φ a)`. -/
theorem partialEval_append {A : Type*} [LinearOrder A] {D k : ℕ} (hk : k ≤ D)
    (φ : (Fin D ↪o A) → ℝ) (a : Fin k ↪o A) (b : Fin (2 * (D - k)) ↪o A)
    (hab : ∀ (i : Fin k) (j : Fin (2 * (D - k))), a i < b j) :
    partialEval k hk φ
        (subTuple (appendOrderEmb a b hab)
          (Fin.castOrderIso (by omega : 2 * D - k = k + 2 * (D - k))).toOrderEmbedding) =
      hypercubicEval (sliceLeft hk φ a) (liftAboveEmb a b hab) := by
  rw [partialEval_def, hypercubicEval_def]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  congr 1; rw [sliceLeft_apply]; apply congrArg φ; ext j
  rw [subTuple_apply, subTuple_apply, subTuple_apply, OrderIso.coe_toOrderEmbedding,
    Fin.castOrderIso_apply, OrderIso.coe_toOrderEmbedding, Fin.castOrderIso_apply]
  by_cases hj : j.1 < k
  · have hc1 : Fin.cast (by omega : D = k + (D - k)) j = Fin.castAdd (D - k) ⟨j.1, hj⟩ := by
      ext; simp
    have hc2 : Fin.cast (by omega : 2 * D - k = k + 2 * (D - k)) (partialCornerEmb hk ε j) =
        Fin.castAdd (2 * (D - k)) ⟨j.1, hj⟩ := by
      ext; simp only [Fin.val_cast, partialCornerEmb_apply_lt hk ε hj, Fin.val_castAdd]
    rw [hc1, hc2, appendOrderEmb_castAdd, appendOrderEmb_castAdd]
  · have hkj : k ≤ j.1 := not_lt.mp hj
    have hc1 : Fin.cast (by omega : D = k + (D - k)) j = Fin.natAdd k ⟨j.1 - k, by omega⟩ := by
      ext; simp only [Fin.val_cast, Fin.val_natAdd]; omega
    have hc2 : Fin.cast (by omega : 2 * D - k = k + 2 * (D - k)) (partialCornerEmb hk ε j) =
        Fin.natAdd k (cubeCornerEmb ε ⟨j.1 - k, by omega⟩) := by
      ext; simp only [Fin.val_cast, partialCornerEmb_apply_ge hk ε hkj, Fin.val_natAdd,
        cubeCornerEmb_apply]; omega
    rw [hc1, hc2, appendOrderEmb_natAdd, appendOrderEmb_natAdd]; simp

/-- Expanded hypercube sum for `partialEval k hk φ` on a concatenated input `(a, b)`. -/
theorem partialEval_append_eq_sum {A : Type*} [LinearOrder A] {D k : ℕ} (hk : k ≤ D)
    (φ : (Fin D ↪o A) → ℝ) (a : Fin k ↪o A) (b : Fin (2 * (D - k)) ↪o A)
    (hab : ∀ (i : Fin k) (j : Fin (2 * (D - k))), a i < b j) :
    partialEval k hk φ
        (subTuple (appendOrderEmb a b hab)
          (Fin.castOrderIso (by omega : 2 * D - k = k + 2 * (D - k))).toOrderEmbedding) =
      ∑ ε : Fin (D - k) → Fin 2, (-1 : ℝ) ^ (∑ i : Fin (D - k), (ε i).1) *
        φ (subTuple (appendOrderEmb a (subTuple b (cubeCornerEmb ε))
            (fun i j ↦ by rw [subTuple_apply]; exact hab i _))
          (Fin.castOrderIso (by omega : D = k + (D - k))).toOrderEmbedding) := by
  rw [partialEval_append, hypercubicEval_def]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  congr 1; rw [sliceLeft_apply]; apply congrArg φ; ext j
  rw [subTuple_apply, subTuple_apply, OrderIso.coe_toOrderEmbedding, Fin.castOrderIso_apply]
  by_cases hj : j.1 < k
  · have hc : Fin.cast (by omega : D = k + (D - k)) j = Fin.castAdd (D - k) ⟨j.1, hj⟩ := by
      ext; simp
    rw [hc, appendOrderEmb_castAdd, appendOrderEmb_castAdd]
  · have hkj : k ≤ j.1 := not_lt.mp hj
    have hc : Fin.cast (by omega : D = k + (D - k)) j = Fin.natAdd k ⟨j.1 - k, by omega⟩ := by
      ext; simp only [Fin.val_cast, Fin.val_natAdd]; omega
    rw [hc, appendOrderEmb_natAdd, appendOrderEmb_natAdd]; simp

/-- Naturality of `partialEval` under precomposition by an order embedding `ι : B ↪o A`. -/
theorem partialEval_comp_orderEmbedding {A B : Type*} [LinearOrder A] [LinearOrder B] {D k : ℕ}
    (hk : k ≤ D) (φ : (Fin D ↪o A) → ℝ) (ι : B ↪o A) (x : Fin (2 * D - k) ↪o B) :
    partialEval k hk (fun b : Fin D ↪o B ↦ φ (b.trans ι)) x = partialEval k hk φ (x.trans ι) := by
  rw [partialEval_def, partialEval_def]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  have hsub : (subTuple x (partialCornerEmb hk ε)).trans ι =
      subTuple (x.trans ι) (partialCornerEmb hk ε) := by ext j; simp
  rw [hsub]

/-- Compatibility of `partialEval` with `restrictTupleFun`. -/
theorem partialEval_restrictTupleFun {A : Type*} [LinearOrder A] {D k : ℕ} (hk : k ≤ D)
    (φ : (Fin D ↪o A) → ℝ) (S : Finset A) (x : Fin (2 * D - k) ↪o S) :
    partialEval k hk (restrictTupleFun φ S) x =
      partialEval k hk φ (x.trans (finsetSubtypeEmb S)) := by
  simpa only [restrictTupleFun_def] using
    partialEval_comp_orderEmbedding hk φ (finsetSubtypeEmb S) x

/-- `partialEval` vanishes on the zero function. -/
theorem partialEval_zeroFun {A : Type*} [LinearOrder A] {D k : ℕ} (hk : k ≤ D)
    (x : Fin (2 * D - k) ↪o A) : partialEval k hk (0 : (Fin D ↪o A) → ℝ) x = 0 := by
  simp [partialEval_def]

/-- `partialEval` preserves addition. -/
theorem partialEval_add {A : Type*} [LinearOrder A] {D k : ℕ} (hk : k ≤ D)
    (φ₁ φ₂ : (Fin D ↪o A) → ℝ) (x : Fin (2 * D - k) ↪o A) :
    partialEval k hk (φ₁ + φ₂) x = partialEval k hk φ₁ x + partialEval k hk φ₂ x := by
  simp [partialEval_def, mul_add, Finset.sum_add_distrib]

/-- `partialEval` preserves subtraction. -/
theorem partialEval_sub {A : Type*} [LinearOrder A] {D k : ℕ} (hk : k ≤ D)
    (φ₁ φ₂ : (Fin D ↪o A) → ℝ) (x : Fin (2 * D - k) ↪o A) :
    partialEval k hk (φ₁ - φ₂) x = partialEval k hk φ₁ x - partialEval k hk φ₂ x := by
  simp [partialEval_def, mul_sub, Finset.sum_sub_distrib]

/-- `partialEval` preserves negation. -/
theorem partialEval_neg {A : Type*} [LinearOrder A] {D k : ℕ} (hk : k ≤ D)
    (φ : (Fin D ↪o A) → ℝ) (x : Fin (2 * D - k) ↪o A) :
    partialEval k hk (-φ) x = -partialEval k hk φ x := by
  simp [partialEval_def, Finset.sum_neg_distrib]

/-- `partialEval` preserves finite sums of tuple functions. -/
theorem partialEval_finset_sum {A ι : Type*} [LinearOrder A] {D k : ℕ} (hk : k ≤ D)
    (s : Finset ι) (g : ι → (Fin D ↪o A) → ℝ) (x : Fin (2 * D - k) ↪o A) :
    partialEval k hk (∑ i ∈ s, g i) x = ∑ i ∈ s, partialEval k hk (g i) x := by
  simp only [partialEval_def, Finset.sum_apply, Finset.mul_sum]; exact Finset.sum_comm

end HypercubicEval

/-! ### Algebraic and telescoping properties of hypercubic and partial evaluations -/

section Properties

/-- `hypercubicEval` vanishes on the zero function. -/
theorem hypercubicEval_zeroFun {A : Type*} [LinearOrder A] {D : ℕ} (x : Fin (2 * D) ↪o A) :
    hypercubicEval (0 : (Fin D ↪o A) → ℝ) x = 0 := by
  simpa using partialEval_zeroFun (Nat.zero_le D) x

/-- `hypercubicEval` is additive:
`hypercubicEval (φ₁ + φ₂) x = hypercubicEval φ₁ x + hypercubicEval φ₂ x`. -/
theorem hypercubicEval_add {A : Type*} [LinearOrder A] {D : ℕ} (φ₁ φ₂ : (Fin D ↪o A) → ℝ)
    (x : Fin (2 * D) ↪o A) :
    hypercubicEval (φ₁ + φ₂) x = hypercubicEval φ₁ x + hypercubicEval φ₂ x := by
  simpa using partialEval_add (Nat.zero_le D) φ₁ φ₂ x

/-- `hypercubicEval` preserves subtraction of tuple functions. -/
theorem hypercubicEval_sub {A : Type*} [LinearOrder A] {D : ℕ} (φ₁ φ₂ : (Fin D ↪o A) → ℝ)
    (x : Fin (2 * D) ↪o A) :
    hypercubicEval (φ₁ - φ₂) x = hypercubicEval φ₁ x - hypercubicEval φ₂ x := by
  simpa using partialEval_sub (Nat.zero_le D) φ₁ φ₂ x

/-- `hypercubicEval` commutes with pointwise negation. -/
theorem hypercubicEval_neg {A : Type*} [LinearOrder A] {D : ℕ} (φ : (Fin D ↪o A) → ℝ)
    (x : Fin (2 * D) ↪o A) : hypercubicEval (-φ) x = -hypercubicEval φ x := by
  simpa using partialEval_neg (Nat.zero_le D) φ x

/-- `hypercubicEval` preserves finite sums of tuple functions. -/
theorem hypercubicEval_finset_sum {A ι : Type*} [LinearOrder A] {D : ℕ} (s : Finset ι)
    (g : ι → (Fin D ↪o A) → ℝ) (x : Fin (2 * D) ↪o A) :
    hypercubicEval (∑ i ∈ s, g i) x = ∑ i ∈ s, hypercubicEval (g i) x := by
  simpa using partialEval_finset_sum (Nat.zero_le D) s g x

/-- If `φ` is independent of coordinate `l : Fin D` and `k ≤ l.1`, then `partialEval k hk φ x = 0`.
-/
theorem partialEval_eq_zero_of_indepOfCoord {A : Type*} [LinearOrder A] {D k : ℕ} (hk : k ≤ D)
    {φ : (Fin D ↪o A) → ℝ} {l : Fin D} (hφ : IndepOfCoord φ l) (hkl : k ≤ l.1)
    (x : Fin (2 * D - k) ↪o A) : partialEval k hk φ x = 0 := by
  rw [partialEval_def]
  let m : Fin (D - k) := ⟨l.1 - k, by omega⟩
  let flip : (Fin (D - k) → Fin 2) → (Fin (D - k) → Fin 2) :=
    fun ε ↦ Function.update ε m (1 - ε m)
  refine Finset.sum_involution (fun ε _ ↦ flip ε) ?_ ?_ (fun _ _ ↦ Finset.mem_univ _) ?_
  · intro ε _
    have hagree : ∀ j : Fin D, j ≠ l →
        subTuple x (partialCornerEmb hk ε) j = subTuple x (partialCornerEmb hk (flip ε)) j := by
      intro j hj; simp only [subTuple_apply]; congr 1; apply Fin.ext
      by_cases hjk : j.1 < k
      · rw [partialCornerEmb_apply_lt hk _ hjk, partialCornerEmb_apply_lt hk _ hjk]
      · have hkj : k ≤ j.1 := not_lt.mp hjk
        rw [partialCornerEmb_apply_ge hk _ hkj, partialCornerEmb_apply_ge hk _ hkj]
        have hne : (⟨j.1 - k, by omega⟩ : Fin (D - k)) ≠ m := fun hEq ↦
          hj (Fin.ext (by have hv := congrArg Fin.val hEq; dsimp [m] at hv; omega))
        simp [flip, Function.update_of_ne hne]
    have hsplit_ε : (∑ i : Fin (D - k), (ε i).1) =
        (ε m).1 + ∑ i ∈ Finset.univ.erase m, (ε i).1 :=
      (Finset.add_sum_erase Finset.univ (fun i ↦ (ε i).1) (Finset.mem_univ m)).symm
    have hsplit_f : (∑ i : Fin (D - k), (flip ε i).1) =
        (1 - ε m).1 + ∑ i ∈ Finset.univ.erase m, (ε i).1 := by
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (flip ε i).1) (Finset.mem_univ m)]
      congr 1
      · simp [flip]
      · exact Finset.sum_congr rfl fun i hi ↦ by
          simp [flip, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [(hφ hagree).symm, hsplit_ε, hsplit_f]
    by_cases h0 : ε m = 0
    · rw [h0]; simp [pow_add]
    · rw [finTwo_eq_one_of_ne_zero h0]; simp [pow_add]
  · intro ε _ _ hEq
    have hval := congrFun hEq m; dsimp [flip] at hval; rw [Function.update_self] at hval
    by_cases h0 : ε m = 0
    · rw [h0] at hval; simp at hval
    · rw [finTwo_eq_one_of_ne_zero h0] at hval; simp at hval
  · intro ε _; ext i
    by_cases hi : i = m
    · subst hi; simp only [flip, Function.update_self]
      by_cases h0 : ε m = 0
      · rw [h0]; rfl
      · rw [finTwo_eq_one_of_ne_zero h0]; rfl
    · simp [flip, Function.update_of_ne hi]

/-- If `φ` is independent of some coordinate `i : Fin D`, then `hypercubicEval φ` is identically
`0`. -/
theorem hypercubicEval_eq_zero_of_indepOfCoord {A : Type*} [LinearOrder A] {D : ℕ}
    {φ : (Fin D ↪o A) → ℝ} {i : Fin D} (hφ : IndepOfCoord φ i) (x : Fin (2 * D) ↪o A) :
    hypercubicEval φ x = 0 := by
  simpa using partialEval_eq_zero_of_indepOfCoord (Nat.zero_le D) hφ (Nat.zero_le i.1) x

/-- `hypercubicEval` is invariant on `TupleEquiv` classes. -/
theorem hypercubicEval_eq_of_tupleEquiv {A : Type*} [LinearOrder A] {D : ℕ}
    {φ φ' : (Fin D ↪o A) → ℝ} (h : TupleEquiv φ φ') (x : Fin (2 * D) ↪o A) :
    hypercubicEval φ x = hypercubicEval φ' x := by
  rcases h with ⟨ρ, hρ⟩
  have hfun : φ = φ' - ∑ i : Fin D, fun a ↦ ρ i (deleteCoord i a) := by ext a; simp [hρ a]
  rw [hfun, hypercubicEval_sub, hypercubicEval_finset_sum]
  have hzero : (∑ i : Fin D, hypercubicEval (fun a ↦ ρ i (deleteCoord i a)) x) = 0 :=
    Finset.sum_eq_zero fun i _ ↦
      hypercubicEval_eq_zero_of_indepOfCoord (indepOfCoord_comp_deleteCoord i (ρ i)) x
  rw [hzero, sub_zero]

private def splitHeadFinTwo {m n : ℕ} (h : m = n + 1) :
    (Fin m → Fin 2) ≃ Fin 2 × (Fin n → Fin 2) where
  toFun ε := (ε ⟨0, by omega⟩, fun i ↦ ε ⟨i.1 + 1, by omega⟩)
  invFun p j := if hj : j.1 = 0 then p.1 else p.2 ⟨j.1 - 1, by omega⟩
  left_inv ε := by
    ext j; by_cases hj : j.1 = 0
    · simp only [hj, ↓reduceDIte]; exact congrArg Fin.val (congrArg ε (Fin.ext hj.symm))
    · simp [hj, show j.1 - 1 + 1 = j.1 by omega]
  right_inv p := by ext i <;> simp

/-- Stepping from `partialEval k` to `partialEval (k + 1)` splits on the pair `(z_k, z_{k+1})`. -/
theorem partialEval_step {A : Type*} [LinearOrder A] {D k : ℕ} (hk : k + 1 ≤ D)
    (φ : (Fin D ↪o A) → ℝ) (z : Fin (2 * D - k) ↪o A) :
    partialEval k (Nat.le_of_succ_le hk) φ z =
      partialEval (k + 1) hk φ
          (subTuple (subTuple z (Fin.castOrderIso (by omega :
            (2 * D - (k + 1)) + 1 = 2 * D - k)).toOrderEmbedding)
            (Fin.succAboveOrderEmb ⟨k, by omega⟩)) -
        partialEval (k + 1) hk φ
          (subTuple (subTuple z (Fin.castOrderIso (by omega :
            (2 * D - (k + 1)) + 1 = 2 * D - k)).toOrderEmbedding)
            (Fin.succAboveOrderEmb ⟨k + 1, by omega⟩)) := by
  let z' : Fin ((2 * D - (k + 1)) + 1) ↪o A :=
    subTuple z (Fin.castOrderIso (by omega : (2 * D - (k + 1)) + 1 = 2 * D - k)).toOrderEmbedding
  let e := splitHeadFinTwo (by omega : D - k = (D - (k + 1)) + 1)
  have hsum_split : ∀ (c : Fin 2) (ε' : Fin (D - (k + 1)) → Fin 2),
      (∑ i : Fin (D - k), (e.symm (c, ε') i).1) = c.1 + ∑ i : Fin (D - (k + 1)), (ε' i).1 := by
    intro c ε'
    rw [← (Fin.castOrderIso (by omega : (D - (k + 1)) + 1 = D - k)).toEquiv.sum_comp,
      Fin.sum_univ_succ]
    refine congrArg₂ (· + ·) (by simp [e, splitHeadFinTwo])
      (Finset.sum_congr rfl fun j _ ↦ by
        simp only [e, splitHeadFinTwo, Equiv.coe_fn_symm_mk, RelIso.coe_fn_toEquiv,
          Fin.castOrderIso_apply, Fin.val_cast, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte,
          Nat.add_sub_cancel, Fin.eta])
  have htuple : ∀ (c : Fin 2) (p : Fin ((2 * D - (k + 1)) + 1)) (hp : p.1 = k + c.1)
      (ε' : Fin (D - (k + 1)) → Fin 2),
      subTuple z (partialCornerEmb (Nat.le_of_succ_le hk) (e.symm (c, ε'))) =
        subTuple (subTuple z' (Fin.succAboveOrderEmb p)) (partialCornerEmb hk ε') := by
    intro c p hp ε'; ext j
    rw [subTuple_apply, subTuple_apply, subTuple_apply, Fin.succAboveOrderEmb_apply,
      subTuple_apply, OrderIso.coe_toOrderEmbedding, Fin.castOrderIso_apply]
    congr 1; apply Fin.ext; rw [Fin.val_cast, val_succAbove]
    by_cases hjk : j.1 < k
    · rw [partialCornerEmb_apply_lt _ _ hjk, partialCornerEmb_apply_lt hk _ (by omega)]
      simp [show j.1 < p.1 by omega]
    · have hkj : k ≤ j.1 := not_lt.mp hjk
      rw [partialCornerEmb_apply_ge _ _ hkj]
      by_cases hjeq : j.1 = k
      · have hec : e.symm (c, ε') ⟨j.1 - k, by omega⟩ = c := by simp [e, splitHeadFinTwo, hjeq]
        rw [hec, partialCornerEmb_apply_lt hk _ (by omega)]
        by_cases hc0 : c = 0
        · subst hc0; simp [hjeq, hp]
        · have hc1 := finTwo_eq_one_of_ne_zero hc0; subst hc1; simp [hjeq, hp]
      · have he1 : e.symm (c, ε') ⟨j.1 - k, by omega⟩ = ε' ⟨j.1 - (k + 1), by omega⟩ := by
          simp [e, splitHeadFinTwo, show j.1 - k ≠ 0 by omega,
            show j.1 - k - 1 = j.1 - (k + 1) by omega]
        rw [he1, partialCornerEmb_apply_ge hk _ (by omega)]
        have hε := (ε' ⟨j.1 - (k + 1), by omega⟩).isLt; have hc2 := c.isLt; split_ifs <;> omega
  rw [partialEval_def, partialEval_def, partialEval_def, ← e.symm.sum_comp, Fintype.sum_prod_type,
    Fin.sum_univ_two, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun ε' _ ↦ by
      rw [hsum_split 0 ε', Fin.val_zero, zero_add, htuple 0 ⟨k, by omega⟩ rfl ε'])
    (Finset.sum_congr rfl fun ε' _ ↦ by
      rw [hsum_split 1 ε', Fin.val_one, pow_add, pow_one, htuple 1 ⟨k + 1, by omega⟩ rfl ε']; ring)

/-- `hypercubicEval φ` splits on the first two coordinates `(z_0, z_1)` via `partialEval 1`. -/
theorem hypercubicEval_cons_pair {A : Type*} [LinearOrder A] {D : ℕ} (hD : 1 ≤ D)
    (φ : (Fin D ↪o A) → ℝ) (z : Fin (2 * D) ↪o A) :
    hypercubicEval φ z =
      partialEval 1 hD φ
          (subTuple (subTuple z (Fin.castOrderIso (by omega :
            (2 * D - 1) + 1 = 2 * D - 0)).toOrderEmbedding)
            (Fin.succAboveOrderEmb ⟨0, by omega⟩)) -
        partialEval 1 hD φ
          (subTuple (subTuple z (Fin.castOrderIso (by omega :
            (2 * D - 1) + 1 = 2 * D - 0)).toOrderEmbedding)
            (Fin.succAboveOrderEmb ⟨1, by omega⟩)) := by
  simpa using partialEval_step (k := 0) hD φ z

/-- For `a₁ < a₂` strictly below every entry of `b`, `hypercubicEval φ` on `(a₁, a₂, b)` splits as
the difference of `hypercubicEval` on `sliceLeft hD φ` at `a₂` and at `a₁`. -/
theorem hypercubicEval_cons_pair_eq_sliceLeft {A : Type*} [LinearOrder A] {D : ℕ} (hD : 1 ≤ D)
    (φ : (Fin D ↪o A) → ℝ) {a₁ a₂ : A} (ha : a₁ < a₂) (b : Fin (2 * (D - 1)) ↪o A)
    (hb : ∀ j : Fin (2 * (D - 1)), a₂ < b j) :
    hypercubicEval φ
        (subTuple (consOrderEmb a₁ (consOrderEmb a₂ b hb)
            (Fin.cases (by rw [consOrderEmb_zero]; exact ha)
              fun j ↦ by rw [consOrderEmb_succ]; exact ha.trans (hb j)))
          (Fin.castOrderIso (by omega : 2 * D = (2 * (D - 1) + 1) + 1)).toOrderEmbedding) =
      hypercubicEval (sliceLeft hD φ (singletonOrderEmb a₂))
          (liftAboveEmb (singletonOrderEmb a₂) b fun _ j ↦ by
            rw [singletonOrderEmb_apply]; exact hb j) -
        hypercubicEval (sliceLeft hD φ (singletonOrderEmb a₁))
          (liftAboveEmb (singletonOrderEmb a₁) b fun _ j ↦ by
            rw [singletonOrderEmb_apply]; exact ha.trans (hb j)) := by
  let z : Fin (2 * D) ↪o A :=
    subTuple (consOrderEmb a₁ (consOrderEmb a₂ b hb)
      (Fin.cases (by rw [consOrderEmb_zero]; exact ha)
        fun j ↦ by rw [consOrderEmb_succ]; exact ha.trans (hb j)))
      (Fin.castOrderIso (by omega : 2 * D = (2 * (D - 1) + 1) + 1)).toOrderEmbedding
  rw [hypercubicEval_cons_pair hD φ z]
  have hz_eq : ∀ (p : Fin ((2 * D - 1) + 1)) (x : A) (hx : ∀ j, x < b j)
      (hval : (p.1 = 0 ∧ x = a₂) ∨ (p.1 = 1 ∧ x = a₁)),
      subTuple (subTuple z (Fin.castOrderIso (by omega :
        (2 * D - 1) + 1 = 2 * D - 0)).toOrderEmbedding) (Fin.succAboveOrderEmb p) =
      subTuple (appendOrderEmb (singletonOrderEmb x) b fun _ j ↦ by
        rw [singletonOrderEmb_apply]; exact hx j)
        (Fin.castOrderIso (by omega : 2 * D - 1 = 1 + 2 * (D - 1))).toOrderEmbedding := by
    intro p x hx hval; ext j
    rw [subTuple_apply, subTuple_apply, subTuple_apply, Fin.succAboveOrderEmb_apply,
      OrderIso.coe_toOrderEmbedding, Fin.castOrderIso_apply, subTuple_apply,
      OrderIso.coe_toOrderEmbedding, Fin.castOrderIso_apply, OrderIso.coe_toOrderEmbedding,
      Fin.castOrderIso_apply]
    by_cases hj0 : j.1 = 0
    · have hjc : Fin.cast (by omega : 2 * D - 1 = 1 + 2 * (D - 1)) j =
          Fin.castAdd (2 * (D - 1)) 0 := by ext; simp [hj0]
      rw [hjc, appendOrderEmb_castAdd, singletonOrderEmb_apply]
      rcases hval with ⟨hp, rfl⟩ | ⟨hp, rfl⟩
      · have hs : (p.succAbove j : ℕ) = 1 := by rw [val_succAbove]; simp [hp, hj0]
        have hcc : Fin.cast (by omega : 2 * D = (2 * (D - 1) + 1) + 1)
            (Fin.cast (by omega : (2 * D - 1) + 1 = 2 * D - 0) (p.succAbove j)) =
            Fin.succ 0 := by ext; simp [hs]
        rw [hcc, consOrderEmb_succ, consOrderEmb_zero]
      · have hs : (p.succAbove j : ℕ) = 0 := by rw [val_succAbove]; simp [hp, hj0]
        have hcc : Fin.cast (by omega : 2 * D = (2 * (D - 1) + 1) + 1)
            (Fin.cast (by omega : (2 * D - 1) + 1 = 2 * D - 0) (p.succAbove j)) = 0 := by
          ext; simp [hs]
        rw [hcc, consOrderEmb_zero]
    · have hjc : Fin.cast (by omega : 2 * D - 1 = 1 + 2 * (D - 1)) j =
          Fin.natAdd 1 ⟨j.1 - 1, by omega⟩ := by
        ext; simp only [Fin.val_cast, Fin.val_natAdd]; omega
      rw [hjc, appendOrderEmb_natAdd]
      have hs : (p.succAbove j : ℕ) = j.1 + 1 := by
        rw [val_succAbove]
        rcases hval with ⟨hp, _⟩ | ⟨hp, _⟩ <;> simp [hp, show ¬ j.1 < 1 by omega]
      have hcc : Fin.cast (by omega : 2 * D = (2 * (D - 1) + 1) + 1)
          (Fin.cast (by omega : (2 * D - 1) + 1 = 2 * D - 0) (p.succAbove j)) =
          (Fin.succ (⟨j.1 - 1, by omega⟩ : Fin (2 * (D - 1)))).succ := by
        ext; simp only [Fin.val_cast, Fin.val_succ, hs]; omega
      rw [hcc, consOrderEmb_succ, consOrderEmb_succ]
  rw [hz_eq ⟨0, by omega⟩ a₂ hb (Or.inl ⟨rfl, rfl⟩),
    hz_eq ⟨1, by omega⟩ a₁ (fun j ↦ ha.trans (hb j)) (Or.inr ⟨rfl, rfl⟩),
    partialEval_append hD φ (singletonOrderEmb a₂) b _,
    partialEval_append hD φ (singletonOrderEmb a₁) b _]

/-- Telescoping addition of `hypercubicEval` across three points `b₁ < b₂ < b₃` at coordinate block
`k : Fin D`. -/
theorem hypercubicEval_middle_add {A : Type*} [LinearOrder A] {D : ℕ} (k : Fin D)
    (φ : (Fin D ↪o A) → ℝ) (z : Fin (2 * D + 1) ↪o A) :
    hypercubicEval φ (subTuple z (Fin.succAboveOrderEmb ⟨2 * k.1 + 2, by omega⟩)) +
        hypercubicEval φ (subTuple z (Fin.succAboveOrderEmb ⟨2 * k.1, by omega⟩)) =
      hypercubicEval φ (subTuple z (Fin.succAboveOrderEmb ⟨2 * k.1 + 1, by omega⟩)) := by
  let z₀₁ := subTuple z (Fin.succAboveOrderEmb ⟨2 * k.1 + 2, by omega⟩)
  let z₁₂ := subTuple z (Fin.succAboveOrderEmb ⟨2 * k.1, by omega⟩)
  let z₀₂ := subTuple z (Fin.succAboveOrderEmb ⟨2 * k.1 + 1, by omega⟩)
  let f : Fin (2 * D) ↪o A → (Fin D → Fin 2) → ℝ := fun w ε ↦
    (-1 : ℝ) ^ (∑ i : Fin D, (ε i).1) * φ (subTuple w (cubeCornerEmb ε))
  let S₀ : Finset (Fin D → Fin 2) := Finset.univ.filter fun ε ↦ ε k = 0
  let S₁ : Finset (Fin D → Fin 2) := Finset.univ.filter fun ε ↦ ¬ (ε k = 0)
  have hmatch : ∀ (p q : Fin (2 * D + 1)) (ε ε' : Fin D → Fin 2)
      (h : ∀ i : Fin D, (p.succAbove (cubeCornerEmb ε i) : ℕ) = q.succAbove (cubeCornerEmb ε' i)),
      subTuple (subTuple z (Fin.succAboveOrderEmb p)) (cubeCornerEmb ε) =
        subTuple (subTuple z (Fin.succAboveOrderEmb q)) (cubeCornerEmb ε') := fun p q ε ε' h ↦ by
    ext i; rw [subTuple_apply, subTuple_apply, subTuple_apply, subTuple_apply,
      Fin.succAboveOrderEmb_apply, Fin.succAboveOrderEmb_apply]
    exact congrArg z (Fin.ext (h i))
  have hsum1 : ∑ ε ∈ S₁, f z₀₁ ε = ∑ ε ∈ S₁, f z₀₂ ε :=
    Finset.sum_congr rfl fun ε hε ↦ by
      have hk1 := finTwo_eq_one_of_ne_zero (Finset.mem_filter.mp hε).2
      dsimp only [f]; congr 2; refine hmatch _ _ ε ε fun i ↦ ?_
      rw [val_succAbove, val_succAbove, cubeCornerEmb_apply]; dsimp only
      have hi := (ε i).isLt
      by_cases hik : i = k
      · subst hik; rw [hk1, Fin.val_one]; split_ifs <;> omega
      · rcases lt_or_gt_of_ne hik with hlt | hgt
        · have : i.1 < k.1 := hlt
          split_ifs <;> omega
        · have : k.1 < i.1 := hgt
          split_ifs <;> omega
  have hsum0 : ∑ ε ∈ S₀, f z₁₂ ε = ∑ ε ∈ S₀, f z₀₂ ε :=
    Finset.sum_congr rfl fun ε hε ↦ by
      have hk0 : ε k = 0 := (Finset.mem_filter.mp hε).2
      dsimp only [f]; congr 2; refine hmatch _ _ ε ε fun i ↦ ?_
      rw [val_succAbove, val_succAbove, cubeCornerEmb_apply]; dsimp only
      have hi := (ε i).isLt
      by_cases hik : i = k
      · subst hik; rw [hk0, Fin.val_zero]; split_ifs <;> omega
      · rcases lt_or_gt_of_ne hik with hlt | hgt
        · have : i.1 < k.1 := hlt
          split_ifs <;> omega
        · have : k.1 < i.1 := hgt
          split_ifs <;> omega
  have hcancel : ∑ ε ∈ S₀, f z₀₁ ε + ∑ ε ∈ S₁, f z₁₂ ε = 0 := by
    have hbij : ∑ ε ∈ S₁, f z₁₂ ε = ∑ ε ∈ S₀, f z₁₂ (Function.update ε k 1) :=
      (Finset.sum_bij' (fun ε _ ↦ Function.update ε k 1) (fun ε _ ↦ Function.update ε k 0)
        (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
        (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
        (fun ε hε ↦ by
          rw [Function.update_idem,
            Function.update_eq_self_iff.mpr (Finset.mem_filter.mp hε).2.symm])
        (fun ε hε ↦ by
          have hk1 := finTwo_eq_one_of_ne_zero (Finset.mem_filter.mp hε).2
          rw [Function.update_idem, Function.update_eq_self_iff.mpr hk1.symm])
        (fun _ _ ↦ rfl)).symm
    rw [hbij, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun ε hε ↦ ?_
    have hk0 : ε k = 0 := (Finset.mem_filter.mp hε).2
    have hsub : subTuple z₁₂ (cubeCornerEmb (Function.update ε k 1)) =
        subTuple z₀₁ (cubeCornerEmb ε) :=
      hmatch _ _ _ _ fun i ↦ by
        rw [val_succAbove, val_succAbove, cubeCornerEmb_apply, cubeCornerEmb_apply]; dsimp only
        have hi := (ε i).isLt
        by_cases hik : i = k
        · subst hik; rw [hk0, Function.update_self, Fin.val_one, Fin.val_zero]; split_ifs <;> omega
        · rw [Function.update_of_ne hik]
          rcases lt_or_gt_of_ne hik with hlt | hgt
          · have : i.1 < k.1 := hlt
            split_ifs <;> omega
          · have : k.1 < i.1 := hgt
            split_ifs <;> omega
    have hpow : (∑ i : Fin D, (Function.update ε k 1 i).1) = 1 + ∑ i : Fin D, (ε i).1 := by
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (Function.update ε k 1 i).1)
        (Finset.mem_univ k), ← Finset.add_sum_erase Finset.univ (fun i ↦ (ε i).1)
        (Finset.mem_univ k)]
      simp only [Function.update_self, Fin.val_one, hk0, Fin.val_zero, zero_add]
      congr 1; exact Finset.sum_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    dsimp only [f]; rw [hsub, hpow, pow_add, pow_one]; ring
  change hypercubicEval φ z₀₁ + hypercubicEval φ z₁₂ = hypercubicEval φ z₀₂
  rw [hypercubicEval_def, hypercubicEval_def, hypercubicEval_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ε ↦ ε k = 0) (f z₀₁),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ε ↦ ε k = 0) (f z₁₂),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ε ↦ ε k = 0) (f z₀₂)]
  change (∑ ε ∈ S₀, f z₀₁ ε + ∑ ε ∈ S₁, f z₀₁ ε) +
      (∑ ε ∈ S₀, f z₁₂ ε + ∑ ε ∈ S₁, f z₁₂ ε) =
    ∑ ε ∈ S₀, f z₀₂ ε + ∑ ε ∈ S₁, f z₀₂ ε
  linarith

end Properties

/-! ### Box tuple sums, adjacent pairs (Property (6)), and Lemma 5.1 -/

section BoxSumsAndAdjPairs

/-- The finset of ordered `D`-tuples `α : Fin D ↪o A` lying in the coordinatewise half-open box
`[a_{2i}, a_{2i+1})` determined by `a : Fin (2 * D) ↪o A`. -/
noncomputable def boxTuples {A : Type*} [Fintype A] [LinearOrder A] {D : ℕ}
    (a : Fin (2 * D) ↪o A) : Finset (Fin D ↪o A) :=
  Finset.univ.filter fun α : Fin D ↪o A ↦
    ∀ i : Fin D, a ⟨2 * i.1, by omega⟩ ≤ α i ∧ α i < a ⟨2 * i.1 + 1, by omega⟩

/-- Definitional unfolding of `boxTuples`. -/
theorem boxTuples_def {A : Type*} [Fintype A] [LinearOrder A] {D : ℕ}
    (a : Fin (2 * D) ↪o A) :
    boxTuples a = Finset.univ.filter fun α : Fin D ↪o A ↦
      ∀ i : Fin D, a ⟨2 * i.1, by omega⟩ ≤ α i ∧ α i < a ⟨2 * i.1 + 1, by omega⟩ := by rfl

@[simp, grind =]
theorem mem_boxTuples_iff {A : Type*} [Fintype A] [LinearOrder A] {D : ℕ}
    {a : Fin (2 * D) ↪o A} {α : Fin D ↪o A} :
    α ∈ boxTuples a ↔
      ∀ i : Fin D, a ⟨2 * i.1, by omega⟩ ≤ α i ∧ α i < a ⟨2 * i.1 + 1, by omega⟩ := by
  simp [boxTuples_def]

/-- Sum of `ρ : (Fin D ↪o A) → ℝ` over all ordered `D`-tuples `α` in `boxTuples a`. -/
noncomputable def boxTupleSum {A : Type*} [Fintype A] [LinearOrder A] {D : ℕ}
    (ρ : (Fin D ↪o A) → ℝ) (a : Fin (2 * D) ↪o A) : ℝ :=
  ∑ α ∈ boxTuples a, ρ α

/-- Definitional unfolding of `boxTupleSum`. -/
theorem boxTupleSum_def {A : Type*} [Fintype A] [LinearOrder A] {D : ℕ}
    (ρ : (Fin D ↪o A) → ℝ) (a : Fin (2 * D) ↪o A) :
    boxTupleSum ρ a = ∑ α ∈ boxTuples a, ρ α := by rfl

private lemma strictMono_of_in_box {A : Type*} [LinearOrder A] {D : ℕ} (a : Fin (2 * D) ↪o A)
    {β : Fin D → A}
    (hβ : ∀ i : Fin D, a ⟨2 * i.1, by omega⟩ ≤ β i ∧ β i < a ⟨2 * i.1 + 1, by omega⟩) :
    StrictMono β := fun i j hij ↦ by
  have h1 := (hβ i).2
  have h2 : a ⟨2 * i.1 + 1, by omega⟩ < a ⟨2 * j.1, by omega⟩ :=
    a.strictMono (by change 2 * i.1 + 1 < 2 * j.1; have : i.1 < j.1 := hij; omega)
  exact h1.trans (h2.trans_le (hβ j).1)

/-- `boxTupleSum ρ a` equals the sum over all raw functions `β : Fin D → A` in the coordinatewise
half-open box `[a_{2i}, a_{2i+1})`, since the box constraints automatically force `StrictMono β`. -/
theorem boxTupleSum_eq_sum_pi {A : Type*} [Fintype A] [LinearOrder A] {D : ℕ}
    (ρ : (Fin D ↪o A) → ℝ) (a : Fin (2 * D) ↪o A) :
    boxTupleSum ρ a =
      ∑ β ∈ Fintype.piFinset (fun i : Fin D ↦
        Finset.univ.filter fun x : A ↦
          a ⟨2 * i.1, by omega⟩ ≤ x ∧ x < a ⟨2 * i.1 + 1, by omega⟩),
        if h : StrictMono β then ρ (OrderEmbedding.ofStrictMono β h) else 0 := by
  classical
  rw [boxTupleSum_def]
  refine Finset.sum_bij' (fun α _ ↦ (α : Fin D → A))
    (fun β hβ ↦ OrderEmbedding.ofStrictMono β (strictMono_of_in_box a fun i ↦
      (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hβ i)).2))
    (fun α hα ↦ Fintype.mem_piFinset.mpr fun i ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_boxTuples_iff.mp hα i⟩)
    (fun β hβ ↦ mem_boxTuples_iff.mpr fun i ↦
      (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hβ i)).2)
    (fun _ _ ↦ by ext _; rfl) (fun _ _ ↦ by ext _; rfl) ?_
  intro α _; have hsm := α.strictMono; simp only [hsm, ↓reduceDIte]; congr 1

/-- Condition on `d : Fin D ↪o Fin N` ensuring `(d_0, d_0 + 1, ..., d_{D-1}, d_{D-1} + 1)`
forms a strictly increasing `2D`-tuple in `Fin N`. -/
def HasAdjPairs {D N : ℕ} (d : Fin D ↪o Fin N) : Prop :=
  (∀ i : Fin D, (d i).1 + 1 < N) ∧ ∀ ⦃i j : Fin D⦄, i < j → (d i).1 + 1 < (d j).1

/-- Definitional unfolding of `HasAdjPairs`. -/
theorem hasAdjPairs_def {D N : ℕ} (d : Fin D ↪o Fin N) :
    HasAdjPairs d =
      ((∀ i : Fin D, (d i).1 + 1 < N) ∧ ∀ ⦃i j : Fin D⦄, i < j → (d i).1 + 1 < (d j).1) := by rfl

@[simp, grind =]
theorem hasAdjPairs_iff {D N : ℕ} {d : Fin D ↪o Fin N} :
    HasAdjPairs d ↔
      (∀ i : Fin D, (d i).1 + 1 < N) ∧ ∀ ⦃i j : Fin D⦄, i < j → (d i).1 + 1 < (d j).1 := Iff.rfl

instance instDecidableHasAdjPairs {D N : ℕ} (d : Fin D ↪o Fin N) : Decidable (HasAdjPairs d) :=
  decidable_of_iff
    ((∀ i : Fin D, (d i).1 + 1 < N) ∧ ∀ i j : Fin D, i < j → (d i).1 + 1 < (d j).1)
    ⟨fun h ↦ hasAdjPairs_iff.mpr ⟨h.1, fun {_ _} hij ↦ h.2 _ _ hij⟩,
     fun h ↦ ⟨(hasAdjPairs_iff.mp h).1, fun _ _ hij ↦ (hasAdjPairs_iff.mp h).2 hij⟩⟩

/-- Every tuple in `boxTuples a` (for `a : Fin (2 * D) ↪o Fin N`) satisfies `HasAdjPairs`. -/
theorem hasAdjPairs_of_mem_boxTuples {D N : ℕ} {a : Fin (2 * D) ↪o Fin N} {d : Fin D ↪o Fin N}
    (hd : d ∈ boxTuples a) : HasAdjPairs d := by
  rw [mem_boxTuples_iff] at hd
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have h1 := (hd i).2; have h2 := (a ⟨2 * i.1 + 1, by omega⟩).isLt; omega
  · have h1 := (hd i).2; have h3 := (hd j).1
    have h2 : (a ⟨2 * i.1 + 1, by omega⟩).1 < (a ⟨2 * j.1, by omega⟩).1 :=
      a.strictMono (by change 2 * i.1 + 1 < 2 * j.1; have : i.1 < j.1 := hij; omega)
    omega

/-- Construct the adjacent-pair `2D`-tuple `(b_0, b_0 + 1, ..., b_{D-1}, b_{D-1} + 1)` in `Fin N`
from `b : Fin D → ℕ`. -/
def adjPairNatEmb {D N : ℕ} (b : Fin D → ℕ) (hb1 : ∀ i : Fin D, b i + 1 < N)
    (hb2 : ∀ ⦃i j : Fin D⦄, i < j → b i + 1 < b j) : Fin (2 * D) ↪o Fin N :=
  OrderEmbedding.ofStrictMono
    (fun m ↦ ⟨b ⟨m.1 / 2, by omega⟩ + m.1 % 2, by have h := hb1 ⟨m.1 / 2, by omega⟩; omega⟩)
    (fun m₁ m₂ hlt ↦ by
      change b ⟨m₁.1 / 2, by omega⟩ + m₁.1 % 2 < b ⟨m₂.1 / 2, by omega⟩ + m₂.1 % 2
      have hm : m₁.1 < m₂.1 := hlt
      by_cases hq : m₁.1 / 2 = m₂.1 / 2
      · rw [show (⟨m₁.1 / 2, by omega⟩ : Fin D) = ⟨m₂.1 / 2, by omega⟩ from Fin.ext hq]; omega
      · have hsep := hb2 (show (⟨m₁.1 / 2, by omega⟩ : Fin D) < ⟨m₂.1 / 2, by omega⟩ by
          change m₁.1 / 2 < m₂.1 / 2; omega)
        omega)

@[simp, grind =]
theorem adjPairNatEmb_apply {D N : ℕ} (b : Fin D → ℕ) (hb1 : ∀ i : Fin D, b i + 1 < N)
    (hb2 : ∀ ⦃i j : Fin D⦄, i < j → b i + 1 < b j) (m : Fin (2 * D)) :
    (adjPairNatEmb b hb1 hb2 m : ℕ) = b ⟨m.1 / 2, by omega⟩ + m.1 % 2 := by rfl

/-- Expand `d : Fin D ↪o Fin N` satisfying `HasAdjPairs d` into the adjacent-pair `2D`-tuple
`Fin (2 * D) ↪o Fin N`. -/
def adjPairEmb {D N : ℕ} (d : Fin D ↪o Fin N) (hd : HasAdjPairs d) : Fin (2 * D) ↪o Fin N :=
  adjPairNatEmb (fun i ↦ (d i).1) hd.1 hd.2

@[simp, grind =]
theorem adjPairEmb_apply {D N : ℕ} (d : Fin D ↪o Fin N) (hd : HasAdjPairs d) (m : Fin (2 * D)) :
    (adjPairEmb d hd m : ℕ) = (d ⟨m.1 / 2, by omega⟩).1 + m.1 % 2 := by rfl

private lemma sum_Ico_sub_eq_ite {u v k : ℕ} (huv : u < v) :
    ∑ b ∈ Finset.Ico u v, ((if k = b + 1 then (1 : ℝ) else 0) - if k = b then 1 else 0) =
      (if k = v then (1 : ℝ) else 0) - if k = u then 1 else 0 := by
  induction v, huv using Nat.le_induction with
  | base => rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
  | succ m hm ih => rw [Finset.sum_Ico_succ_top (Nat.le_of_succ_le hm), ih]; ring

private lemma ite_forall_mul_neg_one_pow {D : ℕ} (p : Fin D → Prop) [DecidablePred p]
    (ε : Fin D → Fin 2) (r : ℝ) :
    (if ∀ i : Fin D, p i then (-1 : ℝ) ^ (∑ i : Fin D, (ε i).1) * r else 0) =
      r * ∏ i : Fin D, (if p i then (-1 : ℝ) ^ (ε i).1 else 0) := by
  rw [Fintype.prod_ite_zero, Finset.prod_pow_eq_pow_sum]; split_ifs <;> ring

private lemma sum_pi_ite_eq {D : ℕ} (s : Finset (Fin D → ℕ)) (f : (Fin D → ℕ) → ℝ)
    (g₀ : Fin D → ℕ) (hg₀ : g₀ ∈ s) (ε : Fin D → Fin 2) :
    (-1 : ℝ) ^ (∑ i : Fin D, (ε i).1) * f g₀ =
      ∑ g ∈ s, f g * ∏ i : Fin D, (if g i = g₀ i then (-1 : ℝ) ^ (ε i).1 else 0) := by
  have hp : ∀ g : Fin D → ℕ,
      f g * ∏ i : Fin D, (if g i = g₀ i then (-1 : ℝ) ^ (ε i).1 else 0) =
        if g = g₀ then (-1 : ℝ) ^ (∑ i : Fin D, (ε i).1) * f g else 0 := fun g ↦ by
    rw [← ite_forall_mul_neg_one_pow (fun i ↦ g i = g₀ i) ε (f g)]
    by_cases h : g = g₀
    · subst h; simp
    · have h' : ¬ ∀ i, g i = g₀ i := fun hfa ↦ h (funext hfa); simp [h, h']
  simp only [hp, Finset.sum_ite_eq', hg₀, ↓reduceIte]

private lemma sum_piFinset_prod_finTwo {D : ℕ} (s : Fin D → Finset ℕ)
    (f : Fin D → ℕ → Fin 2 → ℝ) :
    (∑ b ∈ Fintype.piFinset s, ∑ ε : Fin D → Fin 2, ∏ i : Fin D, f i (b i) (ε i)) =
      ∏ i : Fin D, ∑ x ∈ s i, ∑ c : Fin 2, f i x c := by
  simp_rw [← Fintype.prod_sum]
  exact (Finset.prod_univ_sum s fun i x ↦ ∑ c : Fin 2, f i x c).symm

/-- On `Fin N`, `hypercubicEval φ a` equals the sum of `hypercubicEval φ (adjPairNatEmb b ...)`
over the coordinatewise half-open box. -/
theorem hypercubicEval_fin_eq_sum_box {D N : ℕ} (φ : (Fin D ↪o Fin N) → ℝ)
    (a : Fin (2 * D) ↪o Fin N) :
    hypercubicEval φ a =
      ∑ b ∈ (Fintype.piFinset fun i : Fin D ↦
          Finset.Ico (a ⟨2 * i.1, by omega⟩).1 (a ⟨2 * i.1 + 1, by omega⟩).1).attach,
        hypercubicEval φ
          (adjPairNatEmb b.1
            (fun i ↦ by
              have hi := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp b.2 i)
              have := (a ⟨2 * i.1 + 1, by omega⟩).isLt; omega)
            (fun i j hij ↦ by
              have hi := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp b.2 i)
              have hj := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp b.2 j)
              have ha : (a ⟨2 * i.1 + 1, by omega⟩).1 < (a ⟨2 * j.1, by omega⟩).1 :=
                a.strictMono (by change 2 * i.1 + 1 < 2 * j.1; have : i.1 < j.1 := hij; omega)
              omega)) := by
  classical
  let lo : Fin D → ℕ := fun i ↦ (a ⟨2 * i.1, by omega⟩).1
  let hi : Fin D → ℕ := fun i ↦ (a ⟨2 * i.1 + 1, by omega⟩).1
  have hlohi : ∀ i : Fin D, lo i < hi i := fun i ↦
    a.strictMono (by change 2 * i.1 < 2 * i.1 + 1; omega)
  let box : Finset (Fin D → ℕ) := Fintype.piFinset fun i : Fin D ↦ Finset.Ico (lo i) (hi i)
  let allBox : Finset (Fin D → ℕ) := Fintype.piFinset fun i : Fin D ↦ Finset.Icc (lo i) (hi i)
  let φExt : (Fin D → ℕ) → ℝ := fun g ↦
    if h : (∀ i, g i < N) ∧ StrictMono g then
      φ (OrderEmbedding.ofStrictMono (fun i ↦ ⟨g i, h.1 i⟩) h.2) else 0
  have hφExt : ∀ (g₀ : Fin D → ℕ) (hN : ∀ i, g₀ i < N)
      (hsm : StrictMono fun i : Fin D ↦ (⟨g₀ i, hN i⟩ : Fin N)),
      φ (OrderEmbedding.ofStrictMono (fun i ↦ ⟨g₀ i, hN i⟩) hsm) = φExt g₀ := fun g₀ hN hsm ↦ by
    have hsm' : StrictMono g₀ := fun i j hij ↦ hsm hij
    dsimp only [φExt]; simp [hN, hsm']
  have hb1 : ∀ (b : box) (i : Fin D), b.1 i + 1 < N := fun b i ↦ by
    have hi' := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp b.2 i)
    have haN : hi i < N := (a ⟨2 * i.1 + 1, by omega⟩).isLt
    dsimp only [hi] at hi'; omega
  have hb2 : ∀ (b : box) ⦃i j : Fin D⦄, i < j → b.1 i + 1 < b.1 j := fun b i j hij ↦ by
    have hi' := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp b.2 i)
    have hj' := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp b.2 j)
    have ha : hi i < lo j :=
      a.strictMono (by change 2 * i.1 + 1 < 2 * j.1; have : i.1 < j.1 := hij; omega)
    dsimp only [lo, hi] at hi' hj' ha; omega
  have hbox_lhs :
      (∑ b ∈ box.attach, hypercubicEval φ (adjPairNatEmb b.1 (hb1 b) (hb2 b))) =
        ∑ b ∈ box, ∑ ε : Fin D → Fin 2, ∑ g ∈ allBox, φExt g *
          ∏ i : Fin D, (if g i = b i + 1 - (ε i).1 then (-1 : ℝ) ^ (ε i).1 else 0) := by
    rw [← Finset.sum_attach box (f := fun b ↦ ∑ ε : Fin D → Fin 2, ∑ g ∈ allBox, φExt g *
      ∏ i : Fin D, (if g i = b i + 1 - (ε i).1 then (-1 : ℝ) ^ (ε i).1 else 0))]
    refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [hypercubicEval_def]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    have hmem : (fun i ↦ b.1 i + 1 - (ε i).1) ∈ allBox := Fintype.mem_piFinset.mpr fun i ↦ by
      have hi' := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp b.2 i)
      have hεi := (ε i).isLt; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hN : ∀ i, b.1 i + 1 - (ε i).1 < N := fun i ↦ by have := hb1 b i; omega
    have hsm : StrictMono fun i : Fin D ↦ (⟨b.1 i + 1 - (ε i).1, hN i⟩ : Fin N) := fun i j hij ↦ by
      have hi' := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp b.2 i)
      have hj' := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp b.2 j)
      have ha : hi i < lo j :=
        a.strictMono (by change 2 * i.1 + 1 < 2 * j.1; have : i.1 < j.1 := hij; omega)
      have hεj := (ε j).isLt; change b.1 i + 1 - (ε i).1 < b.1 j + 1 - (ε j).1; omega
    have hsub : subTuple (adjPairNatEmb b.1 (hb1 b) (hb2 b)) (cubeCornerEmb ε) =
        OrderEmbedding.ofStrictMono (fun i ↦ ⟨b.1 i + 1 - (ε i).1, hN i⟩) hsm := by
      ext i
      have hdiv : (2 * i.1 + 1 - (ε i).1) / 2 = i.1 := by have := (ε i).isLt; omega
      have hmod : (2 * i.1 + 1 - (ε i).1) % 2 = 1 - (ε i).1 := by have := (ε i).isLt; omega
      have hidx : (⟨(cubeCornerEmb ε i : ℕ) / 2, by omega⟩ : Fin D) = i :=
        Fin.ext (by simp only [cubeCornerEmb_apply]; exact hdiv)
      rw [subTuple_apply, adjPairNatEmb_apply, hidx]
      change b.1 i + (cubeCornerEmb ε i : ℕ) % 2 = b.1 i + 1 - (ε i).1
      rw [cubeCornerEmb_apply, hmod]
      have := (ε i).isLt; omega
    rw [hsub, hφExt _ hN hsm, sum_pi_ite_eq allBox φExt _ hmem ε]
  have hrhs_eq :
      hypercubicEval φ a =
        ∑ ε : Fin D → Fin 2, ∑ g ∈ allBox, φExt g *
          ∏ i : Fin D, (if g i = (a (cubeCornerEmb ε i)).1 then (-1 : ℝ) ^ (ε i).1 else 0) := by
    rw [hypercubicEval_def]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    have hmem : (fun i ↦ (a (cubeCornerEmb ε i)).1) ∈ allBox := Fintype.mem_piFinset.mpr fun i ↦ by
      have hc := cubeCornerEmb_apply ε i; have hεi := (ε i).isLt
      exact Finset.mem_Icc.mpr ⟨a.monotone (by change 2 * i.1 ≤ _; omega),
        a.monotone (by change _ ≤ 2 * i.1 + 1; omega)⟩
    have hN : ∀ i, (a (cubeCornerEmb ε i)).1 < N := fun i ↦ (a _).isLt
    have hsm : StrictMono fun i : Fin D ↦ (⟨(a (cubeCornerEmb ε i)).1, hN i⟩ : Fin N) :=
      fun i j hij ↦ a.strictMono ((cubeCornerEmb ε).strictMono hij)
    have hsub : subTuple a (cubeCornerEmb ε) =
        OrderEmbedding.ofStrictMono (fun i ↦ ⟨(a (cubeCornerEmb ε i)).1, hN i⟩) hsm := by
      ext i; rw [subTuple_apply]; rfl
    rw [hsub, hφExt _ hN hsm, sum_pi_ite_eq allBox φExt _ hmem ε]
  have hcoeff : ∀ g : Fin D → ℕ,
      (∑ b ∈ box, ∑ ε : Fin D → Fin 2,
          ∏ i : Fin D, (if g i = b i + 1 - (ε i).1 then (-1 : ℝ) ^ (ε i).1 else 0)) =
        ∑ ε : Fin D → Fin 2,
          ∏ i : Fin D, (if g i = (a (cubeCornerEmb ε i)).1 then (-1 : ℝ) ^ (ε i).1 else 0) := by
    intro g
    rw [sum_piFinset_prod_finTwo (fun i ↦ Finset.Ico (lo i) (hi i))
      (fun i bᵢ c ↦ if g i = bᵢ + 1 - c.1 then (-1 : ℝ) ^ c.1 else 0)]
    have hf2 :
        (∏ i : Fin D, ∑ bᵢ ∈ Finset.Ico (lo i) (hi i), ∑ c : Fin 2,
            (if g i = bᵢ + 1 - c.1 then (-1 : ℝ) ^ c.1 else 0)) =
          ∏ i : Fin D, ∑ c : Fin 2,
            (if g i = (a ⟨2 * i.1 + 1 - c.1, by omega⟩).1 then (-1 : ℝ) ^ c.1 else 0) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have h1 := sum_Ico_sub_eq_ite (k := g i) (hlohi i)
      simp only [Fin.sum_univ_two, Fin.val_zero, Nat.sub_zero, pow_zero, Fin.val_one, pow_one,
        Nat.add_sub_cancel]
      have hL : ∀ bᵢ : ℕ, (if g i = bᵢ + 1 then (1 : ℝ) else 0) +
          (if g i = bᵢ then (-1 : ℝ) else 0) =
          (if g i = bᵢ + 1 then (1 : ℝ) else 0) - if g i = bᵢ then 1 else 0 := fun _ ↦ by
        split_ifs <;> ring
      simp_rw [hL, h1]
      dsimp only [lo, hi]; split_ifs <;> ring
    rw [hf2, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun ε _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    congr 2
  change hypercubicEval φ a = ∑ b ∈ box.attach, hypercubicEval φ (adjPairNatEmb b.1 (hb1 b) (hb2 b))
  rw [hbox_lhs, hrhs_eq]; symm
  calc
    (∑ b ∈ box, ∑ ε : Fin D → Fin 2, ∑ g ∈ allBox, φExt g *
        ∏ i : Fin D, (if g i = b i + 1 - (ε i).1 then (-1 : ℝ) ^ (ε i).1 else 0))
        = ∑ ε : Fin D → Fin 2, ∑ g ∈ allBox, ∑ b ∈ box, φExt g *
            ∏ i : Fin D, (if g i = b i + 1 - (ε i).1 then (-1 : ℝ) ^ (ε i).1 else 0) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ g ∈ allBox, φExt g * ∑ b ∈ box, ∑ ε : Fin D → Fin 2,
          ∏ i : Fin D, (if g i = b i + 1 - (ε i).1 then (-1 : ℝ) ^ (ε i).1 else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ ↦ ?_; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
    _ = ∑ g ∈ allBox, φExt g * ∑ ε : Fin D → Fin 2,
          ∏ i : Fin D, (if g i = (a (cubeCornerEmb ε i)).1 then (-1 : ℝ) ^ (ε i).1 else 0) :=
      Finset.sum_congr rfl fun g _ ↦ by rw [hcoeff g]
    _ = ∑ ε : Fin D → Fin 2, ∑ g ∈ allBox, φExt g *
          ∏ i : Fin D, (if g i = (a (cubeCornerEmb ε i)).1 then (-1 : ℝ) ^ (ε i).1 else 0) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ε _ ↦ ?_; simp_rw [← Finset.mul_sum]

/-- On `Fin N`, `hypercubicEval φ a` equals the sum over `d ∈ (boxTuples a).attach` of
`hypercubicEval φ (adjPairEmb d.1 ...)`. -/
theorem hypercubicEval_fin_eq_sum_adjPairs_attach {D N : ℕ} (φ : (Fin D ↪o Fin N) → ℝ)
    (a : Fin (2 * D) ↪o Fin N) :
    hypercubicEval φ a =
      ∑ d ∈ (boxTuples a).attach,
        hypercubicEval φ (adjPairEmb d.1 (hasAdjPairs_of_mem_boxTuples d.2)) := by
  classical
  rw [hypercubicEval_fin_eq_sum_box φ a]
  let box : Finset (Fin D → ℕ) := Fintype.piFinset fun i : Fin D ↦
    Finset.Ico (a ⟨2 * i.1, by omega⟩).1 (a ⟨2 * i.1 + 1, by omega⟩).1
  have h1 : ∀ b ∈ box, ∀ i : Fin D, b i + 1 < N := fun b hb i ↦ by
    have hi := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hb i)
    have hlt := (a ⟨2 * i.1 + 1, by omega⟩).isLt; omega
  have h2 : ∀ b ∈ box, ∀ ⦃i j : Fin D⦄, i < j → b i + 1 < b j := fun b hb i j hij ↦ by
    have hi := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hb i)
    have hj := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hb j)
    have ha : (a ⟨2 * i.1 + 1, by omega⟩).1 < (a ⟨2 * j.1, by omega⟩).1 :=
      a.strictMono (by change 2 * i.1 + 1 < 2 * j.1; have : i.1 < j.1 := hij; omega)
    omega
  change (∑ b ∈ box.attach, hypercubicEval φ (adjPairNatEmb b.1 (h1 b.1 b.2) (h2 b.1 b.2))) =
    ∑ d ∈ (boxTuples a).attach, hypercubicEval φ (adjPairEmb d.1 (hasAdjPairs_of_mem_boxTuples d.2))
  refine Finset.sum_bij'
    (fun b _ ↦ ⟨OrderEmbedding.ofStrictMono (fun i ↦ ⟨b.1 i, by have := h1 b.1 b.2 i; omega⟩)
        (fun i j hij ↦ by have := h2 b.1 b.2 hij; change b.1 i < b.1 j; omega),
      mem_boxTuples_iff.mpr fun i ↦ by
        have h := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp b.2 i)
        exact ⟨h.1, h.2⟩⟩)
    (fun d _ ↦ ⟨fun i ↦ (d.1 i).1,
      Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Ico.mpr (mem_boxTuples_iff.mp d.2 i)⟩)
    (fun _ _ ↦ Finset.mem_attach _ _) (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ ↦ by ext _; rfl) (fun _ _ ↦ by ext _; rfl) fun _ _ ↦ by congr 1

/-- On `Fin N`, `hypercubicEval φ a` equals `boxTupleSum` of `hypercubicEval φ (adjPairEmb d _)`. -/
theorem hypercubicEval_fin_eq_sum_adjPairs {D N : ℕ} (φ : (Fin D ↪o Fin N) → ℝ)
    (a : Fin (2 * D) ↪o Fin N) :
    hypercubicEval φ a =
      boxTupleSum
        (fun d ↦ if h : HasAdjPairs d then hypercubicEval φ (adjPairEmb d h) else 0) a := by
  rw [hypercubicEval_fin_eq_sum_adjPairs_attach φ a, boxTupleSum_def,
    ← Finset.sum_attach (boxTuples a)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs with h
  · rfl
  · exact absurd (hasAdjPairs_of_mem_boxTuples d.2) h

/-- For every finite linearly ordered type `A`, `D : ℕ`, and `ρ : (Fin D ↪o A) → ℝ`, there exists
`φ : (Fin D ↪o A) → ℝ` whose hypercubic evaluation equals `boxTupleSum ρ`. -/
theorem exists_hypercubicEval_eq_boxTupleSum {A : Type*} [Fintype A] [LinearOrder A] {D : ℕ}
    (ρ : (Fin D ↪o A) → ℝ) :
    ∃ φ : (Fin D ↪o A) → ℝ, ∀ a : Fin (2 * D) ↪o A, hypercubicEval φ a = boxTupleSum ρ a := by
  classical
  let ρExt : (Fin D → A) → ℝ := fun β ↦
    if h : StrictMono β then ρ (OrderEmbedding.ofStrictMono β h) else 0
  let φ : (Fin D ↪o A) → ℝ := fun b ↦
    ∑ β ∈ Finset.univ.filter (fun β : Fin D → A ↦ ∀ i : Fin D, β i < b i), ρExt β
  refine ⟨φ, fun a ↦ ?_⟩
  rw [hypercubicEval_def, boxTupleSum_eq_sum_pi]
  have hφ_eq : ∀ ε : Fin D → Fin 2,
      (-1 : ℝ) ^ (∑ i : Fin D, (ε i).1) * φ (subTuple a (cubeCornerEmb ε)) =
        ∑ β : Fin D → A, ρExt β *
          ∏ i : Fin D, (if β i < a (cubeCornerEmb ε i) then (-1 : ℝ) ^ (ε i).1 else 0) := by
    intro ε
    have hp : ∀ β : Fin D → A,
        ρExt β * ∏ i : Fin D, (if β i < a (cubeCornerEmb ε i) then (-1 : ℝ) ^ (ε i).1 else 0) =
          if ∀ i : Fin D, β i < a (cubeCornerEmb ε i) then
            (-1 : ℝ) ^ (∑ i : Fin D, (ε i).1) * ρExt β else 0 := fun β ↦
      (ite_forall_mul_neg_one_pow (fun i ↦ β i < a (cubeCornerEmb ε i)) ε (ρExt β)).symm
    simp_rw [hp]; dsimp only [φ]; rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp_rw [subTuple_apply]; split_ifs <;> ring
  simp_rw [hφ_eq]; rw [Finset.sum_comm]
  have hfactor : ∀ β : Fin D → A,
      (∑ ε : Fin D → Fin 2, ρExt β *
          ∏ i : Fin D, (if β i < a (cubeCornerEmb ε i) then (-1 : ℝ) ^ (ε i).1 else 0)) =
        if ∀ i : Fin D, a ⟨2 * i.1, by omega⟩ ≤ β i ∧ β i < a ⟨2 * i.1 + 1, by omega⟩ then
          ρExt β else 0 := fun β ↦ by
    rw [← Finset.mul_sum]
    have hprod :
        (∑ ε : Fin D → Fin 2,
            ∏ i : Fin D, (if β i < a (cubeCornerEmb ε i) then (-1 : ℝ) ^ (ε i).1 else 0)) =
          ∏ i : Fin D, ∑ c : Fin 2,
            (if β i < a ⟨2 * i.1 + 1 - c.1, by omega⟩ then (-1 : ℝ) ^ c.1 else 0) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun ε _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
      congr 2
    have h1d : ∀ i : Fin D,
        (∑ c : Fin 2, (if β i < a ⟨2 * i.1 + 1 - c.1, by omega⟩ then (-1 : ℝ) ^ c.1 else 0)) =
          if a ⟨2 * i.1, by omega⟩ ≤ β i ∧ β i < a ⟨2 * i.1 + 1, by omega⟩ then (1 : ℝ) else 0 :=
      fun i ↦ by
        have hlt_a : a ⟨2 * i.1, by omega⟩ < a ⟨2 * i.1 + 1, by omega⟩ :=
          a.strictMono (by change 2 * i.1 < 2 * i.1 + 1; omega)
        simp only [Fin.sum_univ_two, Fin.val_zero, Nat.sub_zero, pow_zero, Fin.val_one, pow_one]
        by_cases h1 : a ⟨2 * i.1, by omega⟩ ≤ β i <;>
          by_cases h2 : β i < a ⟨2 * i.1 + 1, by omega⟩
        · simp [h1, h2, not_lt.mpr h1]
        · simp [h1, h2, not_lt.mpr (hlt_a.le.trans (not_lt.mp h2))]
        · simp [h1, (not_le.mp h1).trans hlt_a, not_le.mp h1]
        · exact False.elim (h2 ((not_le.mp h1).trans hlt_a))
    rw [hprod]; simp_rw [h1d]
    have hb : (∏ i : Fin D,
        if a ⟨2 * i.1, by omega⟩ ≤ β i ∧ β i < a ⟨2 * i.1 + 1, by omega⟩ then (1 : ℝ) else 0) =
        if ∀ i : Fin D, a ⟨2 * i.1, by omega⟩ ≤ β i ∧ β i < a ⟨2 * i.1 + 1, by omega⟩ then 1
        else 0 := by
      convert Fintype.prod_boole
    rw [hb]; split_ifs <;> ring
  simp_rw [hfactor, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext β; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]

end BoxSumsAndAdjPairs

end Papers.arxiv_2602_18316
