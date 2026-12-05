module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Brandhuber, Graham R. Brown,
   Sebastien MacDonald, Paolo Pichini, Gabriele Travaglini, Pablo Vives Matasan, "The classical
   limit of the Magnus expansion", arXiv:2609.40291 (v1), https://arxiv.org/abs/2609.40291.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Lie.Subalgebra
public import Papers.arxiv_2609_40291.ConvolutionLogarithm
public import Papers.arxiv_2609_40291.EulerianProjector
public import Papers.arxiv_2609_40291.FriedrichsCriterion
public import Papers.arxiv_2609_40291.WordAlgebra

import PaperLib.Combinatorics.Derangements.Excedance
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Solomon's Theorem, Idempotence, and Shuffle Annihilation

This module formalizes Solomon's theorem identifying the first Eulerian projector `eulerianProj`
with the convolution logarithm `convLogId`, idempotence of `eulerianProj` and its word-pairing
adjoint `adjointEulerianProj`, and annihilation of binary and iterated shuffle products under
`adjointEulerianProj`, from Section 4.1 and Appendix E.3 of `arXiv:2609.40291v1`, under standard
Lean axioms:

- Sorted-subset words `sortedSetWord`, their deshuffle coproduct `shuffleCoprod_sortedSetWord`,
  subset-concatenation permutations `concatSubsetPerm`, and prefix factorization
  `prefixPerm_exists_unique`.
- Explicit descent-binomial formula `reducedConvPow_wordOfPerm_one` for convolution powers of the
  identity permutation word and the alternating binomial identity `alternating_choose_div_sum`.
- Solomon's theorem `eulerianProj_eq_convLogId`, Lie-subalgebra projection
  `eulerianProj_mem_lieSpan` and `eulerianProj_of_mem_lieSpan`, idempotence `eulerianProj_idem`
  and `adjointEulerianProj_idem`, and pairing duality `wordPairing_convLogId_left`.
- Multiplicativity of `wordEpsilon` on `shuffleProduct`, binary shuffle annihilation
  `adjointEulerianProj_shuffleProduct_eq_zero`, and iterated shuffle annihilation
  `adjointEulerianProj_iteratedShuffle_eq_zero` and
  `adjointEulerianProj_iteratedShuffle_ofFn_eq_zero`.

## Main declarations

- `Papers.«arxiv-2609.40291».eulerianProj_eq_convLogId`,
  `Papers.«arxiv-2609.40291».eulerianProj_mem_lieSpan`,
  `Papers.«arxiv-2609.40291».eulerianProj_of_mem_lieSpan`,
  `Papers.«arxiv-2609.40291».eulerianProj_idem`,
  `Papers.«arxiv-2609.40291».adjointEulerianProj_idem`,
  `Papers.«arxiv-2609.40291».wordPairing_convLogId_left`.
- `Papers.«arxiv-2609.40291».wordEpsilon_shuffleProduct`,
  `Papers.«arxiv-2609.40291».adjointEulerianProj_shuffleProduct_eq_zero`,
  `Papers.«arxiv-2609.40291».iteratedShuffle`,
  `Papers.«arxiv-2609.40291».adjointEulerianProj_iteratedShuffle_eq_zero`,
  `Papers.«arxiv-2609.40291».adjointEulerianProj_iteratedShuffle_ofFn_eq_zero`.

## Source correspondence

- `arXiv:2609.40291v1`, Section 4 (`eq:e1-def`, `eq:Eulerian-annihilates-shuffle`,
  `lines 2364–2367`) and Appendix E.3 (`sec:Dyson-Magnus-Eulerian`, `line 4563`, `line 4573`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_40291

open TensorProduct
open scoped TensorProduct BigOperators Papers.arxiv_2609_40291

/-! ### Solomon's theorem via sorted-subset coproduct and rising-binomial decomposition -/

private lemma lift_ι_wordBasis_ofList {R A B : Type*} [CommRing R] (f : B → A) :
    ∀ L : List B,
      FreeAlgebra.lift R (FreeAlgebra.ι R ∘ f) (wordBasis R (FreeMonoid.ofList L)) =
        wordBasis R (FreeMonoid.ofList (L.map f))
  | [] => by
    have h1 : (FreeMonoid.ofList ([] : List B) : FreeMonoid B) = 1 := rfl
    have h2 : (FreeMonoid.ofList ([] : List A) : FreeMonoid A) = 1 := rfl
    simp [h1, h2]
  | b :: bs => by
    have h1 : FreeMonoid.ofList (b :: bs) = FreeMonoid.of b * FreeMonoid.ofList bs := rfl
    have h2 : FreeMonoid.ofList ((b :: bs).map f) =
        FreeMonoid.of (f b) * FreeMonoid.ofList (bs.map f) := rfl
    rw [h1, h2, wordBasis_mul, wordBasis_mul, wordBasis_of, wordBasis_of, map_mul,
      FreeAlgebra.lift_ι_apply, Function.comp_apply, lift_ι_wordBasis_ofList f bs]

private lemma lift_ι_wordOfTuple {R A B : Type*} [CommRing R] (f : B → A) {m : ℕ}
    (u : Fin m → B) :
    FreeAlgebra.lift R (FreeAlgebra.ι R ∘ f) (wordOfTuple R u) = wordOfTuple R (f ∘ u) := by
  rw [wordOfTuple_def, wordOfTuple_def, lift_ι_wordBasis_ofList, List.map_ofFn]

private lemma wordOfTuple_cast {R A : Type*} [CommRing R] {m k : ℕ} (h : m = k) (u : Fin k → A) :
    wordOfTuple R (u ∘ Fin.cast h) = wordOfTuple R u := by subst h; rfl

private noncomputable def sortedSetWord (R : Type*) [CommRing R] {n : ℕ}
    (S : Finset (Fin n)) : FreeAlgebra R (Fin n) :=
  wordOfTuple R (S.orderEmbOfFin rfl)

private lemma sortedSetWord_empty (R : Type*) [CommRing R] {n : ℕ} :
    sortedSetWord R (∅ : Finset (Fin n)) = 1 := by
  rw [sortedSetWord]
  have h0 : (∅ : Finset (Fin n)).card = 0 := Finset.card_empty
  rw [← wordOfTuple_cast h0.symm ((∅ : Finset (Fin n)).orderEmbOfFin rfl), wordOfTuple_zero]

private lemma sortedSetWord_univ (R : Type*) [CommRing R] {n : ℕ} :
    sortedSetWord R (Finset.univ : Finset (Fin n)) =
      wordOfPerm R (1 : Equiv.Perm (Fin n)) := by
  rw [sortedSetWord, wordOfPerm_def]
  have hc : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
  have hcast : ((Finset.univ : Finset (Fin n)).orderEmbOfFin rfl : Fin _ → Fin n) ∘
      Fin.cast hc.symm = (1 : Equiv.Perm (Fin n)) := by
    have h1 := (Finset.univ : Finset (Fin n)).orderEmbOfFin_unique hc
      (fun _ ↦ Finset.mem_univ _)
      ((Finset.univ.orderEmbOfFin rfl).strictMono.comp
        (Fin.castOrderIso hc.symm).strictMono)
    have h2 := (Finset.univ : Finset (Fin n)).orderEmbOfFin_unique hc
      (fun _ ↦ Finset.mem_univ _) strictMono_id
    exact h1.trans h2.symm
  rw [← hcast, wordOfTuple_cast]

private lemma sortedSetWord_eq_lift_wordOfPerm_one (R : Type*) [CommRing R] {n : ℕ}
    (S : Finset (Fin n)) :
    sortedSetWord R S =
      FreeAlgebra.lift R (FreeAlgebra.ι R ∘ S.orderEmbOfFin rfl)
        (wordOfPerm R (1 : Equiv.Perm (Fin S.card))) := by
  rw [wordOfPerm_def, lift_ι_wordOfTuple]; rfl

private lemma sortedSetWord_insert_of_lt (R : Type*) [CommRing R] {n : ℕ}
    (a : Fin n) (T : Finset (Fin n)) (ha : ∀ x ∈ T, a < x) :
    sortedSetWord R (insert a T) = FreeAlgebra.ι R a * sortedSetWord R T := by
  have haT : a ∉ T := fun h ↦ lt_irrefl a (ha a h)
  have hc : (insert a T).card = T.card + 1 := Finset.card_insert_of_notMem haT
  let g : Fin (T.card + 1) → Fin n := Fin.cons a (T.orderEmbOfFin rfl)
  have hg_mem : ∀ i, g i ∈ insert a T :=
    Fin.cases (Finset.mem_insert_self a T) fun j ↦
      Finset.mem_insert_of_mem (Finset.orderEmbOfFin_mem T rfl j)
  have hg_mono : StrictMono g := fun i j hij ↦ by
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd hij (lt_irrefl _)
      | succ j' => exact ha _ (Finset.orderEmbOfFin_mem T rfl j')
    | succ i' =>
      induction j using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ j' => exact (T.orderEmbOfFin rfl).strictMono (Fin.succ_lt_succ_iff.mp hij)
  have hemb : ((insert a T).orderEmbOfFin hc : Fin (T.card + 1) → Fin n) = g :=
    ((insert a T).orderEmbOfFin_unique hc hg_mem hg_mono).symm
  have hcast : ((insert a T).orderEmbOfFin rfl : Fin _ → Fin n) ∘ Fin.cast hc.symm = g := by
    ext i
    rw [Function.comp_apply, ← hemb, Finset.orderEmbOfFin_apply, Finset.orderEmbOfFin_apply]; rfl
  rw [sortedSetWord, ← wordOfTuple_cast hc.symm, hcast, wordOfTuple_def, List.ofFn_succ]
  have hcons : FreeMonoid.ofList (g 0 :: List.ofFn fun i ↦ g i.succ) =
      FreeMonoid.of a * FreeMonoid.ofList (List.ofFn (T.orderEmbOfFin rfl)) := rfl
  rw [hcons, wordBasis_mul, wordBasis_of, ← wordOfTuple_def, ← sortedSetWord]

private lemma shuffleCoprod_sortedSetWord (R : Type*) [CommRing R] {n : ℕ}
    (S : Finset (Fin n)) :
    shuffleCoprod R (Fin n) (sortedSetWord R S) =
      ∑ A ∈ S.powerset, sortedSetWord R A ⊗ₜ[R] sortedSetWord R (S \ A) := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, S.card = k := ⟨S.card, rfl⟩
  induction k generalizing S with
  | zero =>
    rw [Finset.card_eq_zero.mp hk, sortedSetWord_empty, map_one, Finset.powerset_empty,
      Finset.sum_singleton, Finset.sdiff_self, sortedSetWord_empty, Algebra.TensorProduct.one_def]
  | succ k ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let a : Fin n := S.min' hne
    have haS : a ∈ S := Finset.min'_mem S hne
    let T : Finset (Fin n) := S.erase a
    have haT : a ∉ T := Finset.notMem_erase a S
    have hS : S = insert a T := (Finset.insert_erase haS).symm
    have hcardT : T.card = k := by rw [Finset.card_erase_of_mem haS, hk]; omega
    have ha_lt : ∀ x ∈ T, a < x := fun x hx ↦
      lt_of_le_of_ne (Finset.min'_le S x (Finset.mem_of_mem_erase hx))
        (Finset.ne_of_mem_erase hx).symm
    rw [hS, sortedSetWord_insert_of_lt R a T ha_lt, map_mul, shuffleCoprod_ι, ih T hcardT,
      add_mul, Finset.mul_sum, Finset.mul_sum, Finset.powerset_insert]
    have hdisj : Disjoint T.powerset (T.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro B hB himg; rcases Finset.mem_image.mp himg with ⟨C, _, rfl⟩
      exact haT (Finset.mem_powerset.mp hB (Finset.mem_insert_self a C))
    have hinj : Set.InjOn (insert a) (T.powerset : Set (Finset (Fin n))) := by
      intro B₁ hB₁ B₂ hB₂ hEq
      have h1 : a ∉ B₁ := fun h ↦ haT (Finset.mem_powerset.mp hB₁ h)
      have h2 : a ∉ B₂ := fun h ↦ haT (Finset.mem_powerset.mp hB₂ h)
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using
        congr_arg (fun U : Finset (Fin n) ↦ U.erase a) hEq
    rw [Finset.sum_union hdisj, Finset.sum_image hinj, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun B hB ↦ ?_
      rw [Finset.mem_powerset] at hB
      have hsdiff : insert a T \ B = insert a (T \ B) := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
        exact ⟨by rintro ⟨rfl | hxT, hxB⟩; exacts [Or.inl rfl, Or.inr ⟨hxT, hxB⟩],
          by rintro (rfl | ⟨hxT, hxB⟩); exacts
            [⟨Or.inl rfl, fun h ↦ haT (hB h)⟩, ⟨Or.inr hxT, hxB⟩]⟩
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hsdiff,
        sortedSetWord_insert_of_lt R a (T \ B) fun x hx ↦ ha_lt x (Finset.mem_sdiff.mp hx).1]
    · refine Finset.sum_congr rfl fun B hB ↦ ?_
      rw [Finset.mem_powerset] at hB
      have hsdiff : insert a T \ insert a B = T \ B := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
        exact ⟨by rintro ⟨rfl | hxT, hnx⟩; exacts [absurd (Or.inl rfl) hnx,
            ⟨hxT, fun hxB ↦ hnx (Or.inr hxB)⟩],
          fun ⟨hxT, hxB⟩ ↦ ⟨Or.inr hxT, by rintro (rfl | h); exacts [haT hxT, hxB h]⟩⟩
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hsdiff,
        sortedSetWord_insert_of_lt R a B fun x hx ↦ ha_lt x (hB hx)]

private def tupleAppend {A : Type*} {p q : ℕ} (u : Fin p → A) (v : Fin q → A) :
    Fin (p + q) → A :=
  fun i ↦ if h : (i : ℕ) < p then u ⟨i, h⟩ else v ⟨(i : ℕ) - p, by omega⟩

private lemma wordOfTuple_mul (R : Type*) [CommRing R] {A : Type*} {p q : ℕ}
    (u : Fin p → A) (v : Fin q → A) :
    wordOfTuple R u * wordOfTuple R v = wordOfTuple R (tupleAppend u v) := by
  rw [wordOfTuple_def, wordOfTuple_def, wordOfTuple_def, ← wordBasis_mul]
  congr 1; apply FreeMonoid.ext
  rw [FreeMonoid.toList_mul, FreeMonoid.toList_ofList, FreeMonoid.toList_ofList,
    FreeMonoid.toList_ofList]
  refine List.ext_getElem (by simp) fun i _ _ ↦ ?_
  simp only [List.getElem_ofFn, tupleAppend]
  by_cases hip : i < p
  · rw [List.getElem_append_left (by simpa using hip), dite_eq_left hip]; simp
  · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hip), dite_eq_right hip]; simp

private lemma card_sdiff_univ_fin {n : ℕ} (A : Finset (Fin n)) :
    (Finset.univ \ A).card = n - A.card := by
  have hs : Finset.univ \ A = Aᶜ := by ext x; simp
  rw [hs, Finset.card_compl, Fintype.card_fin]

private lemma card_filter_val_lt {n q : ℕ} (hq : q ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < q).card = q := by
  have hset : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < q) =
      Finset.map ⟨fun j : Fin q ↦ ⟨j.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
        Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, by rintro ⟨j, rfl⟩; exact j.2⟩
  rw [hset, Finset.card_map, Finset.card_fin]

private lemma image_orderEmbOfFin {n : ℕ} (A : Finset (Fin n)) :
    Finset.univ.image (A.orderEmbOfFin rfl) = A := by
  refine Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr fun k _ ↦ Finset.orderEmbOfFin_mem A rfl k) ?_
  rw [Finset.card_image_of_injective _ (A.orderEmbOfFin rfl).injective, Finset.card_fin]

private noncomputable def concatSubsetPerm {n : ℕ} (A : Finset (Fin n))
    (σ : Equiv.Perm (Fin A.card)) : Equiv.Perm (Fin n) :=
  let hc : A.card + (Finset.univ \ A).card = n := by
    rw [card_sdiff_univ_fin]; exact Nat.add_sub_of_le ((Finset.card_le_univ A).trans_eq (by simp))
  let f : Fin n → Fin n :=
    tupleAppend (A.orderEmbOfFin rfl ∘ σ) ((Finset.univ \ A).orderEmbOfFin rfl) ∘
      Fin.cast hc.symm
  Equiv.ofBijective f <| by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun i j hij ↦ ?_, by simp⟩
    dsimp only [f, Function.comp_apply, tupleAppend] at hij
    by_cases hi : (i : ℕ) < A.card <;> by_cases hj : (j : ℕ) < A.card
    · simp only [Fin.val_cast, dite_eq_left hi, dite_eq_left hj,
        EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff] at hij
      exact Fin.ext hij
    · simp only [Fin.val_cast, dite_eq_left hi, dite_eq_right hj] at hij
      have h1 : A.orderEmbOfFin rfl (σ ⟨i, hi⟩) ∈ A := Finset.orderEmbOfFin_mem A rfl _
      have h2 := Finset.orderEmbOfFin_mem (Finset.univ \ A) rfl ⟨(j : ℕ) - A.card, by omega⟩
      rw [← hij] at h2; exact absurd h1 (Finset.mem_sdiff.mp h2).2
    · simp only [Fin.val_cast, dite_eq_right hi, dite_eq_left hj] at hij
      have h1 : A.orderEmbOfFin rfl (σ ⟨j, hj⟩) ∈ A := Finset.orderEmbOfFin_mem A rfl _
      have h2 := Finset.orderEmbOfFin_mem (Finset.univ \ A) rfl ⟨(i : ℕ) - A.card, by omega⟩
      rw [hij] at h2; exact absurd h1 (Finset.mem_sdiff.mp h2).2
    · simp only [Fin.val_cast, dite_eq_right hi, dite_eq_right hj,
        EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff] at hij
      exact Fin.ext (by omega)

private lemma wordOfTuple_mul_sortedSetWord_compl (R : Type*) [CommRing R] {n : ℕ}
    (A : Finset (Fin n)) (σ : Equiv.Perm (Fin A.card)) :
    wordOfTuple R (A.orderEmbOfFin rfl ∘ σ) * sortedSetWord R (Finset.univ \ A) =
      wordOfPerm R (concatSubsetPerm A σ) := by
  rw [sortedSetWord, wordOfTuple_mul, wordOfPerm_def]
  have hc : A.card + (Finset.univ \ A).card = n := by
    rw [card_sdiff_univ_fin]; exact Nat.add_sub_of_le ((Finset.card_le_univ A).trans_eq (by simp))
  exact (wordOfTuple_cast hc.symm _).symm

private lemma choose_add_sum_Ico_choose (a b k : ℕ) (hab : a ≤ b) :
    a.choose (k + 1) + ∑ s ∈ Finset.Ico a b, s.choose k = b.choose (k + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, b = a + m := ⟨b - a, by omega⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ← add_assoc, ih (by omega),
      Nat.choose_succ_succ' (a + m) k, add_comm ((a + m).choose k)]

private lemma descentSet_eq_empty_iff_eq_one {n : ℕ} (ρ : Equiv.Perm (Fin n)) :
    ρ.descentSet = ∅ ↔ ρ = 1 := by
  constructor
  · intro h0
    rcases n with _ | m
    · exact Subsingleton.elim ρ 1
    · have hmono : StrictMono ρ := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
        have hnot : i.castSucc ∉ ρ.descentSet := by rw [h0]; simp
        rw [Equiv.Perm.castSucc_mem_descentSet_iff, not_lt] at hnot
        exact lt_of_le_of_ne hnot fun heq ↦ Fin.castSucc_lt_succ.ne (ρ.injective heq)
      have h1 := (Finset.univ : Finset (Fin (m + 1))).orderEmbOfFin_unique (Finset.card_fin (m + 1))
        (fun _ ↦ Finset.mem_univ _) hmono
      have hid := (Finset.univ : Finset (Fin (m + 1))).orderEmbOfFin_unique
        (Finset.card_fin (m + 1)) (fun _ ↦ Finset.mem_univ _) strictMono_id
      exact DFunLike.coe_injective (h1.trans hid.symm)
  · rintro rfl; exact Equiv.Perm.descentSet_perm_one n

private lemma prefixPerm_exists_unique {n : ℕ} (ρ : Equiv.Perm (Fin n)) {q : ℕ} (hq : q ≤ n)
    (A : Finset (Fin n))
    (hA : A = (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < q).image ρ) :
    ∃ σ₀ : Equiv.Perm (Fin A.card),
      (∀ σ : Equiv.Perm (Fin A.card),
        concatSubsetPerm A σ = ρ ↔ σ = σ₀ ∧ ∀ i ∈ ρ.descentSet, (i : ℕ) < q) ∧
      ((∀ i ∈ ρ.descentSet, (i : ℕ) < q) →
        σ₀.descentCount = (ρ.descentSet.filter fun i : Fin n ↦ i.1 + 1 < q).card) := by
  classical
  have hcard : A.card = q := by
    rw [hA, Finset.card_image_of_injective _ ρ.injective, card_filter_val_lt hq]
  have hc_compl : (Finset.univ \ A).card = n - q := by rw [card_sdiff_univ_fin, hcard]
  have hsurj : ∀ j : Fin A.card, ∃ k : Fin A.card, A.orderEmbOfFin rfl k = ρ ⟨j.1, by omega⟩ :=
    fun j ↦ by
      have hj_lt : j.1 < n := lt_of_lt_of_le j.2 (le_of_eq_of_le hcard hq)
      have hj_q : j.1 < q := lt_of_lt_of_eq j.2 hcard
      let jn : Fin n := ⟨j.1, hj_lt⟩
      have h1 : ρ jn ∈ A := by
        rw [hA]
        exact Finset.mem_image.mpr ⟨jn, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_q⟩, rfl⟩
      have hmem : ρ jn ∈ Finset.univ.image (A.orderEmbOfFin rfl) := by
        rw [image_orderEmbOfFin]
        exact h1
      rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩; exact ⟨k, hk⟩
  choose g hg using hsurj
  let σ₀ : Equiv.Perm (Fin A.card) := Equiv.ofBijective g <| by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun j₁ j₂ heq ↦ ?_, rfl⟩
    have h1 := (hg j₁).symm.trans (congr_arg (A.orderEmbOfFin rfl) heq |>.trans (hg j₂))
    exact Fin.ext (Fin.mk.inj (ρ.injective h1))
  have hσ₀ : ∀ j : Fin A.card, A.orderEmbOfFin rfl (σ₀ j) = ρ ⟨j.1, by omega⟩ := hg
  refine ⟨σ₀, fun σ ↦ ?_, fun hdesc_lt ↦ ?_⟩
  · constructor
    · intro hEq
      have hσ : σ = σ₀ := by
        refine Equiv.ext fun j ↦ (A.orderEmbOfFin rfl).injective ?_
        rw [hσ₀ j]
        have hj := congr_arg (fun τ : Equiv.Perm (Fin n) ↦ τ ⟨j.1, by omega⟩) hEq
        simpa [concatSubsetPerm, tupleAppend, j.2] using hj
      refine ⟨hσ, fun i hi ↦ ?_⟩
      by_contra hge
      have hqi : A.card ≤ (i : ℕ) := by omega
      rcases (Equiv.Perm.isDescentAt_iff ρ i).mp ((Equiv.Perm.mem_descentSet_iff ρ i).mp hi) with
        ⟨hi1, hlt⟩
      have hqi1 : A.card ≤ (i : ℕ) + 1 := by omega
      have hv1 := congr_arg (fun τ : Equiv.Perm (Fin n) ↦ τ i) hEq
      have hv2 := congr_arg (fun τ : Equiv.Perm (Fin n) ↦ τ ⟨(i : ℕ) + 1, hi1⟩) hEq
      simp only [concatSubsetPerm, Equiv.coe_ofBijective, Function.comp_apply, Fin.val_cast,
        tupleAppend, dite_eq_right (not_lt.mpr hqi), dite_eq_right (not_lt.mpr hqi1)] at hv1 hv2
      rw [← hv1, ← hv2] at hlt
      have hmono := ((Finset.univ \ A).orderEmbOfFin rfl).strictMono
        (show (⟨(i : ℕ) - A.card, by omega⟩ : Fin (Finset.univ \ A).card) <
          ⟨(i : ℕ) + 1 - A.card, by omega⟩ by simp [Fin.lt_def]; omega)
      exact lt_asymm hlt hmono
    · rintro ⟨rfl, hdesc_lt⟩
      let tail : Fin (n - q) → Fin n := fun k ↦ ρ ⟨q + k.1, by omega⟩
      have htail_mem : ∀ k, tail k ∈ Finset.univ \ A := fun k ↦ by
        rw [Finset.mem_sdiff, hA]; refine ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩
        rcases Finset.mem_image.mp hmem with ⟨i, hi, heq⟩
        have hinj := congr_arg Fin.val (ρ.injective heq)
        have hiq : (i : ℕ) < q := (Finset.mem_filter.mp hi).2
        dsimp only at hinj; omega
      have hstep : ∀ (m : ℕ) (hm : q + m + 1 < n),
          ρ ⟨q + m, by omega⟩ < ρ ⟨q + m + 1, hm⟩ := by
        intro m hm
        have hnot : (⟨q + m, by omega⟩ : Fin n) ∉ ρ.descentSet :=
          fun hd ↦ absurd (hdesc_lt _ hd) (by simp)
        rw [Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff, not_exists] at hnot
        exact lt_of_le_of_ne (not_lt.mp (hnot hm)) fun heq ↦ by
          have hv := congr_arg Fin.val (ρ.injective heq); dsimp only at hv; omega
      have htail_mono : StrictMono tail := by
        intro a b hab
        have hlt_val : a.1 < b.1 := hab
        obtain ⟨d, hd⟩ : ∃ d, b.1 = a.1 + d + 1 := ⟨b.1 - a.1 - 1, by omega⟩
        have hgen : ∀ (s : ℕ) (hlt : q + a.1 + s + 1 < n),
            ρ ⟨q + a.1, by omega⟩ < ρ ⟨q + a.1 + s + 1, hlt⟩ := by
          intro s
          induction s with
          | zero => intro hlt; exact hstep a.1 hlt
          | succ s ihs =>
            intro hlt
            exact lt_trans (ihs (by omega))
              (by simpa [Nat.add_assoc] using hstep (a.1 + s + 1) (by omega))
        dsimp only [tail]
        have hb2 := b.2
        have hres := hgen d (by omega)
        convert hres using 2; apply Fin.ext; dsimp only; omega
      have hemb_tail : ((Finset.univ \ A).orderEmbOfFin hc_compl : Fin (n - q) → Fin n) = tail :=
        ((Finset.univ \ A).orderEmbOfFin_unique hc_compl htail_mem htail_mono).symm
      ext i
      simp only [concatSubsetPerm, Equiv.coe_ofBijective, Function.comp_apply, Fin.val_cast,
        tupleAppend]
      by_cases hi : (i : ℕ) < A.card
      · rw [dite_eq_left hi]; exact congr_arg Fin.val (hσ₀ ⟨i.1, hi⟩)
      · rw [dite_eq_right hi]
        have hval : (Finset.univ \ A).orderEmbOfFin rfl ⟨(i : ℕ) - A.card,
            by rw [hc_compl]; have := i.isLt; omega⟩ =
            (Finset.univ \ A).orderEmbOfFin hc_compl ⟨(i : ℕ) - q, by omega⟩ := by
          rw [Finset.orderEmbOfFin_apply, Finset.orderEmbOfFin_apply]; simp [hcard]
        rw [hval, congr_fun hemb_tail]
        dsimp only [tail]; congr 2; apply Fin.ext; dsimp only; omega
  · rw [Equiv.Perm.descentCount_def]
    refine Finset.card_bij (fun j _ ↦ (⟨j.1, by omega⟩ : Fin n)) ?_ ?_ ?_
    · intro j hj
      rcases (Equiv.Perm.isDescentAt_iff σ₀ j).mp ((Equiv.Perm.mem_descentSet_iff σ₀ j).mp hj)
        with ⟨hj1, hlt⟩
      refine Finset.mem_filter.mpr ⟨?_, by dsimp only; omega⟩
      rw [Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff]
      refine ⟨by dsimp only; omega, ?_⟩
      have hlt' := (A.orderEmbOfFin rfl).strictMono hlt
      rwa [hσ₀ ⟨j.1 + 1, hj1⟩, hσ₀ j] at hlt'
    · intro j₁ _ j₂ _ heq
      exact Fin.ext (Fin.mk.inj heq)
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hid, hiq⟩
      rcases (Equiv.Perm.isDescentAt_iff ρ i).mp ((Equiv.Perm.mem_descentSet_iff ρ i).mp hid)
        with ⟨_, hlt⟩
      refine ⟨⟨i.1, by omega⟩, ?_, rfl⟩
      rw [Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff]
      refine ⟨by dsimp only; omega, ?_⟩
      rwa [← (A.orderEmbOfFin rfl).lt_iff_lt, hσ₀ ⟨i.1 + 1, by omega⟩, hσ₀ ⟨i.1, by omega⟩]

private lemma reducedConvPow_wordOfPerm_one (R : Type*) [CommRing R] :
    ∀ {r n : ℕ}, 1 ≤ r → 1 ≤ n →
      reducedConvPow R (Fin n) r (wordOfPerm R (1 : Equiv.Perm (Fin n))) =
        ∑ ρ : Equiv.Perm (Fin n),
          (if ρ.descentCount + 1 ≤ r then
            ((n - 1 - ρ.descentCount).choose (r - 1 - ρ.descentCount) : R)
          else 0) • wordOfPerm R ρ
  | 0, _, hr, _ => by omega
  | 1, n, _, hn => by
    rw [reducedConvPow_succ, convMul_apply, ← sortedSetWord_univ R, shuffleCoprod_sortedSetWord,
      map_sum, map_sum,
      Finset.sum_eq_single_of_mem ∅ (Finset.mem_powerset.mpr (Finset.empty_subset _))]
    · rw [AlgebraTensorModule.map_tmul, LinearMap.mul'_apply, sortedSetWord_empty,
        Finset.sdiff_empty, sortedSetWord_univ, reducedConvPow_zero, convUnit_apply, map_one,
        map_one, one_mul, reducedId_apply, wordEpsilon_wordOfPerm R hn, map_zero, sub_zero]
      symm
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
      · simp
      · intro ρ _ hρ1
        have hne : ρ.descentCount ≠ 0 := by
          rw [Equiv.Perm.descentCount_def, Finset.card_ne_zero, Finset.nonempty_iff_ne_empty]
          exact fun h0 ↦ hρ1 ((descentSet_eq_empty_iff_eq_one ρ).mp h0)
        rw [ite_eq_right_iff.mpr fun _ ↦ absurd (by omega) hne, zero_smul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro A _ hA0
      rw [AlgebraTensorModule.map_tmul, LinearMap.mul'_apply, reducedConvPow_zero, convUnit_apply,
        sortedSetWord,
        wordEpsilon_wordOfTuple R (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA0)),
        map_zero, zero_mul]
  | r + 2, n, _, hn => by
    classical
    have ih := fun {m : ℕ} (hm : 1 ≤ m) ↦
      reducedConvPow_wordOfPerm_one R (r := r + 1) (n := m) (by omega) hm
    rw [reducedConvPow_succ, convMul_apply, ← sortedSetWord_univ R, shuffleCoprod_sortedSetWord,
      map_sum, map_sum]
    let termCoeff (m k d : ℕ) : R :=
      if d + 1 ≤ k then ((m - 1 - d).choose (k - 1 - d) : R) else 0
    have hterm_eq : ∀ A : Finset (Fin n),
        LinearMap.mul' R (FreeAlgebra R (Fin n))
          ((AlgebraTensorModule.map (reducedConvPow R (Fin n) (r + 1)) (reducedId R (Fin n)))
            (sortedSetWord R A ⊗ₜ[R] sortedSetWord R (Finset.univ \ A))) =
        if 1 ≤ A.card ∧ A.card < n then
          ∑ σ : Equiv.Perm (Fin A.card),
            termCoeff A.card (r + 1) σ.descentCount • wordOfPerm R (concatSubsetPerm A σ)
        else 0 := by
      intro A
      rw [AlgebraTensorModule.map_tmul, LinearMap.mul'_apply]
      by_cases hA1 : 1 ≤ A.card
      · by_cases hAn : A.card < n
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hA1, hAn⟩ h]
          have hcompl_pos : 1 ≤ (Finset.univ \ A).card := by rw [card_sdiff_univ_fin]; omega
          have hred_compl : reducedId R (Fin n) (sortedSetWord R (Finset.univ \ A)) =
              sortedSetWord R (Finset.univ \ A) := by
            rw [reducedId_apply, sortedSetWord, wordEpsilon_wordOfTuple R hcompl_pos, map_zero,
              sub_zero]
          have hlift_pow : reducedConvPow R (Fin n) (r + 1) (sortedSetWord R A) =
              ∑ σ : Equiv.Perm (Fin A.card),
                termCoeff A.card (r + 1) σ.descentCount •
                  wordOfTuple R (A.orderEmbOfFin rfl ∘ σ) := by
            rw [sortedSetWord_eq_lift_wordOfPerm_one,
              ← reducedConvPow_lift_of_isPrimitive (f := FreeAlgebra.ι R ∘ A.orderEmbOfFin rfl)
                (fun _ ↦ (isPrimitive_iff _).mpr (shuffleCoprod_ι R (Fin n) _))
                (fun _ ↦ wordEpsilon_ι R (Fin n) _) (r + 1),
              ih hA1, map_sum]
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            rw [map_smul, wordOfPerm_def, lift_ι_wordOfTuple]
          rw [hlift_pow, hred_compl, Finset.sum_mul]
          exact Finset.sum_congr rfl fun σ _ ↦ by
            rw [smul_mul_assoc, wordOfTuple_mul_sortedSetWord_compl]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hAn]
          have hAu : A = Finset.univ :=
            Finset.eq_univ_of_card A (le_antisymm (Finset.card_le_univ A) (by simpa using hAn))
          rw [hAu, Finset.sdiff_self, sortedSetWord_empty, reducedId_apply, map_one, map_one,
            sub_self, mul_zero]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hA1]
        have hA0 : A = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [hA0, sortedSetWord_empty, ← wordBasis_one R,
          reducedConvPow_wordBasis_eq_zero_of_lt (r + 1) 1 (by simp), zero_mul]
    simp_rw [hterm_eq]
    have hLHS_mem : (∑ A ∈ (Finset.univ : Finset (Fin n)).powerset,
        if 1 ≤ A.card ∧ A.card < n then
          ∑ σ : Equiv.Perm (Fin A.card),
            termCoeff A.card (r + 1) σ.descentCount • wordOfPerm R (concatSubsetPerm A σ)
        else 0) ∈ multilinearSubspace R n :=
      Submodule.sum_mem _ fun A _ ↦ by
        split_ifs
        · exact Submodule.sum_mem _ fun σ _ ↦
            Submodule.smul_mem _ _ (wordOfPerm_mem_multilinearSubspace R _)
        · exact Submodule.zero_mem _
    have hRHS_mem : (∑ ρ : Equiv.Perm (Fin n),
        termCoeff n (r + 2) ρ.descentCount • wordOfPerm R ρ) ∈ multilinearSubspace R n :=
      Submodule.sum_mem _ fun ρ _ ↦ Submodule.smul_mem _ _ (wordOfPerm_mem_multilinearSubspace R ρ)
    suffices hpair : ∀ ρ : Equiv.Perm (Fin n),
        wordPairing (wordOfPerm R ρ) (∑ A ∈ (Finset.univ : Finset (Fin n)).powerset,
          if 1 ≤ A.card ∧ A.card < n then
            ∑ σ : Equiv.Perm (Fin A.card),
              termCoeff A.card (r + 1) σ.descentCount • wordOfPerm R (concatSubsetPerm A σ)
          else 0) =
        wordPairing (wordOfPerm R ρ) (∑ τ : Equiv.Perm (Fin n),
          termCoeff n (r + 2) τ.descentCount • wordOfPerm R τ) by
      have hsub : (⟨_, hLHS_mem⟩ : multilinearSubspace R n) = ⟨_, hRHS_mem⟩ := by
        apply (multilinearEquiv R n).symm.injective
        ext ρ
        rw [multilinearEquiv_symm_apply, multilinearEquiv_symm_apply]
        exact hpair ρ
      exact congr_arg Subtype.val hsub
    intro ρ
    have hrhs_eval : wordPairing (wordOfPerm R ρ) (∑ τ : Equiv.Perm (Fin n),
        termCoeff n (r + 2) τ.descentCount • wordOfPerm R τ) =
        termCoeff n (r + 2) ρ.descentCount := by simp [wordPairing_wordOfPerm]
    rw [hrhs_eval, map_sum]
    let pref (q : ℕ) : Finset (Fin n) :=
      (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < q).image ρ
    have hpref_card : ∀ q ≤ n, (pref q).card = q := fun q hq ↦ by
      rw [Finset.card_image_of_injective _ ρ.injective, card_filter_val_lt hq]
    have hA_eval : ∀ A : Finset (Fin n),
        wordPairing (wordOfPerm R ρ) (if 1 ≤ A.card ∧ A.card < n then
          ∑ σ : Equiv.Perm (Fin A.card),
            termCoeff A.card (r + 1) σ.descentCount • wordOfPerm R (concatSubsetPerm A σ)
          else 0) =
        if 1 ≤ A.card ∧ A.card < n ∧ A = pref A.card ∧ (∀ i ∈ ρ.descentSet, (i : ℕ) < A.card) then
          termCoeff A.card (r + 1) (ρ.descentSet.filter fun i : Fin n ↦ i.1 + 1 < A.card).card
        else 0 := by
      intro A
      by_cases hcard_ok : 1 ≤ A.card ∧ A.card < n
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcard_ok h, map_sum]
        by_cases hApref : A = pref A.card
        · obtain ⟨σ₀, hiff, hcnt⟩ := prefixPerm_exists_unique ρ hcard_ok.2.le A hApref
          by_cases hdesc : ∀ i ∈ ρ.descentSet, (i : ℕ) < A.card
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hcard_ok.1, hcard_ok.2, hApref, hdesc⟩ h,
              Finset.sum_eq_single σ₀]
            · rw [map_smul, wordPairing_wordOfPerm,
                ite_eq_left_iff.mpr fun h ↦ absurd ((hiff σ₀).mpr ⟨rfl, hdesc⟩).symm h,
                smul_eq_mul, mul_one, hcnt hdesc]
            · intro σ _ hne
              rw [map_smul, wordPairing_wordOfPerm,
                ite_eq_right_iff.mpr fun h ↦ absurd ((hiff σ).mp (Eq.symm h)).1 hne,
                smul_eq_mul, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2.2.2 hdesc]
            exact Finset.sum_eq_zero fun σ _ ↦ by
              rw [map_smul, wordPairing_wordOfPerm,
                ite_eq_right_iff.mpr fun h ↦ absurd ((hiff σ).mp (Eq.symm h)).2 hdesc,
                smul_eq_mul, mul_zero]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2.2.1 hApref]
          refine Finset.sum_eq_zero fun σ _ ↦ ?_
          have hne_perm : ρ ≠ concatSubsetPerm A σ := fun hEq ↦ hApref <| by
            refine Finset.eq_of_subset_of_card_le ?_ (by rw [hpref_card A.card hcard_ok.2.le])
            intro x hx; rw [← image_orderEmbOfFin A] at hx
            rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
            obtain ⟨j, rfl⟩ := σ.surjective k
            have hj := congr_arg (fun τ : Equiv.Perm (Fin n) ↦ τ ⟨j.1, by omega⟩) hEq
            simp only [concatSubsetPerm, Equiv.coe_ofBijective, Function.comp_apply, Fin.val_cast,
              tupleAppend, dite_eq_left j.2] at hj
            rw [← hj]
            exact Finset.mem_image.mpr
              ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
          rw [map_smul, wordPairing_wordOfPerm,
            ite_eq_right_iff.mpr fun h ↦ absurd h hne_perm, smul_eq_mul, mul_zero]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcard_ok, map_zero,
          ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hcard_ok]
    simp_rw [hA_eval]
    have hsum_q : (∑ A ∈ (Finset.univ : Finset (Fin n)).powerset,
        if 1 ≤ A.card ∧ A.card < n ∧ A = pref A.card ∧ (∀ i ∈ ρ.descentSet, (i : ℕ) < A.card) then
          termCoeff A.card (r + 1) (ρ.descentSet.filter fun i : Fin n ↦ i.1 + 1 < A.card).card
        else 0) =
        ∑ q ∈ Finset.Icc 1 (n - 1),
          if ∀ i ∈ ρ.descentSet, (i : ℕ) < q then
            termCoeff q (r + 1) (ρ.descentSet.filter fun i : Fin n ↦ i.1 + 1 < q).card
          else 0 := by
      have hinj_pref : Set.InjOn pref (Finset.Icc 1 (n - 1) : Set ℕ) := fun q₁ hq₁ q₂ hq₂ heq ↦ by
        rw [Finset.mem_coe, Finset.mem_Icc] at hq₁ hq₂
        have hc := congr_arg Finset.card heq
        rwa [hpref_card q₁ (by omega), hpref_card q₂ (by omega)] at hc
      rw [← Finset.sum_subset (s₁ := (Finset.Icc 1 (n - 1)).image pref)
        (fun A _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ A))]
      · rw [Finset.sum_image hinj_pref]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        rw [Finset.mem_Icc] at hq
        have hcq : (pref q).card = q := hpref_card q (by omega)
        have hlt_n : q < n := by omega
        simp [hcq, hq.1, hlt_n]
      · intro A _ hnot
        exact ite_eq_right_iff.mpr fun ⟨h1, h2, hAp, _⟩ ↦
          absurd (Finset.mem_image.mpr ⟨A.card, Finset.mem_Icc.mpr ⟨h1, by omega⟩, hAp.symm⟩) hnot
    rw [hsum_q]
    rcases eq_or_ne n 1 with rfl | hn1
    · simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt (by omega : 1 - 1 < 1), Finset.sum_empty]
      dsimp only [termCoeff]
      rw [Equiv.Perm.descentCount_one ρ, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]; simp
    · by_cases hD : ρ.descentSet.Nonempty
      · let m₀ : Fin n := ρ.descentSet.max' hD
        have hm₀ : m₀ ∈ ρ.descentSet := Finset.max'_mem ρ.descentSet hD
        have hm₀_lt : (m₀ : ℕ) + 1 < n :=
          ((Equiv.Perm.isDescentAt_iff ρ m₀).mp ((Equiv.Perm.mem_descentSet_iff ρ m₀).mp hm₀)).1
        set p : ℕ := (m₀ : ℕ) + 1
        set d : ℕ := ρ.descentCount
        have hd_pos : 1 ≤ d := Finset.card_pos.mpr hD
        have hd_le_p : d ≤ p := by
          dsimp only [d]; rw [Equiv.Perm.descentCount_def]
          have hsub : ρ.descentSet ⊆ Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < p :=
            fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i,
              Nat.lt_succ_of_le (Fin.le_def.mp (Finset.le_max' _ i hi))⟩
          exact (Finset.card_le_card hsub).trans_eq (card_filter_val_lt (by omega))
        have hiff_p : ∀ q : ℕ, (∀ i ∈ ρ.descentSet, (i : ℕ) < q) ↔ p ≤ q := fun q ↦
          ⟨fun h ↦ h m₀ hm₀, fun hpq i hi ↦
            lt_of_le_of_lt (Fin.le_def.mp (Finset.le_max' _ i hi)) hpq⟩
        have hsplit_Icc : (∑ q ∈ Finset.Icc 1 (n - 1),
            if ∀ i ∈ ρ.descentSet, (i : ℕ) < q then
              termCoeff q (r + 1) (ρ.descentSet.filter fun i : Fin n ↦ i.1 + 1 < q).card
            else 0) =
            termCoeff p (r + 1) (d - 1) +
              ∑ q ∈ Finset.Icc (p + 1) (n - 1), termCoeff q (r + 1) d := by
          have h1 : (∑ q ∈ Finset.Icc 1 (n - 1),
              if ∀ i ∈ ρ.descentSet, (i : ℕ) < q then
                termCoeff q (r + 1) (ρ.descentSet.filter fun i : Fin n ↦ i.1 + 1 < q).card
              else 0) =
              ∑ q ∈ Finset.Icc p (n - 1),
                termCoeff q (r + 1) (ρ.descentSet.filter fun i : Fin n ↦ i.1 + 1 < q).card := by
            rw [← Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega : 1 ≤ p))]
            · refine Finset.sum_congr rfl fun q hq ↦ ?_
              rw [Finset.mem_Icc] at hq
              exact ite_eq_left_iff.mpr fun h ↦ absurd ((hiff_p q).mpr hq.1) h
            · intro q hq hnot
              rw [Finset.mem_Icc] at hq; simp only [Finset.mem_Icc, not_and] at hnot
              exact ite_eq_right_iff.mpr fun hall ↦ by have := (hiff_p q).mp hall; omega
          have hIcc_ins : Finset.Icc p (n - 1) = insert p (Finset.Icc (p + 1) (n - 1)) := by
            ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [h1, hIcc_ins, Finset.sum_insert (by simp)]
          congr 1
          · congr 1
            have herase : (ρ.descentSet.filter fun i : Fin n ↦ i.1 + 1 < p) =
                ρ.descentSet.erase m₀ := by
              ext i; rw [Finset.mem_filter, Finset.mem_erase]
              exact ⟨fun ⟨hi, hlt⟩ ↦ ⟨fun heq ↦ by subst heq; omega, hi⟩,
                fun ⟨hne, hi⟩ ↦ ⟨hi, by
                  have hlt := lt_of_le_of_ne (Fin.le_def.mp (Finset.le_max' _ i hi))
                    (Fin.val_ne_of_ne hne)
                  omega⟩⟩
            rw [herase, Finset.card_erase_of_mem hm₀, ← Equiv.Perm.descentCount_def]
          · refine Finset.sum_congr rfl fun q hq ↦ ?_
            rw [Finset.mem_Icc] at hq
            have hall : (ρ.descentSet.filter fun i : Fin n ↦ i.1 + 1 < q) = ρ.descentSet :=
              Finset.filter_true_of_mem fun i hi ↦ by
                have := Fin.le_def.mp (Finset.le_max' _ i hi); omega
            rw [hall, ← Equiv.Perm.descentCount_def]
        rw [hsplit_Icc]
        dsimp only [termCoeff]
        by_cases hdr1 : d ≤ r + 1
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : d - 1 + 1 ≤ r + 1) h,
            ite_eq_left_iff.mpr fun h ↦ absurd (by omega : d + 1 ≤ r + 2) h,
            show p - 1 - (d - 1) = p - d by omega, show r + 1 - 1 - (d - 1) = r + 1 - d by omega,
            show r + 2 - 1 - d = r + 1 - d by omega]
          rcases eq_or_lt_of_le hdr1 with hd_eq | hd_lt
          · simp only [hd_eq, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one]
            rw [Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega, add_zero]
          · set k : ℕ := r - d
            have hsum_Ico : (∑ q ∈ Finset.Icc (p + 1) (n - 1),
                (if d + 1 ≤ r + 1 then ((q - 1 - d).choose (r + 1 - 1 - d) : R) else 0)) =
                ∑ s ∈ Finset.Ico (p - d) (n - 1 - d), (s.choose k : R) := by
              refine Finset.sum_bij (fun q _ ↦ q - 1 - d) ?_ ?_ ?_ ?_
              · intro q hq; rw [Finset.mem_Icc] at hq; rw [Finset.mem_Ico]; omega
              · intro q₁ hq₁ q₂ hq₂ heq; rw [Finset.mem_Icc] at hq₁ hq₂; omega
              · intro s hs; rw [Finset.mem_Ico] at hs
                exact ⟨s + d + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro q _
                rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : d + 1 ≤ r + 1) h,
                  show r + 1 - 1 - d = k by omega]
            rw [hsum_Ico, show r + 1 - d = k + 1 by omega, ← Nat.cast_sum, ← Nat.cast_add]
            exact congr_arg (Nat.cast (R := R))
              (choose_add_sum_Ico_choose (p - d) (n - 1 - d) k (by omega))
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd (by omega : d ≤ r + 1) hdr1,
            ite_eq_right_iff.mpr fun h ↦ absurd (by omega : d ≤ r + 1) hdr1, zero_add]
          exact Finset.sum_eq_zero fun _ _ ↦
            ite_eq_right_iff.mpr fun h ↦ absurd (by omega : d ≤ r + 1) hdr1
      · have hD0 : ρ.descentSet = ∅ := Finset.not_nonempty_iff_eq_empty.mp hD
        have hd0 : ρ.descentCount = 0 := by simp [Equiv.Perm.descentCount_def, hD0]
        dsimp only [termCoeff]; rw [hd0]
        simp only [hD0, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, ↓reduceIte,
          Finset.filter_empty, Finset.card_empty, zero_add, Nat.sub_zero,
          ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 1 ≤ r + 1) h,
          ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 1 ≤ r + 2) h,
          show r + 1 - 1 = r by omega, show r + 2 - 1 = r + 1 by omega]
        have hsum_Ico : (∑ q ∈ Finset.Icc 1 (n - 1), ((q - 1).choose r : R)) =
            ∑ s ∈ Finset.Ico 0 (n - 1), (s.choose r : R) := by
          refine Finset.sum_bij (fun q _ ↦ q - 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
          · intro q hq; rw [Finset.mem_Icc] at hq; rw [Finset.mem_Ico]; omega
          · intro q₁ hq₁ q₂ hq₂ heq; rw [Finset.mem_Icc] at hq₁ hq₂; omega
          · intro s hs; rw [Finset.mem_Ico] at hs
            exact ⟨s + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        rw [hsum_Ico, ← zero_add (∑ s ∈ Finset.Ico 0 (n - 1), (s.choose r : R)),
          ← (by simp : (((0 : ℕ).choose (r + 1) : R) = 0)), ← Nat.cast_sum, ← Nat.cast_add]
        exact congr_arg (Nat.cast (R := R)) (choose_add_sum_Ico_choose 0 (n - 1) r (by omega))

private lemma alternating_choose_div_sum {R : Type*} [Field R] [CharZero R] :
    ∀ M d : ℕ,
      (∑ j ∈ Finset.range (M + 1),
        (-1 : R) ^ j * (M.choose j : R) / ((d + 1 + j : ℕ) : R)) =
      1 / (((d + M + 1 : ℕ) : R) * ((d + M).choose d : R))
  | 0, d => by simp
  | M + 1, d => by
    have hsplit : (∑ j ∈ Finset.range (M + 2),
        (-1 : R) ^ j * ((M + 1).choose j : R) / ((d + 1 + j : ℕ) : R)) =
        (∑ j ∈ Finset.range (M + 1),
          (-1 : R) ^ j * (M.choose j : R) / ((d + 1 + j : ℕ) : R)) -
        (∑ j ∈ Finset.range (M + 1),
          (-1 : R) ^ j * (M.choose j : R) / ((d + 2 + j : ℕ) : R)) := by
      rw [Finset.sum_range_succ' _ (M + 1)]
      have h1 : (∑ k ∈ Finset.range (M + 1),
          (-1 : R) ^ (k + 1) * ((M + 1).choose (k + 1) : R) / ((d + 1 + (k + 1) : ℕ) : R)) =
          (∑ k ∈ Finset.range (M + 1),
            (-1 : R) ^ (k + 1) * (M.choose (k + 1) : R) / ((d + 1 + (k + 1) : ℕ) : R)) -
          (∑ k ∈ Finset.range (M + 1),
            (-1 : R) ^ k * (M.choose k : R) / ((d + 2 + k : ℕ) : R)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ, show d + 1 + (k + 1) = d + 2 + k by omega]
        ring
      have h2 : (∑ j ∈ Finset.range (M + 1),
          (-1 : R) ^ j * (M.choose j : R) / ((d + 1 + j : ℕ) : R)) =
          (∑ k ∈ Finset.range (M + 1),
            (-1 : R) ^ (k + 1) * (M.choose (k + 1) : R) / ((d + 1 + (k + 1) : ℕ) : R)) +
          (-1 : R) ^ 0 * ((M + 1).choose 0 : R) / ((d + 1 + 0 : ℕ) : R) := by
        rw [Finset.sum_range_succ' _ M, Finset.sum_range_succ _ M]; simp [Nat.choose_succ_self]
      rw [h1, h2]; ring
    rw [hsplit, alternating_choose_div_sum M d, alternating_choose_div_sum M (d + 1)]
    have hc1 : (((d + 1 : ℕ) : R) * ((d + M + 1).choose (d + 1) : R)) =
        (((d + M + 1 : ℕ) : R) * ((d + M).choose d : R)) := by
      have hnat : (d + 1) * (d + M + 1).choose (d + 1) = (d + M + 1) * (d + M).choose d := by
        rw [mul_comm, Nat.add_one_mul_choose_eq]
      exact_mod_cast hnat
    have hc2 : (((M + 1 : ℕ) : R) * ((d + M + 1).choose d : R)) =
        (((d + M + 1 : ℕ) : R) * ((d + M).choose d : R)) := by
      have hnat : (M + 1) * (d + M + 1).choose d = (d + M + 1) * (d + M).choose d := by
        calc (M + 1) * (d + M + 1).choose d
            = (M + 1) * (d + M + 1).choose (M + 1) := by
                rw [show d + M + 1 = d + (M + 1) by omega, Nat.choose_symm_add]
          _ = (d + M + 1) * (d + M).choose M := by rw [mul_comm, Nat.add_one_mul_choose_eq]
          _ = (d + M + 1) * (d + M).choose d := by rw [Nat.choose_symm_add]
      exact_mod_cast hnat
    have hd1 : ((d + M + 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd2 : ((d + M + 2 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1 : ((M + 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hch1 : ((d + M).choose d : R) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hch2 : ((d + M + 1).choose d : R) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hch3 : ((d + M + 1).choose (d + 1) : R) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    rw [show d + 1 + M + 1 = d + M + 2 by omega, show d + 1 + M = d + M + 1 by omega,
      show d + (M + 1) + 1 = d + M + 2 by omega, show d + (M + 1) = d + M + 1 by omega]
    have hterm2 : 1 / (((d + M + 2 : ℕ) : R) * ((d + M + 1).choose (d + 1) : R)) =
        ((d + 1 : ℕ) : R) /
          (((d + M + 2 : ℕ) : R) * (((d + M + 1 : ℕ) : R) * ((d + M).choose d : R))) := by
      rw [← hc1]; field_simp
    have hsub : 1 / (((d + M + 1 : ℕ) : R) * ((d + M).choose d : R)) -
        1 / (((d + M + 2 : ℕ) : R) * ((d + M + 1).choose (d + 1) : R)) =
        (((M + 1 : ℕ) : R)) /
          (((d + M + 2 : ℕ) : R) * (((d + M + 1 : ℕ) : R) * ((d + M).choose d : R))) := by
      rw [hterm2]; field_simp; push_cast; ring
    rw [hsub, ← hc2]; field_simp

/-- **Solomon's theorem**: over a field of characteristic zero, the first Eulerian projector
`eulerianProj` coincides identically with the convolution logarithm `convLogId` on
`FreeAlgebra R A`. -/
theorem eulerianProj_eq_convLogId {R A : Type*} [Field R] [CharZero R]
    (P : FreeAlgebra R A) : eulerianProj P = convLogId P := by
  have hperm_one : ∀ {n : ℕ}, 1 ≤ n →
      eulerianProj (wordOfPerm R (1 : Equiv.Perm (Fin n))) =
        convLogId (wordOfPerm R (1 : Equiv.Perm (Fin n))) := by
    intro n hn
    have hle : maxWordLen (wordOfPerm R (1 : Equiv.Perm (Fin n))) ≤ n := by
      rw [wordOfPerm_def, wordOfTuple_def]
      exact (maxWordLen_wordBasis_le (R := R) _).trans_eq (by simp)
    rw [convLogId_eq_sum_of_le _ hle]
    have hpow_sum : (∑ r ∈ Finset.Icc 1 n,
        (((-1 : R) ^ (r - 1)) / (r : R)) •
          reducedConvPow R (Fin n) r (wordOfPerm R (1 : Equiv.Perm (Fin n)))) =
        ∑ ρ : Equiv.Perm (Fin n),
          (∑ r ∈ Finset.Icc 1 n,
            (((-1 : R) ^ (r - 1)) / (r : R)) *
              (if ρ.descentCount + 1 ≤ r then
                ((n - 1 - ρ.descentCount).choose (r - 1 - ρ.descentCount) : R)
              else 0)) • wordOfPerm R ρ := by
      have hcongr : (∑ r ∈ Finset.Icc 1 n,
          (((-1 : R) ^ (r - 1)) / (r : R)) •
            reducedConvPow R (Fin n) r (wordOfPerm R (1 : Equiv.Perm (Fin n)))) =
          ∑ r ∈ Finset.Icc 1 n, ∑ ρ : Equiv.Perm (Fin n),
            ((((-1 : R) ^ (r - 1)) / (r : R)) *
              (if ρ.descentCount + 1 ≤ r then
                ((n - 1 - ρ.descentCount).choose (r - 1 - ρ.descentCount) : R)
              else 0)) • wordOfPerm R ρ := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_Icc] at hr
        rw [reducedConvPow_wordOfPerm_one R hr.1 hn, Finset.smul_sum]
        exact Finset.sum_congr rfl fun ρ _ ↦ smul_smul _ _ _
      rw [hcongr, Finset.sum_comm]
      exact Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_smul.symm
    rw [hpow_sum, eulerianProj_wordOfPerm hn]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [one_mul]; congr 1
    set d : ℕ := ρ.descentCount
    have hd : d ≤ n - 1 := ρ.descentCount_le_pred
    set M : ℕ := n - 1 - d
    have hreidx : (∑ r ∈ Finset.Icc 1 n,
        (((-1 : R) ^ (r - 1)) / (r : R)) *
          (if d + 1 ≤ r then ((n - 1 - d).choose (r - 1 - d) : R) else 0)) =
        (-1 : R) ^ d * ∑ j ∈ Finset.range (M + 1),
          (-1 : R) ^ j * (M.choose j : R) / ((d + 1 + j : ℕ) : R) := by
      have h1 : (∑ r ∈ Finset.Icc 1 n,
          (((-1 : R) ^ (r - 1)) / (r : R)) *
            (if d + 1 ≤ r then ((n - 1 - d).choose (r - 1 - d) : R) else 0)) =
          ∑ r ∈ Finset.Icc (d + 1) n,
            (((-1 : R) ^ (r - 1)) / (r : R)) * ((n - 1 - d).choose (r - 1 - d) : R) := by
        rw [← Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega : 1 ≤ d + 1))]
        · refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [Finset.mem_Icc] at hr; rw [ite_eq_left_iff.mpr fun h ↦ absurd hr.1 h]
        · intro r hr hnot
          rw [Finset.mem_Icc] at hr; simp only [Finset.mem_Icc, not_and] at hnot
          rw [ite_eq_right_iff.mpr fun _ ↦ by omega, mul_zero]
      rw [h1, Finset.mul_sum]
      refine Finset.sum_bij (fun r _ ↦ r - (d + 1)) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
      · intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_Icc] at hr₁ hr₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨d + 1 + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r hr
        rw [Finset.mem_Icc] at hr
        rw [show r - 1 - d = r - (d + 1) by omega, show r - 1 = d + (r - (d + 1)) by omega,
          show d + 1 + (r - (d + 1)) = r by omega, pow_add]
        ring
    rw [hreidx, alternating_choose_div_sum M d,
      show d + M + 1 = n by omega, show d + M = n - 1 by omega, eulerianWeight_def]
    ring
  rw [eq_sum_wordBasis R P, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_smul, map_smul]; congr 1
  rcases Nat.eq_zero_or_pos w.toList.length with h0 | hn
  · have hw1 : w = 1 := FreeMonoid.ext (by simp [List.length_eq_zero_iff.mp h0])
    rw [hw1, wordBasis_one, eulerianProj_one]
    have hle0 : maxWordLen (1 : FreeAlgebra R A) ≤ 0 := by
      rw [← wordBasis_one R]; exact (maxWordLen_wordBasis_le (R := R) _).trans_eq (by simp)
    rw [convLogId_eq_sum_of_le _ hle0]; simp
  · set n : ℕ := w.toList.length
    let u : Fin n → A := fun i ↦ w.toList[i.1]'(i.2)
    have hw_u : wordBasis R w = wordOfTuple R u := by
      rw [wordOfTuple_def]; congr 1; apply FreeMonoid.ext
      rw [FreeMonoid.toList_ofList]; exact (List.ofFn_getElem (xs := w.toList)).symm
    have hlift_u : FreeAlgebra.lift R (FreeAlgebra.ι R ∘ u)
        (wordOfPerm R (1 : Equiv.Perm (Fin n))) = wordOfTuple R u := by
      rw [wordOfPerm_def, lift_ι_wordOfTuple]; rfl
    have hlift_eul : FreeAlgebra.lift R (FreeAlgebra.ι R ∘ u)
        (eulerianProj (wordOfPerm R (1 : Equiv.Perm (Fin n)))) =
        eulerianProj (wordOfTuple R u) := by
      rw [eulerianProj_wordOfPerm hn, eulerianProj_wordOfTuple hn, map_sum]
      exact Finset.sum_congr rfl fun ρ _ ↦ by rw [map_smul, one_mul, wordOfPerm_def,
        lift_ι_wordOfTuple]
    have hlift_log : FreeAlgebra.lift R (FreeAlgebra.ι R ∘ u)
        (convLogId (wordOfPerm R (1 : Equiv.Perm (Fin n)))) =
        convLogId (wordOfTuple R u) := by
      rw [convLogId_lift_of_isPrimitive (f := FreeAlgebra.ι R ∘ u)
        (fun _ ↦ (isPrimitive_iff _).mpr (shuffleCoprod_ι R A _))
        (fun _ ↦ wordEpsilon_ι R A _), hlift_u]
    rw [hw_u, ← hlift_eul, hperm_one hn, hlift_log]

/-- Over a field of characteristic zero, `eulerianProj P` lies in `lieSpan R A` for every `P`. -/
theorem eulerianProj_mem_lieSpan {R A : Type*} [Field R] [CharZero R] (P : FreeAlgebra R A) :
    eulerianProj P ∈ lieSpan R A := by
  rw [eulerianProj_eq_convLogId]; exact convLogId_mem_lieSpan P

/-- Over a field of characteristic zero, `eulerianProj` fixes every Lie polynomial
`P ∈ lieSpan R A`. -/
theorem eulerianProj_of_mem_lieSpan {R A : Type*} [Field R] [CharZero R]
    {P : FreeAlgebra R A} (hP : P ∈ lieSpan R A) : eulerianProj P = P := by
  rw [eulerianProj_eq_convLogId]; exact convLogId_of_mem_lieSpan hP

/-- Over a field of characteristic zero, `eulerianProj` is idempotent. -/
theorem eulerianProj_idem {R A : Type*} [Field R] [CharZero R] (P : FreeAlgebra R A) :
    eulerianProj (eulerianProj P) = eulerianProj P :=
  eulerianProj_of_mem_lieSpan (eulerianProj_mem_lieSpan P)

/-- Over a field of characteristic zero, `adjointEulerianProj` is idempotent. -/
theorem adjointEulerianProj_idem {R A : Type*} [Field R] [CharZero R] (P : FreeAlgebra R A) :
    adjointEulerianProj (adjointEulerianProj P) = adjointEulerianProj P := by
  rw [← sub_eq_zero]
  refine wordPairing_nondegenerate fun Q ↦ ?_
  rw [wordPairing_symm, map_sub, wordPairing_adjointEulerianProj, wordPairing_adjointEulerianProj,
    wordPairing_adjointEulerianProj, eulerianProj_idem, sub_self]

/-- Appendix E.3 pairing duality `⟨log_⋆(id)(S), W⟩ = ⟨S, π₁*(W)⟩` (`line 4563`). -/
theorem wordPairing_convLogId_left {R A : Type*} [Field R] [CharZero R]
    (S W : FreeAlgebra R A) :
    wordPairing (convLogId S) W = wordPairing S (adjointEulerianProj W) := by
  rw [← eulerianProj_eq_convLogId, wordPairing_adjointEulerianProj]

/-! ### Shuffle annihilation under the adjoint Eulerian projector -/

/-- The counit `wordEpsilon` is multiplicative with respect to `shuffleProduct`. -/
lemma wordEpsilon_shuffleProduct {R A : Type*} [CommRing R] (U V : FreeAlgebra R A) :
    wordEpsilon R A (shuffleProduct U V) = wordEpsilon R A U * wordEpsilon R A V := by
  rw [wordEpsilon_eq_wordPairing_one, wordPairing_shuffleProduct_eq, map_one,
    Algebra.TensorProduct.one_def, tensorWordPairing_tmul, ← wordEpsilon_eq_wordPairing_one,
    ← wordEpsilon_eq_wordPairing_one]

/-- **Shuffle annihilation**: over a field of characteristic zero, the adjoint Eulerian projector
`π₁*` annihilates every shuffle product `U ⧢ V` of elements with vanishing constant term
(`eq:Eulerian-annihilates-shuffle`, `lines 2364–2367`, `line 4573`). -/
theorem adjointEulerianProj_shuffleProduct_eq_zero {R A : Type*} [Field R] [CharZero R]
    {U V : FreeAlgebra R A} (hU : wordEpsilon R A U = 0) (hV : wordEpsilon R A V = 0) :
    adjointEulerianProj (shuffleProduct U V) = 0 := by
  refine wordPairing_nondegenerate fun X ↦ ?_
  rw [wordPairing_symm, wordPairing_adjointEulerianProj]
  exact friedrichs_criterion (eulerianProj_mem_lieSpan X) hU hV

/-- Iterated shuffle product `U₁ ⧢ U₂ ⧢ … ⧢ U_k` of a list of elements in `FreeAlgebra R A`. -/
noncomputable def iteratedShuffle {R A : Type*} [CommRing R] :
    List (FreeAlgebra R A) → FreeAlgebra R A
  | [] => 1
  | U :: Us => shuffleProduct U (iteratedShuffle Us)

@[simp] lemma iteratedShuffle_nil {R A : Type*} [CommRing R] :
    iteratedShuffle ([] : List (FreeAlgebra R A)) = 1 := by
  rfl

@[simp] lemma iteratedShuffle_cons {R A : Type*} [CommRing R]
    (U : FreeAlgebra R A) (Us : List (FreeAlgebra R A)) :
    iteratedShuffle (U :: Us) = shuffleProduct U (iteratedShuffle Us) := by
  rfl

lemma iteratedShuffle_singleton {R A : Type*} [CommRing R] (U : FreeAlgebra R A) :
    iteratedShuffle [U] = U := by
  rw [iteratedShuffle_cons, iteratedShuffle_nil, shuffleProduct_one_right]

lemma wordEpsilon_iteratedShuffle_eq_zero {R A : Type*} [CommRing R] :
    ∀ {Us : List (FreeAlgebra R A)}, Us ≠ [] → (∀ U ∈ Us, wordEpsilon R A U = 0) →
      wordEpsilon R A (iteratedShuffle Us) = 0
  | [], hne, _ => absurd rfl hne
  | U :: _, _, h0 => by
    rw [iteratedShuffle_cons, wordEpsilon_shuffleProduct, h0 U List.mem_cons_self, zero_mul]

/-- Multi-factor shuffle annihilation: `adjointEulerianProj` annihilates the iterated shuffle
product of `k ≥ 2` elements with vanishing constant term. -/
theorem adjointEulerianProj_iteratedShuffle_eq_zero {R A : Type*} [Field R] [CharZero R]
    {Us : List (FreeAlgebra R A)} (hlen : 2 ≤ Us.length)
    (h0 : ∀ U ∈ Us, wordEpsilon R A U = 0) :
    adjointEulerianProj (iteratedShuffle Us) = 0 := by
  rcases Us with _ | ⟨U₁, _ | ⟨U₂, rest⟩⟩
  · simp at hlen
  · simp at hlen
  · rw [iteratedShuffle_cons]
    refine adjointEulerianProj_shuffleProduct_eq_zero (h0 U₁ List.mem_cons_self) ?_
    exact wordEpsilon_iteratedShuffle_eq_zero (List.cons_ne_nil U₂ rest)
      fun U hU ↦ h0 U (List.mem_cons_of_mem U₁ hU)

/-- Tuple-indexed multi-factor shuffle annihilation for `k ≥ 2` elements of zero counit. -/
theorem adjointEulerianProj_iteratedShuffle_ofFn_eq_zero {R A : Type*} [Field R] [CharZero R]
    {k : ℕ} (hk : 2 ≤ k) (f : Fin k → FreeAlgebra R A) (hf : ∀ i, wordEpsilon R A (f i) = 0) :
    adjointEulerianProj (iteratedShuffle (List.ofFn f)) = 0 := by
  refine adjointEulerianProj_iteratedShuffle_eq_zero (by simpa using hk) fun U hU ↦ ?_
  rcases List.mem_ofFn.mp hU with ⟨i, rfl⟩
  exact hf i

end Papers.arxiv_2609_40291
