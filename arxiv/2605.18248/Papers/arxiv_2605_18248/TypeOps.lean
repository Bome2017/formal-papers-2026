module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rabinovich, "Decidability of MSO
   Reparameterization over Countable Chains", arXiv:2605.18248,
   https://arxiv.org/abs/2605.18248. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_18248.SigmaSum
public import Papers.arxiv_2605_18248.CantorShuffle
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Basic.Countable.Small
import Mathlib.Tactic.Linarith

/-!
# Computable MSO Type Operations (`ω`, `ω*`, and Shuffle) and Ramsey/Cofinal Helpers

This module defines the computable Läuchli–Leonard / Shelah operations `omegaType`,
`omegaStarType`, and `shuffleType` on `MSOType k r 0 n` by structural recursion on quantifier rank
`r`, together with finite least fixed points, infinite Ramsey on `ℕ`, and cofinal/coinitial
decompositions of countable linear orders.

## Main definitions

- `Papers.arxiv_2605_18248.lfpFinset`, `lfpFinset4`: computable finite least fixed points.
- `Papers.arxiv_2605_18248.plusClosure`, `starClosure`: computable semigroup/monoid closures
  under `addType` on `MSOType k r 0 n`.
- `Papers.arxiv_2605_18248.omegaType`, `omegaStarType`, `shuffleType`: computable MSO type
  operations for `ω`-powers, `ω*`-powers, and dense shuffles along `ℚ`.
- `Papers.arxiv_2605_18248.shuffleBuckets`, `shuffleBucketClosed`: computable 4-bucket
  endpoint-flagged closure computing the second-order extension set of a dense shuffle.

## Main results

- `Papers.arxiv_2605_18248.lfpFinset_fixed`, `lfpFinset4_fixed`: fixed-point soundness.
- `Papers.arxiv_2605_18248.ramsey_pairs`: infinite Ramsey's theorem for pairs on `ℕ`.
- `Papers.arxiv_2605_18248.exists_strictMono_cofinal`,
  `Papers.arxiv_2605_18248.exists_strictAnti_coinitial`: cofinal/coinitial `ℕ`-sequences in
  countable linear orders without maximum/minimum.

## References

- H. Läuchli and J. Leonard, *On the elementary theory of linear order*, Fundamenta Mathematicae
  59 (1966), 109–116.
- S. Shelah, *The monadic theory of order*, Annals of Mathematics 102(3) (1975), 379–419.
- A. Rabinovich, *Decidability of MSO Reparameterization over Countable Chains*,
  arXiv:2605.18248 (2026).
-/

public section

namespace Papers.arxiv_2605_18248

/-! ### Computable Finite Least Fixed Points -/

/-- Iterate `step` `n` times starting from `init`. -/
def iterFinset {α : Type*} (step : Finset α → Finset α) : ℕ → Finset α → Finset α
  | 0, cur => cur
  | n + 1, cur => iterFinset step n (step cur)

/-- Computable least fixed point of an inflationary operator on `Finset α` bounded by `fuel`. -/
def lfpFinset {α : Type*} (fuel : ℕ) (init : Finset α) (step : Finset α → Finset α) : Finset α :=
  iterFinset step fuel init

theorem iterFinset_subset_of_closed {α : Type*} {step : Finset α → Finset α} {S : Finset α}
    (hClosed : ∀ A, A ⊆ S → step A ⊆ S) :
    ∀ (n : ℕ) {A : Finset α}, A ⊆ S → iterFinset step n A ⊆ S
  | 0, _, hA => hA
  | n + 1, A, hA => iterFinset_subset_of_closed hClosed n (hClosed A hA)

theorem lfpFinset_subset_of_closed {α : Type*} {fuel : ℕ} {init S : Finset α}
    {step : Finset α → Finset α} (hInit : init ⊆ S) (hClosed : ∀ A, A ⊆ S → step A ⊆ S) :
    lfpFinset fuel init step ⊆ S :=
  iterFinset_subset_of_closed hClosed fuel hInit

theorem iterFinset_mono_steps {α : Type*} {step : Finset α → Finset α}
    (hInfl : ∀ A, A ⊆ step A) :
    ∀ (n : ℕ) (A : Finset α), A ⊆ iterFinset step n A
  | 0, _ => Finset.Subset.refl _
  | n + 1, A => Finset.Subset.trans (hInfl A) (iterFinset_mono_steps hInfl n (step A))

theorem init_subset_lfpFinset {α : Type*} {fuel : ℕ} {init : Finset α}
    {step : Finset α → Finset α} (hInfl : ∀ A, A ⊆ step A) :
    init ⊆ lfpFinset fuel init step :=
  iterFinset_mono_steps hInfl fuel init

private theorem iterFinset_fixed_aux {α : Type*} {step : Finset α → Finset α}
    (hInfl : ∀ A, A ⊆ step A) (hMono : ∀ A B, A ⊆ B → step A ⊆ step B) :
    ∀ (n : ℕ) (A : Finset α),
      (∀ B : Finset α, B.card ≤ n + A.card) →
      step (iterFinset step n A) ⊆ iterFinset step n A
  | 0, A, hBound => by
      have hSub : A ⊆ step A := hInfl A
      have hLe : (step A).card ≤ A.card := by simpa using hBound (step A)
      exact (Finset.eq_of_subset_of_card_le hSub hLe).symm.subset
  | n + 1, A, hBound => by
      by_cases hEq : step A = A
      · have hConst : ∀ m, iterFinset step m A = A := by
          intro m
          induction m with
          | zero => rfl
          | succ m ih => rw [iterFinset, hEq, ih]
        rw [iterFinset, hEq, hConst n, hEq]
      · have hLt : A.card < (step A).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hInfl A, Ne.symm hEq⟩)
        rw [iterFinset]
        exact iterFinset_fixed_aux hInfl hMono n (step A) (fun B => by
          have := hBound B; omega)

/-- For any inflationary monotone operator on `Finset α` with `∀ B, B.card ≤ fuel`,
`lfpFinset fuel init step` is a post-fixed point (`step X ⊆ X`). -/
theorem lfpFinset_fixed {α : Type*} {fuel : ℕ} {init : Finset α} {step : Finset α → Finset α}
    (hInfl : ∀ A, A ⊆ step A) (hMono : ∀ A B, A ⊆ B → step A ⊆ step B)
    (hBound : ∀ B : Finset α, B.card ≤ fuel) :
    step (lfpFinset fuel init step) ⊆ lfpFinset fuel init step :=
  iterFinset_fixed_aux hInfl hMono fuel init (fun B => le_trans (hBound B) (Nat.le_add_right _ _))

/-- 4-bucket finite state indexed by `(hasMin, hasMax) : Bool × Bool`. -/
abbrev Bucket4 (α : Type*) := Bool × Bool → Finset α

/-- Componentwise inclusion on 4-bucket states. -/
def Bucket4.Sub {α : Type*} (A B : Bucket4 α) : Prop :=
  ∀ p : Bool × Bool, A p ⊆ B p

/-- Total cardinality of a 4-bucket state. -/
def Bucket4.totalCard {α : Type*} (A : Bucket4 α) : ℕ :=
  (A (false, false)).card + (A (true, false)).card +
    (A (false, true)).card + (A (true, true)).card

/-- Iterate a 4-bucket operator `n` times. -/
def iterFinset4 {α : Type*} (step : Bucket4 α → Bucket4 α) : ℕ → Bucket4 α → Bucket4 α
  | 0, cur => cur
  | n + 1, cur => iterFinset4 step n (step cur)

/-- Computable least fixed point of an inflationary monotone 4-bucket operator. -/
def lfpFinset4 {α : Type*} (fuel : ℕ) (init : Bucket4 α) (step : Bucket4 α → Bucket4 α) :
    Bucket4 α :=
  iterFinset4 step fuel init

theorem iterFinset4_subset_of_closed {α : Type*} {step : Bucket4 α → Bucket4 α} {S : Bucket4 α}
    (hClosed : ∀ A, Bucket4.Sub A S → Bucket4.Sub (step A) S) :
    ∀ (n : ℕ) {A : Bucket4 α}, Bucket4.Sub A S → Bucket4.Sub (iterFinset4 step n A) S
  | 0, _, hA => hA
  | n + 1, A, hA => iterFinset4_subset_of_closed hClosed n (hClosed A hA)

theorem lfpFinset4_subset_of_closed {α : Type*} {fuel : ℕ} {init S : Bucket4 α}
    {step : Bucket4 α → Bucket4 α}
    (hInit : Bucket4.Sub init S) (hClosed : ∀ A, Bucket4.Sub A S → Bucket4.Sub (step A) S) :
    Bucket4.Sub (lfpFinset4 fuel init step) S :=
  iterFinset4_subset_of_closed hClosed fuel hInit

private theorem bucket4_totalCard_lt {α : Type*} {A B : Bucket4 α} (hSub : Bucket4.Sub A B)
    (hNe : A ≠ B) : A.totalCard < B.totalCard := by
  have h1 := Finset.card_le_card (hSub (false, false))
  have h2 := Finset.card_le_card (hSub (true, false))
  have h3 := Finset.card_le_card (hSub (false, true))
  have h4 := Finset.card_le_card (hSub (true, true))
  have hex : ∃ p : Bool × Bool, A p ≠ B p := by
    by_contra hall
    push Not at hall
    exact hNe (funext hall)
  obtain ⟨⟨b1, b2⟩, hne⟩ := hex
  have hlt : (A (b1, b2)).card < (B (b1, b2)).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSub (b1, b2), hne⟩)
  cases b1 <;> cases b2 <;> simp only [Bucket4.totalCard] <;> omega

private theorem bucket4_eq_of_sub_of_totalCard_le {α : Type*} {A B : Bucket4 α}
    (hSub : Bucket4.Sub A B) (hLe : B.totalCard ≤ A.totalCard) : A = B := by
  by_contra hNe
  have := bucket4_totalCard_lt hSub hNe
  omega

private theorem iterFinset4_fixed_aux {α : Type*} {step : Bucket4 α → Bucket4 α}
    (hInfl : ∀ A, Bucket4.Sub A (step A)) :
    ∀ (n : ℕ) (A : Bucket4 α),
      (∀ B : Bucket4 α, B.totalCard ≤ n + A.totalCard) →
      Bucket4.Sub (step (iterFinset4 step n A)) (iterFinset4 step n A)
  | 0, A, hBound => by
      have hEq : A = step A :=
        bucket4_eq_of_sub_of_totalCard_le (hInfl A) (by simpa using hBound (step A))
      intro p
      rw [iterFinset4, ← hEq]
  | n + 1, A, hBound => by
      by_cases hEq : step A = A
      · have hConst : ∀ m, iterFinset4 step m A = A := by
          intro m
          induction m with
          | zero => rfl
          | succ m ih => rw [iterFinset4, hEq, ih]
        intro p
        rw [iterFinset4, hEq, hConst n, hEq]
      · have hLt : A.totalCard < (step A).totalCard :=
          bucket4_totalCard_lt (hInfl A) (Ne.symm hEq)
        rw [iterFinset4]
        exact iterFinset4_fixed_aux hInfl n (step A) (fun B => by
          have := hBound B; omega)

theorem lfpFinset4_fixed {α : Type*} {fuel : ℕ} {init : Bucket4 α}
    {step : Bucket4 α → Bucket4 α}
    (hInfl : ∀ A, Bucket4.Sub A (step A))
    (hBound : ∀ B : Bucket4 α, B.totalCard ≤ fuel) :
    Bucket4.Sub (step (lfpFinset4 fuel init step)) (lfpFinset4 fuel init step) :=
  iterFinset4_fixed_aux hInfl fuel init (fun B => le_trans (hBound B) (Nat.le_add_right _ _))

/-- Upper bound on the cardinality of any `Finset (MSOType k r m n)` using the computable
list length `(MSOType.allList k r m n).length`. -/
theorem card_le_allList_length {k r m n : ℕ} (S : Finset (MSOType k r m n)) :
    S.card ≤ (MSOType.allList k r m n).length := by
  have hSub : S ⊆ (MSOType.allList k r m n).toFinset := fun x _ =>
    List.mem_toFinset.mpr (MSOType.mem_allList k x)
  exact le_trans (Finset.card_le_card hSub) (List.toFinset_card_le _)

/-! ### Semigroup and Monoid Closures under `addType` -/

/-- Computable semigroup closure `S⁺` under `addType` in `MSOType k r 0 n`. -/
def plusClosure {k r n : ℕ} (S : Finset (MSOType k r 0 n)) : Finset (MSOType k r 0 n) :=
  lfpFinset (MSOType.allList k r 0 n).length S
    (fun A => A ∪ (A ×ˢ A).image fun p => addType p.1 p.2)

/-- Computable monoid closure `S* = {emptyType} ∪ S⁺` under `addType` in `MSOType k r 0 n`. -/
def starClosure {k r n : ℕ} (S : Finset (MSOType k r 0 n)) : Finset (MSOType k r 0 n) :=
  insert (emptyType k r n) (plusClosure S)

theorem subset_plusClosure {k r n : ℕ} (S : Finset (MSOType k r 0 n)) : S ⊆ plusClosure S :=
  init_subset_lfpFinset (fun _ => Finset.subset_union_left)

theorem addType_mem_plusClosure {k r n : ℕ} {S : Finset (MSOType k r 0 n)}
    {t₁ t₂ : MSOType k r 0 n} (h₁ : t₁ ∈ plusClosure S) (h₂ : t₂ ∈ plusClosure S) :
    addType t₁ t₂ ∈ plusClosure S := by
  have hFix := lfpFinset_fixed (fuel := (MSOType.allList k r 0 n).length) (init := S)
    (step := fun A => A ∪ (A ×ˢ A).image fun p => addType p.1 p.2)
    (fun _ => Finset.subset_union_left)
    (fun A B hAB => Finset.union_subset_union hAB
      (Finset.image_subset_image (Finset.product_subset_product hAB hAB)))
    (fun B => card_le_allList_length B)
  exact hFix (Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(t₁, t₂), Finset.mem_product.mpr ⟨h₁, h₂⟩, rfl⟩))

theorem emptyType_mem_starClosure {k r n : ℕ} (S : Finset (MSOType k r 0 n)) :
    emptyType k r n ∈ starClosure S :=
  Finset.mem_insert_self _ _

theorem plusClosure_subset_starClosure {k r n : ℕ} (S : Finset (MSOType k r 0 n)) :
    plusClosure S ⊆ starClosure S :=
  Finset.subset_insert _ _

/-- Positive finite power `t + ... + t` (`m + 1` copies, avoiding `emptyType` on the left). -/
def posPowType {k r n : ℕ} (t : MSOType k r 0 n) : ℕ → MSOType k r 0 n
  | 0 => t
  | m + 1 => addType (posPowType t m) t

theorem posPowType_mem_plusClosure {k r n : ℕ} {S : Finset (MSOType k r 0 n)}
    {t : MSOType k r 0 n} (ht : t ∈ S) :
    ∀ m : ℕ, posPowType t m ∈ plusClosure S
  | 0 => subset_plusClosure S ht
  | m + 1 => addType_mem_plusClosure (posPowType_mem_plusClosure ht m) (subset_plusClosure S ht)

theorem posPowType_eq_finPowType_realized {k r n : ℕ} (M : Chain.{0} k)
    (V : Fin n → Set M.carrier) :
    ∀ m : ℕ, posPowType (chainType r M Fin.elim0 V) m =
      finPowType (chainType r M Fin.elim0 V) (m + 1)
  | 0 => by
      rw [posPowType, finPowType_succ, finPowType_zero]
      let e : ChainEquiv ((Chain.empty k).sum M) M :=
        { toOrderIso := @OrderIso.emptySumLex M.carrier (Chain.empty k).carrier _ _
            (inferInstanceAs (IsEmpty Empty))
          map_pred := fun _ x => by
            obtain ⟨e | a, rfl⟩ := toLex.surjective x
            · exact e.elim
            · rfl }
      rw [← chainType_empty r n (fun _ => ∅),
          ← chainType_sum r (Chain.empty k) M Fin.elim0 Fin.elim0 (fun _ => ∅) V,
          ← chainType_congr e r]
      congr 1
      · funext i; exact i.elim0
      · funext j
        ext a
        constructor
        · intro ha
          exact ⟨Sum.inrₗ a, Or.inr ⟨a, ha, rfl⟩, rfl⟩
        · rintro ⟨w, hw, rfl⟩
          rcases hw with ⟨emp, _, rfl⟩ | ⟨b, hb, rfl⟩
          · exact emp.elim
          · exact hb
  | m + 1 => by
      rw [posPowType, finPowType_succ, posPowType_eq_finPowType_realized M V m]

theorem finPowType_mem_starClosure_realized {k r n : ℕ} (M : Chain.{0} k)
    (V : Fin n → Set M.carrier) (m : ℕ) :
    finPowType (chainType r M Fin.elim0 V) m ∈ starClosure {chainType r M Fin.elim0 V} := by
  cases m with
  | zero =>
    rw [finPowType_zero]
    exact emptyType_mem_starClosure _
  | succ m' =>
    rw [← posPowType_eq_finPowType_realized M V m']
    exact plusClosure_subset_starClosure _
      (posPowType_mem_plusClosure (Finset.mem_singleton_self _) m')

theorem plusClosure_ind {k r n : ℕ} {S : Finset (MSOType k r 0 n)} {P : MSOType k r 0 n → Prop}
    (hBase : ∀ t ∈ S, P t)
    (hAdd : ∀ t₁ t₂, P t₁ → P t₂ → P (addType t₁ t₂)) :
    ∀ t ∈ plusClosure S, P t := by
  classical
  let SP : Finset (MSOType k r 0 n) := Finset.univ.filter P
  have hSub : plusClosure S ⊆ SP := by
    apply lfpFinset_subset_of_closed
    · intro t ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBase t ht⟩
    · intro A hA t ht
      rcases Finset.mem_union.mp ht with htA | htImg
      · exact hA htA
      · obtain ⟨⟨t₁, t₂⟩, hprod, rfl⟩ := Finset.mem_image.mp htImg
        rcases Finset.mem_product.mp hprod with ⟨h₁, h₂⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hAdd t₁ t₂ (Finset.mem_filter.mp (hA h₁)).2 (Finset.mem_filter.mp (hA h₂)).2⟩
  intro t ht
  exact (Finset.mem_filter.mp (hSub ht)).2

/-! ### Computable `RankOps`: `omegaType`, `omegaStarType`, and `shuffleType` -/

/-- Bundle of computable `ω`, `ω*`, and dense-shuffle operations at quantifier rank `r`. -/
structure RankOps (k r : ℕ) where
  /-- Effective `ω`-sum type operator at rank `r`. -/
  omegaOp : {n : ℕ} → MSOType k r 0 n → MSOType k r 0 n
  /-- Effective `ω*`-sum type operator at rank `r`. -/
  omegaStarOp : {n : ℕ} → MSOType k r 0 n → MSOType k r 0 n
  /-- Effective dense-shuffle type operator at rank `r`. -/
  shuffleOp : {n : ℕ} → Finset (MSOType k r 0 n) → MSOType k r 0 n

/-- Extend a 4-bucket state `B` by adding singleton types `U` into the `(true, true)` bucket. -/
def addSingletons4 {α : Type*} [DecidableEq α] (U : Finset α) (B : Bucket4 α) : Bucket4 α :=
  fun p => if p.1 && p.2 then U ∪ B p else B p

/-- One step of the 4-bucket endpoint-flagged closure for the second-order extension set of a dense
shuffle of `S : Finset (MSOType k (r + 1) 0 n)`. -/
def shuffleStep {k r n : ℕ} (ops : RankOps k r) (S : Finset (MSOType k (r + 1) 0 n))
    (B : Bucket4 (MSOType k r 0 (n + 1))) : Bucket4 (MSOType k r 0 (n + 1)) :=
  let U : Finset (MSOType k r 0 (n + 1)) := S.biUnion (fun t => t.2.2)
  let Btilde := addSingletons4 U B
  let allBtilde : Finset (MSOType k r 0 (n + 1)) :=
    Btilde (false, false) ∪ Btilde (true, false) ∪ Btilde (false, true) ∪ Btilde (true, true)
  let anyNonSing : Finset (MSOType k r 0 (n + 1)) :=
    B (false, false) ∪ B (true, false) ∪ B (false, true) ∪ B (true, true)
  fun p =>
    let l := p.1
    let rFlag := p.2
    let addPart : Finset (MSOType k r 0 (n + 1)) :=
      ([false, true].toFinset ×ˢ [false, true].toFinset).biUnion fun mid =>
        if !(mid.1 && mid.2) then
          (Btilde (l, mid.1) ×ˢ Btilde (mid.2, rFlag)).image fun q => addType q.1 q.2
        else ∅
    let omegaPart : Finset (MSOType k r 0 (n + 1)) :=
      if !rFlag then
        ([false, true].toFinset).biUnion fun r1 =>
          if !(r1 && l) then (Btilde (l, r1)).image ops.omegaOp else ∅
      else ∅
    let omegaStarPart : Finset (MSOType k r 0 (n + 1)) :=
      if !l then
        ([false, true].toFinset).biUnion fun l1 =>
          if !(rFlag && l1) then (Btilde (l1, rFlag)).image ops.omegaStarOp else ∅
      else ∅
    let shufflePart : Finset (MSOType k r 0 (n + 1)) :=
      if !l && !rFlag then
        (allBtilde.powerset.filter fun W =>
          W.Nonempty ∧ ((W ∩ anyNonSing).Nonempty ∨ ∀ t ∈ S, (W ∩ t.2.2).Nonempty)).image
          ops.shuffleOp
      else ∅
    B p ∪ addPart ∪ omegaPart ∪ omegaStarPart ∪ shufflePart

/-- Computable 4-bucket endpoint-flagged least fixed point for `shuffleType` at rank `r + 1`. -/
def shuffleBuckets {k r n : ℕ} (ops : RankOps k r) (S : Finset (MSOType k (r + 1) 0 n)) :
    Bucket4 (MSOType k r 0 (n + 1)) :=
  lfpFinset4 (4 * (MSOType.allList k r 0 (n + 1)).length) (fun _ => ∅) (shuffleStep ops S)

/-- Computable `RankOps k r` defined by structural recursion on `r : ℕ`. -/
def rankOps (k : ℕ) : (r : ℕ) → RankOps k r
  | 0 =>
      { omegaOp := fun _ => AtomicType.zero k _
        omegaStarOp := fun _ => AtomicType.zero k _
        shuffleOp := fun _ => AtomicType.zero k _ }
  | r + 1 =>
      let prev := rankOps k r
      { omegaOp := fun {n} t =>
          let foSet :=
            (starClosure {t.proj} ×ˢ t.2.1).image fun p =>
              addType p.1 (addType p.2 (prev.omegaOp t.proj))
          let soSet :=
            (starClosure t.2.2 ×ˢ plusClosure t.2.2).image fun p =>
              addType p.1 (prev.omegaOp p.2)
          (AtomicType.zero k n, foSet, soSet)
        omegaStarOp := fun {n} t =>
          let foSet :=
            (t.2.1 ×ˢ starClosure {t.proj}).image fun p =>
              addType (prev.omegaStarOp t.proj) (addType p.1 p.2)
          let soSet :=
            (plusClosure t.2.2 ×ˢ starClosure t.2.2).image fun p =>
              addType (prev.omegaStarOp p.1) p.2
          (AtomicType.zero k n, foSet, soSet)
        shuffleOp := fun {n} S =>
          if S = ∅ then emptyType k (r + 1) n
          else
            let sh := prev.shuffleOp (S.image MSOType.proj)
            let foSet := (S.biUnion fun t => t.2.1).image fun s => addType sh (addType s sh)
            let soSet := (shuffleBuckets prev S) (false, false)
            (AtomicType.zero k n, foSet, soSet) }

/-- Computable `ω`-power operation on `MSOType k r 0 n`. -/
def omegaType {k r n : ℕ} (t : MSOType k r 0 n) : MSOType k r 0 n :=
  (rankOps k r).omegaOp t

/-- Computable `ω*`-power operation on `MSOType k r 0 n`. -/
def omegaStarType {k r n : ℕ} (t : MSOType k r 0 n) : MSOType k r 0 n :=
  (rankOps k r).omegaStarOp t

/-- Computable dense-shuffle operation on nonempty `Finset (MSOType k r 0 n)`. -/
def shuffleType {k r n : ℕ} (S : Finset (MSOType k r 0 n)) : MSOType k r 0 n :=
  (rankOps k r).shuffleOp S

@[simp]
theorem rankOps_omegaOp {k r n : ℕ} (t : MSOType k r 0 n) :
    (rankOps k r).omegaOp t = omegaType t := by
  rfl

@[simp]
theorem rankOps_omegaStarOp {k r n : ℕ} (t : MSOType k r 0 n) :
    (rankOps k r).omegaStarOp t = omegaStarType t := by
  rfl

@[simp]
theorem rankOps_shuffleOp {k r n : ℕ} (S : Finset (MSOType k r 0 n)) :
    (rankOps k r).shuffleOp S = shuffleType S := by
  rfl

theorem omegaType_succ {k r n : ℕ} (t : MSOType k (r + 1) 0 n) :
    omegaType t =
      (AtomicType.zero k n,
        (starClosure {t.proj} ×ˢ t.2.1).image (fun p =>
          addType p.1 (addType p.2 (omegaType t.proj))),
        (starClosure t.2.2 ×ˢ plusClosure t.2.2).image (fun p =>
          addType p.1 (omegaType p.2))) := by
  rfl

theorem omegaStarType_succ {k r n : ℕ} (t : MSOType k (r + 1) 0 n) :
    omegaStarType t =
      (AtomicType.zero k n,
        (t.2.1 ×ˢ starClosure {t.proj}).image (fun p =>
          addType (omegaStarType t.proj) (addType p.1 p.2)),
        (plusClosure t.2.2 ×ˢ starClosure t.2.2).image (fun p =>
          addType (omegaStarType p.1) p.2)) := by
  rfl

theorem shuffleType_succ {k r n : ℕ} {S : Finset (MSOType k (r + 1) 0 n)} (hS : S.Nonempty) :
    shuffleType S =
      (AtomicType.zero k n,
        (S.biUnion fun t => t.2.1).image (fun s =>
          addType (shuffleType (S.image MSOType.proj))
            (addType s (shuffleType (S.image MSOType.proj)))),
        (shuffleBuckets (rankOps k r) S) (false, false)) := by
  have hNe : S ≠ ∅ := Finset.Nonempty.ne_empty hS
  simp only [shuffleType, rankOps, hNe, ↓reduceIte]
  rfl

theorem mem_addSingletons4 {α : Type*} [DecidableEq α] {U : Finset α} {B : Bucket4 α}
    {l rFlag : Bool} {x : α} :
    x ∈ addSingletons4 U B (l, rFlag) ↔ (l = true ∧ rFlag = true ∧ x ∈ U) ∨ x ∈ B (l, rFlag) := by
  cases l <;> cases rFlag <;> simp [addSingletons4]

theorem starClosure_ind {k r n : ℕ} {S : Finset (MSOType k r 0 n)} {P : MSOType k r 0 n → Prop}
    (hEmpty : P (emptyType k r n))
    (hBase : ∀ t ∈ S, P t)
    (hAdd : ∀ t₁ t₂, P t₁ → P t₂ → P (addType t₁ t₂)) :
    ∀ t ∈ starClosure S, P t := by
  intro t ht
  rcases Finset.mem_insert.mp ht with rfl | hPlus
  · exact hEmpty
  · exact plusClosure_ind hBase hAdd t hPlus

theorem shuffleBuckets_ind {k r n : ℕ} (ops : RankOps k r) (S : Finset (MSOType k (r + 1) 0 n))
    (P : Bool × Bool → MSOType k r 0 (n + 1) → Prop)
    (hAdd : ∀ l r1 l2 rFlag, !(r1 && l2) → ∀ t₁ t₂,
      ((l = true ∧ r1 = true ∧ ∃ s ∈ S, t₁ ∈ s.2.2) ∨ P (l, r1) t₁) →
      ((l2 = true ∧ rFlag = true ∧ ∃ s ∈ S, t₂ ∈ s.2.2) ∨ P (l2, rFlag) t₂) →
      P (l, rFlag) (addType t₁ t₂))
    (hOmega : ∀ l r1, !(r1 && l) → ∀ t,
      ((l = true ∧ r1 = true ∧ ∃ s ∈ S, t ∈ s.2.2) ∨ P (l, r1) t) →
      P (l, false) (ops.omegaOp t))
    (hOmegaStar : ∀ l1 rFlag, !(rFlag && l1) → ∀ t,
      ((l1 = true ∧ rFlag = true ∧ ∃ s ∈ S, t ∈ s.2.2) ∨ P (l1, rFlag) t) →
      P (false, rFlag) (ops.omegaStarOp t))
    (hShuffle : ∀ W : Finset (MSOType k r 0 (n + 1)), W.Nonempty →
      (∀ w ∈ W, (∃ s ∈ S, w ∈ s.2.2) ∨ ∃ p : Bool × Bool, P p w) →
      ((∃ w ∈ W, ∃ p : Bool × Bool, P p w) ∨ ∀ s ∈ S, ∃ w ∈ W, w ∈ s.2.2) →
      P (false, false) (ops.shuffleOp W)) :
    ∀ p t, t ∈ shuffleBuckets ops S p → P p t := by
  classical
  let Target : Bucket4 (MSOType k r 0 (n + 1)) := fun p => Finset.univ.filter (P p)
  have hSub : Bucket4.Sub (shuffleBuckets ops S) Target := by
    apply lfpFinset4_subset_of_closed (fun _ _ h => (Finset.notMem_empty _ h).elim)
    intro B hB ⟨l, rFlag⟩ x hx
    simp only [shuffleStep, Finset.mem_union] at hx
    have hBtilde : ∀ a b t, t ∈ addSingletons4 (S.biUnion fun s => s.2.2) B (a, b) →
        (a = true ∧ b = true ∧ ∃ s ∈ S, t ∈ s.2.2) ∨ P (a, b) t := by
      intro a b t ht
      rcases (mem_addSingletons4).mp ht with ⟨ha, hb, hu⟩ | hbt
      · exact Or.inl ⟨ha, hb, Finset.mem_biUnion.mp hu⟩
      · exact Or.inr (Finset.mem_filter.mp (hB (a, b) hbt)).2
    rcases hx with (((hBx | hAddMem) | hOmMem) | hOmSMem) | hShMem
    · exact hB (l, rFlag) hBx
    · rw [Finset.mem_biUnion] at hAddMem
      obtain ⟨⟨r1, l2⟩, _, hMem⟩ := hAddMem
      split_ifs at hMem with hMid
      · obtain ⟨⟨t₁, t₂⟩, hprod, rfl⟩ := Finset.mem_image.mp hMem
        rcases Finset.mem_product.mp hprod with ⟨h₁, h₂⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hAdd l r1 l2 rFlag hMid t₁ t₂ (hBtilde l r1 t₁ h₁) (hBtilde l2 rFlag t₂ h₂)⟩
      · exact (Finset.notMem_empty _ hMem).elim
    · split_ifs at hOmMem with hrF
      · cases rFlag
        · rw [Finset.mem_biUnion] at hOmMem
          obtain ⟨r1, _, hMem⟩ := hOmMem
          split_ifs at hMem with hMid
          · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hMem
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hOmega l r1 hMid t (hBtilde l r1 t ht)⟩
          · exact (Finset.notMem_empty _ hMem).elim
        · simp at hrF
      · exact (Finset.notMem_empty _ hOmMem).elim
    · split_ifs at hOmSMem with hlF
      · cases l
        · rw [Finset.mem_biUnion] at hOmSMem
          obtain ⟨l1, _, hMem⟩ := hOmSMem
          split_ifs at hMem with hMid
          · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hMem
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hOmegaStar l1 rFlag hMid t (hBtilde l1 rFlag t ht)⟩
          · exact (Finset.notMem_empty _ hMem).elim
        · simp at hlF
      · exact (Finset.notMem_empty _ hOmSMem).elim
    · split_ifs at hShMem with hlr
      · cases l <;> cases rFlag <;> simp at hlr
        obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hShMem
        rw [Finset.mem_filter, Finset.mem_powerset] at hW
        obtain ⟨hWsub, hWne, hWcov⟩ := hW
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hShuffle W hWne ?_ ?_⟩
        · intro w hw
          have hwAll := hWsub hw
          simp only [Finset.mem_union] at hwAll
          rcases hwAll with ((h1 | h2) | h3) | h4
          · rcases hBtilde false false w h1 with ⟨h, _, _⟩ | hp
            · cases h
            · exact Or.inr ⟨(false, false), hp⟩
          · rcases hBtilde true false w h2 with ⟨_, h, _⟩ | hp
            · cases h
            · exact Or.inr ⟨(true, false), hp⟩
          · rcases hBtilde false true w h3 with ⟨h, _, _⟩ | hp
            · cases h
            · exact Or.inr ⟨(false, true), hp⟩
          · rcases hBtilde true true w h4 with ⟨_, _, hu⟩ | hp
            · exact Or.inl hu
            · exact Or.inr ⟨(true, true), hp⟩
        · rcases hWcov with ⟨w, hwInter⟩ | hAllS
          · left
            rcases Finset.mem_inter.mp hwInter with ⟨hwW, hwNon⟩
            simp only [Finset.mem_union] at hwNon
            refine ⟨w, hwW, ?_⟩
            rcases hwNon with ((h1 | h2) | h3) | h4
            · exact ⟨(false, false), (Finset.mem_filter.mp (hB _ h1)).2⟩
            · exact ⟨(true, false), (Finset.mem_filter.mp (hB _ h2)).2⟩
            · exact ⟨(false, true), (Finset.mem_filter.mp (hB _ h3)).2⟩
            · exact ⟨(true, true), (Finset.mem_filter.mp (hB _ h4)).2⟩
          · right
            intro s hs
            obtain ⟨w, hwInter⟩ := hAllS s hs
            exact ⟨w, (Finset.mem_inter.mp hwInter).1, (Finset.mem_inter.mp hwInter).2⟩
      · exact (Finset.notMem_empty _ hShMem).elim
  intro p t ht
  exact (Finset.mem_filter.mp (hSub p ht)).2

theorem shuffleStep_infl {k r n : ℕ} (ops : RankOps k r) (S : Finset (MSOType k (r + 1) 0 n))
    (B : Bucket4 (MSOType k r 0 (n + 1))) :
    Bucket4.Sub B (shuffleStep ops S B) := by
  intro p x hx
  simp only [shuffleStep, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl hx)))

theorem shuffleBuckets_fixed {k r n : ℕ} (ops : RankOps k r)
    (S : Finset (MSOType k (r + 1) 0 n)) :
    Bucket4.Sub (shuffleStep ops S (shuffleBuckets ops S)) (shuffleBuckets ops S) := by
  apply lfpFinset4_fixed (shuffleStep_infl ops S)
  intro B
  have h1 := card_le_allList_length (B (false, false))
  have h2 := card_le_allList_length (B (true, false))
  have h3 := card_le_allList_length (B (false, true))
  have h4 := card_le_allList_length (B (true, true))
  simp only [Bucket4.totalCard]
  omega

theorem shuffleBuckets_subset_of_closed {k r n : ℕ} (ops : RankOps k r)
    (S : Finset (MSOType k (r + 1) 0 n)) (Target : Bucket4 (MSOType k r 0 (n + 1)))
    (hClosed : ∀ B, Bucket4.Sub B Target → Bucket4.Sub (shuffleStep ops S B) Target) :
    Bucket4.Sub (shuffleBuckets ops S) Target :=
  lfpFinset4_subset_of_closed (fun _ _ h => (Finset.notMem_empty _ h).elim) hClosed

theorem shuffleBuckets_add_mem {k r n : ℕ} (ops : RankOps k r)
    (S : Finset (MSOType k (r + 1) 0 n))
    {l r1 l2 rFlag : Bool} (hMid : !(r1 && l2))
    {t₁ t₂ : MSOType k r 0 (n + 1)}
    (h₁ : t₁ ∈ addSingletons4 (S.biUnion fun t => t.2.2) (shuffleBuckets ops S) (l, r1))
    (h₂ : t₂ ∈ addSingletons4 (S.biUnion fun t => t.2.2) (shuffleBuckets ops S) (l2, rFlag)) :
    addType t₁ t₂ ∈ shuffleBuckets ops S (l, rFlag) := by
  apply shuffleBuckets_fixed ops S (l, rFlag)
  simp only [shuffleStep, Finset.mem_union]
  refine Or.inl (Or.inl (Or.inl (Or.inr ?_)))
  rw [Finset.mem_biUnion]
  refine ⟨(r1, l2), Finset.mem_product.mpr ⟨by cases r1 <;> simp, by cases l2 <;> simp⟩, ?_⟩
  simp only [hMid, ↓reduceIte, Finset.mem_image, Finset.mem_product]
  exact ⟨(t₁, t₂), ⟨h₁, h₂⟩, rfl⟩

theorem shuffleBuckets_omega_mem {k r n : ℕ} (ops : RankOps k r)
    (S : Finset (MSOType k (r + 1) 0 n))
    {l r1 : Bool} (hMid : !(r1 && l))
    {t : MSOType k r 0 (n + 1)}
    (ht : t ∈ addSingletons4 (S.biUnion fun s => s.2.2) (shuffleBuckets ops S) (l, r1)) :
    ops.omegaOp t ∈ shuffleBuckets ops S (l, false) := by
  apply shuffleBuckets_fixed ops S (l, false)
  simp only [shuffleStep, Finset.mem_union]
  refine Or.inl (Or.inl (Or.inr ?_))
  simp only [Bool.not_false, ↓reduceIte, Finset.mem_biUnion]
  refine ⟨r1, by cases r1 <;> simp, ?_⟩
  simp only [hMid, ↓reduceIte, Finset.mem_image]
  exact ⟨t, ht, rfl⟩

theorem shuffleBuckets_omegaStar_mem {k r n : ℕ} (ops : RankOps k r)
    (S : Finset (MSOType k (r + 1) 0 n))
    {l1 rFlag : Bool} (hMid : !(rFlag && l1))
    {t : MSOType k r 0 (n + 1)}
    (ht : t ∈ addSingletons4 (S.biUnion fun s => s.2.2) (shuffleBuckets ops S) (l1, rFlag)) :
    ops.omegaStarOp t ∈ shuffleBuckets ops S (false, rFlag) := by
  apply shuffleBuckets_fixed ops S (false, rFlag)
  simp only [shuffleStep, Finset.mem_union]
  refine Or.inl (Or.inr ?_)
  simp only [Bool.not_false, ↓reduceIte, Finset.mem_biUnion]
  refine ⟨l1, by cases l1 <;> simp, ?_⟩
  simp only [hMid, ↓reduceIte, Finset.mem_image]
  exact ⟨t, ht, rfl⟩

theorem shuffleBuckets_shuffle_mem {k r n : ℕ} (ops : RankOps k r)
    (S : Finset (MSOType k (r + 1) 0 n))
    {W : Finset (MSOType k r 0 (n + 1))}
    (hWne : W.Nonempty)
    (hWsub : ∀ w ∈ W, ∃ p : Bool × Bool,
      w ∈ addSingletons4 (S.biUnion fun s => s.2.2) (shuffleBuckets ops S) p)
    (hWcov : (∃ w ∈ W, ∃ p : Bool × Bool, w ∈ shuffleBuckets ops S p) ∨
      ∀ s ∈ S, ∃ w ∈ W, w ∈ s.2.2) :
    ops.shuffleOp W ∈ shuffleBuckets ops S (false, false) := by
  apply shuffleBuckets_fixed ops S (false, false)
  simp only [shuffleStep, Finset.mem_union]
  refine Or.inr ?_
  simp only [Bool.not_false, Bool.and_self, ↓reduceIte, Finset.mem_image, Finset.mem_filter,
    Finset.mem_powerset]
  refine ⟨W, ⟨?_, hWne, ?_⟩, rfl⟩
  · intro w hw
    obtain ⟨⟨b1, b2⟩, hb⟩ := hWsub w hw
    cases b1 <;> cases b2 <;> simp only [Finset.mem_union]
    · exact Or.inl (Or.inl (Or.inl hb))
    · exact Or.inl (Or.inr hb)
    · exact Or.inl (Or.inl (Or.inr hb))
    · exact Or.inr hb
  · rcases hWcov with ⟨w, hwW, ⟨b1, b2⟩, hb⟩ | hAll
    · left
      refine ⟨w, Finset.mem_inter.mpr ⟨hwW, ?_⟩⟩
      cases b1 <;> cases b2 <;> simp only [Finset.mem_union]
      · exact Or.inl (Or.inl (Or.inl hb))
      · exact Or.inl (Or.inr hb)
      · exact Or.inl (Or.inl (Or.inr hb))
      · exact Or.inr hb
    · right
      intro s hs
      obtain ⟨w, hwW, hws⟩ := hAll s hs
      exact ⟨w, Finset.mem_inter.mpr ⟨hwW, hws⟩⟩

/-! ### Infinite Ramsey's Theorem for Pairs on `ℕ` -/

/-- Infinite Ramsey's theorem for pairs on `ℕ` with finitely many colors. -/
theorem ramsey_pairs {α : Type*} [Finite α] (c : ℕ → ℕ → α) :
    ∃ (col : α) (f : ℕ → ℕ), StrictMono f ∧ ∀ i j : ℕ, i < j → c (f i) (f j) = col := by
  classical
  -- Step 1: inductively pick `(x_k, col_k, A_k)` where `A_k` is infinite, `x_k ∈ A_k`,
  -- and every `y ∈ A_{k+1}` satisfies `x_k < y` and `c x_k y = col_k`.
  have hNext : ∀ (A : Set ℕ), A.Infinite →
      ∃ (x : ℕ) (col : α) (A' : Set ℕ),
        x ∈ A ∧ A' ⊆ A ∧ A'.Infinite ∧ ∀ y ∈ A', x < y ∧ c x y = col := by
    intro A hA
    obtain ⟨x, hx⟩ := hA.nonempty
    let T : Set ℕ := { y ∈ A | x < y }
    have hTinf : T.Infinite := by
      have hDiff : (A \ Set.Iic x).Infinite := hA.sdiff (Set.finite_Iic x)
      have hSub : A \ Set.Iic x ⊆ T := fun y hy => ⟨hy.1, not_le.mp hy.2⟩
      exact hDiff.mono hSub
    have _ : Infinite T := hTinf.to_subtype
    obtain ⟨col, hFiber⟩ := Finite.exists_infinite_fiber (fun y : T => c x y.1)
    let A' : Set ℕ := { y ∈ A | x < y ∧ c x y = col }
    have hA'inf : A'.Infinite := by
      have hImg : (Subtype.val '' ((fun y : T => c x y.1) ⁻¹' {col})).Infinite :=
        (Set.infinite_coe_iff.mp hFiber).image (Subtype.val_injective.injOn)
      refine hImg.mono ?_
      rintro _ ⟨⟨y, hyT⟩, hyCol, rfl⟩
      exact ⟨hyT.1, hyT.2, hyCol⟩
    exact ⟨x, col, A', hx, fun _ hy => hy.1, hA'inf, fun _ hy => hy.2⟩
  let recStep : ℕ → { A : Set ℕ // A.Infinite } :=
    Nat.rec (motive := fun _ => { A : Set ℕ // A.Infinite })
      ⟨Set.univ, Set.infinite_univ⟩
      (fun _ prev =>
        let h := hNext prev.1 prev.2
        ⟨Classical.choose (Classical.choose_spec (Classical.choose_spec h)),
          (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).2.2.1⟩)
  let xSeq : ℕ → ℕ := fun k => Classical.choose (hNext (recStep k).1 (recStep k).2)
  let colSeq : ℕ → α := fun k =>
    Classical.choose (Classical.choose_spec (hNext (recStep k).1 (recStep k).2))
  have hxMem : ∀ k, xSeq k ∈ (recStep k).1 := fun k =>
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (hNext (recStep k).1 (recStep k).2)))).1
  have hSubStep : ∀ k, (recStep (k + 1)).1 ⊆ (recStep k).1 := fun k =>
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (hNext (recStep k).1 (recStep k).2)))).2.1
  have hPropStep : ∀ k, ∀ y ∈ (recStep (k + 1)).1, xSeq k < y ∧ c (xSeq k) y = colSeq k :=
    fun k => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (hNext (recStep k).1 (recStep k).2)))).2.2.2
  have hSubMono : ∀ {m n}, m ≤ n → (recStep n).1 ⊆ (recStep m).1 := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact Set.Subset.trans (hSubStep _) ih
  have hxRel : ∀ {m n}, m < n → xSeq m < xSeq n ∧ c (xSeq m) (xSeq n) = colSeq m := by
    intro m n hmn
    exact hPropStep m (xSeq n) (hSubMono hmn (hxMem n))
  -- Step 2: infinite pigeonhole on `colSeq : ℕ → α`.
  obtain ⟨col, hInfCol⟩ := Finite.exists_infinite_fiber colSeq
  have hUnbdd : ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ colSeq k = col := by
    intro N
    have hDiff : ((colSeq ⁻¹' {col}) \ Set.Iio N).Infinite :=
      (Set.infinite_coe_iff.mp hInfCol).sdiff (Set.finite_Iio N)
    obtain ⟨k, hk1, hk2⟩ := hDiff.nonempty
    exact ⟨k, not_lt.mp hk2, hk1⟩
  let g : ℕ → ℕ :=
    Nat.rec (Classical.choose (hUnbdd 0))
      (fun _ prev => Classical.choose (hUnbdd (prev + 1)))
  have hgCol : ∀ i, colSeq (g i) = col := by
    intro i
    cases i with
    | zero => exact (Classical.choose_spec (hUnbdd 0)).2
    | succ i' => exact (Classical.choose_spec (hUnbdd (g i' + 1))).2
  have hgStep : ∀ i, g i < g (i + 1) := by
    intro i
    have hle : g i + 1 ≤ Classical.choose (hUnbdd (g i + 1)) :=
      (Classical.choose_spec (hUnbdd (g i + 1))).1
    change g i < Classical.choose (hUnbdd (g i + 1))
    omega
  have hgMono : StrictMono g := strictMono_nat_of_lt_succ hgStep
  refine ⟨col, fun i => xSeq (g i), fun i j hij => (hxRel (hgMono hij)).1, ?_⟩
  intro i j hij
  rw [(hxRel (hgMono hij)).2, hgCol i]

/-! ### Cofinal and Coinitial Sequences in Countable Linear Orders -/

/-- Any countable linear order with no maximum element admits a strictly increasing cofinal
sequence starting at any prescribed element `a`. -/
theorem exists_strictMono_cofinal {α : Type*} [LinearOrder α] [Countable α]
    (a : α) (hNoMax : ∀ x : α, ∃ y : α, x < y) :
    ∃ f : ℕ → α, f 0 = a ∧ StrictMono f ∧ ∀ x : α, ∃ n : ℕ, x < f n := by
  classical
  have _ : Nonempty α := ⟨a⟩
  obtain ⟨e, he⟩ := exists_surjective_nat α
  let f : ℕ → α :=
    Nat.rec a (fun n prev =>
      Classical.choose (hNoMax (max prev (e n))))
  have hf0 : f 0 = a := rfl
  have hfStep : ∀ n, max (f n) (e n) < f (n + 1) := fun n =>
    Classical.choose_spec (hNoMax (max (f n) (e n)))
  have hfMono : StrictMono f :=
    strictMono_nat_of_lt_succ fun n => lt_of_le_of_lt (le_max_left _ _) (hfStep n)
  refine ⟨f, hf0, hfMono, fun x => ?_⟩
  obtain ⟨n, rfl⟩ := he x
  exact ⟨n + 1, lt_of_le_of_lt (le_max_right _ _) (hfStep n)⟩

/-- Dual of `exists_strictMono_cofinal`: any countable linear order with no minimum element admits
a strictly decreasing coinitial sequence starting at `b`. -/
theorem exists_strictAnti_coinitial {α : Type*} [LinearOrder α] [Countable α]
    (b : α) (hNoMin : ∀ x : α, ∃ y : α, y < x) :
    ∃ f : ℕ → α, f 0 = b ∧ StrictAnti f ∧ ∀ x : α, ∃ n : ℕ, f n < x := by
  have hNoMaxDual : ∀ x : αᵒᵈ, ∃ y : αᵒᵈ, x < y := fun x =>
    let ⟨y, hy⟩ := hNoMin (OrderDual.ofDual x)
    ⟨OrderDual.toDual y, hy⟩
  have _ : Countable αᵒᵈ :=
    Function.Injective.countable (f := OrderDual.ofDual) fun _ _ h => h
  obtain ⟨f, hf0, hfMono, hCof⟩ := exists_strictMono_cofinal (OrderDual.toDual b) hNoMaxDual
  refine ⟨fun n => OrderDual.ofDual (f n), ?_, fun i j hij => hfMono hij, fun x => ?_⟩
  · exact congrArg OrderDual.ofDual hf0
  · obtain ⟨n, hn⟩ := hCof (OrderDual.toDual x)
    exact ⟨n, hn⟩

end Papers.arxiv_2605_18248

end
