module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Ayala, "The number of labeled
   partial orders and topologies on 19 points", arXiv:2606.31526 (v1),
   https://arxiv.org/abs/2606.31526v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31526.Defs
public import Papers.arxiv_2606_31526.InsertionHarvest
public import PaperLib.Order.Extension.LinearExtension
public import PaperLib.Order.MobiusInversion.Inversion
public import PaperLib.Order.UpperLower.Covering
public import Mathlib.Order.Irreducible
public import Mathlib.Order.UpperLower.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Birkhoff

/-!
# Down/Up Zeta Transforms and BHKKNP Fast-Zeta Sweeps on `LowerSet Q` (`arXiv:2606.31526v1`)

Formalizes the cumulative zeta transforms (`downZeta`, `upZeta`), Möbius inversion on the
ideal lattice `LowerSet Q`, the join-irreducible count `|J(LowerSet Q)| = |Q|`, and the
BHKKNP fast-zeta linear-extension sweeps (`bhkknpDownSweep`, `bhkknpUpSweep`, and in-place
single-array execution `inPlaceDownSweep`, `inPlaceUpSweep`) used in Section 2.3 and
Proposition 1 of Rafael Ayala's *"The number of labeled partial orders and topologies on 19
points"* (`arXiv:2606.31526v1`).

## Main declarations

- `downZeta`, `upZeta`: cumulative down- and up-zeta transforms on `LowerSet Q`.
- `moebiusLowerTransform_downZeta`, `moebiusUpperTransform_upZeta`: Möbius inversion recovery.
- `card_supIrred_lowerSet`: `|J(LowerSet Q)| = |Q|`.
- `bhkknpDownSweep_eq_downZeta`, `bhkknpUpSweep_eq_upZeta`: exactness of BHKKNP fast-zeta
  linear-extension sweeps along any linear extension of `Q`.
- `inPlaceDownSweepWithOps`, `inPlaceUpSweepWithOps`: single-array `O(d)`-word in-place
  sweep execution with exact addition counters along linear extensions of `Q` and `LowerSet Q`.

## Source correspondence

- `p19.tex`, Section 2.3 (`fig:idealzeta`, `fig:sweep`,
  Proposition 1 `prop:kernel` part `(iii)`, and Algorithm 1 `alg:kernel`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_31526

public section

open scoped Papers.arxiv_2606_31526

/-! ### Down-Zeta, Up-Zeta, and Möbius Inversion on `LowerSet Q` -/

section ZetaTransforms

/-- Cumulative down-zeta transform `(DownZeta f)(X) = ∑_{Y ≤ X} f(Y)` on `LowerSet Q`. -/
noncomputable def downZeta {Q M : Type*} [PartialOrder Q] [Finite Q] [AddCommMonoid M]
    (f : LowerSet Q → M) (X : LowerSet Q) : M := by
  classical
  let _ : Fintype (LowerSet Q) := instFintypeLowerSet Q
  exact ∑ Y ∈ Finset.univ.filter (· ≤ X), f Y

/-- Cumulative up-zeta transform `(UpZeta f)(X) = ∑_{X ≤ Y} f(Y)` on `LowerSet Q`. -/
noncomputable def upZeta {Q M : Type*} [PartialOrder Q] [Finite Q] [AddCommMonoid M]
    (f : LowerSet Q → M) (X : LowerSet Q) : M := by
  classical
  let _ : Fintype (LowerSet Q) := instFintypeLowerSet Q
  exact ∑ Y ∈ Finset.univ.filter (X ≤ ·), f Y

/-- Explicit finite-sum form of `downZeta` for any `Fintype` and `DecidableLE` instances. -/
theorem downZeta_eq_sum (Q : Type*) {M : Type*} [PartialOrder Q] [Finite Q] [AddCommMonoid M]
    [Fintype (LowerSet Q)] [DecidableLE (LowerSet Q)] (f : LowerSet Q → M) (X : LowerSet Q) :
    downZeta f X = ∑ Y ∈ Finset.univ.filter (· ≤ X), f Y := by
  classical
  dsimp only [downZeta]
  exact Finset.sum_congr (Finset.ext fun Y => by simp) fun _ _ => rfl

/-- Explicit finite-sum form of `upZeta` for any `Fintype` and `DecidableLE` instances. -/
theorem upZeta_eq_sum (Q : Type*) {M : Type*} [PartialOrder Q] [Finite Q] [AddCommMonoid M]
    [Fintype (LowerSet Q)] [DecidableLE (LowerSet Q)] (f : LowerSet Q → M) (X : LowerSet Q) :
    upZeta f X = ∑ Y ∈ Finset.univ.filter (X ≤ ·), f Y := by
  classical
  dsimp only [upZeta]
  exact Finset.sum_congr (Finset.ext fun Y => by simp) fun _ _ => rfl

/-- `downZeta` on `LowerSet Q` coincides with `Order.zetaLowerTransform`. -/
theorem downZeta_eq_zetaLowerTransform (Q : Type*) {M : Type*} [PartialOrder Q] [Finite Q]
    [AddCommMonoid M] [LocallyFiniteOrderBot (LowerSet Q)] (f : LowerSet Q → M)
    (X : LowerSet Q) :
    downZeta f X = Order.zetaLowerTransform f X := by
  classical
  let _ : Fintype (LowerSet Q) := instFintypeLowerSet Q
  rw [downZeta_eq_sum Q, Order.zetaLowerTransform_apply]
  exact Finset.sum_congr (Finset.ext fun Y => by simp) fun _ _ => rfl

/-- `upZeta` on `LowerSet Q` coincides with `Order.zetaUpperTransform`. -/
theorem upZeta_eq_zetaUpperTransform (Q : Type*) {M : Type*} [PartialOrder Q] [Finite Q]
    [AddCommMonoid M] [LocallyFiniteOrderTop (LowerSet Q)] (f : LowerSet Q → M)
    (X : LowerSet Q) :
    upZeta f X = Order.zetaUpperTransform f X := by
  classical
  let _ : Fintype (LowerSet Q) := instFintypeLowerSet Q
  rw [upZeta_eq_sum Q, Order.zetaUpperTransform_apply]
  exact Finset.sum_congr (Finset.ext fun Y => by simp) fun _ _ => rfl

/-- `cSub` is the down-zeta transform of the constant function `1`. -/
theorem downZeta_ones_eq_cSub {Q : Type*} [PartialOrder Q] [Finite Q] (J : LowerSet Q) :
    downZeta (fun _ => (1 : ℕ)) J = cSub J := by
  classical
  let _ : Fintype (LowerSet Q) := instFintypeLowerSet Q
  rw [downZeta_eq_sum Q, Finset.sum_const, smul_eq_mul, mul_one, cSub_def,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- `cSup` is the up-zeta transform of the constant function `1`. -/
theorem upZeta_ones_eq_cSup {Q : Type*} [PartialOrder Q] [Finite Q] (D : LowerSet Q) :
    upZeta (fun _ => (1 : ℕ)) D = cSup D := by
  classical
  let _ : Fintype (LowerSet Q) := instFintypeLowerSet Q
  rw [upZeta_eq_sum Q, Finset.sum_const, smul_eq_mul, mul_one, cSup_def,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Möbius inversion recovers `f` from `downZeta f` on `LowerSet Q`. -/
theorem moebiusLowerTransform_downZeta (Q : Type*) {M : Type*} [PartialOrder Q] [Finite Q]
    [LocallyFiniteOrder (LowerSet Q)] [LocallyFiniteOrderBot (LowerSet Q)]
    [DecidableEq (LowerSet Q)] [AddCommGroup M] (f : LowerSet Q → M) :
    Order.moebiusLowerTransform (downZeta f) = f := by
  have hfun : downZeta f = Order.zetaLowerTransform f :=
    funext fun X => downZeta_eq_zetaLowerTransform Q f X
  rw [hfun, Order.moebiusLowerTransform_zetaLowerTransform]

/-- Möbius inversion recovers `f` from `upZeta f` on `LowerSet Q`. -/
theorem moebiusUpperTransform_upZeta (Q : Type*) {M : Type*} [PartialOrder Q] [Finite Q]
    [LocallyFiniteOrder (LowerSet Q)] [LocallyFiniteOrderTop (LowerSet Q)]
    [DecidableEq (LowerSet Q)] [AddCommGroup M] (f : LowerSet Q → M) :
    Order.moebiusUpperTransform (upZeta f) = f := by
  have hfun : upZeta f = Order.zetaUpperTransform f :=
    funext fun X => upZeta_eq_zetaUpperTransform Q f X
  rw [hfun, Order.moebiusUpperTransform_zetaUpperTransform]

end ZetaTransforms

/-! ### Join-Irreducibles and BHKKNP Fast-Zeta Sweeps on `LowerSet Q` -/

section FastZeta

/-- The join-irreducibles of `LowerSet Q` are in bijection with `Q`, so their count is `|Q|`. -/
theorem card_supIrred_lowerSet (Q : Type*) [PartialOrder Q] [Finite Q] :
    Nat.card { I : LowerSet Q // SupIrred I } = Nat.card Q :=
  (Nat.card_congr (OrderIso.supIrredLowerSet (α := Q)).toEquiv).symm

/-- Inserting an element `p` that is minimal outside a lower set `X` yields `insert p X`. -/
def insertMinComplLowerSet {Q : Type*} [PartialOrder Q] (X : LowerSet Q) (p : Q)
    (hp : Minimal (· ∉ (X : Set Q)) p) : LowerSet Q where
  carrier := insert p (X : Set Q)
  lower' _ b hba ha := by
    rcases ha with ha_eq | haX
    · rw [ha_eq] at hba
      by_cases hbp : b = p
      · exact Or.inl hbp
      · right
        by_contra hnot
        exact hbp (le_antisymm hba (hp.2 hnot hba))
    · exact Or.inr (X.lower hba haX)

@[simp]
theorem mem_insertMinComplLowerSet_iff {Q : Type*} [PartialOrder Q] (X : LowerSet Q) (p : Q)
    (hp : Minimal (· ∉ (X : Set Q)) p) {x : Q} :
    x ∈ insertMinComplLowerSet X p hp ↔ x = p ∨ x ∈ X := by
  rfl

/-- Inserting a minimal exterior element `p` into `X` produces a strictly larger lower set. -/
theorem lt_insertMinComplLowerSet {Q : Type*} [PartialOrder Q] (X : LowerSet Q) (p : Q)
    (hp : Minimal (· ∉ (X : Set Q)) p) :
    X < insertMinComplLowerSet X p hp := by
  refine lt_of_le_of_ne (fun _ hx => Or.inr hx) fun heq => ?_
  have hmem : p ∈ insertMinComplLowerSet X p hp := Or.inl rfl
  rw [← heq] at hmem
  exact hp.1 hmem

/-- Single BHKKNP down-zeta step at element `p : Q`. -/
noncomputable def bhkknpDownStep {Q M : Type*} [PartialOrder Q] [AddCommMonoid M]
    (p : Q) (g : LowerSet Q → M) (X : LowerSet Q) : M := by
  classical
  exact if h : Maximal (· ∈ X) p then g X + g (LowerSet.eraseMax X h) else g X

/-- Single BHKKNP up-zeta step at element `p : Q`. -/
noncomputable def bhkknpUpStep {Q M : Type*} [PartialOrder Q] [AddCommMonoid M]
    (p : Q) (g : LowerSet Q → M) (X : LowerSet Q) : M := by
  classical
  exact if h : Minimal (· ∉ (X : Set Q)) p then g X + g (insertMinComplLowerSet X p h) else g X

/-- `t`-th prefix round of the BHKKNP down-zeta sweep along `e : Fin n ≃ Q`. -/
noncomputable def bhkknpDownRound {Q M : Type*} [PartialOrder Q] [AddCommMonoid M] {n : ℕ}
    (e : Fin n ≃ Q) : ℕ → (LowerSet Q → M) → (LowerSet Q → M)
  | 0, f => f
  | t + 1, f =>
    if ht : t < n then bhkknpDownStep (e ⟨t, ht⟩) (bhkknpDownRound e t f)
    else bhkknpDownRound e t f

/-- Full BHKKNP down-zeta sweep along `e : Fin (Fintype.card Q) ≃ Q`. -/
noncomputable def bhkknpDownSweep {Q M : Type*} [PartialOrder Q] [Fintype Q] [AddCommMonoid M]
    (e : Fin (Fintype.card Q) ≃ Q) (f : LowerSet Q → M) : LowerSet Q → M :=
  bhkknpDownRound e (Fintype.card Q) f

/-- `t`-th prefix round of the BHKKNP up-zeta sweep along `e : Fin n ≃ Q` (top-down). -/
noncomputable def bhkknpUpRound {Q M : Type*} [PartialOrder Q] [AddCommMonoid M] {n : ℕ}
    (e : Fin n ≃ Q) : ℕ → (LowerSet Q → M) → (LowerSet Q → M)
  | 0, f => f
  | t + 1, f =>
    if ht : t < n then
      bhkknpUpStep (e ⟨n - 1 - t, by omega⟩) (bhkknpUpRound e t f)
    else bhkknpUpRound e t f

/-- Full BHKKNP up-zeta sweep along `e : Fin (Fintype.card Q) ≃ Q`. -/
noncomputable def bhkknpUpSweep {Q M : Type*} [PartialOrder Q] [Fintype Q] [AddCommMonoid M]
    (e : Fin (Fintype.card Q) ≃ Q) (f : LowerSet Q → M) : LowerSet Q → M :=
  bhkknpUpRound e (Fintype.card Q) f

private def prefixDownRel {Q : Type*} [PartialOrder Q] {n : ℕ} (e : Fin n ≃ Q)
    (t : ℕ) (X Y : LowerSet Q) : Prop :=
  (∀ i : Fin n, (i : ℕ) < t → (e i ∈ Y → e i ∈ X)) ∧
    (∀ i : Fin n, t ≤ (i : ℕ) → (e i ∈ Y ↔ e i ∈ X))

private lemma prefixDownRel_zero {Q : Type*} [PartialOrder Q] {n : ℕ} (e : Fin n ≃ Q)
    (X Y : LowerSet Q) : prefixDownRel e 0 X Y ↔ Y = X := by
  refine ⟨fun ⟨_, hge⟩ => SetLike.ext fun x => ?_, fun h => ?_⟩
  · simpa using hge (e.symm x) (Nat.zero_le _)
  · subst h
    exact ⟨fun _ _ hx => hx, fun _ _ => Iff.rfl⟩

private lemma prefixDownRel_full {Q : Type*} [PartialOrder Q] {n : ℕ} (e : Fin n ≃ Q)
    (X Y : LowerSet Q) : prefixDownRel e n X Y ↔ Y ≤ X := by
  refine ⟨fun ⟨hlt, _⟩ x hx => ?_, fun hle => ⟨fun i _ hx => hle hx, fun i hi => ?_⟩⟩
  · simpa using hlt (e.symm x) (e.symm x).isLt (by simpa using hx)
  · exact absurd hi (Nat.not_le_of_lt i.isLt)

private noncomputable def prefixDownFinset {Q : Type*} [PartialOrder Q] [Finite Q]
    {n : ℕ} (e : Fin n ≃ Q) (t : ℕ) (X : LowerSet Q) : Finset (LowerSet Q) :=
  let _ := Classical.propDecidable
  Finset.univ.filter (prefixDownRel e t X)

private lemma mem_prefixDownFinset_iff {Q : Type*} [PartialOrder Q] [Finite Q]
    {n : ℕ} (e : Fin n ≃ Q) (t : ℕ) (X Y : LowerSet Q) :
    Y ∈ prefixDownFinset e t X ↔ prefixDownRel e t X Y := by
  classical
  simp [prefixDownFinset]

private lemma bhkknpDownRound_eq_sum {Q M : Type*} [PartialOrder Q] [Fintype Q]
    [AddCommMonoid M] (e : Fin (Fintype.card Q) ≃ Q) (he : e.IsLinearExtension)
    (f : LowerSet Q → M) :
    ∀ t : ℕ, t ≤ Fintype.card Q → ∀ X : LowerSet Q,
      bhkknpDownRound e t f X = ∑ Y ∈ prefixDownFinset e t X, f Y
  | 0, _, X => by
    simp only [bhkknpDownRound]
    have hfilt : prefixDownFinset e 0 X = {X} := by
      ext Y; simp [mem_prefixDownFinset_iff, prefixDownRel_zero]
    rw [hfilt, Finset.sum_singleton]
  | t + 1, ht_le, X => by
    classical
    have ht : t < Fintype.card Q := Nat.lt_of_succ_le ht_le
    have ih := bhkknpDownRound_eq_sum e he f t (Nat.le_of_lt ht)
    rw [bhkknpDownRound, dite_eq_left ht]
    dsimp only [bhkknpDownStep]
    let k : Fin (Fintype.card Q) := ⟨t, ht⟩
    let p : Q := e k
    split_ifs with hmax
    · rw [ih X, ih (LowerSet.eraseMax X hmax)]
      have hpart := Finset.sum_filter_add_sum_filter_not
        (prefixDownFinset e (t + 1) X) (fun Y : LowerSet Q => p ∈ Y) f
      have hs1 : (prefixDownFinset e (t + 1) X).filter (fun Y : LowerSet Q => p ∈ Y) =
          prefixDownFinset e t X := by
        ext Y
        simp only [Finset.mem_filter, mem_prefixDownFinset_iff, prefixDownRel]
        constructor
        · rintro ⟨⟨hlt, hge⟩, hpY⟩
          refine ⟨fun i hi => hlt i (Nat.lt_succ_of_lt hi), fun i hi => ?_⟩
          rcases Nat.eq_or_lt_of_le hi with heq | hlt'
          · have hik : i = k := Fin.ext heq.symm
            rw [hik]
            exact ⟨fun _ => hmax.1, fun _ => hpY⟩
          · exact hge i hlt'
        · rintro ⟨hlt, hge⟩
          have hpY : p ∈ Y := (hge k le_rfl).mpr hmax.1
          refine ⟨⟨fun i hi => ?_, fun i hi => hge i (Nat.le_of_lt hi)⟩, hpY⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi'
          · exact hlt i hi'
          · have hik : i = k := Fin.ext hi'
            rw [hik]
            exact fun _ => hmax.1
      have hs2 : (prefixDownFinset e (t + 1) X).filter (fun Y : LowerSet Q => ¬ p ∈ Y) =
          prefixDownFinset e t (LowerSet.eraseMax X hmax) := by
        ext Y
        simp only [Finset.mem_filter, mem_prefixDownFinset_iff, prefixDownRel]
        constructor
        · rintro ⟨⟨hlt, hge⟩, hpY⟩
          refine ⟨fun i hi => ?_, fun i hi => ?_⟩
          · have hne : e i ≠ p := fun h => by
              have hik := e.injective h
              have : (i : ℕ) = t := congrArg Fin.val hik
              omega
            intro hy
            exact (LowerSet.mem_eraseMax_iff X hmax _).mpr ⟨hlt i (Nat.lt_succ_of_lt hi) hy, hne⟩
          · rcases Nat.eq_or_lt_of_le hi with heq | hlt'
            · have hik : i = k := Fin.ext heq.symm
              rw [hik, LowerSet.mem_eraseMax_iff]
              exact ⟨fun hp => absurd hp hpY, fun ⟨_, hne⟩ => absurd rfl hne⟩
            · have hne : e i ≠ p := fun h => by
                have hik := e.injective h
                have : (i : ℕ) = t := congrArg Fin.val hik
                omega
              rw [LowerSet.mem_eraseMax_iff]
              exact (hge i hlt').trans ⟨fun hx => ⟨hx, hne⟩, And.left⟩
        · rintro ⟨hlt, hge⟩
          have hpY : p ∉ Y := by
            intro hpY
            have h := (hge k le_rfl).mp hpY
            exact ((LowerSet.mem_eraseMax_iff X hmax p).mp h).2 rfl
          refine ⟨⟨fun i hi => ?_, fun i hi => ?_⟩, hpY⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi'
            · exact fun hy => ((LowerSet.mem_eraseMax_iff X hmax (e i)).mp (hlt i hi' hy)).1
            · have hik : i = k := Fin.ext hi'
              rw [hik]
              intro hp
              exact absurd hp hpY
          · have hne : e i ≠ p := fun h => by
              have hik := e.injective h
              have : (i : ℕ) = t := congrArg Fin.val hik
              omega
            exact (hge i (Nat.le_of_lt hi)).trans
              ⟨And.left, fun hx => (LowerSet.mem_eraseMax_iff X hmax (e i)).mpr ⟨hx, hne⟩⟩
      rw [hs1, hs2] at hpart
      exact hpart
    · rw [ih X]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext Y
      simp only [mem_prefixDownFinset_iff, prefixDownRel]
      refine ⟨fun ⟨hlt, hge⟩ => ⟨fun i hi => ?_, fun i hi => hge i (Nat.le_of_lt hi)⟩,
        fun ⟨hlt, hge⟩ => ⟨fun i hi => hlt i (Nat.lt_succ_of_lt hi), fun i hi => ?_⟩⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi'
        · exact hlt i hi'
        · have hik : i = k := Fin.ext hi'
          rw [hik]
          exact (hge k le_rfl).mp
      · rcases Nat.eq_or_lt_of_le hi with heq | hlt'
        · have hik : i = k := Fin.ext heq.symm
          rw [hik]
          by_cases hpX : p ∈ X
          · refine ⟨fun _ => hpX, fun _ => ?_⟩
            have hnot : ¬ ∀ q ∈ (X : Set Q), p ≤ q → q ≤ p := fun h => hmax ⟨hpX, h⟩
            push Not at hnot
            obtain ⟨q, hqX, hpq, hnqp⟩ := hnot
            have hne : p ≠ q := fun h => hnqp (h ▸ le_rfl)
            have hk_le : k ≤ e.symm q := by
              simpa [p] using he.symm_le_of_le hpq
            have hk_lt : (k : ℕ) < (e.symm q : ℕ) :=
              lt_of_le_of_ne (Fin.le_def.mp hk_le) fun h => hne (by
                have hsq : k = e.symm q := Fin.ext h
                simpa [p] using congrArg e hsq)
            have hqY : q ∈ Y := by
              have hq := (hge (e.symm q) hk_lt).mpr (by simpa using hqX)
              simpa using hq
            exact Y.lower hpq hqY
          · exact ⟨fun hy => absurd (hlt k (Nat.lt_succ_self t) hy) hpX,
              fun hx => absurd hx hpX⟩
        · exact hge i hlt'

/-- **BHKKNP fast down-zeta theorem**: along any linear extension `e` of `Q`, `bhkknpDownSweep`
computes `downZeta f` identically. -/
theorem bhkknpDownSweep_eq_downZeta {Q M : Type*} [PartialOrder Q] [Fintype Q] [AddCommMonoid M]
    {e : Fin (Fintype.card Q) ≃ Q} (he : e.IsLinearExtension) (f : LowerSet Q → M)
    (X : LowerSet Q) :
    bhkknpDownSweep e f X = downZeta f X := by
  classical
  let _ : Fintype (LowerSet Q) := instFintypeLowerSet Q
  rw [bhkknpDownSweep, bhkknpDownRound_eq_sum e he f _ le_rfl X, downZeta_eq_sum Q]
  exact Finset.sum_congr (Finset.ext fun Y => by
    simp [mem_prefixDownFinset_iff, prefixDownRel_full]) fun _ _ => rfl

private def prefixUpRel {Q : Type*} [PartialOrder Q] {n : ℕ} (e : Fin n ≃ Q)
    (t : ℕ) (X Y : LowerSet Q) : Prop :=
  (∀ i : Fin n, n - t ≤ (i : ℕ) → (e i ∈ X → e i ∈ Y)) ∧
    (∀ i : Fin n, (i : ℕ) < n - t → (e i ∈ Y ↔ e i ∈ X))

private lemma prefixUpRel_zero {Q : Type*} [PartialOrder Q] {n : ℕ} (e : Fin n ≃ Q)
    (X Y : LowerSet Q) : prefixUpRel e 0 X Y ↔ Y = X := by
  refine ⟨fun ⟨_, hlt⟩ => SetLike.ext fun x => ?_, fun h => ?_⟩
  · have hmem := hlt (e.symm x) (by simp)
    simpa using hmem
  · subst h
    exact ⟨fun _ _ hx => hx, fun _ _ => Iff.rfl⟩

private lemma prefixUpRel_full {Q : Type*} [PartialOrder Q] {n : ℕ} (e : Fin n ≃ Q)
    (X Y : LowerSet Q) : prefixUpRel e n X Y ↔ X ≤ Y := by
  refine ⟨fun ⟨hge, _⟩ x hx => ?_, fun hle => ⟨fun i _ hx => hle hx, fun i hi => ?_⟩⟩
  · simpa using hge (e.symm x) (by simp) (by simpa using hx)
  · rw [Nat.sub_self] at hi; exact absurd hi (Nat.not_lt_zero _)

private noncomputable def prefixUpFinset {Q : Type*} [PartialOrder Q] [Finite Q]
    {n : ℕ} (e : Fin n ≃ Q) (t : ℕ) (X : LowerSet Q) : Finset (LowerSet Q) :=
  let _ := Classical.propDecidable
  Finset.univ.filter (prefixUpRel e t X)

private lemma mem_prefixUpFinset_iff {Q : Type*} [PartialOrder Q] [Finite Q]
    {n : ℕ} (e : Fin n ≃ Q) (t : ℕ) (X Y : LowerSet Q) :
    Y ∈ prefixUpFinset e t X ↔ prefixUpRel e t X Y := by
  classical
  simp [prefixUpFinset]

private lemma bhkknpUpRound_eq_sum {Q M : Type*} [PartialOrder Q] [Fintype Q]
    [AddCommMonoid M] (e : Fin (Fintype.card Q) ≃ Q) (he : e.IsLinearExtension)
    (f : LowerSet Q → M) :
    ∀ t : ℕ, t ≤ Fintype.card Q → ∀ X : LowerSet Q,
      bhkknpUpRound e t f X = ∑ Y ∈ prefixUpFinset e t X, f Y
  | 0, _, X => by
    simp only [bhkknpUpRound]
    have hfilt : prefixUpFinset e 0 X = {X} := by
      ext Y; simp [mem_prefixUpFinset_iff, prefixUpRel_zero]
    rw [hfilt, Finset.sum_singleton]
  | t + 1, ht_le, X => by
    classical
    have ht : t < Fintype.card Q := Nat.lt_of_succ_le ht_le
    have ih := bhkknpUpRound_eq_sum e he f t (Nat.le_of_lt ht)
    rw [bhkknpUpRound, dite_eq_left ht]
    dsimp only [bhkknpUpStep]
    let idxVal : ℕ := Fintype.card Q - 1 - t
    have hidx_lt : idxVal < Fintype.card Q := by dsimp [idxVal]; omega
    let k : Fin (Fintype.card Q) := ⟨idxVal, hidx_lt⟩
    let p : Q := e k
    have hsub1 : Fintype.card Q - (t + 1) = idxVal := by dsimp [idxVal]; omega
    have hsub0 : Fintype.card Q - t = idxVal + 1 := by dsimp [idxVal]; omega
    split_ifs with hmin
    · rw [ih X, ih (insertMinComplLowerSet X p hmin)]
      have hpart := Finset.sum_filter_add_sum_filter_not
        (prefixUpFinset e (t + 1) X) (fun Y : LowerSet Q => p ∉ Y) f
      have hs1 : (prefixUpFinset e (t + 1) X).filter (fun Y : LowerSet Q => p ∉ Y) =
          prefixUpFinset e t X := by
        ext Y
        simp only [Finset.mem_filter, mem_prefixUpFinset_iff, prefixUpRel, hsub1, hsub0]
        constructor
        · rintro ⟨⟨hge, hlt⟩, hpY⟩
          refine ⟨fun i hi => hge i (Nat.le_of_succ_le hi), fun i hi => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt' | heq
          · exact hlt i hlt'
          · have hik : i = k := Fin.ext heq
            rw [hik]
            exact ⟨fun hp => absurd hp hpY, fun hp => absurd hp hmin.1⟩
        · rintro ⟨hge, hlt⟩
          have hpY : p ∉ Y := fun hp => hmin.1 ((hlt k (Nat.lt_succ_self idxVal)).mp hp)
          refine ⟨⟨fun i hi => ?_, fun i hi => hlt i (Nat.lt_succ_of_lt hi)⟩, hpY⟩
          rcases Nat.eq_or_lt_of_le hi with heq | hlt'
          · have hik : i = k := Fin.ext heq.symm
            rw [hik]
            exact fun hp => absurd hp hmin.1
          · exact hge i hlt'
      have hs2 : (prefixUpFinset e (t + 1) X).filter (fun Y : LowerSet Q => ¬ p ∉ Y) =
          prefixUpFinset e t (insertMinComplLowerSet X p hmin) := by
        ext Y
        simp only [Finset.mem_filter, mem_prefixUpFinset_iff, prefixUpRel, hsub1, hsub0, not_not]
        constructor
        · rintro ⟨⟨hge, hlt⟩, hpY⟩
          refine ⟨fun i hi => ?_, fun i hi => ?_⟩
          · have hne : e i ≠ p := fun h => by
              have hik := e.injective h
              have : (i : ℕ) = idxVal := congrArg Fin.val hik
              omega
            rw [mem_insertMinComplLowerSet_iff]
            rintro (hxp | hx)
            · rw [hxp]
              exact hpY
            · exact hge i (Nat.le_of_succ_le hi) hx
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt' | heq
            · have hne : e i ≠ p := fun h => by
                have hik := e.injective h
                have : (i : ℕ) = idxVal := congrArg Fin.val hik
                omega
              rw [mem_insertMinComplLowerSet_iff]
              exact (hlt i hlt').trans ⟨Or.inr, fun h => h.elim (fun he => absurd he hne) id⟩
            · have hik : i = k := Fin.ext heq
              rw [hik, mem_insertMinComplLowerSet_iff]
              exact ⟨fun _ => Or.inl rfl, fun _ => hpY⟩
        · rintro ⟨hge, hlt⟩
          have hpY : p ∈ Y := (hlt k (Nat.lt_succ_self idxVal)).mpr
            ((mem_insertMinComplLowerSet_iff X p hmin).mpr (Or.inl rfl))
          refine ⟨⟨fun i hi => ?_, fun i hi => ?_⟩, hpY⟩
          · rcases Nat.eq_or_lt_of_le hi with heq | hlt'
            · have hik : i = k := Fin.ext heq.symm
              rw [hik]
              exact fun _ => hpY
            · exact fun hx => hge i hlt' ((mem_insertMinComplLowerSet_iff X p hmin).mpr (Or.inr hx))
          · have hne : e i ≠ p := fun h => by
              have hik := e.injective h
              have : (i : ℕ) = idxVal := congrArg Fin.val hik
              omega
            exact (hlt i (Nat.lt_succ_of_lt hi)).trans
              ⟨fun h => h.elim (fun he => absurd he hne) id, Or.inr⟩
      rw [hs1, hs2] at hpart
      exact hpart
    · rw [ih X]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext Y
      simp only [mem_prefixUpFinset_iff, prefixUpRel, hsub1, hsub0]
      refine ⟨fun ⟨hge, hlt⟩ => ⟨fun i hi => ?_, fun i hi => hlt i (Nat.lt_succ_of_lt hi)⟩,
        fun ⟨hge, hlt⟩ => ⟨fun i hi => hge i (Nat.le_of_succ_le hi), fun i hi => ?_⟩⟩
      · rcases Nat.eq_or_lt_of_le hi with heq | hlt'
        · have hik : i = k := Fin.ext heq.symm
          rw [hik]
          exact (hlt k (Nat.lt_succ_self idxVal)).mpr
        · exact hge i hlt'
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt' | heq
        · exact hlt i hlt'
        · have hik : i = k := Fin.ext heq
          rw [hik]
          by_cases hpX : p ∈ X
          · exact ⟨fun _ => hpX, fun _ => hge k le_rfl hpX⟩
          · refine ⟨fun hpY => ?_, fun hp => absurd hp hpX⟩
            have hnot : ¬ ∀ q ∉ (X : Set Q), q ≤ p → p ≤ q := fun h => hmin ⟨hpX, h⟩
            push Not at hnot
            obtain ⟨q, hqX, hqp, hnpq⟩ := hnot
            have hne : q ≠ p := fun h => hnpq (h ▸ le_rfl)
            have hq_le : e.symm q ≤ k := by
              simpa [p] using he.symm_le_of_le hqp
            have hq_lt : (e.symm q : ℕ) < idxVal :=
              lt_of_le_of_ne (Fin.le_def.mp hq_le) fun h => hne (by
                have hsq : e.symm q = k := Fin.ext h
                simpa [p] using congrArg e hsq)
            have hqY : q ∈ Y := Y.lower hqp hpY
            have hqX' : q ∈ X := by
              have hq := (hlt (e.symm q) hq_lt).mp (by simpa using hqY)
              simpa using hq
            exact absurd hqX' hqX

/-- **BHKKNP fast up-zeta theorem**: along any linear extension `e` of `Q`, `bhkknpUpSweep`
computes `upZeta f` identically. -/
theorem bhkknpUpSweep_eq_upZeta {Q M : Type*} [PartialOrder Q] [Fintype Q] [AddCommMonoid M]
    {e : Fin (Fintype.card Q) ≃ Q} (he : e.IsLinearExtension) (f : LowerSet Q → M)
    (X : LowerSet Q) :
    bhkknpUpSweep e f X = upZeta f X := by
  classical
  let _ : Fintype (LowerSet Q) := instFintypeLowerSet Q
  rw [bhkknpUpSweep, bhkknpUpRound_eq_sum e he f _ le_rfl X, upZeta_eq_sum Q]
  exact Finset.sum_congr (Finset.ext fun Y => by
    simp [mem_prefixUpFinset_iff, prefixUpRel_full]) fun _ _ => rfl

/-- Single-array in-place reverse-order update along a linear extension `E : Fin d ≃ LowerSet Q`
for `bhkknpDownStep`, using `O(d)` working memory (`prop:kernel`, Figure 7). -/
noncomputable def inPlaceDownArray {Q M : Type*} [PartialOrder Q] [AddCommMonoid M] {d : ℕ}
    (p : Q) (E : Fin d ≃ LowerSet Q) (r : ℕ) (arr : Fin d → M) : Fin d → M :=
  match r with
  | 0 => arr
  | r + 1 =>
    let prev := inPlaceDownArray p E r arr
    if hr : r < d then
      let j : Fin d := ⟨d - 1 - r, by omega⟩
      by
        classical
        exact if h : Maximal (· ∈ E j) p then
          Function.update prev j (prev j + prev (E.symm (LowerSet.eraseMax (E j) h)))
        else prev
    else prev

private lemma inPlaceDownArray_spec {Q M : Type*} [PartialOrder Q] [AddCommMonoid M] {d : ℕ}
    (p : Q) {E : Fin d ≃ LowerSet Q} (hE : E.IsLinearExtension) (g : LowerSet Q → M) :
    ∀ r : ℕ, r ≤ d →
      (∀ i : Fin d, (i : ℕ) < d - r →
        inPlaceDownArray p E r (g ∘ E) i = g (E i)) ∧
      (∀ i : Fin d, d - r ≤ (i : ℕ) →
        inPlaceDownArray p E r (g ∘ E) i = bhkknpDownStep p g (E i))
  | 0, _ => by
    refine ⟨fun i _ => rfl, fun i hi => by simp only [Nat.sub_zero] at hi; omega⟩
  | r + 1, hr_le => by
    classical
    have hr : r < d := Nat.lt_of_succ_le hr_le
    obtain ⟨ih_lt, ih_ge⟩ := inPlaceDownArray_spec p hE g r (Nat.le_of_lt hr)
    let j : Fin d := ⟨d - 1 - r, by omega⟩
    rw [inPlaceDownArray, dite_eq_left hr]
    split_ifs with hmax
    · refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have hne : i ≠ j := fun h => by
          have : (i : ℕ) = d - 1 - r := congrArg Fin.val h
          omega
        rw [Function.update_of_ne hne]
        exact ih_lt i (by omega)
      · rcases Nat.eq_or_lt_of_le hi with heq | hgt
        · have hij : i = j := Fin.ext (by dsimp [j]; omega)
          subst hij
          rw [Function.update_self]
          let X' := LowerSet.eraseMax (E j) hmax
          have hlt_X' : X' < E j := LowerSet.eraseMax_lt (E j) hmax
          have hi_lt_j : E.symm X' < j := by
            simpa [X'] using hE.symm_lt_of_lt hlt_X'
          have hj_old : inPlaceDownArray p E r (g ∘ E) j = g (E j) :=
            ih_lt j (by omega)
          have hX'_old : inPlaceDownArray p E r (g ∘ E) (E.symm X') = g X' := by
            simpa using ih_lt (E.symm X') (by have := Fin.lt_def.mp hi_lt_j; omega)
          rw [hj_old, hX'_old]
          dsimp only [bhkknpDownStep]
          rw [dite_eq_left hmax]
        · have hne : i ≠ j := fun h => by
            have : (i : ℕ) = d - 1 - r := congrArg Fin.val h
            omega
          rw [Function.update_of_ne hne]
          exact ih_ge i (by omega)
    · refine ⟨fun i hi => ih_lt i (by omega), fun i hi => ?_⟩
      rcases Nat.eq_or_lt_of_le hi with heq | hgt
      · have hij : i = j := Fin.ext (by dsimp [j]; omega)
        subst hij
        rw [ih_lt j (by omega)]
        dsimp only [bhkknpDownStep]
        rw [dite_eq_right hmax]
      · exact ih_ge i (by omega)

/-- In-place execution of `bhkknpDownStep` in one `d`-word array along a linear extension
`E : Fin d ≃ LowerSet Q` matches `bhkknpDownStep` identically. -/
theorem inPlaceDownArray_full_eq {Q M : Type*} [PartialOrder Q] [AddCommMonoid M] {d : ℕ}
    (p : Q) {E : Fin d ≃ LowerSet Q} (hE : E.IsLinearExtension) (g : LowerSet Q → M)
    (i : Fin d) :
    inPlaceDownArray p E d (g ∘ E) i = bhkknpDownStep p g (E i) :=
  (inPlaceDownArray_spec p hE g d le_rfl).2 i (by simp)

/-- Single-array in-place forward-order update along a linear extension `E : Fin d ≃ LowerSet Q`
for `bhkknpUpStep`, using `O(d)` working memory (`prop:kernel`, Figure 5). -/
noncomputable def inPlaceUpArray {Q M : Type*} [PartialOrder Q] [AddCommMonoid M] {d : ℕ}
    (p : Q) (E : Fin d ≃ LowerSet Q) (r : ℕ) (arr : Fin d → M) : Fin d → M :=
  match r with
  | 0 => arr
  | r + 1 =>
    let prev := inPlaceUpArray p E r arr
    if hr : r < d then
      let j : Fin d := ⟨r, hr⟩
      by
        classical
        exact if h : Minimal (· ∉ (E j : Set Q)) p then
          Function.update prev j (prev j + prev (E.symm (insertMinComplLowerSet (E j) p h)))
        else prev
    else prev

private lemma inPlaceUpArray_spec {Q M : Type*} [PartialOrder Q] [AddCommMonoid M] {d : ℕ}
    (p : Q) {E : Fin d ≃ LowerSet Q} (hE : E.IsLinearExtension) (g : LowerSet Q → M) :
    ∀ r : ℕ, r ≤ d →
      (∀ i : Fin d, (i : ℕ) < r →
        inPlaceUpArray p E r (g ∘ E) i = bhkknpUpStep p g (E i)) ∧
      (∀ i : Fin d, r ≤ (i : ℕ) →
        inPlaceUpArray p E r (g ∘ E) i = g (E i))
  | 0, _ => by
    refine ⟨fun i hi => by omega, fun i _ => rfl⟩
  | r + 1, hr_le => by
    classical
    have hr : r < d := Nat.lt_of_succ_le hr_le
    obtain ⟨ih_lt, ih_ge⟩ := inPlaceUpArray_spec p hE g r (Nat.le_of_lt hr)
    let j : Fin d := ⟨r, hr⟩
    rw [inPlaceUpArray, dite_eq_left hr]
    split_ifs with hmin
    · refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · have hne : i ≠ j := fun h => by
            have : (i : ℕ) = r := congrArg Fin.val h
            omega
          rw [Function.update_of_ne hne]
          exact ih_lt i hlt
        · have hij : i = j := Fin.ext (by dsimp [j]; omega)
          subst hij
          rw [Function.update_self]
          let X' := insertMinComplLowerSet (E j) p hmin
          have hlt_X' : E j < X' := lt_insertMinComplLowerSet (E j) p hmin
          have hj_lt_X' : j < E.symm X' := by
            simpa [X'] using hE.symm_lt_of_lt hlt_X'
          have hj_old : inPlaceUpArray p E r (g ∘ E) j = g (E j) :=
            ih_ge j (by dsimp [j]; omega)
          have hX'_old : inPlaceUpArray p E r (g ∘ E) (E.symm X') = g X' := by
            have hlt_idx : r < (E.symm X' : ℕ) := by
              have := Fin.lt_def.mp hj_lt_X'
              dsimp [j] at this
              omega
            simpa using ih_ge (E.symm X') hlt_idx.le
          rw [hj_old, hX'_old]
          dsimp only [bhkknpUpStep]
          rw [dite_eq_left hmin]
      · have hne : i ≠ j := fun h => by
          have : (i : ℕ) = r := congrArg Fin.val h
          omega
        rw [Function.update_of_ne hne]
        exact ih_ge i (by omega)
    · refine ⟨fun i hi => ?_, fun i hi => ih_ge i (by omega)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact ih_lt i hlt
      · have hij : i = j := Fin.ext (by dsimp [j]; omega)
        subst hij
        rw [ih_ge j (by dsimp [j]; omega)]
        dsimp only [bhkknpUpStep]
        rw [dite_eq_right hmin]

/-- In-place execution of `bhkknpUpStep` in one `d`-word array along a linear extension
`E : Fin d ≃ LowerSet Q` matches `bhkknpUpStep` identically. -/
theorem inPlaceUpArray_full_eq {Q M : Type*} [PartialOrder Q] [AddCommMonoid M] {d : ℕ}
    (p : Q) {E : Fin d ≃ LowerSet Q} (hE : E.IsLinearExtension) (g : LowerSet Q → M)
    (i : Fin d) :
    inPlaceUpArray p E d (g ∘ E) i = bhkknpUpStep p g (E i) :=
  (inPlaceUpArray_spec p hE g d le_rfl).1 i i.isLt

/-- Single-array in-place down-step returning the updated `d`-word array and exact scalar
additions executed (`≤ r`). -/
noncomputable def inPlaceDownArrayWithOps {Q M : Type*} [PartialOrder Q] [AddCommMonoid M] {d : ℕ}
    (p : Q) (E : Fin d ≃ LowerSet Q) (r : ℕ) (arr : Fin d → M) : (Fin d → M) × ℕ :=
  match r with
  | 0 => (arr, 0)
  | r + 1 =>
    let prev := inPlaceDownArrayWithOps p E r arr
    if hr : r < d then
      let j : Fin d := ⟨d - 1 - r, by omega⟩
      by
        classical
        exact if h : Maximal (· ∈ E j) p then
          (Function.update prev.1 j
            (prev.1 j + prev.1 (E.symm (LowerSet.eraseMax (E j) h))), prev.2 + 1)
        else prev
    else prev

theorem inPlaceDownArrayWithOps_fst {Q M : Type*} [PartialOrder Q] [AddCommMonoid M] {d : ℕ}
    (p : Q) (E : Fin d ≃ LowerSet Q) (r : ℕ) (arr : Fin d → M) :
    (inPlaceDownArrayWithOps p E r arr).1 = inPlaceDownArray p E r arr := by
  induction r with
  | zero => rfl
  | succ r ih =>
    dsimp only [inPlaceDownArrayWithOps, inPlaceDownArray]
    split_ifs <;> simp [ih]

theorem inPlaceDownArrayWithOps_snd_le {Q M : Type*} [PartialOrder Q] [AddCommMonoid M] {d : ℕ}
    (p : Q) (E : Fin d ≃ LowerSet Q) (r : ℕ) (arr : Fin d → M) :
    (inPlaceDownArrayWithOps p E r arr).2 ≤ r := by
  induction r with
  | zero => simp [inPlaceDownArrayWithOps]
  | succ r ih =>
    dsimp only [inPlaceDownArrayWithOps]
    split_ifs <;> omega

/-- Single-array in-place up-step returning the updated `d`-word array and exact scalar
additions executed (`≤ r`). -/
noncomputable def inPlaceUpArrayWithOps {Q M : Type*} [PartialOrder Q] [AddCommMonoid M] {d : ℕ}
    (p : Q) (E : Fin d ≃ LowerSet Q) (r : ℕ) (arr : Fin d → M) : (Fin d → M) × ℕ :=
  match r with
  | 0 => (arr, 0)
  | r + 1 =>
    let prev := inPlaceUpArrayWithOps p E r arr
    if hr : r < d then
      let j : Fin d := ⟨r, hr⟩
      by
        classical
        exact if h : Minimal (· ∉ (E j : Set Q)) p then
          (Function.update prev.1 j
            (prev.1 j + prev.1 (E.symm (insertMinComplLowerSet (E j) p h))), prev.2 + 1)
        else prev
    else prev

theorem inPlaceUpArrayWithOps_fst {Q M : Type*} [PartialOrder Q] [AddCommMonoid M] {d : ℕ}
    (p : Q) (E : Fin d ≃ LowerSet Q) (r : ℕ) (arr : Fin d → M) :
    (inPlaceUpArrayWithOps p E r arr).1 = inPlaceUpArray p E r arr := by
  induction r with
  | zero => rfl
  | succ r ih =>
    dsimp only [inPlaceUpArrayWithOps, inPlaceUpArray]
    split_ifs <;> simp [ih]

theorem inPlaceUpArrayWithOps_snd_le {Q M : Type*} [PartialOrder Q] [AddCommMonoid M] {d : ℕ}
    (p : Q) (E : Fin d ≃ LowerSet Q) (r : ℕ) (arr : Fin d → M) :
    (inPlaceUpArrayWithOps p E r arr).2 ≤ r := by
  induction r with
  | zero => simp [inPlaceUpArrayWithOps]
  | succ r ih =>
    dsimp only [inPlaceUpArrayWithOps]
    split_ifs <;> omega

/-- `t`-round in-place BHKKNP down-zeta sweep on one `d`-word array with addition count. -/
noncomputable def inPlaceDownSweepRoundWithOps {Q M : Type*} [PartialOrder Q]
    [AddCommMonoid M] {n d : ℕ} (e : Fin n ≃ Q) (E : Fin d ≃ LowerSet Q) :
    ℕ → (Fin d → M) → (Fin d → M) × ℕ
  | 0, arr => (arr, 0)
  | t + 1, arr =>
    let prev := inPlaceDownSweepRoundWithOps e E t arr
    if ht : t < n then
      let step := inPlaceDownArrayWithOps (e ⟨t, ht⟩) E d prev.1
      (step.1, prev.2 + step.2)
    else prev

/-- Full in-place BHKKNP down-zeta sweep along `e : Fin |Q| ≃ Q` and `E : Fin d ≃ LowerSet Q`
returning the updated `d`-word buffer and exact number of executed additions. -/
noncomputable def inPlaceDownSweepWithOps {Q M : Type*} [PartialOrder Q] [Fintype Q]
    [AddCommMonoid M] {d : ℕ} (e : Fin (Fintype.card Q) ≃ Q) (E : Fin d ≃ LowerSet Q)
    (arr : Fin d → M) : (Fin d → M) × ℕ :=
  inPlaceDownSweepRoundWithOps e E (Fintype.card Q) arr

/-- Full in-place BHKKNP down-zeta array transform on a single `d`-word buffer. -/
noncomputable def inPlaceDownSweep {Q M : Type*} [PartialOrder Q] [Fintype Q]
    [AddCommMonoid M] {d : ℕ} (e : Fin (Fintype.card Q) ≃ Q) (E : Fin d ≃ LowerSet Q)
    (arr : Fin d → M) : Fin d → M :=
  (inPlaceDownSweepWithOps e E arr).1

private lemma inPlaceDownSweepRoundWithOps_fst {Q M : Type*} [PartialOrder Q]
    [AddCommMonoid M] {n d : ℕ} (e : Fin n ≃ Q) {E : Fin d ≃ LowerSet Q}
    (hE : E.IsLinearExtension) (f : LowerSet Q → M) :
    ∀ t : ℕ, (inPlaceDownSweepRoundWithOps e E t (f ∘ E)).1 = bhkknpDownRound e t f ∘ E
  | 0 => rfl
  | t + 1 => by
    have ih := inPlaceDownSweepRoundWithOps_fst e hE f t
    dsimp only [inPlaceDownSweepRoundWithOps, bhkknpDownRound]
    split_ifs with ht
    · rw [ih, inPlaceDownArrayWithOps_fst]
      funext i
      exact inPlaceDownArray_full_eq (e ⟨t, ht⟩) hE (bhkknpDownRound e t f) i
    · exact ih

theorem inPlaceDownSweepWithOps_fst_eq_downZeta {Q M : Type*} [PartialOrder Q] [Fintype Q]
    [AddCommMonoid M] {d : ℕ} {e : Fin (Fintype.card Q) ≃ Q} (he : e.IsLinearExtension)
    {E : Fin d ≃ LowerSet Q} (hE : E.IsLinearExtension) (f : LowerSet Q → M) (i : Fin d) :
    (inPlaceDownSweepWithOps e E (f ∘ E)).1 i = downZeta f (E i) := by
  have hfst := congrFun (inPlaceDownSweepRoundWithOps_fst e hE f (Fintype.card Q)) i
  rw [inPlaceDownSweepWithOps, hfst]
  exact bhkknpDownSweep_eq_downZeta he f (E i)

theorem inPlaceDownSweep_eq_downZeta {Q M : Type*} [PartialOrder Q] [Fintype Q]
    [AddCommMonoid M] {d : ℕ} {e : Fin (Fintype.card Q) ≃ Q} (he : e.IsLinearExtension)
    {E : Fin d ≃ LowerSet Q} (hE : E.IsLinearExtension) (f : LowerSet Q → M) (i : Fin d) :
    inPlaceDownSweep e E (f ∘ E) i = downZeta f (E i) :=
  inPlaceDownSweepWithOps_fst_eq_downZeta he hE f i

private lemma inPlaceDownSweepRoundWithOps_snd_le {Q M : Type*} [PartialOrder Q]
    [AddCommMonoid M] {n d : ℕ} (e : Fin n ≃ Q) (E : Fin d ≃ LowerSet Q) (arr : Fin d → M) :
    ∀ t : ℕ, (inPlaceDownSweepRoundWithOps e E t arr).2 ≤ d * t
  | 0 => by simp [inPlaceDownSweepRoundWithOps]
  | t + 1 => by
    have ih := inPlaceDownSweepRoundWithOps_snd_le e E arr t
    dsimp only [inPlaceDownSweepRoundWithOps]
    split_ifs with ht
    · have hstep := inPlaceDownArrayWithOps_snd_le (e ⟨t, ht⟩) E d
        (inPlaceDownSweepRoundWithOps e E t arr).1
      rw [Nat.mul_succ]
      exact Nat.add_le_add ih hstep
    · exact le_trans ih (Nat.mul_le_mul_left d (Nat.le_succ t))

theorem inPlaceDownSweepWithOps_snd_le {Q M : Type*} [PartialOrder Q] [Fintype Q]
    [AddCommMonoid M] {d : ℕ} (e : Fin (Fintype.card Q) ≃ Q) (E : Fin d ≃ LowerSet Q)
    (arr : Fin d → M) :
    (inPlaceDownSweepWithOps e E arr).2 ≤ d * Fintype.card Q :=
  inPlaceDownSweepRoundWithOps_snd_le e E arr (Fintype.card Q)

/-- `t`-round in-place BHKKNP up-zeta sweep on one `d`-word array with addition count. -/
noncomputable def inPlaceUpSweepRoundWithOps {Q M : Type*} [PartialOrder Q]
    [AddCommMonoid M] {n d : ℕ} (e : Fin n ≃ Q) (E : Fin d ≃ LowerSet Q) :
    ℕ → (Fin d → M) → (Fin d → M) × ℕ
  | 0, arr => (arr, 0)
  | t + 1, arr =>
    let prev := inPlaceUpSweepRoundWithOps e E t arr
    if ht : t < n then
      let step := inPlaceUpArrayWithOps (e ⟨n - 1 - t, by omega⟩) E d prev.1
      (step.1, prev.2 + step.2)
    else prev

/-- Full in-place BHKKNP up-zeta sweep along `e : Fin |Q| ≃ Q` and `E : Fin d ≃ LowerSet Q`
returning the updated `d`-word buffer and exact number of executed additions. -/
noncomputable def inPlaceUpSweepWithOps {Q M : Type*} [PartialOrder Q] [Fintype Q]
    [AddCommMonoid M] {d : ℕ} (e : Fin (Fintype.card Q) ≃ Q) (E : Fin d ≃ LowerSet Q)
    (arr : Fin d → M) : (Fin d → M) × ℕ :=
  inPlaceUpSweepRoundWithOps e E (Fintype.card Q) arr

/-- Full in-place BHKKNP up-zeta array transform on a single `d`-word buffer. -/
noncomputable def inPlaceUpSweep {Q M : Type*} [PartialOrder Q] [Fintype Q]
    [AddCommMonoid M] {d : ℕ} (e : Fin (Fintype.card Q) ≃ Q) (E : Fin d ≃ LowerSet Q)
    (arr : Fin d → M) : Fin d → M :=
  (inPlaceUpSweepWithOps e E arr).1

private lemma inPlaceUpSweepRoundWithOps_fst {Q M : Type*} [PartialOrder Q]
    [AddCommMonoid M] {n d : ℕ} (e : Fin n ≃ Q) {E : Fin d ≃ LowerSet Q}
    (hE : E.IsLinearExtension) (f : LowerSet Q → M) :
    ∀ t : ℕ, (inPlaceUpSweepRoundWithOps e E t (f ∘ E)).1 = bhkknpUpRound e t f ∘ E
  | 0 => rfl
  | t + 1 => by
    have ih := inPlaceUpSweepRoundWithOps_fst e hE f t
    dsimp only [inPlaceUpSweepRoundWithOps, bhkknpUpRound]
    split_ifs with ht
    · rw [ih, inPlaceUpArrayWithOps_fst]
      funext i
      exact inPlaceUpArray_full_eq (e ⟨n - 1 - t, by omega⟩) hE (bhkknpUpRound e t f) i
    · exact ih

theorem inPlaceUpSweepWithOps_fst_eq_upZeta {Q M : Type*} [PartialOrder Q] [Fintype Q]
    [AddCommMonoid M] {d : ℕ} {e : Fin (Fintype.card Q) ≃ Q} (he : e.IsLinearExtension)
    {E : Fin d ≃ LowerSet Q} (hE : E.IsLinearExtension) (f : LowerSet Q → M) (i : Fin d) :
    (inPlaceUpSweepWithOps e E (f ∘ E)).1 i = upZeta f (E i) := by
  have hfst := congrFun (inPlaceUpSweepRoundWithOps_fst e hE f (Fintype.card Q)) i
  rw [inPlaceUpSweepWithOps, hfst]
  exact bhkknpUpSweep_eq_upZeta he f (E i)

theorem inPlaceUpSweep_eq_upZeta {Q M : Type*} [PartialOrder Q] [Fintype Q]
    [AddCommMonoid M] {d : ℕ} {e : Fin (Fintype.card Q) ≃ Q} (he : e.IsLinearExtension)
    {E : Fin d ≃ LowerSet Q} (hE : E.IsLinearExtension) (f : LowerSet Q → M) (i : Fin d) :
    inPlaceUpSweep e E (f ∘ E) i = upZeta f (E i) :=
  inPlaceUpSweepWithOps_fst_eq_upZeta he hE f i

private lemma inPlaceUpSweepRoundWithOps_snd_le {Q M : Type*} [PartialOrder Q]
    [AddCommMonoid M] {n d : ℕ} (e : Fin n ≃ Q) (E : Fin d ≃ LowerSet Q) (arr : Fin d → M) :
    ∀ t : ℕ, (inPlaceUpSweepRoundWithOps e E t arr).2 ≤ d * t
  | 0 => by simp [inPlaceUpSweepRoundWithOps]
  | t + 1 => by
    have ih := inPlaceUpSweepRoundWithOps_snd_le e E arr t
    dsimp only [inPlaceUpSweepRoundWithOps]
    split_ifs with ht
    · have hstep := inPlaceUpArrayWithOps_snd_le (e ⟨n - 1 - t, by omega⟩) E d
        (inPlaceUpSweepRoundWithOps e E t arr).1
      rw [Nat.mul_succ]
      exact Nat.add_le_add ih hstep
    · exact le_trans ih (Nat.mul_le_mul_left d (Nat.le_succ t))

theorem inPlaceUpSweepWithOps_snd_le {Q M : Type*} [PartialOrder Q] [Fintype Q]
    [AddCommMonoid M] {d : ℕ} (e : Fin (Fintype.card Q) ≃ Q) (E : Fin d ≃ LowerSet Q)
    (arr : Fin d → M) :
    (inPlaceUpSweepWithOps e E arr).2 ≤ d * Fintype.card Q :=
  inPlaceUpSweepRoundWithOps_snd_le e E arr (Fintype.card Q)

end FastZeta

end

end Papers.arxiv_2606_31526
