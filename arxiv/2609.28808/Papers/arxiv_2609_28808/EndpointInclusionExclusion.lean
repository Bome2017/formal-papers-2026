module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madjid Mirzavaziri, Daniel Yaqubi, "Cyclic
   Latin Eulerian Numbers", arXiv:2609.28808, https://arxiv.org/abs/2609.28808. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28808.EndpointEulerian
public import Papers.arxiv_2609_28808.EndpointReduction

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inclusion-Exclusion Endpoint Formula, Explicit Cyclic Distribution, and DP Benchmarks

Formalization of the second half of Section 7 (`thm:E-explicit`, `cor:Tc-explicit`, lines 597–645)
and Section 8 cyclic DP benchmarks (`T_5^c`, `T_6^c`, lines 685–694) of
`CLEN.tex`.

## Main declarations

- **Inclusion-exclusion endpoint formula (`thm:E-explicit`)**:
  `Papers.arxiv_2609_28808.rawEndpointCount`,
  `Papers.arxiv_2609_28808.rawEndpointCount_def`,
  `Papers.arxiv_2609_28808.rawEndpointCount_zero`,
  `Papers.arxiv_2609_28808.rawEndpointCount_succ`,
  `Papers.arxiv_2609_28808.rawEndpointCount_eq_sum_endpointEulerian`,
  `Papers.arxiv_2609_28808.endpointEulerian_eq_sum_rawEndpointCount`.
- **Explicit cyclic distribution (`cor:Tc-explicit`)**:
  `Papers.arxiv_2609_28808.cyclicTotalAscentCount_eq_sum_endpointEulerian`,
  `Papers.arxiv_2609_28808.cyclicTotalAscentCount_eq_explicit`,
  `Papers.arxiv_2609_28808.cyclicTotalAscentCount_eq_explicit_one_zero`,
  `Papers.arxiv_2609_28808.cyclicTotalAscentCount_eq_zero_of_lt_pred`,
  `Papers.arxiv_2609_28808.cyclicTotalAscentCount_eq_zero_of_sq_pred_lt`,
  `Papers.arxiv_2609_28808.sum_Icc_cyclicTotalAscentCount`.
- **Computable recurrence and Section 8 benchmarks**:
  `Papers.arxiv_2609_28808.dpE`,
  `Papers.arxiv_2609_28808.dpE_eq_endpointEulerian`,
  `Papers.arxiv_2609_28808.dpTc`,
  `Papers.arxiv_2609_28808.dpTc_eq_cyclicTotalAscentCount`,
  `Papers.arxiv_2609_28808.cyclicTotalAscentCount_five_row`,
  `Papers.arxiv_2609_28808.cyclicTotalAscentCount_six_row`.

## Source correspondence

`CLEN.tex`, Sections 7 and 8 (lines 597–645 and 685–694):
- Theorem `\label{thm:E-explicit}` (lines 597–625): `rawEndpointCount`,
  `rawEndpointCount_eq_sum_endpointEulerian`, `endpointEulerian_eq_sum_rawEndpointCount`.
- Corollary `\label{cor:Tc-explicit}` (lines 633–645):
  `cyclicTotalAscentCount_eq_sum_endpointEulerian`, `cyclicTotalAscentCount_eq_explicit`,
  `cyclicTotalAscentCount_eq_zero_of_lt_pred`, `cyclicTotalAscentCount_eq_zero_of_sq_pred_lt`,
  `sum_Icc_cyclicTotalAscentCount`.
- Section 8 (`T_5^c`, `T_6^c`, lines 685–694): `dpE`, `dpE_eq_endpointEulerian`, `dpTc`,
  `dpTc_eq_cyclicTotalAscentCount`, `cyclicTotalAscentCount_five_row`,
  `cyclicTotalAscentCount_six_row`.

## Formalization Notes

In `CLEN.tex`, Section 7, `\label{cor:Tc-explicit}` (lines 633–638)
states $T_n^c(m) = \sum_{j=0}^{n-1} \sum_{a - b = m - nj} E(n, j, a, b)$ "with $E(n, j, a, b)$ given
explicitly by Theorem~\ref{thm:E-explicit}". The unguarded endpoint decomposition
(`Papers.arxiv_2609_28808.cyclicTotalAscentCount_eq_sum_endpointEulerian`) holds for all `1 ≤ n`,
whereas substituting the explicit inclusion-exclusion formula from `thm:E-explicit` (which assumes
`a ≠ b`) requires `2 ≤ n` (`Papers.arxiv_2609_28808.cyclicTotalAscentCount_eq_explicit`): at
`n = 1, m = 0`, `a = b = 0` is the sole pair and restricting to `a ≠ b` yields `0 ≠ 1 = T_1^c(0)`
(`Papers.arxiv_2609_28808.cyclicTotalAscentCount_eq_explicit_one_zero`).
-/

public section

namespace Papers.arxiv_2609_28808

open LatinSquare
open scoped Papers.arxiv_2609_28808

/-! ### Raw endpoint counts and binomial relation -/

/-- The raw ordered-partition count $N(n, i, a, b)$ over cut configurations with `i` parts
before inclusion-exclusion over maximal increasing intervals. -/
def rawEndpointCount (n i a b : ℕ) : ℤ :=
  let p := min a b; let q := n - 1 - max a b; let c := a - b - 1; let s := b - a - 1
  if i = 0 then if a = n - 1 ∧ b = 0 then 1 else 0
  else ∑ l ∈ Finset.range i, (-1 : ℤ) ^ l * ((i - 1).choose l : ℤ) *
    ((i - l : ℕ) : ℤ) ^ (p + q) * ((i + 1 - l : ℕ) : ℤ) ^ c * ((i - 1 - l : ℕ) : ℤ) ^ s

/-- Definitional unfolding of `rawEndpointCount`. -/
lemma rawEndpointCount_def (n i a b : ℕ) :
    rawEndpointCount n i a b =
      let p := min a b; let q := n - 1 - max a b; let c := a - b - 1; let s := b - a - 1
      if i = 0 then if a = n - 1 ∧ b = 0 then 1 else 0
      else ∑ l ∈ Finset.range i, (-1 : ℤ) ^ l * ((i - 1).choose l : ℤ) *
        ((i - l : ℕ) : ℤ) ^ (p + q) * ((i + 1 - l : ℕ) : ℤ) ^ c *
        ((i - 1 - l : ℕ) : ℤ) ^ s := by rfl

/-- Evaluation of `rawEndpointCount` at `i = 0`. -/
@[simp]
theorem rawEndpointCount_zero (n a b : ℕ) :
    rawEndpointCount n 0 a b = if a = n - 1 ∧ b = 0 then 1 else 0 := by
  simp [rawEndpointCount_def]

/-- Evaluation of `rawEndpointCount` at `i = m + 1`. -/
theorem rawEndpointCount_succ (n m a b : ℕ) :
    rawEndpointCount n (m + 1) a b =
      ∑ l ∈ Finset.range (m + 1), (-1 : ℤ) ^ l * (m.choose l : ℤ) *
        ((m + 1 - l : ℕ) : ℤ) ^ (min a b + (n - 1 - max a b)) *
        ((m + 2 - l : ℕ) : ℤ) ^ (a - b - 1) * ((m - l : ℕ) : ℤ) ^ (b - a - 1) := by
  simp [rawEndpointCount_def]

private lemma strictMono_perm_eq_one {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : StrictMono σ) :
    σ = 1 := by
  have hle : ∀ (τ : Equiv.Perm (Fin n)), StrictMono τ → ∀ i : Fin n, i ≤ τ i := fun τ hτ ⟨k, hk⟩ ↦
    by induction k with
    | zero => exact Fin.le_def.mpr (Nat.zero_le _)
    | succ k ih => exact Fin.le_def.mpr (Nat.succ_le_of_lt
      (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hk)) (hτ (Fin.lt_def.mpr (Nat.lt_succ_self k)))))
  have hσ_inv : StrictMono σ.symm := fun i j hij ↦
    not_le.mp fun hle' ↦ (not_lt.mpr (hσ.le_iff_le.mpr hle')) (by simpa using hij)
  exact Equiv.Perm.ext fun i ↦ le_antisymm (by simpa using hle σ.symm hσ_inv (σ i)) (hle σ hσ i)

private lemma endpointEulerian_zero_ascent {n : ℕ} (hn : 1 ≤ n) (a b : ℕ) :
    endpointEulerian n 0 a b = if a = n - 1 ∧ b = 0 then 1 else 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one.mpr hn
  rw [endpointEulerian_succ r, Nat.add_sub_cancel]
  have hiff : ∀ π : Equiv.Perm (Fin (r + 1)), π.ascentCount = 0 ↔ π = Fin.revPerm := fun π ↦
    ⟨fun h0 ↦ by
      rw [Equiv.Perm.ascentCount_succ_eq_card_filter, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff] at h0
      have hanti : StrictAnti π := Fin.strictAnti_iff_succ_lt.mpr fun j ↦
        lt_of_le_of_ne (not_lt.mp fun h ↦ h0 (Finset.mem_univ j) h)
          (fun h ↦ Fin.castSucc_lt_succ.ne' (π.injective h))
      have hmul := strictMono_perm_eq_one (σ := π * Fin.revPerm) fun i j hij ↦ by
        simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply]
        exact hanti (Fin.lt_def.mpr (by simp [Fin.val_rev]; omega))
      exact Equiv.Perm.ext fun x ↦ by
        simpa [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_rev] using
          congrArg (fun τ : Equiv.Perm (Fin (r + 1)) ↦ τ (Fin.revPerm x)) hmul,
    fun h ↦ by
      rw [h, ← one_mul (Fin.revPerm : Equiv.Perm (Fin (r + 1))),
        Equiv.Perm.ascentCount_mul_revPerm, Equiv.Perm.descentCount_perm_one]⟩
  split_ifs with hab
  · rcases hab with ⟨rfl, rfl⟩; rw [Finset.card_eq_one]
    exact ⟨Fin.revPerm, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [(hiff _).mpr rfl, Nat.cast_zero],
        by simp [Fin.revPerm_apply]⟩, fun π hπ ↦ (hiff π).mp
          (by have := (Finset.mem_filter.mp hπ).2.1; omega)⟩⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro π _ hπ
    obtain rfl : π = Fin.revPerm := (hiff π).mp (by omega)
    simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_zero, Fin.val_last, Nat.sub_self] at hπ
    exact hab ⟨hπ.2.1.symm, hπ.2.2.symm⟩

private abbrev slotPred {n : ℕ} (m : ℕ) (a b : Fin n) (S : Finset (Fin m))
    (x : Fin n) (y : Fin (m + 2)) : Prop :=
  (x = a → y = 0) ∧ (x = b → y = Fin.last (m + 1)) ∧
    (a < x → y ≠ 0) ∧ (x < b → y ≠ Fin.last (m + 1)) ∧ (∀ k ∈ S, y ≠ k.castSucc.succ)

private def RawSlotMap {n : ℕ} (m : ℕ) (a b : Fin n) : Type :=
  {f : Fin n → Fin (m + 2) // f a = 0 ∧ f b = Fin.last (m + 1) ∧
    (∀ x : Fin n, a < x → f x ≠ 0) ∧ (∀ x : Fin n, x < b → f x ≠ Fin.last (m + 1))}

private def ValidRawSlotMap {n : ℕ} (m : ℕ) (a b : Fin n) : Type :=
  {f : RawSlotMap m a b // ∀ k : Fin m, ∃ x : Fin n, f.1 x = k.castSucc.succ}

private noncomputable instance instFintypeRawSlotMap {n : ℕ} (m : ℕ) (a b : Fin n) :
    Fintype (RawSlotMap m a b) := by classical exact Subtype.fintype _

private noncomputable instance instFintypeValidRawSlotMap {n : ℕ} (m : ℕ) (a b : Fin n) :
    Fintype (ValidRawSlotMap m a b) := by classical exact Subtype.fintype _

private lemma card_slotPred {n : ℕ} (m : ℕ) {a b : Fin n} (hab : a ≠ b) (S : Finset (Fin m))
    (x : Fin n) [DecidablePred (slotPred m a b S x)] :
    (Finset.univ.filter (slotPred m a b S x)).card = if x = a ∨ x = b then 1
      else (if ¬ a < x then 1 else 0) + (if ¬ x < b then 1 else 0) + (m - S.card) := by
  classical
  have h0l : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by simp [Fin.ext_iff]
  have h0k : ∀ k : Fin m, (0 : Fin (m + 2)) ≠ k.castSucc.succ := fun k ↦ by simp [Fin.ext_iff]
  have hlk : ∀ k : Fin m, (Fin.last (m + 1) : Fin (m + 2)) ≠ k.castSucc.succ :=
    fun k ↦ by simp [Fin.ext_iff]; omega
  rw [Finset.card_filter]; by_cases hxa : x = a
  · subst hxa; simp only [true_or, ↓reduceIte]
    rw [Finset.sum_eq_single 0 (fun _ _ hy ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h.1 rfl) hy)
      (fun h ↦ absurd (Finset.mem_univ 0) h)]
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨fun _ ↦ rfl, fun h' ↦ absurd h' hab,
      fun h' ↦ absurd h' (lt_irrefl x), fun _ ↦ h0l, fun k _ ↦ h0k k⟩ h
  · by_cases hxb : x = b
    · subst hxb; simp only [or_true, ↓reduceIte]
      rw [Finset.sum_eq_single (Fin.last (m + 1)) (fun _ _ hy ↦ ite_eq_right_iff.mpr
          fun h ↦ absurd (h.2.1 rfl) hy) (fun h ↦ absurd (Finset.mem_univ _) h)]
      exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨fun h' ↦ absurd h' hxa, fun _ ↦ rfl,
        fun _ ↦ h0l.symm, fun h' ↦ absurd h' (lt_irrefl x), fun k _ ↦ hlk k⟩ h
    · rw [ite_eq_right_iff.mpr fun h ↦ (h.elim hxa hxb).elim, Fin.sum_univ_succ,
        Fin.sum_univ_castSucc, Fin.succ_last,
        show (if slotPred m a b S x 0 then 1 else 0) = if ¬ a < x then 1 else 0 by
          simp [slotPred, hxa, hxb, h0l, h0k],
        show (if slotPred m a b S x (Fin.last (m + 1)) then 1 else 0) =
          if ¬ x < b then 1 else 0 by simp [slotPred, hxa, hxb, h0l.symm, hlk],
        show (∑ k : Fin m, if slotPred m a b S x k.castSucc.succ then 1 else 0) = m - S.card by
          simp_rw [show ∀ k : Fin m, (if slotPred m a b S x k.castSucc.succ then 1 else 0) =
              if k ∉ S then 1 else 0 from fun k ↦ by simp [slotPred, hxa, hxb,
                Fin.succ_ne_zero, (hlk k).symm, Fin.succ_inj, Fin.castSucc_inj],
            ← Finset.card_filter,
            show (Finset.univ.filter fun k : Fin m ↦ k ∉ S) = Finset.univ \ S by ext; simp,
            Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]]
      omega

private lemma card_rawSlotMap_avoid {n : ℕ} (m : ℕ) {a b : Fin n} (hab : a ≠ b)
    (S : Finset (Fin m)) :
    (Finset.univ.filter fun f : RawSlotMap m a b ↦
        ∀ k ∈ S, ∀ x : Fin n, f.1 x ≠ k.castSucc.succ).card =
      (m + 1 - S.card) ^ (min a.val b.val + (n - 1 - max a.val b.val)) *
        (m + 2 - S.card) ^ (a.val - b.val - 1) * (m - S.card) ^ (b.val - a.val - 1) := by
  classical
  let e : {f : RawSlotMap m a b // ∀ k ∈ S, ∀ x : Fin n, f.1 x ≠ k.castSucc.succ} ≃
      ((x : Fin n) → {y : Fin (m + 2) // slotPred m a b S x y}) :=
    { toFun := fun f x ↦ ⟨f.1.1 x, fun h ↦ h ▸ f.1.2.1, fun h ↦ h ▸ f.1.2.2.1,
        f.1.2.2.2.1 x, f.1.2.2.2.2 x, fun k hk ↦ f.2 k hk x⟩
      invFun := fun g ↦ ⟨⟨fun x ↦ (g x).1, (g a).2.1 rfl, (g b).2.2.1 rfl,
        fun x ↦ (g x).2.2.2.1, fun x ↦ (g x).2.2.2.2.1⟩, fun k hk x ↦ (g x).2.2.2.2.2 k hk⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ funext fun _ ↦ Subtype.ext rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi]
  simp_rw [Fintype.card_subtype, card_slotPred m hab S]
  have hS : S.card ≤ m := by simpa using Finset.card_le_univ S
  have hprod : (∏ x : Fin n, if x = a ∨ x = b then 1
        else (if ¬ a < x then 1 else 0) + (if ¬ x < b then 1 else 0) + (m - S.card)) =
      ∏ x : Fin n, (if x < a ∧ x < b then m + 1 - S.card else 1) *
        (if a < x ∧ b < x then m + 1 - S.card else 1) *
        (if b < x ∧ x < a then m + 2 - S.card else 1) *
        (if a < x ∧ x < b then m - S.card else 1) := by
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    by_cases hxa : x = a
    · subst hxa; simp
    · by_cases hxb : x = b
      · subst hxb; simp [hxa]
      · rcases lt_or_gt_of_ne hxa with h | h <;> rcases lt_or_gt_of_ne hxb with h' | h' <;>
          simp [hxa, hxb, h, h', not_lt_of_gt] <;> omega
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hIco : ∀ (P : Fin n → Prop) [DecidablePred P] (c lo hi : ℕ), hi ≤ n →
      (∀ x : Fin n, P x ↔ lo ≤ x.val ∧ x.val < hi) →
      (∏ x : Fin n, if P x then c else 1) = c ^ (hi - lo) := fun P _ c lo hi hhi hP ↦ by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
      show Finset.univ.filter P = Finset.univ.filter (fun x : Fin n ↦ lo ≤ x.val ∧ x.val < hi)
        by ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hP],
      ← Nat.card_Ico lo hi]
    congr 1; exact Finset.card_bij (fun x _ ↦ x.val) (fun _ hx ↦ Finset.mem_Ico.mpr
      (Finset.mem_filter.mp hx).2) (fun _ _ _ _ h ↦ Fin.ext h) fun k hk ↦ ⟨⟨k, lt_of_lt_of_le
        (Finset.mem_Ico.mp hk).2 hhi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_Ico.mp hk⟩, rfl⟩
  rw [hIco _ _ 0 (min a.val b.val) (min_le_of_left_le a.isLt.le)
      (fun x ↦ by simp only [Fin.lt_def, lt_min_iff, Nat.zero_le, true_and]),
    hIco _ _ (max a.val b.val + 1) n le_rfl
      (fun x ↦ by simp only [Fin.lt_def, max_lt_iff, Nat.succ_le_iff, x.isLt, and_true]),
    hIco _ _ (b.val + 1) a.val a.isLt.le (fun x ↦ by simp only [Fin.lt_def, Nat.succ_le_iff]),
    hIco _ _ (a.val + 1) b.val b.isLt.le (fun x ↦ by simp only [Fin.lt_def, Nat.succ_le_iff]),
    pow_add, Nat.sub_zero, show n - (max a.val b.val + 1) = n - 1 - max a.val b.val by omega,
    show a.val - (b.val + 1) = a.val - b.val - 1 by omega,
    show b.val - (a.val + 1) = b.val - a.val - 1 by omega]

private lemma sum_powerset_neg_one {α : Type*} [DecidableEq α] (T : Finset α) :
    ∑ S ∈ T.powerset, (-1 : ℤ) ^ S.card = if T = ∅ then 1 else 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (T.card + 1)) (g := Finset.card)
    fun S hS ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card
      (Finset.mem_powerset.mp hS)))]
  have hsum : (∑ k ∈ Finset.range (T.card + 1),
      ∑ S ∈ T.powerset.filter (·.card = k), (-1 : ℤ) ^ S.card) =
      ∑ k ∈ Finset.range (T.card + 1), ((-1) ^ k * T.card.choose k : ℤ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfilt : T.powerset.filter (·.card = k) = T.powersetCard k := by
      ext; simp [Finset.mem_powersetCard]
    rw [Finset.sum_congr rfl (fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]),
      Finset.sum_const, hfilt, Finset.card_powersetCard, nsmul_eq_mul]; ring
  rw [hsum, Int.alternating_sum_range_choose]; simp only [Finset.card_eq_zero]

private lemma rawEndpointCount_eq_card_validRawSlotMap {n : ℕ} (m : ℕ) {a b : Fin n}
    (hab : a ≠ b) :
    rawEndpointCount n (m + 1) a.val b.val = (Fintype.card (ValidRawSlotMap m a b) : ℤ) := by
  classical
  let missed : RawSlotMap m a b → Finset (Fin m) := fun f ↦
    Finset.univ.filter fun k : Fin m ↦ ∀ x : Fin n, f.1 x ≠ k.castSucc.succ
  have hLHS : rawEndpointCount n (m + 1) a.val b.val = ∑ S : Finset (Fin m), (-1 : ℤ) ^ S.card *
      ((Finset.univ.filter fun f : RawSlotMap m a b ↦
        ∀ k ∈ S, ∀ x : Fin n, f.1 x ≠ k.castSucc.succ).card : ℤ) := by
    rw [rawEndpointCount_succ, ← Finset.sum_fiberwise_of_maps_to (t := Finset.range (m + 1))
      (g := Finset.card) fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
        (by simpa using Finset.card_le_univ S))]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hcard_l : (Finset.univ.filter (fun S : Finset (Fin m) ↦ S.card = l)).card =
        m.choose l := by
      rw [show (Finset.univ.filter (fun S : Finset (Fin m) ↦ S.card = l)) =
        Finset.powersetCard l Finset.univ by ext; simp [Finset.mem_powersetCard]]; simp
    have hterm : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ S.card = l),
        (-1 : ℤ) ^ S.card * ((Finset.univ.filter fun f : RawSlotMap m a b ↦
          ∀ k ∈ S, ∀ x : Fin n, f.1 x ≠ k.castSucc.succ).card : ℤ) = (-1 : ℤ) ^ l *
          ((m + 1 - l : ℕ) : ℤ) ^ (min a.val b.val + (n - 1 - max a.val b.val)) *
          ((m + 2 - l : ℕ) : ℤ) ^ (a.val - b.val - 1) * ((m - l : ℕ) : ℤ) ^ (b.val - a.val - 1) :=
      fun S hS ↦ by rw [card_rawSlotMap_avoid m hab S, (Finset.mem_filter.mp hS).2]; push_cast; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard_l]; ring
  have hswap : (∑ S : Finset (Fin m), (-1 : ℤ) ^ S.card * ((Finset.univ.filter fun
      f : RawSlotMap m a b ↦ ∀ k ∈ S, ∀ x : Fin n, f.1 x ≠ k.castSucc.succ).card : ℤ)) =
      ∑ f : RawSlotMap m a b, ∑ S ∈ (missed f).powerset, (-1 : ℤ) ^ S.card := by
    calc _ = ∑ S : Finset (Fin m), ∑ f : RawSlotMap m a b, if S ⊆ missed f then (-1 : ℤ) ^ S.card
          else 0 := Finset.sum_congr rfl fun S _ ↦ by
            rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            simp only [show (∀ k ∈ S, ∀ x : Fin n, f.1 x ≠ k.castSucc.succ) ↔ S ⊆ missed f by
              simp [missed, Finset.subset_iff]]; split_ifs <;> ring
      _ = ∑ f : RawSlotMap m a b, ∑ S : Finset (Fin m), if S ⊆ missed f then (-1 : ℤ) ^ S.card
          else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun f _ ↦ by
          rw [← Finset.sum_filter]; congr 1; ext; simp [Finset.mem_powerset]
  rw [hLHS, hswap]; simp_rw [sum_powerset_neg_one]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← Fintype.card_subtype]
  exact congrArg Nat.cast (Fintype.card_congr
    { toFun := fun f ↦ ⟨f.1, fun k ↦ by
        by_contra hno
        have hk : k ∈ missed f.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hno⟩
        exact Finset.notMem_empty k (f.2 ▸ hk)⟩
      invFun := fun f ↦ ⟨f.1, Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦
        let ⟨x, hx⟩ := f.2 k; (Finset.mem_filter.mp hk).2 x hx⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl })

private def ascentGaps {r : ℕ} (π : Equiv.Perm (Fin (r + 1))) : Finset (Fin r) :=
  Finset.univ.filter fun j : Fin r ↦ π j.castSucc < π j.succ

private def ValidCut {r : ℕ} (m : ℕ) (a b : Fin (r + 1)) : Type :=
  {p : Equiv.Perm (Fin (r + 1)) × Finset (Fin r) //
    p.1 0 = a ∧ p.1 (Fin.last r) = b ∧ p.2.card = m + 1 ∧ ascentGaps p.1 ⊆ p.2}

private noncomputable instance instFintypeValidCut {r : ℕ} (m : ℕ) (a b : Fin (r + 1)) :
    Fintype (ValidCut m a b) := by classical exact Subtype.fintype _

private lemma card_filter_lt_succ {r : ℕ} (B : Finset (Fin r)) (j : Fin r) :
    (B.filter fun k : Fin r ↦ k.castSucc < j.succ).card =
      (B.filter fun k : Fin r ↦ k.castSucc < j.castSucc).card + if j ∈ B then 1 else 0 := by
  by_cases hj : j ∈ B
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h,
      show (B.filter fun k : Fin r ↦ k.castSucc < j.succ) = insert j
        (B.filter fun k : Fin r ↦ k.castSucc < j.castSucc) by
          ext k; simp only [Finset.mem_filter, Finset.mem_insert, Fin.lt_def, Fin.val_castSucc,
            Fin.val_succ, Fin.ext_iff]
          exact ⟨fun ⟨hkB, hkj⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hkj).elim (fun h ↦ Or.inr ⟨hkB, h⟩)
            Or.inl, fun h ↦ h.elim (fun h' ↦ ⟨Fin.ext h' ▸ hj, by omega⟩) fun ⟨hkB, hkj⟩ ↦
              ⟨hkB, by omega⟩⟩, Finset.card_insert_of_notMem (by simp [Finset.mem_filter])]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, add_zero]
    congr 1; ext k; simp only [Finset.mem_filter, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    exact ⟨fun ⟨hkB, hkj⟩ ↦ ⟨hkB, lt_of_le_of_ne (Nat.lt_succ_iff.mp hkj)
      fun he ↦ hj (Fin.ext he ▸ hkB)⟩, fun ⟨hkB, hkj⟩ ↦ ⟨hkB, Nat.lt_succ_of_lt hkj⟩⟩

private lemma strictAnti_of_no_ascentGap {r : ℕ} {π : Equiv.Perm (Fin (r + 1))}
    {B : Finset (Fin r)} (hsub : ascentGaps π ⊆ B) {i j : Fin (r + 1)} (hij : i < j)
    (hno : ∀ k ∈ B, ¬ (i ≤ k.castSucc ∧ k.castSucc < j)) : π j < π i := by
  have hstep : ∀ k : Fin r, i.val ≤ k.val → k.val < j.val → π k.succ < π k.castSucc :=
    fun k hik hkt ↦ by
      have hna : k ∉ ascentGaps π :=
        fun ha ↦ hno k (hsub ha) ⟨Fin.le_def.mpr hik, Fin.lt_def.mpr hkt⟩
      rw [ascentGaps, Finset.mem_filter, not_and] at hna
      exact lt_of_le_of_ne (not_lt.mp (hna (Finset.mem_univ k)))
        (fun h ↦ Fin.castSucc_lt_succ.ne' (π.injective h))
  suffices h : ∀ (d : ℕ) (hd : i.val + d ≤ j.val),
      π ⟨i.val + d, lt_of_le_of_lt hd j.isLt⟩ ≤ π i by
    have hijv := Fin.lt_def.mp hij
    have hd := h (j.val - i.val) (Nat.add_sub_of_le hijv.le).le
    rw [show (⟨i.val + (j.val - i.val), _⟩ : Fin (r + 1)) = j from
      Fin.ext (Nat.add_sub_of_le hijv.le)] at hd
    exact lt_of_le_of_ne hd (fun h' ↦ hij.ne' (π.injective h'))
  intro d hd; induction d with
  | zero => exact le_rfl
  | succ d ih => exact le_trans (le_of_lt (hstep ⟨i.val + d, by have := j.isLt; omega⟩
      (by dsimp; omega) (by dsimp; omega))) (ih (by omega))

private lemma validRawSlotMapEquivValidCut_aux_iv {r : ℕ} (B : Finset (Fin r))
    (y : ℕ) (hy : y ≤ (B.filter fun j : Fin r ↦ j.castSucc < Fin.last r).card) :
    ∃ i : Fin (r + 1), (B.filter fun j : Fin r ↦ j.castSucc < i).card = y := by
  let g : Fin (r + 1) → ℕ := fun i ↦ (B.filter fun j : Fin r ↦ j.castSucc < i).card
  suffices h : ∀ i : Fin (r + 1), ∀ z ≤ g i, ∃ i' : Fin (r + 1), g i' = z from h (Fin.last r) y hy
  intro i; induction i using Fin.induction with
  | zero => intro z hz; exact ⟨0, by simp [g, Nat.le_zero.mp (by simpa [g] using hz)]⟩
  | succ j ih =>
    intro z hz; have hstep : g j.succ ≤ g j.castSucc + 1 := by
      dsimp [g]; rw [card_filter_lt_succ]; split_ifs <;> omega
    exact (Nat.lt_or_eq_of_le hz).elim (fun h ↦ ih z (by omega)) (fun h ↦ ⟨j.succ, h.symm⟩)

private noncomputable def rawSlotSortPerm {r m : ℕ} {a b : Fin (r + 1)}
    (f : ValidRawSlotMap m a b) : Equiv.Perm (Fin (r + 1)) :=
  Tuple.sort fun x : Fin (r + 1) ↦ toLex (f.1.1 x, OrderDual.toDual x)

private def cutSlotFun {r : ℕ} (m : ℕ) (π : Equiv.Perm (Fin (r + 1))) (B : Finset (Fin r))
    (hB : B.card ≤ m + 1) (x : Fin (r + 1)) : Fin (m + 2) :=
  ⟨(B.filter fun j : Fin r ↦ j.castSucc < π.symm x).card,
    Nat.lt_succ_of_le ((Finset.card_le_card (Finset.filter_subset _ B)).trans hB)⟩

private lemma rawSlotSortPerm_spec {r m : ℕ} {a b : Fin (r + 1)} (f : ValidRawSlotMap m a b) :
    let π := rawSlotSortPerm f
    let B := Finset.univ.filter fun j : Fin r ↦ f.1.1 (π j.castSucc) < f.1.1 (π j.succ)
    StrictMono (fun x ↦ toLex (f.1.1 (π x), OrderDual.toDual (π x))) ∧
      π 0 = a ∧ π (Fin.last r) = b ∧ B.card = m + 1 ∧ ascentGaps π ⊆ B ∧
      ∀ i : Fin (r + 1), (f.1.1 (π i)).val = (B.filter fun j : Fin r ↦ j.castSucc < i).card := by
  let key : Fin (r + 1) → Fin (m + 2) ×ₗ (Fin (r + 1))ᵒᵈ :=
    fun x ↦ toLex (f.1.1 x, OrderDual.toDual x)
  let π := rawSlotSortPerm f
  have hπ_mono : StrictMono (key ∘ π) := fun _ _ hij ↦ lt_of_le_of_ne
    (Tuple.monotone_sort key hij.le) fun h ↦ hij.ne (π.injective
      (OrderDual.toDual.injective (Prod.ext_iff.mp (toLex.injective h)).2))
  have hfπ_mono : Monotone (f.1.1 ∘ π) := fun _ _ hij ↦ (eq_or_lt_of_le hij).elim
    (fun h ↦ h ▸ le_rfl) fun hlt ↦ (Prod.Lex.toLex_lt_toLex.mp (hπ_mono hlt)).elim (·.le) (·.1.le)
  let B : Finset (Fin r) :=
    Finset.univ.filter fun j : Fin r ↦ f.1.1 (π j.castSucc) < f.1.1 (π j.succ)
  have hπ0 : π 0 = a := by
    by_contra hne; let i := π.symm a
    have hi0 : 0 < i := Fin.pos_of_ne_zero fun hi ↦ hne (by simpa [i] using congrArg π hi.symm)
    rcases Prod.Lex.toLex_lt_toLex.mp (hπ_mono hi0) with h1 | ⟨h1, h2⟩
    · simp [i, f.1.2.1] at h1
    · rw [show f.1.1 (π i) = 0 by simp [i, f.1.2.1]] at h1
      exact f.1.2.2.2.1 (π 0) (by simpa [i, OrderDual.toDual_lt_toDual] using h2) h1
  have hπlast : π (Fin.last r) = b := by
    by_contra hne; let i := π.symm b
    have hil : i < Fin.last r :=
      Fin.lt_last_iff_ne_last.mpr fun hi ↦ hne (by simpa [i] using congrArg π hi.symm)
    rcases Prod.Lex.toLex_lt_toLex.mp (hπ_mono hil) with h1 | ⟨h1, h2⟩
    · simp [i, f.1.2.2.1, not_lt_of_ge (Fin.le_last _)] at h1
    · rw [show f.1.1 (π i) = Fin.last (m + 1) by simp [i, f.1.2.2.1]] at h1
      exact f.1.2.2.2.2 (π (Fin.last r))
        (by simpa [i, OrderDual.toDual_lt_toDual] using h2) h1.symm
  have hval : ∀ i : Fin (r + 1),
      (f.1.1 (π i)).val = (B.filter fun j : Fin r ↦ j.castSucc < i).card := by
    intro i; induction i using Fin.induction with
    | zero => simp [hπ0, f.1.2.1]
    | succ j ih =>
      have hle1 : (f.1.1 (π j.succ)).val ≤ (f.1.1 (π j.castSucc)).val + 1 := by
        by_contra hgt; push Not at hgt
        let k : Fin m := ⟨(f.1.1 (π j.castSucc)).val, by have := (f.1.1 (π j.succ)).isLt; omega⟩
        obtain ⟨x, hx⟩ := f.2 k
        have hkv : k.castSucc.succ.val = (f.1.1 (π j.castSucc)).val + 1 := rfl
        have h1 : j.castSucc < π.symm x := not_le.mp fun hle ↦ (hfπ_mono hle).not_gt (Fin.lt_def.mpr
          (by dsimp only [Function.comp_apply]; rw [π.apply_symm_apply, hx, hkv]; omega))
        have h2 : π.symm x < j.succ := not_le.mp fun hle ↦ (hfπ_mono hle).not_gt (Fin.lt_def.mpr
          (by dsimp only [Function.comp_apply]; rw [π.apply_symm_apply, hx, hkv]; exact hgt))
        have hv1 := Fin.lt_def.mp h1; have hv2 := Fin.lt_def.mp h2
        simp only [Fin.val_castSucc, Fin.val_succ] at hv1 hv2; omega
      rw [card_filter_lt_succ, ← ih]; by_cases hj : j ∈ B
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
        have := Fin.lt_def.mp (Finset.mem_filter.mp hj).2; omega
      · have heq : f.1.1 (π j.succ) = f.1.1 (π j.castSucc) :=
          le_antisymm (not_lt.mp fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
            (hfπ_mono Fin.castSucc_lt_succ.le)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, congrArg Fin.val heq, add_zero]
  have hBcard : B.card = m + 1 := by
    have hv := hval (Fin.last r)
    rw [hπlast, f.1.2.2.1, Fin.val_last,
      Finset.filter_true_of_mem fun j _ ↦ Fin.castSucc_lt_last j] at hv; exact hv.symm
  have hsub : ascentGaps π ⊆ B := fun j hj ↦ (Prod.Lex.toLex_lt_toLex.mp
    (hπ_mono Fin.castSucc_lt_succ)).elim (fun h1 ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    fun ⟨_, h2⟩ ↦ absurd (OrderDual.toDual_lt_toDual.mp h2) (lt_asymm (Finset.mem_filter.mp hj).2)
  exact ⟨hπ_mono, hπ0, hπlast, hBcard, hsub, hval⟩

private def cutToRawSlot {r m : ℕ} {a b : Fin (r + 1)} (p : ValidCut m a b) :
    ValidRawSlotMap m a b := by
  rcases p with ⟨⟨π, B⟩, hπ0, hπlast, hBcard, hsub⟩; dsimp only at hπ0 hπlast hBcard hsub
  let f := cutSlotFun m π B hBcard.le
  refine ⟨⟨f, Fin.ext (by simp [f, cutSlotFun, π.symm_apply_eq.mpr hπ0.symm]),
    Fin.ext (by simp [f, cutSlotFun, π.symm_apply_eq.mpr hπlast.symm, hBcard]),
    fun x hax hx0 ↦ ?_, fun x hxb hxl ↦ ?_⟩, fun k ↦ ?_⟩
  · have hdec := strictAnti_of_no_ascentGap hsub (Fin.pos_of_ne_zero fun h ↦
      hax.ne' (by simpa [hπ0] using congrArg π h)) fun k hk hle ↦ Finset.notMem_empty k
      ((Finset.card_eq_zero.mp (congrArg Fin.val hx0)) ▸ Finset.mem_filter.mpr ⟨hk, hle.2⟩)
    rw [π.apply_symm_apply, hπ0] at hdec; exact lt_asymm hax hdec
  · have hsubB : B ⊆ B.filter fun j : Fin r ↦ j.castSucc < π.symm x :=
      (Finset.eq_of_subset_of_card_le (Finset.filter_subset _ B)
        (by rw [hBcard]; exact (congrArg Fin.val hxl).ge)).symm.subset
    have hdec := strictAnti_of_no_ascentGap hsub (Fin.lt_last_iff_ne_last.mpr fun h ↦
      hxb.ne (by simpa [hπlast] using congrArg π h)) fun k hk hle ↦
        not_le_of_gt (Finset.mem_filter.mp (hsubB hk)).2 hle.1
    rw [π.apply_symm_apply, hπlast] at hdec; exact lt_asymm hxb hdec
  · have hlast : (B.filter fun j : Fin r ↦ j.castSucc < Fin.last r).card = m + 1 := by
      rw [Finset.filter_true_of_mem fun j _ ↦ Fin.castSucc_lt_last j, hBcard]
    obtain ⟨i, hi⟩ := validRawSlotMapEquivValidCut_aux_iv B (k.val + 1) (by rw [hlast]; omega)
    exact ⟨π i, Fin.ext (by simpa [f, cutSlotFun] using hi)⟩

private noncomputable def validRawSlotMapEquivValidCut {r : ℕ} (m : ℕ) {a b : Fin (r + 1)} :
    ValidRawSlotMap m a b ≃ ValidCut m a b :=
  { toFun := fun f ↦ let hs := rawSlotSortPerm_spec f
      ⟨(rawSlotSortPerm f, Finset.univ.filter fun j : Fin r ↦
          f.1.1 (rawSlotSortPerm f j.castSucc) < f.1.1 (rawSlotSortPerm f j.succ)),
        hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1⟩
    invFun := cutToRawSlot
    left_inv := fun f ↦ Subtype.ext <| Subtype.ext <| funext fun x ↦ Fin.ext <| by
      have hval := (rawSlotSortPerm_spec f).2.2.2.2.2 ((rawSlotSortPerm f).symm x)
      rw [Equiv.apply_symm_apply] at hval; exact hval.symm
    right_inv := fun ⟨⟨π, B⟩, hπ0, hπlast, hBcard, hsub⟩ ↦ by
      dsimp only at hπ0 hπlast hBcard hsub; apply Subtype.ext; dsimp only
      let fVal := cutToRawSlot ⟨(π, B), hπ0, hπlast, hBcard, hsub⟩
      have hstrict2 : StrictMono (fun i ↦
          toLex (fVal.1.1 (π i), OrderDual.toDual (π i))) := fun i j hij ↦ by
        rw [Prod.Lex.toLex_lt_toLex]
        have hle : fVal.1.1 (π i) ≤ fVal.1.1 (π j) := Fin.le_def.mpr (by
          dsimp [fVal, cutToRawSlot, cutSlotFun]; simp only [π.symm_apply_apply]
          exact Finset.card_le_card fun k hk ↦ Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hk).1, lt_trans (Finset.mem_filter.mp hk).2 hij⟩)
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact Or.inl hlt
        · refine Or.inr ⟨heq, OrderDual.toDual_lt_toDual.mpr
            (strictAnti_of_no_ascentGap hsub hij fun k hk ⟨hik, hkj⟩ ↦ ?_)⟩
          have hc1 : (B.filter fun t : Fin r ↦ t.castSucc < i).card <
              (B.filter fun t : Fin r ↦ t.castSucc < j).card := Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨fun t ht ↦ Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp ht).1, lt_trans (Finset.mem_filter.mp ht).2 hij⟩,
              fun hEq ↦ not_le_of_gt (Finset.mem_filter.mp ((Finset.ext_iff.mp hEq k).mpr
                (Finset.mem_filter.mpr ⟨hk, hkj⟩))).2 hik⟩)
          have hceq := congrArg Fin.val heq
          dsimp [fVal, cutToRawSlot, cutSlotFun] at hceq; simp only [π.symm_apply_apply] at hceq
          omega
      have hperm : rawSlotSortPerm fVal = π := by
        have hmul : StrictMono (π⁻¹ * rawSlotSortPerm fVal) := fun i j hij ↦ hstrict2.lt_iff_lt.mp
          (by simpa [Equiv.Perm.mul_apply] using (rawSlotSortPerm_spec fVal).1 hij)
        calc rawSlotSortPerm fVal = π * (π⁻¹ * rawSlotSortPerm fVal) := by simp
          _ = π := by rw [strictMono_perm_eq_one hmul, mul_one]
      refine Prod.ext hperm ?_; rw [hperm]; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, cutToRawSlot, cutSlotFun,
        π.symm_apply_apply]
      rw [Fin.lt_def]; dsimp only; rw [card_filter_lt_succ]; by_cases hj : j ∈ B <;> simp [hj] }

private lemma card_validCut_eq_sum {r : ℕ} (m : ℕ) {a b : Fin (r + 1)} :
    Fintype.card (ValidCut m a b) =
      ∑ j ∈ Finset.range (m + 2),
        (r - j).choose (m + 1 - j) * endpointEulerian (r + 1) (j : ℤ) a.val b.val := by
  classical
  have hcard : Fintype.card (ValidCut m a b) =
      ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (r + 1)) ↦ π.ascentCount ≤ m + 1),
        if π 0 = a ∧ π (Fin.last r) = b then
          (r - π.ascentCount).choose (m + 1 - π.ascentCount) else 0 := by
    dsimp only [ValidCut]
    rw [Fintype.card_subtype, Finset.card_filter, ← Finset.univ_product_univ,
      Finset.sum_product, Finset.sum_filter]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    have hasc : (ascentGaps π).card = π.ascentCount := by
      rw [ascentGaps, Equiv.Perm.ascentCount_succ_eq_card_filter]
    split_ifs with h1 h2
    · have hsub : ∑ B : Finset (Fin r), (if π 0 = a ∧ π (Fin.last r) = b ∧ B.card = m + 1 ∧
          ascentGaps π ⊆ B then 1 else 0) =
          ((Finset.univ \ ascentGaps π).powersetCard (m + 1 - π.ascentCount)).card := by
        rw [← Finset.card_filter]
        refine Finset.card_bij (fun B _ ↦ B \ ascentGaps π) (fun B hB ↦ by
          rcases (Finset.mem_filter.mp hB).2 with ⟨_, _, hBc, hBa⟩
          exact Finset.mem_powersetCard.mpr ⟨fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
            (Finset.mem_sdiff.mp hx).2⟩, by rw [Finset.card_sdiff_of_subset hBa, hBc, hasc]⟩)
          (fun B₁ hB₁ B₂ hB₂ hEq ↦ by rw [← Finset.sdiff_union_of_subset
            (Finset.mem_filter.mp hB₁).2.2.2.2, hEq, Finset.sdiff_union_of_subset
              (Finset.mem_filter.mp hB₂).2.2.2.2]) (fun C hC ↦ by
          rcases Finset.mem_powersetCard.mp hC with ⟨hCu, hCc⟩
          have hdisj : Disjoint C (ascentGaps π) := Finset.disjoint_left.mpr fun x hx ↦
            (Finset.mem_sdiff.mp (hCu hx)).2
          exact ⟨C ∪ ascentGaps π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.1, h2.2,
            by rw [Finset.card_union_of_disjoint hdisj, hCc, hasc]; omega,
            Finset.subset_union_right⟩, Finset.union_sdiff_cancel_right hdisj⟩)
      rw [hsub, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, hasc]
    · exact Finset.sum_eq_zero fun B _ ↦ ite_eq_right_iff.mpr fun hB ↦ (h2 ⟨hB.1, hB.2.1⟩).elim
    · exact Finset.sum_eq_zero fun B _ ↦ ite_eq_right_iff.mpr fun hB ↦ (h1
        (by rw [← hasc, ← hB.2.2.1]; exact Finset.card_le_card hB.2.2.2)).elim
  rw [hcard, ← Finset.sum_fiberwise_of_maps_to (t := Finset.range (m + 2))
    (g := Equiv.Perm.ascentCount) fun π hπ ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hπ).2)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Finset.sum_congr rfl (fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2]), ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_comm, endpointEulerian_succ r (j : ℤ) a.val b.val]
  refine congrArg (_ * ·) (congrArg Finset.card ?_); ext π
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨⟨_, hasc⟩, h0, hl⟩ ↦ ⟨congrArg Nat.cast hasc, congrArg Fin.val h0,
    congrArg Fin.val hl⟩, fun ⟨hasc, h0, hl⟩ ↦
      ⟨⟨Int.ofNat.inj hasc ▸ hj_le, Int.ofNat.inj hasc⟩, Fin.ext h0, Fin.ext hl⟩⟩

/-- Upper-triangular binomial relation between `rawEndpointCount` and `endpointEulerian`:
`N(n, i, a, b) = ∑ j ≤ i, C(n - 1 - j, i - j) * E(n, j, a, b)` for all `i : ℕ`. -/
theorem rawEndpointCount_eq_sum_endpointEulerian {n i a b : ℕ} (hn : 2 ≤ n) (ha : a < n)
    (hb : b < n) (hab : a ≠ b) :
    rawEndpointCount n i a b =
      ∑ j ∈ Finset.range (i + 1),
        ((n - 1 - j).choose (i - j) : ℤ) * (endpointEulerian n j a b : ℤ) := by
  cases i with
  | zero => simp [endpointEulerian_zero_ascent (by omega : 1 ≤ n) a b]
  | succ m =>
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one.mpr (by omega : 1 ≤ n)
    let a' : Fin (r + 1) := ⟨a, ha⟩; let b' : Fin (r + 1) := ⟨b, hb⟩
    have hab' : a' ≠ b' := fun h ↦ hab (congrArg Fin.val h)
    rw [show a = a'.val from rfl, show b = b'.val from rfl,
      rawEndpointCount_eq_card_validRawSlotMap m hab',
      Fintype.card_congr (validRawSlotMapEquivValidCut m), card_validCut_eq_sum]
    push_cast; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma binom_inv_sum (n j k : ℕ) (hk : k ≤ j) :
    (∑ i ∈ Finset.range (j + 1), if k ≤ i then (-1 : ℤ) ^ (j - i) *
        ((n - 1 - i).choose (j - i) : ℤ) * ((n - 1 - k).choose (i - k) : ℤ) else 0) =
      if k = j then 1 else 0 := by
  let d := j - k
  have hshift : (∑ i ∈ Finset.range (j + 1), if k ≤ i then (-1 : ℤ) ^ (j - i) *
        ((n - 1 - i).choose (j - i) : ℤ) * ((n - 1 - k).choose (i - k) : ℤ) else 0) =
      ((n - 1 - k).choose d : ℤ) *
        ∑ t ∈ Finset.range (d + 1), (-1 : ℤ) ^ (d - t) * (d.choose t : ℤ) := by
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij (fun i _ ↦ i - k) (fun i hi ↦ Finset.mem_range.mpr
      (by simp only [Finset.mem_filter, Finset.mem_range] at hi; omega))
      (fun _ hi₁ _ hi₂ _ ↦ by
        have := (Finset.mem_filter.mp hi₁).2; have := (Finset.mem_filter.mp hi₂).2; omega)
      (fun t ht ↦ ⟨k + t, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega), by omega⟩, by omega⟩)
      fun i hi ↦ ?_
    have hi_lt : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    have hki : k ≤ i := (Finset.mem_filter.mp hi).2
    have hcm := Nat.choose_mul (n := n - 1 - k) (k := d) (s := i - k) (by omega)
    rw [show n - 1 - k - (i - k) = n - 1 - i by omega,
      show d - (i - k) = j - i by omega] at hcm
    have hcmz : ((n - 1 - i).choose (j - i) : ℤ) * ((n - 1 - k).choose (i - k) : ℤ) =
        ((n - 1 - k).choose d : ℤ) * (d.choose (i - k) : ℤ) := by
      exact_mod_cast (Nat.mul_comm _ _).trans hcm.symm
    rw [mul_assoc, hcmz, show j - i = d - (i - k) by omega]; ring
  have halt : (∑ t ∈ Finset.range (d + 1), (-1 : ℤ) ^ (d - t) * (d.choose t : ℤ)) =
      if d = 0 then 1 else 0 := by
    rw [← Int.alternating_sum_range_choose,
      ← Finset.sum_range_reflect (fun t ↦ ((-1) ^ t * d.choose t : ℤ)) (d + 1)]
    exact Finset.sum_congr rfl fun t ht ↦ by
      rw [Nat.add_sub_cancel, Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))]
  rw [hshift, halt]; by_cases hkj : k = j
  · simp [d, hkj]
  · simp [d, hkj]; omega

/-- Explicit inclusion-exclusion formula for the two-endpoint Eulerian numbers when `1 ≤ n` and
`a, b < n` are distinct:
`E(n, j, a, b) = ∑ i ≤ j, (-1)^(j - i) * C(n - 1 - i, j - i) * N(n, i, a, b)` for all `j : ℕ`. -/
theorem endpointEulerian_eq_sum_rawEndpointCount {n j a b : ℕ} (hn : 1 ≤ n)
    (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    (endpointEulerian n j a b : ℤ) =
      ∑ i ∈ Finset.range (j + 1),
        (-1 : ℤ) ^ (j - i) * ((n - 1 - i).choose (j - i) : ℤ) * rawEndpointCount n i a b := by
  have hsub : ∑ i ∈ Finset.range (j + 1), (-1 : ℤ) ^ (j - i) * ((n - 1 - i).choose (j - i) : ℤ) *
        rawEndpointCount n i a b = ∑ i ∈ Finset.range (j + 1), ∑ k ∈ Finset.range (j + 1),
      if k ≤ i then (-1 : ℤ) ^ (j - i) * ((n - 1 - i).choose (j - i) : ℤ) *
        ((n - 1 - k).choose (i - k) : ℤ) * (endpointEulerian n k a b : ℤ) else 0 :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [rawEndpointCount_eq_sum_endpointEulerian (by omega) ha hb hab,
        Finset.mul_sum, ← Finset.sum_filter,
        show Finset.range (i + 1) = (Finset.range (j + 1)).filter (· ≤ i) by
          ext k; simp only [Finset.mem_range, Finset.mem_filter]
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); omega]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsub, Finset.sum_comm]
  have hinner : ∀ k ∈ Finset.range (j + 1),
      (∑ i ∈ Finset.range (j + 1), if k ≤ i then (-1 : ℤ) ^ (j - i) *
        ((n - 1 - i).choose (j - i) : ℤ) * ((n - 1 - k).choose (i - k) : ℤ) *
        (endpointEulerian n k a b : ℤ) else 0) =
      if k = j then (endpointEulerian n j a b : ℤ) else 0 := fun k hk ↦ by
    have hfac : ∀ i : ℕ, (if k ≤ i then (-1 : ℤ) ^ (j - i) * ((n - 1 - i).choose (j - i) : ℤ) *
        ((n - 1 - k).choose (i - k) : ℤ) * (endpointEulerian n k a b : ℤ) else 0) =
        (if k ≤ i then (-1 : ℤ) ^ (j - i) * ((n - 1 - i).choose (j - i) : ℤ) *
          ((n - 1 - k).choose (i - k) : ℤ) else 0) * (endpointEulerian n k a b : ℤ) :=
      fun i ↦ by split_ifs <;> ring
    simp_rw [hfac, ← Finset.sum_mul, binom_inv_sum n j k
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    split_ifs with hkj <;> simp [hkj]
  rw [Finset.sum_congr rfl hinner]; simp

/-! ### Explicit cyclic distribution and range bounds -/

/-- Decomposition of `cyclicTotalAscentCount n m` over ascent count `j` and endpoints `a, b` for
`1 ≤ n`. -/
theorem cyclicTotalAscentCount_eq_sum_endpointEulerian {n : ℕ} (hn : 1 ≤ n) (m : ℤ) :
    cyclicTotalAscentCount n m =
      ∑ j ∈ Finset.range n, ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
        if (a : ℤ) - (b : ℤ) = m - (n : ℤ) * (j : ℤ) then endpointEulerian n j a b else 0 := by
  let F : ℕ → ℕ → ℕ → Equiv.Perm (Fin n) → ℕ := fun j a b π ↦
    if (a : ℤ) - (b : ℤ) = m - (n : ℤ) * (j : ℤ) ∧ (π.ascentCount : ℤ) = (j : ℤ) ∧
      (π ⟨0, hn⟩).val = a ∧ (π ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).val = b then 1 else 0
  rw [cyclicTotalAscentCount_def, Finset.card_filter]
  simp_rw [endpointEulerian_eq_card_filter hn, Finset.card_filter]
  have hite : ∀ j a b : ℕ, (if (a : ℤ) - (b : ℤ) = m - (n : ℤ) * (j : ℤ) then
      ∑ π : Equiv.Perm (Fin n), if (π.ascentCount : ℤ) = (j : ℤ) ∧ (π ⟨0, hn⟩).val = a ∧
        (π ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).val = b then 1 else 0 else 0) =
      ∑ π : Equiv.Perm (Fin n), F j a b π := fun j a b ↦ by
    split_ifs with h
    · exact Finset.sum_congr rfl fun _ _ ↦ by simp [F, h]
    · exact (Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h' ↦ absurd h'.1 h).symm
  simp_rw [hite, Finset.sum_comm (s := Finset.range n)
    (t := (Finset.univ : Finset (Equiv.Perm (Fin n))))]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hasc : π.ascentCount < n := lt_of_le_of_lt (Equiv.Perm.ascentCount_le_pred π) (by omega)
  rw [Finset.sum_eq_single π.ascentCount (fun _ _ hj ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (Int.ofNat.inj h.2.1.symm) hj) (fun h ↦ absurd (Finset.mem_range.mpr hasc) h),
    Finset.sum_eq_single (π ⟨0, hn⟩).val (fun _ _ ha ↦ Finset.sum_eq_zero fun _ _ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h.2.2.1.symm ha)
      (fun h ↦ absurd (Finset.mem_range.mpr (π ⟨0, hn⟩).isLt) h),
    Finset.sum_eq_single (π ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).val
      (fun _ _ hb ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2.2.2.symm hb)
      (fun h ↦ absurd (Finset.mem_range.mpr (π ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).isLt) h)]
  have := totalAscent_cyclicLatinSquare_eq_ascentCount_endpoint hn π
  by_cases hm : (totalAscent (cyclicLatinSquare π) : ℤ) = m <;> simp [hm] <;> omega

/-- Explicit inclusion-exclusion expansion of `cyclicTotalAscentCount n m` in terms of
`rawEndpointCount` for `2 ≤ n`. -/
theorem cyclicTotalAscentCount_eq_explicit {n : ℕ} (hn : 2 ≤ n) (m : ℤ) :
    (cyclicTotalAscentCount n m : ℤ) =
      ∑ j ∈ Finset.range n, ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
        if a ≠ b ∧ (a : ℤ) - (b : ℤ) = m - (n : ℤ) * (j : ℤ) then
          ∑ i ∈ Finset.range (j + 1),
            (-1 : ℤ) ^ (j - i) * ((n - 1 - i).choose (j - i) : ℤ) * rawEndpointCount n i a b
        else 0 := by
  rw [congrArg (Nat.cast (R := ℤ)) (cyclicTotalAscentCount_eq_sum_endpointEulerian (by omega) m)]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a ha ↦
    Finset.sum_congr rfl fun b hb ↦ ?_
  by_cases hab : a = b
  · subst hab; simp [endpointEulerian_diag_eq_zero hn]
  · simp only [hab, ne_eq, not_false_eq_true, true_and]
    split_ifs with heq
    · exact endpointEulerian_eq_sum_rawEndpointCount (by omega)
        (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
    · rfl

/-- Counterexample at `n = 1, m = 0` showing that the `a ≠ b` explicit inclusion-exclusion sum
vanishes (`0 ≠ 1 = cyclicTotalAscentCount 1 0`), so `cyclicTotalAscentCount_eq_explicit` requires
`2 ≤ n`. -/
theorem cyclicTotalAscentCount_eq_explicit_one_zero :
    (cyclicTotalAscentCount 1 0 : ℤ) = 1 ∧
      (∑ j ∈ Finset.range 1, ∑ a ∈ Finset.range 1, ∑ b ∈ Finset.range 1,
        if a ≠ b ∧ (a : ℤ) - (b : ℤ) = 0 - (1 : ℤ) * (j : ℤ) then
          ∑ i ∈ Finset.range (j + 1),
            (-1 : ℤ) ^ (j - i) * ((1 - 1 - i).choose (j - i) : ℤ) * rawEndpointCount 1 i a b
        else 0) = 0 := by
  refine ⟨?_, by simp⟩
  rw [cyclicTotalAscentCount_eq_sum_endpointEulerian (by omega) 0]
  simp [endpointEulerian_one_zero]

/-- Vanishing of `cyclicTotalAscentCount n m` below the lower bound `n - 1`. -/
theorem cyclicTotalAscentCount_eq_zero_of_lt_pred {n : ℕ} (hn : 1 ≤ n) {m : ℤ}
    (hm : m < ((n - 1 : ℕ) : ℤ)) : cyclicTotalAscentCount n m = 0 := by
  rw [cyclicTotalAscentCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro π _ hπ; have hge := pred_le_totalAscent (cyclicLatinSquare π) hn; omega

/-- Vanishing of `cyclicTotalAscentCount n m` above the upper bound `(n - 1)^2`. -/
theorem cyclicTotalAscentCount_eq_zero_of_sq_pred_lt {n : ℕ} (hn : 1 ≤ n) {m : ℤ}
    (hm : (((n - 1) ^ 2 : ℕ) : ℤ) < m) : cyclicTotalAscentCount n m = 0 := by
  rw [cyclicTotalAscentCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro π _ hπ; have hle := totalAscent_le_sq_pred (cyclicLatinSquare π) hn; omega

/-- Total mass identity summing `cyclicTotalAscentCount n m` over `n - 1 ≤ m ≤ (n - 1)^2` to `n!`
for `1 ≤ n`. -/
theorem sum_Icc_cyclicTotalAscentCount {n : ℕ} (hn : 1 ≤ n) :
    ∑ m ∈ Finset.Icc (n - 1) ((n - 1) ^ 2), cyclicTotalAscentCount n m = n.factorial := by
  have hmaps : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      totalAscent (cyclicLatinSquare π) ∈ Finset.Icc (n - 1) ((n - 1) ^ 2) := fun π _ ↦
    Finset.mem_Icc.mpr ⟨pred_le_totalAscent _ hn, totalAscent_le_sq_pred _ hn⟩
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hcard; rw [hcard]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [cyclicTotalAscentCount_def]; congr 1; ext π; simp [Nat.cast_inj]

/-! ### Computable recurrence and Section 8 benchmarks (`T_5^c`, `T_6^c`) -/

/-- Computable structural recursion implementing the two-endpoint Eulerian recurrence (tabulated
$O(n^4)$ dynamic programming in the paper). -/
@[expose] def dpE : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | 1, j, a, b => if j = 0 ∧ a = 0 ∧ b = 0 then 1 else 0
  | m + 2, j, a, b =>
    if m + 2 ≤ j ∨ m + 2 ≤ a ∨ m + 2 ≤ b ∨ a = b then 0
    else if a = m + 1 then ∑ a' ∈ Finset.range (m + 1), dpE (m + 1) j a' b
    else if b = m + 1 then
      if j = 0 then 0 else ∑ b' ∈ Finset.range (m + 1), dpE (m + 1) (j - 1) a b'
    else j * dpE (m + 1) j a b +
      (m + 1 - j) * (if j = 0 then 0 else dpE (m + 1) (j - 1) a b)

/-- Correctness of the computable recurrence `dpE` against `endpointEulerian`. -/
theorem dpE_eq_endpointEulerian (n j a b : ℕ) : dpE n j a b = endpointEulerian n j a b := by
  induction n generalizing j a b with
  | zero => simp [dpE]
  | succ m ih =>
    cases m with
    | zero => rw [dpE, endpointEulerian_one_eq_ite]; by_cases h : j = 0 ∧ a = 0 ∧ b = 0 <;> simp [h]
    | succ r =>
      have hn : 2 ≤ r + 2 := by omega
      rw [dpE]; by_cases h0 : r + 2 ≤ j ∨ r + 2 ≤ a ∨ r + 2 ≤ b ∨ a = b
      · simp only [h0, ↓reduceIte]; rcases h0 with hj | ha' | hb' | hab
        · exact (endpointEulerian_eq_zero_of_ge (by omega) (by omega) a b).symm
        · exact (endpointEulerian_eq_zero_of_le_left ha' b).symm
        · exact (endpointEulerian_eq_zero_of_le_right a hb').symm
        · subst hab; exact (endpointEulerian_diag_eq_zero hn j a).symm
      · simp only [h0, ↓reduceIte]; push Not at h0; rcases h0 with ⟨hj, ha', hb', hab⟩
        split_ifs with ha hb hj1 hj2
        · subst ha; change ∑ a' ∈ Finset.range (r + 1), dpE (r + 1) j a' b =
            endpointEulerian (r + 2) (j : ℤ) (r + 2 - 1) b
          rw [endpointEulerian_rec_front_max hn (j : ℤ) b]
          exact Finset.sum_congr rfl fun a' _ ↦ ih j a' b
        · subst hb; subst hj1; change 0 = endpointEulerian (r + 2) (0 : ℤ) a (r + 2 - 1)
          rw [endpointEulerian_rec_back_max hn (0 : ℤ) a]
          exact (Finset.sum_eq_zero fun b' _ ↦ endpointEulerian_eq_zero_of_neg (by omega) a b').symm
        · subst hb; change ∑ b' ∈ Finset.range (r + 1), dpE (r + 1) (j - 1) a b' =
            endpointEulerian (r + 2) (j : ℤ) a (r + 2 - 1)
          rw [endpointEulerian_rec_back_max hn (j : ℤ) a]
          exact Finset.sum_congr rfl fun b' _ ↦ by
            rw [ih (j - 1) a b', show ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 by omega]; rfl
        · subst hj2; change 0 * dpE (r + 1) 0 a b + (r + 1 - 0) * 0 =
            endpointEulerian (r + 2) (0 : ℕ) a b
          rw [endpointEulerian_rec_interior_nat hn (j := 0) hj (by omega) (by omega)]
          simp [endpointEulerian_eq_zero_of_neg (by omega : (-1 : ℤ) < 0)]
        · change j * dpE (r + 1) j a b + (r + 1 - j) * dpE (r + 1) (j - 1) a b =
            endpointEulerian (r + 2) (j : ℤ) a b
          rw [endpointEulerian_rec_interior_nat hn hj (by omega) (by omega),
            ih j a b, ih (j - 1) a b, show ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 by omega]; rfl

/-- Computable evaluation of `cyclicTotalAscentCount n m` via `dpE`. -/
@[expose] def dpTc (n : ℕ) (m : ℤ) : ℕ :=
  ∑ j ∈ Finset.range n, ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
    if (a : ℤ) - (b : ℤ) = m - (n : ℤ) * (j : ℤ) then dpE n j a b else 0

/-- Equivalence of `dpTc` and `cyclicTotalAscentCount` for `1 ≤ n`. -/
theorem dpTc_eq_cyclicTotalAscentCount {n : ℕ} (hn : 1 ≤ n) (m : ℤ) :
    dpTc n m = cyclicTotalAscentCount n m := by
  rw [dpTc, cyclicTotalAscentCount_eq_sum_endpointEulerian hn m]; simp_rw [dpE_eq_endpointEulerian]

/-- Cyclic total-ascent row `T_5^c(4..16) = [5, 0, 5, 10, 20, 20, 0, 20, 20, 10, 5, 0, 5]`. -/
theorem cyclicTotalAscentCount_five_row :
    (fun i : Fin 13 ↦ cyclicTotalAscentCount 5 (4 + (i.val : ℤ))) =
      ![5, 0, 5, 10, 20, 20, 0, 20, 20, 10, 5, 0, 5] := by
  simpa [dpTc_eq_cyclicTotalAscentCount (n := 5) (by decide)] using (by decide :
    (fun i : Fin 13 ↦ dpTc 5 (4 + (i.val : ℤ))) = ![5, 0, 5, 10, 20, 20, 0, 20, 20, 10, 5, 0, 5])

/-- Cyclic total-ascent row
`T_6^c(5..25) = [6, 0, 6, 12, 24, 48, 66, 0, 66, 84, 96, 84, 66, 0, 66, 48, 24, 12, 6, 0, 6]`. -/
theorem cyclicTotalAscentCount_six_row :
    (fun i : Fin 21 ↦ cyclicTotalAscentCount 6 (5 + (i.val : ℤ))) =
      ![6, 0, 6, 12, 24, 48, 66, 0, 66, 84, 96, 84, 66, 0, 66, 48, 24, 12, 6, 0, 6] := by
  simpa [dpTc_eq_cyclicTotalAscentCount (n := 6) (by decide)] using (by decide :
    (fun i : Fin 21 ↦ dpTc 6 (5 + (i.val : ℤ))) =
      ![6, 0, 6, 12, 24, 48, 66, 0, 66, 84, 96, 84, 66, 0, 66, 48, 24, 12, 6, 0, 6])
end Papers.arxiv_2609_28808
