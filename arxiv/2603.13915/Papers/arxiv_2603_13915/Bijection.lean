module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gargi Mukherjee, "Parity of parts and
   excludant statistics in partitions", arXiv:2603.13915v1, https://arxiv.org/abs/2603.13915.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13915.Defs

import PaperLib.Combinatorics.Young.BetaSet
import PaperLib.Combinatorics.Young.RowLens
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import TauCeti.Data.Fin.StrictAnti

/-!
# Combinatorial Proofs and Ballantine–Merca Staircase Bijection

Formalizes Section 3 (`\label{sec3}`) of `arXiv:2603.13915v1`: tail-count identities
`\label{Mod}`–`\label{Mod4}`, Euler's equivalence between $\mathcal{P}_{ed}(n)$ and $D^e_2(n)$,
and the Ballantine–Merca staircase-profile bijection proving Theorem `\label{rem2}`
($\sigma_{od}\mathrm{meex}(n) = 2 p_{ed}(n)$) with the worked example at $n = 16$. All proofs use
standard Lean axioms.
-/

public section

open Finset Multiset YoungDiagram

namespace Papers.arxiv_2603_13915

/-! ### 1. Tail-Count Identities (`\label{Mod}`–`\label{Mod4}`) -/

/-- The count $M^{od}_m(n)$ of partitions in $\mathcal{P}_{od}(n)$ with `moex p > m`. -/
def countMoexGt (n m : ℕ) : ℕ := ((oddDistinct n).filter fun p ↦ m < moex p).card
lemma countMoexGt_def (n m : ℕ) :
    countMoexGt n m = ((oddDistinct n).filter fun p ↦ m < moex p).card := by rfl

/-- The count $\overline{M}^{od}_m(n)$ of partitions in $\mathcal{P}_{od}(n)$ with
`meex p > m`. -/
def countMeexGt (n m : ℕ) : ℕ := ((oddDistinct n).filter fun p ↦ m < meex p).card
lemma countMeexGt_def (n m : ℕ) :
    countMeexGt n m = ((oddDistinct n).filter fun p ↦ m < meex p).card := by rfl

/-- Equation `\label{Mod}` at $m = 0$: $M^{od}_0(n) = p_{od}(n)$. -/
theorem countMoexGt_zero (n : ℕ) : countMoexGt n 0 = pOd n := by
  rw [countMoexGt_def, pOd_def]
  exact congrArg Finset.card (filter_true_of_mem fun p _ ↦ moex_pos p)

private def arithStair (a j : ℕ) : Multiset ℕ := (Finset.range j).val.map fun i ↦ 2 * i + a
private lemma mem_arithStair {a j x : ℕ} : x ∈ arithStair a j ↔ ∃ i < j, 2 * i + a = x := by
  simp [arithStair]
private lemma nodup_arithStair (a j : ℕ) : (arithStair a j).Nodup :=
  Multiset.Nodup.map (fun _ _ h ↦ by omega) (Finset.range j).nodup
private lemma sum_arithStair (a j : ℕ) (ha : 1 ≤ a) : (arithStair a j).sum = j * (j + a - 1) := by
  change ∑ i ∈ Finset.range j, (2 * i + a) = j * (j + a - 1)
  rw [sum_add_distrib, ← mul_sum, sum_range_id, sum_const, Finset.card_range, smul_eq_mul,
    Nat.mul_div_cancel' (Nat.even_mul_pred_self j).two_dvd]
  cases j with | zero => simp | succ k =>
    rw [Nat.add_sub_cancel, show k + 1 + a - 1 = k + a by omega]; ring
private lemma card_filter_sub_bij {n c : ℕ} {S : Multiset ℕ} {P : n.Partition → Prop}
    [DecidablePred P] {T : Finset (n - c).Partition} (hsum : S.sum = c)
    (hleS : ∀ p : n.Partition, P p → S ≤ p.parts) (hspos : ∀ x ∈ S, 0 < x)
    (hT : ∀ p ∈ (oddDistinct n).filter P, ∀ q : (n - c).Partition, q.parts = p.parts - S → q ∈ T)
    (hF : ∀ q ∈ T, ∀ p : n.Partition, p.parts = q.parts + S → p ∈ (oddDistinct n).filter P) :
    ((oddDistinct n).filter P).card = if c ≤ n then T.card else 0 := by
  split_ifs with hle
  · refine card_bij (fun p hp ↦ ⟨p.parts - S, fun hx ↦
        p.parts_pos (mem_of_le (Multiset.sub_le_self _ _) hx), by
      have hs := congrArg Multiset.sum (tsub_add_cancel_of_le (hleS p (Finset.mem_filter.mp hp).2))
      rw [sum_add, hsum, p.parts_sum] at hs; omega⟩) (fun p hp ↦ hT p hp _ rfl)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        ext1; rw [← Multiset.sub_add_cancel (hleS p₁ (Finset.mem_filter.mp hp₁).2),
          ← Multiset.sub_add_cancel (hleS p₂ (Finset.mem_filter.mp hp₂).2),
          show p₁.parts - S = p₂.parts - S from congrArg Nat.Partition.parts heq])
      fun q hq ↦ ⟨⟨q.parts + S, fun hx ↦ (mem_add.mp hx).elim q.parts_pos (hspos _),
        by rw [sum_add, q.parts_sum, hsum]; omega⟩, hF q hq _ rfl,
        by ext1; exact Multiset.add_sub_cancel_right⟩
  · rw [Finset.card_eq_zero, filter_eq_empty_iff]; intro p _ hp
    rcases Multiset.le_iff_exists_add.mp (hleS p hp) with ⟨t, ht⟩
    have hs := congrArg Multiset.sum ht; rw [p.parts_sum, sum_add, hsum] at hs; omega

/-- Equation `\label{Mod}`: removing $\{1, 3, \dots, 2j - 1\}$ (sum $j^2$) gives a bijection
between $\{p \in \mathcal{P}_{od}(n) \mid \mathrm{moex}(p) > 2j - 1\}$ and
$\mathcal{P}_{od}(n - j^2, 2j - 1)$. -/
theorem countMoexGt_two_mul_sub_one (n j : ℕ) (hj : 1 ≤ j) :
    countMoexGt n (2 * j - 1) = if j ^ 2 ≤ n then pOdFrom (n - j ^ 2) (2 * j - 1) else 0 := by
  rw [countMoexGt_def, pOdFrom_def]; refine card_filter_sub_bij (S := arithStair 1 j)
    (by rw [sum_arithStair 1 j le_rfl, Nat.add_sub_cancel]; ring)
    (fun p h ↦ (le_iff_subset (nodup_arithStair 1 j)).mpr fun _ hx ↦ by
      rcases mem_arithStair.mp hx with ⟨i, hi, rfl⟩
      exact (two_mul_sub_one_lt_moex_iff hj).mp h i hi)
    (fun _ hx ↦ by rcases mem_arithStair.mp hx with ⟨_, _, rfl⟩; omega) ?_ ?_
  · intro p hp q hqp
    have hp' := Finset.mem_filter.mp hp; rw [mem_oddDistinctFrom, mem_oddDistinct]
    refine ⟨fun i _ hi ↦ hqp ▸ (count_le_of_le i (Multiset.sub_le_self _ _)).trans
      (mem_oddDistinct_iff_forall.mp hp'.1 i hi), fun i hi ⟨m, hm⟩ ↦ ?_⟩
    by_contra; subst hm; rw [hqp] at hi
    have h1 := Multiset.count_pos.mpr (mem_arithStair (a := 1).mpr ⟨m, show m < j by omega, rfl⟩)
    have h2 := mem_oddDistinct_iff_forall.mp hp'.1 (2 * m + 1) ⟨m, rfl⟩
    have h3 := Multiset.count_pos.mpr hi; rw [count_sub] at h3; omega
  · intro q hq p hqp; have hq' := mem_oddDistinctFrom.mp hq
    rw [Finset.mem_filter, mem_oddDistinct_iff_forall, two_mul_sub_one_lt_moex_iff hj]
    refine ⟨fun i hi ↦ ?_, fun k hk ↦ hqp ▸ mem_add.mpr (Or.inr (mem_arithStair.mpr ⟨k, hk, rfl⟩))⟩
    rw [hqp, count_add]; by_cases hlt : i ≤ 2 * j - 1
    · rw [count_eq_zero_of_notMem (fun hm ↦ by have := hq'.2 i hm hi; omega), zero_add]
      exact nodup_iff_count_le_one.mp (nodup_arithStair 1 j) i
    · rw [count_eq_zero_of_notMem (s := arithStair 1 j) (fun hm ↦ by
        rcases mem_arithStair.mp hm with ⟨_, _, rfl⟩; omega), add_zero]
      exact mem_oddDistinct_iff_forall.mp hq'.1 i hi

/-- Equation `\label{Mod2}`: $\sigma_{od}\mathrm{moex}(n) = p_{od}(n) +
2 \sum_{j=1}^n M^{od}_{2j-1}(n)$. -/
theorem sigmaOdMoex_eq_sum_countMoexGt (n : ℕ) :
    sigmaOdMoex n = pOd n + 2 * ∑ j ∈ Finset.Icc 1 n, countMoexGt n (2 * j - 1) := by
  have hterm (p : n.Partition) :
      moex p = 1 + 2 * ∑ j ∈ Finset.Icc 1 n, if 2 * j - 1 < moex p then 1 else 0 := by
    rcases odd_moex p with ⟨k, hk⟩
    have hkn : k ≤ n := by
      rcases Nat.eq_zero_or_pos k with rfl | _; · exact Nat.zero_le n
      · have := Nat.Partition.le_of_mem_parts (mem_of_odd_lt_moex (p := p) (k := k - 1) (by omega))
        omega
    rw [← card_filter, show ((Finset.Icc 1 n).filter fun j ↦ 2 * j - 1 < moex p) = Finset.Icc 1 k
      by ext j; simp only [Finset.mem_filter, Finset.mem_Icc, hk]; omega, Nat.card_Icc]; omega
  rw [sigmaOdMoex_def, pOd_def]; simp_rw [countMoexGt_def, card_filter]
  rw [sum_congr rfl fun p _ ↦ hterm p, sum_add_distrib, sum_const, smul_eq_mul, mul_one,
    ← mul_sum, sum_comm]

/-- Equation `\label{Mod3}`: removing $\{2, 4, \dots, 2j\}$ (sum $j(j + 1)$) gives a bijection
between $\{p \in \mathcal{P}_{od}(n) \mid \mathrm{meex}(p) > 2j\}$ and
$\mathcal{P}_{od}(n - j(j + 1))$. -/
theorem countMeexGt_two_mul (n j : ℕ) :
    countMeexGt n (2 * j) = if j * (j + 1) ≤ n then pOd (n - j * (j + 1)) else 0 := by
  rw [countMeexGt_def, pOd_def]
  refine card_filter_sub_bij (S := arithStair 2 j) (by rw [sum_arithStair 2 j (by decide)]; rfl)
    (fun p h ↦ (le_iff_subset (nodup_arithStair 2 j)).mpr fun _ hx ↦ by
      rcases mem_arithStair.mp hx with ⟨i, hi, rfl⟩
      simpa [Nat.mul_add] using two_mul_lt_meex_iff.mp h i hi)
    (fun _ hx ↦ by rcases mem_arithStair.mp hx with ⟨_, _, rfl⟩; omega)
    (fun p hp q hqp ↦ mem_oddDistinct_iff_forall.mpr fun i hi ↦ hqp ▸
      (count_le_of_le i (Multiset.sub_le_self _ _)).trans
        (mem_oddDistinct_iff_forall.mp (Finset.mem_filter.mp hp).1 i hi)) ?_
  intro q hq p hqp; rw [Finset.mem_filter, mem_oddDistinct_iff_forall, two_mul_lt_meex_iff]
  refine ⟨fun i hi ↦ ?_, fun k hk ↦ hqp ▸ mem_add.mpr (Or.inr
    (mem_arithStair.mpr ⟨k, hk, by omega⟩))⟩
  rw [hqp, count_add, count_eq_zero_of_notMem (s := arithStair 2 j) (fun hm ↦ by
    rcases mem_arithStair.mp hm with ⟨_, _, rfl⟩; rcases hi with ⟨_, _⟩; omega), add_zero]
  exact mem_oddDistinct_iff_forall.mp hq i hi

/-- Equation `\label{Mod4}`: $\sigma_{od}\mathrm{meex}(n) =
2 \sum_{j=0}^n \overline{M}^{od}_{2j}(n)$. -/
theorem sigmaOdMeex_eq_two_mul_sum_countMeexGt (n : ℕ) :
    sigmaOdMeex n = 2 * ∑ j ∈ Finset.range (n + 1), countMeexGt n (2 * j) := by
  have hterm (p : n.Partition) :
      meex p = 2 * ∑ j ∈ Finset.range (n + 1), if 2 * j < meex p then 1 else 0 := by
    rcases even_meex p with ⟨m, hm⟩; have hm2 := two_le_meex p
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hkn : k ≤ n := by
      rcases Nat.eq_zero_or_pos k with rfl | _; · exact Nat.zero_le n
      · have := Nat.Partition.le_of_mem_parts
          (mem_of_pos_even_lt_meex (p := p) (k := k - 1) (by omega))
        omega
    rw [← card_filter, show ((Finset.range (n + 1)).filter fun j ↦ 2 * j < meex p) =
      Finset.range (k + 1) by ext j; simp only [Finset.mem_filter, Finset.mem_range, hm]; omega,
      Finset.card_range]; omega
  rw [sigmaOdMeex_def]; simp_rw [countMeexGt_def, card_filter]
  rw [sum_congr rfl fun p _ ↦ hterm p, ← mul_sum, sum_comm]

/-! ### 2. Two-Colored Even-Distinct Partitions $D^e_2(n)$ and Euler's Identity -/

/-- A two-colored partition of $n$ in $D^e_2(n)$: distinct positive odd parts (`oddParts`)
together with distinct positive even parts of color `0` (`evenZero`) and color `1` (`evenOne`),
summing to `n`. -/
@[ext]
structure TwoColoredEvenDistinct (n : ℕ) where
  /-- Distinct positive odd parts. -/ oddParts : Finset ℕ
  /-- Distinct positive even parts of color `0`. -/ evenZero : Finset ℕ
  /-- Distinct positive even parts of color `1`. -/ evenOne : Finset ℕ
  /-- Every element of `oddParts` is odd. -/ odd_mem : ∀ x ∈ oddParts, Odd x
  /-- Every element of `evenZero` is positive. -/ evenZero_pos : ∀ x ∈ evenZero, 0 < x
  /-- Every element of `evenZero` is even. -/ evenZero_even : ∀ x ∈ evenZero, Even x
  /-- Every element of `evenOne` is positive. -/ evenOne_pos : ∀ x ∈ evenOne, 0 < x
  /-- Every element of `evenOne` is even. -/ evenOne_even : ∀ x ∈ evenOne, Even x
  /-- Total sum of all three components equals `n`. -/
  sum_eq : (∑ x ∈ oddParts, x) + (∑ x ∈ evenZero, x) + (∑ x ∈ evenOne, x) = n
deriving DecidableEq

/-- Fintype instance for two-colored even-distinct partitions of `n`. -/
instance instFintypeTwoColoredEvenDistinct (n : ℕ) : Fintype (TwoColoredEvenDistinct n) :=
  let P := (Finset.Icc 1 n).powerset; let T := (P ×ˢ P ×ˢ P).filter fun t ↦
    (∀ x ∈ t.1, Odd x) ∧ (∀ x ∈ t.2.1, 0 < x ∧ Even x) ∧ (∀ x ∈ t.2.2, 0 < x ∧ Even x) ∧
      (∑ x ∈ t.1, x) + (∑ x ∈ t.2.1, x) + (∑ x ∈ t.2.2, x) = n
  Fintype.ofEquiv {t // t ∈ T}
    { toFun := fun t ↦ have h := (Finset.mem_filter.mp t.2).2
        ⟨t.1.1, t.1.2.1, t.1.2.2, h.1, fun x hx ↦ (h.2.1 x hx).1, fun x hx ↦ (h.2.1 x hx).2,
          fun x hx ↦ (h.2.2.1 x hx).1, fun x hx ↦ (h.2.2.1 x hx).2, h.2.2.2⟩
      invFun := fun c ↦ ⟨(c.oddParts, c.evenZero, c.evenOne), by
        have hsub (S : Finset ℕ) (hp : ∀ x ∈ S, 0 < x) (hl : ∑ x ∈ S, x ≤ n) : S ∈ P :=
          Finset.mem_powerset.mpr fun x hx ↦
            Finset.mem_Icc.mpr ⟨hp x hx, (single_le_sum (fun _ _ ↦ Nat.zero_le _) hx).trans hl⟩
        have hs := c.sum_eq
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub c.oddParts (fun x hx ↦ by
          rcases c.odd_mem x hx with ⟨_, rfl⟩; omega) (by omega), Finset.mem_product.mpr
          ⟨hsub c.evenZero c.evenZero_pos (by omega), hsub c.evenOne c.evenOne_pos (by omega)⟩⟩,
          c.odd_mem, fun x hx ↦ ⟨c.evenZero_pos x hx, c.evenZero_even x hx⟩,
          fun x hx ↦ ⟨c.evenOne_pos x hx, c.evenOne_even x hx⟩, hs⟩⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl, right_inv := fun c ↦ by cases c; rfl }

/-- Number $d^e_2(n) = |D^e_2(n)|$ of two-colored partitions of $n$ into distinct parts where
only even parts carry two colors. -/
def dTwoEven (n : ℕ) : ℕ := Fintype.card (TwoColoredEvenDistinct n)
lemma dTwoEven_def (n : ℕ) : dTwoEven n = Fintype.card (TwoColoredEvenDistinct n) := by rfl

private lemma sum_finset_val (S : Finset ℕ) : ∑ x ∈ S, x = S.val.sum := by simp [sum_val]
private lemma nodup_filter_parity {m : Multiset ℕ} {P : ℕ → Prop} [DecidablePred P]
    (h : ∀ i, P i → m.count i ≤ 1) : (m.filter P).Nodup :=
  nodup_iff_count_le_one.mpr fun i ↦ by
    rw [count_filter]; split_ifs with hi; exacts [h i hi, Nat.zero_le 1]
private lemma filter_add_disjoint_parity {P : ℕ → Prop} [DecidablePred P] {S : Finset ℕ}
    {m : Multiset ℕ} (hS : ∀ x ∈ S, P x) (hm : ∀ x ∈ m, ¬ P x) :
    ((S.val + m).filter P).toFinset = S ∧ (S.val + m).filter (¬ P ·) = m :=
  ⟨by ext x; rw [mem_toFinset, filter_add, Multiset.filter_eq_self.mpr hS,
        Multiset.filter_eq_nil.mpr hm, add_zero]; rfl,
   by rw [filter_add, Multiset.filter_eq_nil.mpr (fun x hx ↦ not_not.mpr (hS x hx)),
        Multiset.filter_eq_self.mpr hm, zero_add]⟩
private lemma sum_filter_toFinset {m : Multiset ℕ} {P : ℕ → Prop} [DecidablePred P]
    (h : (m.filter P).Nodup) : ∑ x ∈ (m.filter P).toFinset, x = (m.filter P).sum := by
  rw [sum_finset_val, toFinset_val, h.dedup]

/-- Euler's partition identity for even-distinct partitions: $p_{ed}(n) = d^e_2(n)$. -/
theorem pEd_eq_dTwoEven (n : ℕ) : pEd n = dTwoEven n := by
  let ES := ((Finset.Icc 1 n).powerset).filter fun E ↦ (∀ x ∈ E, Even x) ∧ ∑ x ∈ E, x ≤ n
  have hES (E : Finset ℕ) : E ∈ ES ↔ (∀ x ∈ E, 0 < x ∧ Even x) ∧ ∑ x ∈ E, x ≤ n := by
    simp only [ES, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff, Finset.mem_Icc]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun x hx ↦ ⟨(h1 hx).1, h2 x hx⟩, h3⟩, fun ⟨h1, h2⟩ ↦
      ⟨fun x hx ↦ ⟨(h1 x hx).1, (single_le_sum (fun _ _ ↦ Nat.zero_le _) hx).trans h2⟩,
        fun x hx ↦ (h1 x hx).2, h2⟩⟩
  have hsumP (p : n.Partition) : (p.parts.filter Even).sum + (p.parts.filter (¬ Even ·)).sum = n :=
    by rw [← sum_add, filter_add_not, p.parts_sum]
  rw [pEd_def, dTwoEven_def, ← card_univ,
    card_eq_sum_card_fiberwise (f := fun p : n.Partition ↦ (p.parts.filter Even).toFinset)
      (t := ES) fun p hp ↦ by
        have h1 := sum_filter_toFinset (nodup_filter_parity (mem_evenDistinct_iff_forall.mp hp))
        have := hsumP p
        exact (hES _).mpr ⟨fun _ hx ↦ let h := Multiset.mem_filter.mp (mem_toFinset.mp hx)
          ⟨p.parts_pos h.1, h.2⟩, by dsimp only; omega⟩,
    card_eq_sum_card_fiberwise (f := TwoColoredEvenDistinct.evenZero) (t := ES) fun c _ ↦
      (hES _).mpr ⟨fun x hx ↦ ⟨c.evenZero_pos x hx, c.evenZero_even x hx⟩,
        by have := c.sum_eq; omega⟩]
  refine sum_congr rfl fun E hE ↦ ?_; rcases (hES E).mp hE with ⟨hEv, hEle⟩
  calc _ = (Nat.Partition.odds (n - ∑ x ∈ E, x)).card :=
        card_bij (fun p hp ↦ ⟨p.parts.filter (¬ Even ·),
            fun hx ↦ p.parts_pos (Multiset.mem_filter.mp hx).1, by
              have h1 := sum_filter_toFinset (nodup_filter_parity
                (mem_evenDistinct_iff_forall.mp (Finset.mem_filter.mp hp).1))
              have := hsumP p; rw [(Finset.mem_filter.mp hp).2] at h1; omega⟩)
          (fun _ _ ↦ by simp [Nat.Partition.odds, Nat.Partition.restricted])
          (fun p₁ hp₁ p₂ hp₂ heq ↦ by
            have hd {p} (hp : p ∈ evenDistinct n) :
                (p.parts.filter Even).toFinset.val = p.parts.filter Even := by
              rw [toFinset_val, (nodup_filter_parity (mem_evenDistinct_iff_forall.mp hp)).dedup]
            ext1; rw [← filter_add_not Even p₁.parts, ← filter_add_not Even p₂.parts,
              show p₁.parts.filter (¬ Even ·) = p₂.parts.filter (¬ Even ·) from
                congrArg Nat.Partition.parts heq, ← hd (Finset.mem_filter.mp hp₁).1,
              ← hd (Finset.mem_filter.mp hp₂).1, (Finset.mem_filter.mp hp₁).2,
              (Finset.mem_filter.mp hp₂).2])
          fun q hq ↦ by
            have hqo : ∀ i ∈ q.parts, ¬ Even i := by
              simpa [Nat.Partition.odds, Nat.Partition.restricted] using hq
            have hf := filter_add_disjoint_parity (fun x hx ↦ (hEv x hx).2) hqo
            exact ⟨⟨E.val + q.parts, fun hx ↦ (mem_add.mp hx).elim (fun h ↦ (hEv _ h).1)
                q.parts_pos, by rw [sum_add, ← sum_finset_val, q.parts_sum]; omega⟩,
              Finset.mem_filter.mpr ⟨mem_evenDistinct_iff_forall.mpr fun i hi ↦ by
                change Multiset.count i (E.val + q.parts) ≤ 1
                rw [count_add, count_eq_zero_of_notMem (fun hm ↦ hqo i hm hi), add_zero]
                exact nodup_iff_count_le_one.mp E.nodup i, hf.1⟩, Nat.Partition.ext hf.2⟩
    _ = (Nat.Partition.distincts (n - ∑ x ∈ E, x)).card :=
        Nat.Partition.card_odds_eq_card_distincts _
    _ = _ := by
        symm
        have hun (D : Finset ℕ) : D.filter Odd ∪ D.filter Even = D := by
          ext x; simp only [Finset.mem_union, Finset.mem_filter, ← and_or_left]
          exact and_iff_left_of_imp fun _ ↦ (Nat.even_or_odd x).symm
        refine card_bij (fun c hc ↦ ⟨(c.oddParts ∪ c.evenOne).val, fun hx ↦
            (Finset.mem_union.mp hx).elim (fun h ↦ by rcases c.odd_mem _ h with ⟨_, rfl⟩; omega)
              (c.evenOne_pos _), by
            rw [← sum_finset_val, sum_union (disjoint_left.mpr fun x h1 h2 ↦
              (Nat.not_odd_iff_even.mpr (c.evenOne_even x h2)) (c.odd_mem x h1))]
            have := c.sum_eq; have := (Finset.mem_filter.mp hc).2; subst this; omega⟩)
          (fun c _ ↦ by simpa [Nat.Partition.distincts] using (c.oddParts ∪ c.evenOne).nodup)
          (fun c₁ hc₁ c₂ hc₂ heq ↦ by
            have hu : c₁.oddParts ∪ c₁.evenOne = c₂.oddParts ∪ c₂.evenOne :=
              Finset.val_injective (congrArg Nat.Partition.parts heq)
            have hpart (c : TwoColoredEvenDistinct n) : (c.oddParts ∪ c.evenOne).filter Odd =
                c.oddParts ∧ (c.oddParts ∪ c.evenOne).filter Even = c.evenOne :=
              ⟨by rw [Finset.filter_union, filter_true_of_mem c.odd_mem, filter_false_of_mem
                    fun x h ↦ Nat.not_odd_iff_even.mpr (c.evenOne_even x h), union_empty],
               by rw [Finset.filter_union, filter_false_of_mem
                    fun x h ↦ Nat.not_even_iff_odd.mpr (c.odd_mem x h),
                    filter_true_of_mem c.evenOne_even, empty_union]⟩
            exact TwoColoredEvenDistinct.ext (by rw [← (hpart c₁).1, hu, (hpart c₂).1])
              (by rw [(Finset.mem_filter.mp hc₁).2, (Finset.mem_filter.mp hc₂).2])
              (by rw [← (hpart c₁).2, hu, (hpart c₂).2]))
          fun q hq ↦ by
            have hnod : q.parts.Nodup := by simpa [Nat.Partition.distincts] using hq
            let D := q.parts.toFinset
            have hsumD : (∑ x ∈ D.filter Odd, x) + (∑ x ∈ D.filter Even, x) = n - ∑ x ∈ E, x := by
              rw [← sum_union (disjoint_filter.mpr fun _ _ ho he ↦ Nat.not_odd_iff_even.mpr he ho),
                hun D, sum_finset_val, toFinset_val, hnod.dedup, q.parts_sum]
            exact ⟨⟨D.filter Odd, E, D.filter Even, fun _ hx ↦ (Finset.mem_filter.mp hx).2,
              fun x hx ↦ (hEv x hx).1, fun x hx ↦ (hEv x hx).2,
              fun _ hx ↦ q.parts_pos (mem_toFinset.mp (Finset.mem_filter.mp hx).1),
              fun _ hx ↦ (Finset.mem_filter.mp hx).2, by omega⟩,
              Finset.mem_filter.mpr ⟨mem_univ _, rfl⟩, Nat.Partition.ext (by
                change (D.filter Odd ∪ D.filter Even).val = q.parts
                rw [hun D, toFinset_val, hnod.dedup])⟩

/-- Euler/Glaisher equivalence between $\mathcal{P}_{ed}(n)$ and $D^e_2(n)$. -/
noncomputable def evenDistinctEquivTwoColored (n : ℕ) :
    {p : n.Partition // p ∈ evenDistinct n} ≃ TwoColoredEvenDistinct n :=
  Fintype.equivOfCardEq (by rw [Fintype.card_coe, ← pEd_def, pEd_eq_dTwoEven, dTwoEven_def])

/-! ### 3. Ballantine–Merca Staircase-Profile Bijection and Theorem `\label{rem2}` -/

private def shiftedDurfee (k : ℕ) (μ : YoungDiagram) : ℕ :=
  ((Finset.range (μ.colLen 0)).filter fun r ↦ (r, k + r) ∈ μ).card
private lemma mem_shifted_diag_iff {k : ℕ} {μ : YoungDiagram} {r : ℕ} :
    (r, k + r) ∈ μ ↔ r < shiftedDurfee k μ := by
  let S := (Finset.range (μ.colLen 0)).filter fun i ↦ (i, k + i) ∈ μ
  have hS : S = Finset.range S.card := by
    by_contra hne; obtain ⟨b, hbS, hbnot⟩ := not_subset.mp fun hsub ↦
      hne (eq_of_subset_of_card_le hsub (by simp))
    rcases Finset.mem_filter.mp hbS with ⟨hbr, hbm⟩
    have hc := card_le_card (s := Finset.range (b + 1)) (t := S) fun a ha ↦
      have hab := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt hab (Finset.mem_range.mp hbr)),
        μ.up_left_mem hab (Nat.add_le_add_left hab k) hbm⟩
    rw [Finset.card_range] at hc; rw [Finset.mem_range] at hbnot; omega
  refine ⟨fun hr ↦ ?_,
    fun hr ↦ (Finset.mem_filter.mp (show r ∈ S by rwa [hS, Finset.mem_range])).2⟩
  have h1 : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le _) hr)), hr⟩
  rwa [hS, Finset.mem_range] at h1
private def stairLeft (k : ℕ) (μ : YoungDiagram) : Finset ℕ :=
  (Finset.range (k + shiftedDurfee k μ)).image fun j ↦ k + μ.colLen j - j
private def stairRightRaw (k : ℕ) (μ : YoungDiagram) : Finset ℕ :=
  (Finset.range (shiftedDurfee k μ)).image fun r ↦ μ.rowLen r - (k + r + 1)
private def stairRight (k : ℕ) (μ : YoungDiagram) : Finset ℕ := (stairRightRaw k μ).erase 0
private lemma lt_add_colLen {k : ℕ} {μ : YoungDiagram} {j : ℕ}
    (hj : j < k + shiftedDurfee k μ) : j < k + μ.colLen j := by
  by_cases hjk : j < k; · omega
  · have hm := mem_shifted_diag_iff.mpr (show j - k < shiftedDurfee k μ by omega)
    rw [show k + (j - k) = j by omega] at hm; have := mem_iff_lt_colLen.mp hm; omega
private lemma saL (k : ℕ) (μ : YoungDiagram) {j₁ j₂ : ℕ} (h12 : j₁ < j₂)
    (hj₂ : j₂ < k + shiftedDurfee k μ) : k + μ.colLen j₂ - j₂ < k + μ.colLen j₁ - j₁ := by
  have := lt_add_colLen hj₂; have := μ.colLen_anti j₁ j₂ h12.le; omega
private lemma saR (k : ℕ) (μ : YoungDiagram) {r₁ r₂ : ℕ} (h12 : r₁ < r₂)
    (hr₂ : r₂ < shiftedDurfee k μ) : μ.rowLen r₂ - (k + r₂ + 1) < μ.rowLen r₁ - (k + r₁ + 1) := by
  have := mem_iff_lt_rowLen.mp (mem_shifted_diag_iff.mpr hr₂)
  have := μ.rowLen_anti r₁ r₂ h12.le; omega
private lemma injOn_sa {n : ℕ} {f : ℕ → ℕ}
    (hf : ∀ {i j}, i < j → j < n → f j < f i) : Set.InjOn f (Finset.range n) :=
  fun i hi j hj h ↦ (lt_trichotomy i j).elim
    (fun hlt ↦ absurd h (hf hlt (Finset.mem_range.mp hj)).ne')
    fun h' ↦ h'.elim id fun hgt ↦ absurd h (hf hgt (Finset.mem_range.mp hi)).ne
private lemma betaDescElem_image_range {n : ℕ} {f : ℕ → ℕ}
    (hf : ∀ {i j}, i < j → j < n → f j < f i) (m : Fin ((Finset.range n).image f).card) :
    betaDescElem ((Finset.range n).image f) m = f m := by
  let S := (Finset.range n).image f
  have hc : S.card = n := by rw [card_image_of_injOn (injOn_sa hf), Finset.card_range]
  have hfun : (fun i : Fin S.card ↦ f (Fin.rev i)) = ⇑(S.orderEmbOfFin rfl) :=
    orderEmbOfFin_unique rfl (fun i ↦ mem_image.mpr
      ⟨(Fin.rev i : ℕ), Finset.mem_range.mpr (by have := (Fin.rev i).isLt; omega), rfl⟩)
      (fun i₁ _ hlt ↦ hf (Fin.rev_lt_rev.mpr hlt) (by have := (Fin.rev i₁).isLt; omega))
  have h := congrFun hfun (Fin.rev m); rw [Fin.rev_rev] at h; exact h.symm
private lemma card_stairLeft (k : ℕ) (μ : YoungDiagram) :
    (stairLeft k μ).card = k + shiftedDurfee k μ := by
  rw [stairLeft, card_image_of_injOn (injOn_sa (saL k μ)), Finset.card_range]
private lemma card_stairRightRaw (k : ℕ) (μ : YoungDiagram) :
    (stairRightRaw k μ).card = shiftedDurfee k μ := by
  rw [stairRightRaw, card_image_of_injOn (injOn_sa (saR k μ)), Finset.card_range]
private lemma card_stair_diff (k : ℕ) (μ : YoungDiagram) :
    (stairLeft k μ).card = k + (stairRight k μ).card ∨
      (stairLeft k μ).card = k + (stairRight k μ).card + 1 := by
  rw [card_stairLeft, stairRight]; by_cases h0 : 0 ∈ stairRightRaw k μ
  · right; have h1 := card_erase_of_mem h0
    have h2 := Finset.card_pos.mpr ⟨0, h0⟩; rw [card_stairRightRaw] at h1 h2; omega
  · left; rw [erase_eq_of_notMem h0, card_stairRightRaw]
private lemma sum_stairLeft_add_sum_stairRight (k : ℕ) (μ : YoungDiagram) :
    (∑ a ∈ stairLeft k μ, a) + (∑ b ∈ stairRight k μ, b) = k * (k + 1) / 2 + μ.card := by
  set t := shiftedDurfee k μ
  rw [stairLeft, sum_image (injOn_sa (saL k μ)), stairRight,
    sum_erase (f := fun b ↦ b) (a := 0) _ rfl, stairRightRaw, sum_image (injOn_sa (saR k μ))]
  set μL := μ.cells.filter fun c ↦ c.2 ≤ k + c.1
  set μR := μ.cells.filter fun c ↦ ¬ (c.2 ≤ k + c.1)
  have hsplit : μL.card + μR.card = μ.card := card_filter_add_card_filter_not _
  have hμR : μR.card = ∑ r ∈ Finset.range t, (μ.rowLen r - (k + r + 1)) := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.range t) fun c hc ↦
      Finset.mem_range.mpr (mem_shifted_diag_iff.mp (μ.up_left_mem le_rfl
        (by have := (Finset.mem_filter.mp hc).2; omega) (Finset.mem_filter.mp hc).1))]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [show μR.filter (fun c ↦ c.1 = r) = {r} ×ˢ Finset.Ico (k + r + 1) (μ.rowLen r) by
      ext ⟨i, j⟩; simp only [μR, Finset.mem_filter, mem_cells, Finset.mem_product,
        Finset.mem_singleton, Finset.mem_Ico, mem_iff_lt_rowLen]
      exact ⟨fun ⟨⟨h1, _⟩, hr⟩ ↦ ⟨hr, by omega, hr ▸ h1⟩,
        fun ⟨hr, _, h2⟩ ↦ ⟨⟨hr.symm ▸ h2, by omega⟩, hr⟩⟩,
      Finset.card_product, Finset.card_singleton, one_mul, Nat.card_Ico]
  have hμL : μL.card = ∑ j ∈ Finset.range (k + t), (μ.colLen j - (j - k)) := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.range (k + t)) fun c hc ↦ by
      rcases Finset.mem_filter.mp hc with ⟨hm, _⟩; rw [Finset.mem_coe, Finset.mem_range]
      by_cases hjk : c.2 < k; · omega
      · have := mem_shifted_diag_iff.mp (show (c.2 - k, k + (c.2 - k)) ∈ μ by
          rw [show k + (c.2 - k) = c.2 by omega]; exact μ.up_left_mem (by omega) le_rfl hm); omega]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [show μL.filter (fun c ↦ c.2 = j) = Finset.Ico (j - k) (μ.colLen j) ×ˢ {j} by
      ext ⟨i, j'⟩; simp only [μL, Finset.mem_filter, mem_cells, Finset.mem_product,
        Finset.mem_singleton, Finset.mem_Ico, mem_iff_lt_colLen]
      exact ⟨fun ⟨⟨h1, _⟩, hj⟩ ↦ ⟨⟨by omega, hj ▸ h1⟩, hj⟩,
        fun ⟨⟨_, h2⟩, hj⟩ ↦ ⟨⟨hj.symm ▸ h2, by omega⟩, hj⟩⟩,
      Finset.card_product, Finset.card_singleton, mul_one, Nat.card_Ico]
  have htri : ∑ j ∈ Finset.range (k + t), (k - j) = k * (k + 1) / 2 := by
    rw [← sum_subset (range_subset_range.mpr (Nat.le_add_right k t))
      (fun j _ hj ↦ by rw [Finset.mem_range] at hj; omega),
      show (∑ j ∈ Finset.range k, (k - j)) = ∑ j ∈ Finset.range k, (k - 1 - j + 1) from
        sum_congr rfl fun j hj ↦ by rw [Finset.mem_range] at hj; omega,
      sum_range_reflect (fun i ↦ i + 1) k, ← Nat.add_zero (∑ i ∈ Finset.range k, (i + 1)),
      ← sum_range_succ' (fun i ↦ i) k, sum_range_id, Nat.add_sub_cancel, Nat.mul_comm]
  rw [← hsplit, ← Nat.add_assoc, ← htri, hμL, ← sum_add_distrib, hμR]
  exact congrArg (· + _) (sum_congr rfl fun j _ ↦ by omega)
private lemma antitone_rectRowFn (k t : ℕ) (L R : YoungDiagram) (hL : L.colLen 0 ≤ k + t) :
    Antitone (fun i : Fin (t + L.rowLen 0) ↦
      if (i : ℕ) < t then (k + t) + R.rowLen i else L.colLen ((i : ℕ) - t)) := fun i₁ i₂ h12 ↦ by
  dsimp only; split_ifs
  · exact Nat.add_le_add_left (R.rowLen_anti _ _ h12) _
  · omega
  · exact (L.colLen_anti 0 _ (Nat.zero_le _)).trans (hL.trans (Nat.le_add_right _ _))
  · exact L.colLen_anti _ _ (Nat.sub_le_sub_right h12 t)
private def ofRectDecomp (k t : ℕ) (L R : YoungDiagram) (hL : L.colLen 0 ≤ k + t) :
    YoungDiagram := ofRowLensFin _ (antitone_rectRowFn k t L R hL)
private lemma rowLen_ofRectDecomp (k t : ℕ) (L R : YoungDiagram) (hL : L.colLen 0 ≤ k + t)
    (i : ℕ) : (ofRectDecomp k t L R hL).rowLen i =
      if i < t then (k + t) + R.rowLen i else L.colLen (i - t) := by
  by_cases hi : i < t + L.rowLen 0
  · exact rowLen_ofRowLensFin _ (antitone_rectRowFn k t L R hL) ⟨i, hi⟩
  · rw [ofRectDecomp, rowLen_ofRowLensFin_eq_zero_of_le _ (antitone_rectRowFn k t L R hL)
      (Nat.not_lt.mp hi), ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    symm; by_contra hne
    have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne)); omega
private lemma eq_of_lt_iff {a b : ℕ} (h : ∀ x, x < a ↔ x < b) : a = b :=
  le_antisymm (not_lt.mp fun hgt ↦ lt_irrefl _ ((h _).mp hgt))
    (not_lt.mp fun hlt ↦ lt_irrefl _ ((h _).mpr hlt))
private lemma shiftedDurfee_ofRectDecomp (k t : ℕ) (L R : YoungDiagram)
    (hL : L.colLen 0 ≤ k + t) : shiftedDurfee k (ofRectDecomp k t L R hL) = t :=
  eq_of_lt_iff fun r ↦ by
    rw [← mem_shifted_diag_iff, mem_iff_lt_rowLen, rowLen_ofRectDecomp]; split_ifs with hrt
    · exact iff_of_true (by omega) hrt
    · have := (L.colLen_anti 0 (r - t) (Nat.zero_le _)).trans hL; exact iff_of_false (by omega) hrt
private lemma colLen_ofRectDecomp_lt (k t : ℕ) (L R : YoungDiagram) (hL : L.colLen 0 ≤ k + t)
    {j : ℕ} (hj : j < k + t) : (ofRectDecomp k t L R hL).colLen j = t + L.rowLen j :=
  eq_of_lt_iff fun i ↦ by
    rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen, rowLen_ofRectDecomp]; split_ifs with hit
    · exact iff_of_true (by omega) (by omega)
    · rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen]; omega
private lemma antitone_betaSub (A : Finset ℕ) (hA : ∀ x ∈ A, 0 < x) :
    Antitone (fun j : Fin A.card ↦ betaDescElem A j - (A.card - (j : ℕ))) := by
  intro j₁ j₂ hj; have := (strictAnti_betaDescElem A).add_sub_le_nat hj
  have hp := lt_betaDescElem_of_pos hA j₂
  have := j₁.isLt; have := j₂.isLt; dsimp only at hp ⊢; omega
private def ofStaircase (k : ℕ) (A B : Finset ℕ) (hA : ∀ x ∈ A, 0 < x) : YoungDiagram :=
  ofRectDecomp k (A.card - k) (ofRowLensFin _ (antitone_betaSub A hA))
    (ofBetaSet (if A.card = k + B.card then B else insert 0 B))
    (by have := colLen_zero_ofRowLensFin_le _ (antitone_betaSub A hA); omega)
private lemma stair_ofStaircase (k : ℕ) (A B : Finset ℕ) (hA : ∀ x ∈ A, 0 < x)
    (hB : ∀ x ∈ B, 0 < x) (hcard : A.card = k + B.card ∨ A.card = k + B.card + 1) :
    stairLeft k (ofStaircase k A B hA) = A ∧ stairRight k (ofStaircase k A B hA) = B := by
  have hsd : shiftedDurfee k (ofStaircase k A B hA) = A.card - k :=
    shiftedDurfee_ofRectDecomp _ _ _ _ _
  refine ⟨eq_of_subset_of_card_le (fun a ha ↦ ?_) (by rw [card_stairLeft, hsd]; omega), ?_⟩
  · rcases mem_image.mp ha with ⟨j, hj, rfl⟩
    rw [Finset.mem_range, hsd] at hj; have hjA : j < A.card := by omega
    simp only [ofStaircase]
    rw [colLen_ofRectDecomp_lt _ _ _ _ _ (by omega), rowLen_ofRowLensFin _ _ ⟨j, hjA⟩]
    have hp := lt_betaDescElem_of_pos hA ⟨j, hjA⟩; dsimp only at hp ⊢
    rw [show k + (A.card - k + (betaDescElem A ⟨j, hjA⟩ - (A.card - j))) - j =
        betaDescElem A ⟨j, hjA⟩ by omega]
    exact betaDescElem_mem A ⟨j, hjA⟩
  · let B₀ := if A.card = k + B.card then B else insert 0 B
    have h0B : 0 ∉ B := fun h ↦ Nat.lt_irrefl 0 (hB 0 h)
    have hBc : B₀.card = A.card - k := by
      dsimp only [B₀]; split_ifs; · omega
      · rw [card_insert_of_notMem h0B]; omega
    have hraw : stairRightRaw k (ofStaircase k A B hA) = B₀ := by
      refine eq_of_subset_of_card_le (fun b hb ↦ ?_) (by rw [card_stairRightRaw, hsd, hBc])
      rcases mem_image.mp hb with ⟨r, hr, rfl⟩
      rw [Finset.mem_range, hsd] at hr; have hr' : r < B₀.card := by omega
      change (ofRectDecomp k (A.card - k) _ (ofBetaSet B₀) _).rowLen r - (k + r + 1) ∈ B₀
      rw [rowLen_ofRectDecomp]; simp only [hr, ↓reduceIte, rowLen_ofBetaSet_lt B₀ hr']
      have hle := le_betaDescElem B₀ ⟨r, hr'⟩; dsimp only at hle
      rw [show k + (A.card - k) + (betaDescElem B₀ ⟨r, hr'⟩ - (B₀.card - 1 - r)) -
          (k + r + 1) = betaDescElem B₀ ⟨r, hr'⟩ by omega]
      exact betaDescElem_mem B₀ ⟨r, hr'⟩
    rw [stairRight, hraw]; dsimp only [B₀]
    split_ifs <;> [exact erase_eq_of_notMem h0B; exact erase_insert h0B]
private lemma ofStaircase_stair (k : ℕ) (μ : YoungDiagram) :
    ofStaircase k (stairLeft k μ) (stairRight k μ)
      (fun _ ha ↦ by rcases mem_image.mp ha with ⟨j, hj, rfl⟩
                     have := lt_add_colLen (Finset.mem_range.mp hj); omega) = μ := by
  have hAc := card_stairLeft k μ; have hRc := card_stairRightRaw k μ
  have hB₀ : (if (stairLeft k μ).card = k + (stairRight k μ).card then stairRight k μ
      else insert 0 (stairRight k μ)) = stairRightRaw k μ := by
    split_ifs with h
    · refine erase_eq_of_notMem fun h0 ↦ ?_
      have := card_erase_of_mem h0; have := Finset.card_pos.mpr ⟨0, h0⟩; rw [stairRight] at h; omega
    · refine insert_erase (by_contra fun hnot ↦ h ?_)
      rw [stairRight, erase_eq_of_notMem hnot]; omega
  refine YoungDiagram.ext (Finset.ext fun ⟨i, j⟩ ↦ ?_); simp only [mem_cells]
  by_cases hi : i < shiftedDurfee k μ
  · have hi' : i < (stairRightRaw k μ).card := by omega
    have hbR : betaDescElem (stairRightRaw k μ) ⟨i, hi'⟩ = μ.rowLen i - (k + i + 1) :=
      betaDescElem_image_range (saR k μ) ⟨i, hi'⟩
    rw [mem_iff_lt_rowLen, mem_iff_lt_rowLen, ofStaircase, rowLen_ofRectDecomp,
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, hB₀, rowLen_ofBetaSet_lt _ hi', hbR]
    have := mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.le_sub_one_of_lt hi) le_rfl
      (mem_shifted_diag_iff.mpr (Nat.sub_lt (by omega) Nat.one_pos)))
    rw [show k + ((stairLeft k μ).card - k) +
        (μ.rowLen i - (k + i + 1) - ((stairRightRaw k μ).card - 1 - i)) = μ.rowLen i by omega]
  · by_cases hj : j < k + shiftedDurfee k μ
    · have hjA : j < (stairLeft k μ).card := by omega
      have hbL : betaDescElem (stairLeft k μ) ⟨j, hjA⟩ = k + μ.colLen j - j :=
        betaDescElem_image_range (saL k μ) ⟨j, hjA⟩
      rw [mem_iff_lt_colLen, mem_iff_lt_colLen, ofStaircase, colLen_ofRectDecomp_lt _ _ _ _ _
        (by omega), rowLen_ofRowLensFin _ _ ⟨j, hjA⟩, hbL]
      have hcg : shiftedDurfee k μ ≤ μ.colLen j := by
        by_cases ht : shiftedDurfee k μ = 0; · omega
        · have := mem_iff_lt_colLen.mp (show (shiftedDurfee k μ - 1, j) ∈ μ from
            μ.up_left_mem le_rfl (by omega)
              (mem_shifted_diag_iff.mpr (Nat.sub_lt (Nat.pos_of_ne_zero ht) Nat.one_pos)))
          omega
      dsimp only; rw [show ((stairLeft k μ).card - k) +
        (k + μ.colLen j - j - ((stairLeft k μ).card - j)) = μ.colLen j by omega]
    · refine iff_of_false ?_ (fun hm ↦ lt_irrefl (shiftedDurfee k μ)
        (mem_shifted_diag_iff.mp (μ.up_left_mem (by omega) (by omega) hm)))
      rw [mem_iff_lt_rowLen, ofStaircase, rowLen_ofRectDecomp,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      exact not_lt_of_ge (((ofRowLensFin _ _).colLen_anti 0 _ (Nat.zero_le _)).trans
        ((colLen_zero_ofRowLensFin_le _ _).trans (by omega)))
private abbrev PartSigma (f : ℕ → ℕ) (M : ℕ) := Σ k : {k : ℕ // f k ≤ M}, (M - f k.1).Partition
private abbrev CorePairs (M : ℕ) :=
  {ab : Finset ℕ × Finset ℕ // (∀ x ∈ ab.1, 0 < x) ∧ (∀ x ∈ ab.2, 0 < x) ∧
    (∑ x ∈ ab.1, x) + (∑ x ∈ ab.2, x) = M}
private lemma sigma_part_ext {M : ℕ} {f : ℕ → ℕ} {s₁ s₂ : PartSigma f M}
    (hk : s₁.1.1 = s₂.1.1) (hp : s₁.2.parts = s₂.2.parts) : s₁ = s₂ := by
  rcases s₁ with ⟨⟨k₁, h₁⟩, p₁⟩; rcases s₂ with ⟨⟨k₂, h₂⟩, p₂⟩; dsimp only at hk hp; subst hk
  exact congrArg (Sigma.mk (⟨k₁, h₁⟩ : {k : ℕ // f k ≤ M})) (Nat.Partition.ext hp)
private lemma heq_partSigma {m₁ m₂ : ℕ} (he : m₁ = m₂)
    {s₁ : PartSigma (fun k ↦ k * (k + 1) / 2) m₁} {s₂ : PartSigma (fun k ↦ k * (k + 1) / 2) m₂}
    (hk : s₁.1.1 = s₂.1.1) (hp : s₁.2.parts = s₂.2.parts) : HEq s₁ s₂ := by
  subst he; exact heq_of_eq (sigma_part_ext hk hp)
private def staircaseCoreFwd (M : ℕ) (s : PartSigma (fun k ↦ k * (k + 1) / 2) M) : CorePairs M :=
  let L := stairLeft s.1.1 (ofPartition s.2); let R := stairRight s.1.1 (ofPartition s.2)
  have hsum : (∑ a ∈ L, a) + (∑ b ∈ R, b) = M := by
    have h1 := sum_stairLeft_add_sum_stairRight s.1.1 (ofPartition s.2)
    rw [card_ofPartition] at h1; have := s.1.2; dsimp only [L, R] at *; omega
  have hL : ∀ x ∈ L, 0 < x := fun _ ha ↦ by
    rcases mem_image.mp ha with ⟨j, hj, rfl⟩; have := lt_add_colLen (Finset.mem_range.mp hj); omega
  have hR : ∀ x ∈ R, 0 < x := fun _ h ↦ Nat.pos_of_ne_zero (ne_of_mem_erase h)
  if Even s.1.1 then ⟨(L, R), hL, hR, hsum⟩ else ⟨(R, L), hR, hL, by dsimp only; omega⟩
private def staircaseInvB (M k : ℕ) (A B : Finset ℕ) (hA : ∀ x ∈ A, 0 < x)
    (hB : ∀ x ∈ B, 0 < x) (hc : A.card = k + B.card ∨ A.card = k + B.card + 1)
    (hs : (∑ x ∈ A, x) + (∑ x ∈ B, x) = M) : PartSigma (fun j ↦ j * (j + 1) / 2) M :=
  have h : k * (k + 1) / 2 + (ofStaircase k A B hA).card = M := by
    have h0 := sum_stairLeft_add_sum_stairRight k (ofStaircase k A B hA)
    have hlr := stair_ofStaircase k A B hA hB hc; rw [hlr.1, hlr.2] at h0; omega
  ⟨⟨k, by dsimp only; omega⟩, (ofStaircase k A B hA).toPartition (by dsimp only; omega)⟩
private def staircaseCoreInv (M : ℕ) (ab : CorePairs M) :
    PartSigma (fun k ↦ k * (k + 1) / 2) M :=
  if hle : ab.1.2.card ≤ ab.1.1.card then
    staircaseInvB M (if Even (ab.1.1.card - ab.1.2.card) then ab.1.1.card - ab.1.2.card
      else ab.1.1.card - ab.1.2.card - 1) ab.1.1 ab.1.2 ab.2.1 ab.2.2.1
      (by split_ifs <;> omega) ab.2.2.2
  else
    staircaseInvB M (if Odd (ab.1.2.card - ab.1.1.card) then ab.1.2.card - ab.1.1.card
      else ab.1.2.card - ab.1.1.card - 1) ab.1.2 ab.1.1 ab.2.2.1 ab.2.1
      (by split_ifs <;> omega) (by have := ab.2.2.2; omega)

/-- Core Ballantine–Merca staircase-profile bijection on ordinary partitions of
`M - k * (k + 1) / 2` and pairs `(D₀, D₁)` of finite sets of positive integers summing to `M`. -/
def staircaseCoreEquiv (M : ℕ) :
    (Σ k : {k : ℕ // k * (k + 1) / 2 ≤ M}, (M - k.1 * (k.1 + 1) / 2).Partition) ≃
      {ab : Finset ℕ × Finset ℕ // (∀ x ∈ ab.1, 0 < x) ∧ (∀ x ∈ ab.2, 0 < x) ∧
        (∑ x ∈ ab.1, x) + (∑ x ∈ ab.2, x) = M} where
  toFun := staircaseCoreFwd M; invFun := staircaseCoreInv M; left_inv := fun ⟨⟨k, hk⟩, p⟩ ↦ by
    set μ := ofPartition p; set x := staircaseCoreFwd M ⟨⟨k, hk⟩, p⟩
    have hd := card_stair_diff k μ; set d := (stairLeft k μ).card - (stairRight k μ).card
    have hck {P : ℕ → Prop} [DecidablePred P] (hP : P k) (hPn : ¬ P (k + 1)) :
        (if P d then d else d - 1) = k := by
      rcases hd with h | h <;> [rw [show d = k by omega]; rw [show d = k + 1 by omega]] <;>
        simp [hP, hPn]
    have hinv {k' A B hA hB hc hs} (hk' : k' = k) (hAe : A = stairLeft k μ)
        (hBe : B = stairRight k μ) : staircaseInvB M k' A B hA hB hc hs = ⟨⟨k, hk⟩, p⟩ := by
      refine sigma_part_ext hk' ?_; dsimp only [staircaseInvB, toPartition]
      subst hk'; subst hAe; subst hBe; simp [ofStaircase_stair, μ]
    by_cases hev : Even k
    · have hf : x.1 = (stairLeft k μ, stairRight k μ) := by simp [x, staircaseCoreFwd, hev, μ]
      have hle : x.1.2.card ≤ x.1.1.card := by rw [hf]; dsimp only; omega
      rw [staircaseCoreInv]; simp only [hle, ↓reduceDIte]
      refine hinv ?_ (congrArg Prod.fst hf) (congrArg Prod.snd hf)
      rw [hf]; exact hck hev (by rcases hev with ⟨_, rfl⟩; intro ⟨_, _⟩; omega)
    · have hodd := Nat.not_even_iff_odd.mp hev
      have : 1 ≤ k := by rcases hodd with ⟨_, rfl⟩; omega
      have hf : x.1 = (stairRight k μ, stairLeft k μ) := by simp [x, staircaseCoreFwd, hev, μ]
      have hgt : ¬ (x.1.2.card ≤ x.1.1.card) := by rw [hf]; dsimp only; omega
      rw [staircaseCoreInv]; simp only [hgt, ↓reduceDIte]
      refine hinv ?_ (congrArg Prod.snd hf) (congrArg Prod.fst hf)
      rw [hf]; exact hck hodd (by rcases hodd with ⟨_, rfl⟩; intro ⟨_, _⟩; omega)
  right_inv := fun ⟨⟨D0, D1⟩, h0, h1, hsum⟩ ↦ by
    have hfb (k A B hA hB hc hs) : (staircaseCoreFwd M (staircaseInvB M k A B hA hB hc hs)).1 =
        if Even k then (A, B) else (B, A) := by
      have hlr := stair_ofStaircase k A B hA hB hc
      simp only [staircaseCoreFwd, staircaseInvB, ofPartition_toPartition, hlr.1, hlr.2]
      split_ifs <;> rfl
    apply Subtype.ext; rw [staircaseCoreInv]; by_cases hle : D1.card ≤ D0.card
    · simp only [hle, ↓reduceDIte, hfb]
      have hev : Even (if Even (D0.card - D1.card) then D0.card - D1.card
          else D0.card - D1.card - 1) := by
        split_ifs with h; · exact h
        · rcases Nat.not_even_iff_odd.mp h with ⟨r, _⟩; exact ⟨r, by omega⟩
      simp [hev]
    · simp only [hle, ↓reduceDIte, hfb]
      have hnev : ¬ Even (if Odd (D1.card - D0.card) then D1.card - D0.card
          else D1.card - D0.card - 1) := by
        rw [Nat.not_even_iff_odd]; split_ifs with h; · exact h
        · rcases Nat.not_odd_iff_even.mp h with ⟨r, _⟩; exact ⟨r - 1, by omega⟩
      simp [hnev]

private def oddDistinctHalfEquiv (n : ℕ) :
    (Σ k : {k : ℕ // k * (k + 1) ≤ n}, oddDistinct (n - k.1 * (k.1 + 1))) ≃
      Σ O : {O : Finset ℕ // (∀ x ∈ O, Odd x) ∧ ∑ x ∈ O, x ≤ n ∧ Even (n - ∑ x ∈ O, x)},
        PartSigma (fun k ↦ k * (k + 1) / 2) ((n - ∑ x ∈ O.1, x) / 2) where
  toFun := fun ⟨⟨k, hk⟩, ⟨p, hp⟩⟩ ↦
    let O := (p.parts.filter Odd).toFinset; let ev := p.parts.filter (¬ Odd ·)
    have hOs : ∑ x ∈ O, x = (p.parts.filter Odd).sum :=
      sum_filter_toFinset (nodup_filter_parity (mem_oddDistinct_iff_forall.mp hp))
    have hsp : (p.parts.filter Odd).sum + ev.sum = n - k * (k + 1) := by
      rw [← sum_add, filter_add_not, p.parts_sum]
    have hev : ∀ x ∈ ev, Even x := fun _ hx ↦
      Nat.not_odd_iff_even.mp (Multiset.mem_filter.mp hx).2
    have hEs : Even ev.sum :=
      even_iff_two_dvd.mpr (dvd_sum fun _ hx ↦ even_iff_two_dvd.mp (hev _ hx))
    have hke := Nat.even_mul_succ_self k
    ⟨⟨O, fun _ hx ↦ (Multiset.mem_filter.mp (mem_toFinset.mp hx)).2, by omega,
      by rcases hEs with ⟨r, _⟩; rcases hke with ⟨s, _⟩; exact ⟨r + s, by omega⟩⟩,
     ⟨⟨k, by rcases hke with ⟨_, _⟩; rcases hEs with ⟨_, _⟩; dsimp only; omega⟩,
      ⟨ev.map (· / 2), fun hx ↦ by
        rcases mem_map.mp hx with ⟨a, ha, rfl⟩
        have := p.parts_pos (Multiset.mem_filter.mp ha).1; rcases hev a ha with ⟨_, rfl⟩; omega,
        by have h2 : 2 * (ev.map (· / 2)).sum = ev.sum := by
            rw [← sum_map_mul_left]; exact congrArg Multiset.sum
              ((map_congr rfl fun x hx ↦ by rcases hev x hx with ⟨_, rfl⟩; dsimp; omega).trans
                (map_id ev))
           rcases hke with ⟨_, _⟩; rcases hEs with ⟨_, _⟩; dsimp only; omega⟩⟩⟩
  invFun := fun ⟨⟨O, hOo, hOl, hOe⟩, ⟨⟨k, hkM⟩, q⟩⟩ ↦
    have hke := Nat.even_mul_succ_self k
    have hM2 : 2 * ((n - ∑ x ∈ O, x) / 2) = n - ∑ x ∈ O, x := by rcases hOe with ⟨_, _⟩; omega
    ⟨⟨k, by rcases hke with ⟨_, _⟩; dsimp only at hkM; omega⟩,
      ⟨⟨O.val + q.parts.map (2 * ·), fun hx ↦ (mem_add.mp hx).elim
          (fun h ↦ by rcases hOo _ h with ⟨_, rfl⟩; omega) fun h ↦ by
            rcases mem_map.mp h with ⟨a, ha, rfl⟩; have := q.parts_pos ha; omega, by
          rw [sum_add, ← sum_finset_val, sum_map_mul_left]
          simp only [map_id', q.parts_sum]; rcases hke with ⟨_, _⟩; dsimp only at hkM ⊢; omega⟩,
        mem_oddDistinct_iff_forall.mpr fun i hi ↦ by
          change Multiset.count i (O.val + q.parts.map (2 * ·)) ≤ 1
          rw [count_add, count_eq_zero_of_notMem (s := q.parts.map (2 * ·)) (fun hm ↦ by
            rcases mem_map.mp hm with ⟨_, _, rfl⟩; rcases hi with ⟨_, _⟩; omega), add_zero]
          exact nodup_iff_count_le_one.mp O.nodup i⟩⟩
  left_inv := fun ⟨⟨k, hk⟩, ⟨p, hp⟩⟩ ↦
    Sigma.ext rfl (heq_of_eq (Subtype.ext (Nat.Partition.ext (by
      change (p.parts.filter Odd).toFinset.val +
        Multiset.map (2 * ·) ((p.parts.filter (¬ Odd ·)).map (· / 2)) = p.parts
      rw [toFinset_val, (nodup_filter_parity (mem_oddDistinct_iff_forall.mp hp)).dedup,
        Multiset.map_map, (map_congr rfl fun x hx ↦ by
          rcases Nat.not_odd_iff_even.mp (Multiset.mem_filter.mp hx).2 with ⟨_, rfl⟩; dsimp; omega
          : _ = Multiset.map id _), map_id, filter_add_not]))))
  right_inv := fun ⟨⟨O, hOo, hOl, hOe⟩, ⟨⟨k, hkM⟩, q⟩⟩ ↦ by
    have h := filter_add_disjoint_parity (P := Odd) (m := q.parts.map (2 * ·)) hOo fun _ hx ↦ by
      rcases mem_map.mp hx with ⟨a, _, rfl⟩; exact Nat.not_odd_iff_even.mpr ⟨a, by omega⟩
    have hm : ((O.val + q.parts.map (2 * ·)).filter (¬ Odd ·)).map (· / 2) = q.parts := by
      rw [h.2, Multiset.map_map]; exact (map_congr rfl fun a _ ↦ by dsimp; omega).trans (map_id _)
    exact Sigma.ext (Subtype.ext h.1)
      (heq_partSigma (congrArg (fun S ↦ (n - ∑ x ∈ S, x) / 2) h.1) rfl hm)

/-- Ballantine–Merca bijection $\phi : \bigsqcup_{k \ge 0} \mathcal{P}_{od}(n - k(k+1)) \to
D^e_2(n)$ lifting `staircaseCoreEquiv` to even parts while fixing odd parts. -/
noncomputable def ballantineMercaEquiv (n : ℕ) :
    (Σ k : {k : ℕ // k * (k + 1) ≤ n}, oddDistinct (n - k.1 * (k.1 + 1))) ≃
      TwoColoredEvenDistinct n :=
  let OddS := {O : Finset ℕ // (∀ x ∈ O, Odd x) ∧ ∑ x ∈ O, x ≤ n ∧ Even (n - ∑ x ∈ O, x)}
  have hsum2 {S : Finset ℕ} (hS : ∀ x ∈ S, Even x) : 2 * ∑ x ∈ S.image (· / 2), x = ∑ x ∈ S, x := by
    rw [sum_image (fun a ha b hb h ↦ by
      rcases hS a ha with ⟨_, rfl⟩; rcases hS b hb with ⟨_, rfl⟩; omega), mul_sum]
    exact sum_congr rfl fun x hx ↦ by rcases hS x hx with ⟨_, rfl⟩; omega
  have himg {S : Finset ℕ} {f g : ℕ → ℕ} (h : ∀ x ∈ S, g (f x) = x) :
      (S.image f).image g = S := by rw [image_image]; exact (image_congr h).trans image_id
  have himP {S : Finset ℕ} {f : ℕ → ℕ} {P : ℕ → Prop} (h : ∀ a ∈ S, P (f a)) :
      ∀ y ∈ S.image f, P y := fun _ hy ↦ by rcases mem_image.mp hy with ⟨a, ha, rfl⟩; exact h a ha
  let eOut : (Σ O : OddS, CorePairs ((n - ∑ x ∈ O.1, x) / 2)) ≃ TwoColoredEvenDistinct n :=
    { toFun := fun ⟨⟨O, hOo, _, hOe⟩, ⟨⟨D0, D1⟩, h0, h1, hsum⟩⟩ ↦
        ⟨O, D0.image (2 * ·), D1.image (2 * ·), hOo, himP fun a ha ↦ by have := h0 a ha; omega,
          himP fun a _ ↦ ⟨a, by omega⟩, himP fun a ha ↦ by have := h1 a ha; omega,
          himP fun a _ ↦ ⟨a, by omega⟩, by
            rw [sum_image (fun _ _ _ _ h ↦ by omega), sum_image (fun _ _ _ _ h ↦ by omega),
              ← mul_sum, ← mul_sum]; rcases hOe with ⟨_, _⟩; dsimp at hsum; omega⟩
      invFun := fun c ↦
        have h0 := hsum2 c.evenZero_even; have h1 := hsum2 c.evenOne_even; have hs := c.sum_eq
        ⟨⟨c.oddParts, c.odd_mem, by omega,
          ⟨(∑ x ∈ c.evenZero.image (· / 2), x) + (∑ x ∈ c.evenOne.image (· / 2), x), by omega⟩⟩,
         ⟨(c.evenZero.image (· / 2), c.evenOne.image (· / 2)),
          himP fun a ha ↦ by
            have := c.evenZero_pos a ha; rcases c.evenZero_even a ha with ⟨_, rfl⟩; omega,
          himP fun a ha ↦ by
            have := c.evenOne_pos a ha; rcases c.evenOne_even a ha with ⟨_, rfl⟩; omega,
          by dsimp only; omega⟩⟩
      left_inv := fun ⟨_, ⟨⟨D0, D1⟩, _⟩⟩ ↦ Sigma.ext rfl (heq_of_eq (Subtype.ext (Prod.ext
        (himg fun _ _ ↦ by omega) (himg fun _ _ ↦ by omega))))
      right_inv := fun c ↦ TwoColoredEvenDistinct.ext rfl
        (himg fun x hx ↦ by rcases c.evenZero_even x hx with ⟨_, rfl⟩; omega)
        (himg fun x hx ↦ by rcases c.evenOne_even x hx with ⟨_, rfl⟩; omega) }
  (oddDistinctHalfEquiv n).trans ((Equiv.sigmaCongrRight fun (O : OddS) ↦
    staircaseCoreEquiv ((n - ∑ x ∈ O.1, x) / 2)).trans eOut)

/-- Combinatorial proof of Theorem `\label{rem2}`: $\sigma_{od}\mathrm{meex}(n) = 2 p_{ed}(n)$,
obtained by combining `\label{Mod3}`, `\label{Mod4}`, `ballantineMercaEquiv`, and
`pEd_eq_dTwoEven`. -/
theorem sigmaOdMeex_eq_two_mul_pEd_combinatorial (n : ℕ) : sigmaOdMeex n = 2 * pEd n := by
  rw [sigmaOdMeex_eq_two_mul_sum_countMeexGt, pEd_eq_dTwoEven, dTwoEven_def]; congr 1
  let K := (Finset.range (n + 1)).filter fun k ↦ k * (k + 1) ≤ n
  have hK : ∀ k : ℕ, k ∈ K ↔ k * (k + 1) ≤ n := fun k ↦ by
    simp only [K, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]; intro h; nlinarith
  let instK : Fintype {k : ℕ // k * (k + 1) ≤ n} := Fintype.subtype K hK
  rw [← Fintype.card_congr (ballantineMercaEquiv n), Fintype.card_sigma]
  simp_rw [Fintype.card_coe, countMeexGt_two_mul, pOd_def]; rw [← sum_filter]
  exact sum_subtype K hK fun k ↦ (oddDistinct (n - k * (k + 1))).card

/-- Concrete verification of the paper's worked example (`n = 16`, `k = 1`,
`\lambda = (6, 4, 3, 1) \in \mathcal{P}_{od}(14)`): `ballantineMercaEquiv 16` sends it to
`({3, 1}, {2}, {6, 4}) \in D^e_2(16)` and its inverse maps back to `(k = 1, (6, 4, 3, 1))`. -/
theorem ballantineMercaEquiv_example_sixteen :
    ∃ (p : (16 - 1 * (1 + 1)).Partition) (hp : p ∈ oddDistinct (16 - 1 * (1 + 1)))
      (y : TwoColoredEvenDistinct 16),
      p.parts = {6, 4, 3, 1} ∧ y.oddParts = {3, 1} ∧ y.evenZero = {2} ∧ y.evenOne = {6, 4} ∧
        ballantineMercaEquiv 16 ⟨⟨1, by decide⟩, ⟨p, hp⟩⟩ = y ∧
        (ballantineMercaEquiv 16).symm y = ⟨⟨1, by decide⟩, ⟨p, hp⟩⟩ := by
  let p : (16 - 1 * (1 + 1)).Partition := ⟨{6, 4, 3, 1}, by decide, by decide⟩
  have hp : p ∈ oddDistinct (16 - 1 * (1 + 1)) := by rw [mem_oddDistinct]; decide
  let y : TwoColoredEvenDistinct 16 :=
    ⟨{3, 1}, {2}, {6, 4}, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hfwd : ballantineMercaEquiv 16 ⟨⟨1, by decide⟩, ⟨p, hp⟩⟩ = y := by
    let O₀ : {O : Finset ℕ // (∀ x ∈ O, Odd x) ∧ ∑ x ∈ O, x ≤ 16 ∧ Even (16 - ∑ x ∈ O, x)} :=
      ⟨{3, 1}, by decide, by decide, by decide⟩
    let q : ((16 - ∑ x ∈ O₀.1, x) / 2 - 1 * (1 + 1) / 2).Partition := ⟨{3, 2}, by decide, by decide⟩
    let μ := ofPartition q
    have hμ0 : μ.colLen 0 = 2 := by rw [colLen_ofPartition]; decide
    have hμ1 : μ.colLen 1 = 2 := by rw [colLen_ofPartition]; decide
    have hrow (i r : ℕ) (h1 : ¬ i < (q.parts.filter (r < ·)).card)
        (h2 : i < (q.parts.filter (r - 1 < ·)).card) (hr : 0 < r) : μ.rowLen i = r :=
      Nat.le_antisymm (Nat.not_lt.mp (by rwa [← mem_iff_lt_rowLen, mem_iff_lt_colLen,
        colLen_ofPartition])) (by have := mem_iff_lt_rowLen.mp (show (i, r - 1) ∈ μ by
          rwa [mem_iff_lt_colLen, colLen_ofPartition]); omega)
    have hr0 := hrow 0 3 (by decide) (by decide) (by decide)
    have hr1 := hrow 1 2 (by decide) (by decide) (by decide)
    have hr2 : Finset.range 2 = {0, 1} := by decide
    have hsd : shiftedDurfee 1 μ = 1 := by
      rw [shiftedDurfee, hμ0, hr2]
      simp [filter_insert, Finset.filter_singleton, mem_iff_lt_rowLen, hr0, hr1]
    have hL : stairLeft 1 μ = {3, 2} := by
      rw [stairLeft, hsd, show 1 + 1 = 2 by rfl, hr2]; simp [hμ0, hμ1, Finset.pair_comm]
    have hR : stairRight 1 μ = {1} := by
      rw [stairRight, stairRightRaw, hsd, range_one]; simp [hr0]
    let ms : Multiset ℕ := {6, 4, 3, 1}
    have hhalf :
        oddDistinctHalfEquiv 16 ⟨⟨1, by decide⟩, ⟨p, hp⟩⟩ = ⟨O₀, ⟨⟨1, by decide⟩, q⟩⟩ :=
      Sigma.ext (Subtype.ext (show (ms.filter Odd).toFinset = {3, 1} by decide))
        (heq_partSigma (show (16 - ∑ x ∈ (ms.filter Odd).toFinset, x) / 2 =
          (16 - ∑ x ∈ ({3, 1} : Finset ℕ), x) / 2 by decide) rfl
          (show (ms.filter (¬ Odd ·)).map (· / 2) = {3, 2} by decide))
    rw [ballantineMercaEquiv, Equiv.trans_apply, Equiv.trans_apply, hhalf,
      Equiv.sigmaCongrRight_apply, show staircaseCoreEquiv _ ⟨⟨1, by decide⟩, q⟩ =
        ⟨({1}, {3, 2}), by decide, by decide, by decide⟩ from
        Subtype.ext (by simp [staircaseCoreEquiv, staircaseCoreFwd, μ, hL, hR])]
    exact TwoColoredEvenDistinct.ext (by decide) (by decide) (by decide)
  exact ⟨p, hp, y, rfl, rfl, rfl, rfl, hfwd, (Equiv.symm_apply_eq _).mpr hfwd.symm⟩

end Papers.arxiv_2603_13915
