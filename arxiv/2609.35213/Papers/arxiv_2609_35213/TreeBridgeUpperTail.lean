module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itai Benjamini, "Very sharp distance and
   range transitions for random walk bridges on Ramanujan graphs", arXiv:2609.35213,
   https://arxiv.org/abs/2609.35213. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2609.35213/README.md.
-/

public import PaperLib.Probability.RandomWalk.ReflectionPrinciple.BinaryTrajectory
public import Papers.arxiv_2609_35213.TreeBridgeExcursions

import PaperLib.Probability.RandomWalk.ReflectionPrinciple.Ballot

/-!
# Sub-Gaussian Upper-Tail Bounds for Uniform Dyck Paths and Tree Bridges

This file formalizes the cycle-lemma rotation, ballot reflection identities, and sub-Gaussian
maximum-height upper-tail bounds for uniform Dyck words and $2n$-step simple random walk bridges
on the $D$-regular tree $\mathbb{T}_D$ ($D \ge 3$) from Itai Benjamini, *Very sharp distance and
range transitions for random walk bridges on Ramanujan graphs* (`arXiv:2609.35213`), proved under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2609.35213».choose_two_mul_add_one_eq_mul_catalan`: binomial--Catalan identity
  $\binom{2n + 1}{n} = (2n + 1) C_n$.
* `Papers.«arxiv-2609.35213».card_ballot_max_ge_eq`,
  `Papers.«arxiv-2609.35213».card_ballot_min_le_eq`: exact reflection counts at $+h$ and $-h$
  for $(2n + 1)$-step $\pm 1$ trajectories ending at $-1$.
* `Papers.«arxiv-2609.35213».ballotRatio_prod_eq_and_le`: product expansion and exponential upper
  bound $\binom{2n + 1}{n - h} / \binom{2n + 1}{n} \le \exp(-h(h + 1) / (2n + 1))$.
* `Papers.«arxiv-2609.35213».dyckProb_maxHeight_ge_le`: uniform Dyck maximum-height upper tail
  (`eq:uniformdyckupper`).
* `Papers.«arxiv-2609.35213».treeBridgeHeight_upper_all`,
  `Papers.«arxiv-2609.35213».treeBridgeHeight_upper`,
  `Papers.«arxiv-2609.35213».exists_treeBridgeHeight_upper`: sub-Gaussian upper-tail bounds for
  the maximum root distance of a $2n$-step tree bridge (`eq:treeheightupper`).

## Source correspondence

Corresponds to `R-bridges.tex` (`arXiv:2609.35213`), Section 4,
upper-tail half of Lemma `\label{lem:treeheight}` (`\label{eq:uniformdyckupper}` and
`\label{eq:treeheightupper}`, lines 462--469 and 524--553), proved under standard Lean axioms.

-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2609_35213

section UpperTail

open TauCeti.Probability

private lemma catalan_pos_local (n : ℕ) : 0 < catalan n := by
  have h := succ_mul_catalan_eq_centralBinom n
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  have hpos : 0 < (2 * n).choose n := Nat.choose_pos (by omega)
  nlinarith

/-- Binomial--Catalan identity $\binom{2n + 1}{n} = (2n + 1) C_n$. -/
theorem choose_two_mul_add_one_eq_mul_catalan (n : ℕ) :
    (2 * n + 1).choose n = (2 * n + 1) * catalan n := by
  have hcat : (n + 1) * catalan n = (2 * n).choose n := by
    simpa [Nat.centralBinom_eq_two_mul_choose] using succ_mul_catalan_eq_centralBinom n
  have hstep : (2 * n).choose n * (2 * n + 1) = (2 * n + 1).choose n * (2 * n + 1 - n) :=
    Nat.choose_mul_succ_eq (2 * n) n
  rw [show 2 * n + 1 - n = n + 1 by omega, ← hcat] at hstep
  nlinarith

private def dyckBaseSteps {n : ℕ} (p : {p : DyckWord // p.semilength = n}) :
    Fin (2 * n + 1) → Bool := fun j ↦
  if h : j.1 < p.1.toList.length then decide (p.1.toList[j.1]'h == DyckStep.U) else false

private def dyckRotateSteps {n : ℕ} (p : {p : DyckWord // p.semilength = n})
    (r : Fin (2 * n + 1)) : Fin (2 * n + 1) → Bool := fun j ↦
  if _ : j.1 < r.1 then
    dyckBaseSteps p ⟨j.1 + (2 * n + 1 - r.1), by omega⟩
  else
    dyckBaseSteps p ⟨j.1 - r.1, by omega⟩

private lemma dyckWord_length_eq {n : ℕ} (p : {p : DyckWord // p.semilength = n}) :
    p.1.toList.length = 2 * n := by
  have h := p.1.two_mul_semilength_eq_length
  omega

private lemma dyckHeight_succ_step {p : DyckWord} {i : ℕ} (hi : i < p.toList.length) :
    (dyckHeight p (i + 1) : ℤ) =
      (dyckHeight p i : ℤ) + if p.toList[i]'hi = DyckStep.U then 1 else -1 := by
  have hpre1 : (p.toList.take i).count DyckStep.D ≤ (p.toList.take i).count DyckStep.U :=
    p.count_D_le_count_U i
  have hpre2 :
      (p.toList.take (i + 1)).count DyckStep.D ≤ (p.toList.take (i + 1)).count DyckStep.U :=
    p.count_D_le_count_U (i + 1)
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.count_append,
    List.count_append] at hpre2
  rw [dyckHeight_def, dyckHeight_def, List.take_add_one, List.getElem?_eq_getElem hi,
    Option.toList_some, List.count_append, List.count_append]
  cases hstep : p.toList[i]'hi <;> simp [hstep] at hpre2 ⊢ <;> omega

private lemma binaryWalkPos_dyckBaseSteps_of_le {n : ℕ} (p : {p : DyckWord // p.semilength = n})
    {k : ℕ} (hk : k ≤ 2 * n) :
    binaryWalkPos 0 (dyckBaseSteps p) k = (dyckHeight p.1 k : ℤ) := by
  have hlen := dyckWord_length_eq p
  induction k with
  | zero => simp [binaryWalkPos_zero, dyckHeight_def]
  | succ k ih =>
    have hk_lt : k < 2 * n + 1 := by omega
    have hk_list : k < p.1.toList.length := by omega
    rw [binaryWalkPos_succ_of_lt 0 (dyckBaseSteps p) hk_lt, ih (by omega),
      dyckHeight_succ_step hk_list]
    have hbase : dyckBaseSteps p ⟨k, hk_lt⟩ = decide (p.1.toList[k]'hk_list == DyckStep.U) := by
      simp [dyckBaseSteps, hk_list]
    rw [hbase]
    cases p.1.toList[k]'hk_list <;> simp [binaryStep_true, binaryStep_false]

private lemma dyckHeight_two_mul {n : ℕ} (p : {p : DyckWord // p.semilength = n}) :
    dyckHeight p.1 (2 * n) = 0 := by
  have hlen := dyckWord_length_eq p
  rw [dyckHeight_def, List.take_of_length_le hlen.le, p.1.count_U_eq_count_D, Nat.sub_self]

private lemma binaryWalkPos_dyckBaseSteps_end {n : ℕ} (p : {p : DyckWord // p.semilength = n}) :
    binaryWalkPos 0 (dyckBaseSteps p) (2 * n + 1) = -1 := by
  have hlen := dyckWord_length_eq p
  rw [binaryWalkPos_succ_of_lt 0 (dyckBaseSteps p) (by omega : 2 * n < 2 * n + 1),
    binaryWalkPos_dyckBaseSteps_of_le p le_rfl, dyckHeight_two_mul p]
  have hlast : dyckBaseSteps p ⟨2 * n, by omega⟩ = false := by simp [dyckBaseSteps, hlen]
  simp [hlast, binaryStep_false]

private lemma binaryWalkPos_dyckRotateSteps_le {n : ℕ} (p : {p : DyckWord // p.semilength = n})
    (r : Fin (2 * n + 1)) {k : ℕ} (hkr : k ≤ r.1) :
    binaryWalkPos 0 (dyckRotateSteps p r) k =
      binaryWalkPos 0 (dyckBaseSteps p) (2 * n + 1 - r.1 + k) -
        binaryWalkPos 0 (dyckBaseSteps p) (2 * n + 1 - r.1) := by
  induction k with
  | zero => simp [binaryWalkPos_zero]
  | succ k ih =>
    have hk_lt : k < 2 * n + 1 := by omega
    have hkr_lt : k < r.1 := by omega
    have hrot : dyckRotateSteps p r ⟨k, hk_lt⟩ =
        dyckBaseSteps p ⟨k + (2 * n + 1 - r.1), by omega⟩ := by
      simp [dyckRotateSteps, hkr_lt]
    rw [binaryWalkPos_succ_of_lt 0 (dyckRotateSteps p r) hk_lt, ih (by omega), hrot,
      show 2 * n + 1 - r.1 + (k + 1) = (2 * n + 1 - r.1 + k) + 1 by omega,
      binaryWalkPos_succ_of_lt 0 (dyckBaseSteps p) (by omega : 2 * n + 1 - r.1 + k < 2 * n + 1),
      show (⟨k + (2 * n + 1 - r.1), _⟩ : Fin (2 * n + 1)) =
        ⟨2 * n + 1 - r.1 + k, by omega⟩ by ext; dsimp; omega]
    ring

private lemma binaryWalkPos_dyckRotateSteps_ge {n : ℕ} (p : {p : DyckWord // p.semilength = n})
    (r : Fin (2 * n + 1)) {k : ℕ} (hrk : r.1 ≤ k) (hk : k ≤ 2 * n + 1) :
    binaryWalkPos 0 (dyckRotateSteps p r) k =
      binaryWalkPos 0 (dyckRotateSteps p r) r.1 +
        binaryWalkPos 0 (dyckBaseSteps p) (k - r.1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrk
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp [binaryWalkPos_zero]
  | succ d ih =>
    have hd_lt : r.1 + d < 2 * n + 1 := by omega
    have hnlt : ¬ r.1 + d < r.1 := by omega
    have hrot : dyckRotateSteps p r ⟨r.1 + d, hd_lt⟩ =
        dyckBaseSteps p ⟨d, by omega⟩ := by
      simp only [dyckRotateSteps, hnlt, ↓reduceDIte]
      exact congrArg (dyckBaseSteps p) (Fin.ext (by dsimp; omega))
    rw [show r.1 + (d + 1) = (r.1 + d) + 1 by omega,
      binaryWalkPos_succ_of_lt 0 (dyckRotateSteps p r) hd_lt, ih (by omega) (by omega), hrot,
      binaryWalkPos_succ_of_lt 0 (dyckBaseSteps p) (by omega : d < 2 * n + 1)]
    ring

private lemma binaryWalkPos_dyckRotateSteps_end {n : ℕ} (p : {p : DyckWord // p.semilength = n})
    (r : Fin (2 * n + 1)) :
    binaryWalkPos 0 (dyckRotateSteps p r) (2 * n + 1) = -1 := by
  rw [binaryWalkPos_dyckRotateSteps_ge p r r.2.le le_rfl,
    binaryWalkPos_dyckRotateSteps_le p r le_rfl,
    show 2 * n + 1 - r.1 + r.1 = 2 * n + 1 by omega,
    binaryWalkPos_dyckBaseSteps_end p]
  ring

private lemma dyckRotateSteps_unique_first_min {n : ℕ} (p : {p : DyckWord // p.semilength = n})
    (r : Fin (2 * n + 1)) :
    let kStar : ℕ := if r.1 = 0 then 2 * n + 1 else r.1
    (∀ k < kStar,
      binaryWalkPos 0 (dyckRotateSteps p r) kStar < binaryWalkPos 0 (dyckRotateSteps p r) k) ∧
    (∀ k, kStar ≤ k → k ≤ 2 * n + 1 →
      binaryWalkPos 0 (dyckRotateSteps p r) kStar ≤ binaryWalkPos 0 (dyckRotateSteps p r) k) := by
  dsimp only
  by_cases hr0 : r.1 = 0
  · simp only [hr0, ↓reduceIte]
    have hval : ∀ k ≤ 2 * n,
        binaryWalkPos 0 (dyckRotateSteps p r) k = (dyckHeight p.1 k : ℤ) := fun k hk ↦ by
      rw [binaryWalkPos_dyckRotateSteps_ge p r (by omega) (by omega),
        binaryWalkPos_dyckRotateSteps_le p r le_rfl]
      simp [hr0, binaryWalkPos_dyckBaseSteps_of_le p hk]
    refine ⟨fun k hk ↦ ?_, fun k hk1 hk2 ↦ ?_⟩
    · rw [binaryWalkPos_dyckRotateSteps_end p r, hval k (by omega)]; omega
    · obtain rfl : k = 2 * n + 1 := by omega
      exact le_rfl
  · simp only [hr0, ↓reduceIte]
    have hSr : binaryWalkPos 0 (dyckRotateSteps p r) r.1 =
        -1 - (dyckHeight p.1 (2 * n + 1 - r.1) : ℤ) := by
      rw [binaryWalkPos_dyckRotateSteps_le p r le_rfl,
        show 2 * n + 1 - r.1 + r.1 = 2 * n + 1 by omega,
        binaryWalkPos_dyckBaseSteps_end p,
        binaryWalkPos_dyckBaseSteps_of_le p (by omega : 2 * n + 1 - r.1 ≤ 2 * n)]
    refine ⟨fun k hk ↦ ?_, fun k hk1 hk2 ↦ ?_⟩
    · rw [binaryWalkPos_dyckRotateSteps_le p r hk.le,
        binaryWalkPos_dyckBaseSteps_of_le p (by omega : 2 * n + 1 - r.1 + k ≤ 2 * n),
        binaryWalkPos_dyckBaseSteps_of_le p (by omega : 2 * n + 1 - r.1 ≤ 2 * n), hSr]
      omega
    · rcases eq_or_lt_of_le hk2 with rfl | hk_lt
      · rw [binaryWalkPos_dyckRotateSteps_end p r, hSr]; omega
      · rw [binaryWalkPos_dyckRotateSteps_ge p r hk1 hk2,
          binaryWalkPos_dyckBaseSteps_of_le p (by omega : k - r.1 ≤ 2 * n)]
        omega

private lemma dyckRotateSteps_injective (n : ℕ) :
    Function.Injective (fun pr : {p : DyckWord // p.semilength = n} × Fin (2 * n + 1) ↦
      dyckRotateSteps pr.1 pr.2) := by
  rintro ⟨p₁, r₁⟩ ⟨p₂, r₂⟩ heq
  have hm₁ := dyckRotateSteps_unique_first_min p₁ r₁
  have hm₂ := dyckRotateSteps_unique_first_min p₂ r₂
  dsimp only at heq hm₁ hm₂
  rw [heq] at hm₁
  set k₁ : ℕ := if r₁.1 = 0 then 2 * n + 1 else r₁.1
  set k₂ : ℕ := if r₂.1 = 0 then 2 * n + 1 else r₂.1
  have hk₁_le : k₁ ≤ 2 * n + 1 := by dsimp [k₁]; split_ifs <;> omega
  have hk₂_le : k₂ ≤ 2 * n + 1 := by dsimp [k₂]; split_ifs <;> omega
  have hk_eq : k₁ = k₂ := by
    rcases lt_trichotomy k₁ k₂ with hlt | h | hgt
    · exact absurd (hm₁.2 k₂ hlt.le hk₂_le) (not_le_of_gt (hm₂.1 k₁ hlt))
    · exact h
    · exact absurd (hm₂.2 k₁ hgt.le hk₁_le) (not_le_of_gt (hm₁.1 k₂ hgt))
  have hr_eq : r₁ = r₂ := by
    ext
    dsimp [k₁, k₂] at hk_eq
    split_ifs at hk_eq with h1 h2 h2 <;> omega
  subst hr_eq
  have hr₁_lt : r₁.1 < 2 * n + 1 := r₁.2
  have hbase_eq : ∀ (i : ℕ) (hi : i < 2 * n),
      dyckBaseSteps p₁ ⟨i, Nat.lt_succ_of_lt hi⟩ = dyckBaseSteps p₂ ⟨i, Nat.lt_succ_of_lt hi⟩ := by
    intro i hi
    by_cases hir : r₁.1 + i < 2 * n + 1
    · have hfun := congrFun heq ⟨r₁.1 + i, hir⟩
      have hnlt : ¬ r₁.1 + i < r₁.1 := by omega
      simp only [dyckRotateSteps, hnlt, ↓reduceDIte] at hfun
      simpa only [show (⟨r₁.1 + i - r₁.1, by omega⟩ : Fin (2 * n + 1)) = ⟨i, by omega⟩ from
        Fin.ext (by dsimp; omega)] using hfun
    · have hir' : r₁.1 + i - (2 * n + 1) < 2 * n + 1 := by omega
      have hfun := congrFun heq ⟨r₁.1 + i - (2 * n + 1), hir'⟩
      have hlt : r₁.1 + i - (2 * n + 1) < r₁.1 := by omega
      simp only [dyckRotateSteps, hlt, ↓reduceDIte] at hfun
      simpa only [show (⟨r₁.1 + i - (2 * n + 1) + (2 * n + 1 - r₁.1), by omega⟩ :
          Fin (2 * n + 1)) = ⟨i, by omega⟩ from Fin.ext (by dsimp; omega)] using hfun
  have hlen₁ := dyckWord_length_eq p₁
  have hlen₂ := dyckWord_length_eq p₂
  have hlist : p₁.1.toList = p₂.1.toList := by
    apply List.ext_getElem (hlen₁.trans hlen₂.symm)
    intro i hi₁ hi₂
    have hb := hbase_eq i (by omega)
    simp only [dyckBaseSteps, hi₁, hi₂, ↓reduceDIte] at hb
    cases h1 : p₁.1.toList[i]'hi₁ <;> cases h2 : p₂.1.toList[i]'hi₂ <;> simp [h1, h2] at hb ⊢
  exact Prod.ext (Subtype.ext (DyckWord.ext hlist)) rfl

private lemma dyckHeight_le_oscillation_dyckRotateSteps {n : ℕ}
    (p : {p : DyckWord // p.semilength = n}) (r : Fin (2 * n + 1)) (i : ℕ) (hi : i ≤ 2 * n) :
    ∃ k₁ ≤ 2 * n + 1, ∃ k₂ ≤ 2 * n + 1,
      (dyckHeight p.1 i : ℤ) ≤
        binaryWalkPos 0 (dyckRotateSteps p r) k₁ - binaryWalkPos 0 (dyckRotateSteps p r) k₂ := by
  by_cases hr0 : r.1 = 0
  · refine ⟨i, by omega, 0, by omega, ?_⟩
    rw [binaryWalkPos_zero, sub_zero,
      binaryWalkPos_dyckRotateSteps_ge p r (by omega) (by omega),
      binaryWalkPos_dyckRotateSteps_le p r le_rfl]
    simp [hr0, binaryWalkPos_dyckBaseSteps_of_le p hi]
  · by_cases hir : r.1 + i ≤ 2 * n
    · refine ⟨r.1 + i, by omega, r.1, by omega, ?_⟩
      rw [binaryWalkPos_dyckRotateSteps_ge p r (by omega) (by omega),
        show r.1 + i - r.1 = i by omega, binaryWalkPos_dyckBaseSteps_of_le p hi]
      omega
    · refine ⟨r.1 + i - (2 * n + 1), by omega, r.1, by omega, ?_⟩
      have hSr : binaryWalkPos 0 (dyckRotateSteps p r) r.1 =
          -1 - (dyckHeight p.1 (2 * n + 1 - r.1) : ℤ) := by
        rw [binaryWalkPos_dyckRotateSteps_le p r le_rfl,
          show 2 * n + 1 - r.1 + r.1 = 2 * n + 1 by omega,
          binaryWalkPos_dyckBaseSteps_end p,
          binaryWalkPos_dyckBaseSteps_of_le p (by omega : 2 * n + 1 - r.1 ≤ 2 * n)]
      rw [binaryWalkPos_dyckRotateSteps_le p r (by omega : r.1 + i - (2 * n + 1) ≤ r.1),
        show 2 * n + 1 - r.1 + (r.1 + i - (2 * n + 1)) = i by omega,
        binaryWalkPos_dyckBaseSteps_of_le p hi,
        binaryWalkPos_dyckBaseSteps_of_le p (by omega : 2 * n + 1 - r.1 ≤ 2 * n), hSr]
      omega

private lemma card_filter_true_eq_choose (M u : ℕ) :
    (Finset.univ.filter fun ε : Fin M → Bool ↦
      (Finset.univ.filter fun j : Fin M ↦ ε j = true).card = u).card = M.choose u := by
  have hbij :
      (Finset.univ.filter fun ε : Fin M → Bool ↦
        (Finset.univ.filter fun j : Fin M ↦ ε j = true).card = u).card =
      ((Finset.univ : Finset (Fin M)).powersetCard u).card := by
    refine Finset.card_bij (fun ε _ ↦ Finset.univ.filter fun j : Fin M ↦ ε j = true)
      (fun ε hε ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.mem_filter.mp hε).2⟩)
      (fun ε₁ _ ε₂ _ h ↦ by
        funext j
        have hj := Finset.ext_iff.mp h j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        cases h1 : ε₁ j <;> cases h2 : ε₂ j <;> simp_all)
      (fun s hs ↦ ⟨fun j ↦ decide (j ∈ s),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hcard := (Finset.mem_powersetCard.mp hs).2
          convert hcard using 2; ext j; simp⟩,
        by ext j; simp⟩)
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_binaryWalkPos_end_eq (n u : ℕ) :
    (Finset.univ.filter fun ε : Fin (2 * n + 1) → Bool ↦
      binaryWalkPos 0 ε (2 * n + 1) = 2 * (u : ℤ) - (2 * (n : ℤ) + 1)).card =
      (2 * n + 1).choose u := by
  rw [← card_filter_true_eq_choose (2 * n + 1) u]
  congr 1; ext ε
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, binaryWalkPos_end]
  push_cast; omega

/-- Exact reflection count at $+h$: the number of $(2n + 1)$-step $\pm 1$ paths ending at $-1$
whose running maximum reaches $h$ equals $\binom{2n + 1}{n + h + 1}$. -/
theorem card_ballot_max_ge_eq (n h : ℕ) :
    (Finset.univ.filter fun ε : Fin (2 * n + 1) → Bool ↦
      (∃ k ≤ 2 * n + 1, (h : ℤ) ≤ binaryWalkPos 0 ε k) ∧
        binaryWalkPos 0 ε (2 * n + 1) = -1).card = (2 * n + 1).choose (n + h + 1) := by
  have heq := Fintype.card_congr
    (reflectMaxEndpointEquiv (n := 2 * n + 1) (x := 0) (a := (h : ℤ)) (y := -1)
      (by omega) (by omega))
  simp only [Fintype.card_subtype] at heq
  rw [heq, ← card_binaryWalkPos_end_eq n (n + h + 1)]
  congr 1; ext ε
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  push_cast; omega

/-- Exact reflection count at $-h$ ($h \ge 1$): the number of $(2n + 1)$-step $\pm 1$ paths ending
at $-1$ whose running minimum reaches $-h$ equals $\binom{2n + 1}{n + h}$. -/
theorem card_ballot_min_le_eq (n : ℕ) {h : ℕ} (hh : 1 ≤ h) :
    (Finset.univ.filter fun ε : Fin (2 * n + 1) → Bool ↦
      (∃ k ≤ 2 * n + 1, binaryWalkPos 0 ε k ≤ -(h : ℤ)) ∧
        binaryWalkPos 0 ε (2 * n + 1) = -1).card = (2 * n + 1).choose (n + h) := by
  have hneg :
      (Finset.univ.filter fun ε : Fin (2 * n + 1) → Bool ↦
        (∃ k ≤ 2 * n + 1, binaryWalkPos 0 ε k ≤ -(h : ℤ)) ∧
          binaryWalkPos 0 ε (2 * n + 1) = -1).card =
      (Finset.univ.filter fun η : Fin (2 * n + 1) → Bool ↦
        (∃ k ≤ 2 * n + 1, (h : ℤ) ≤ binaryWalkPos 0 η k) ∧
          binaryWalkPos 0 η (2 * n + 1) = 1).card := by
    refine Finset.card_bij (fun ε _ j ↦ !ε j)
      (fun ε hε ↦ by
        obtain ⟨⟨k, hk, hle⟩, hend⟩ := (Finset.mem_filter.mp hε).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨k, hk, ?_⟩, ?_⟩
        · have hn := binaryWalkPos_neg 0 ε k
          simp only [neg_zero] at hn; omega
        · have hn := binaryWalkPos_neg 0 ε (2 * n + 1)
          simp only [neg_zero] at hn; omega)
      (fun ε₁ _ ε₂ _ h ↦ by
        funext j; simpa using congrFun h j)
      (fun η hη ↦ ⟨fun j ↦ !η j, by
        obtain ⟨⟨k, hk, hge⟩, hend⟩ := (Finset.mem_filter.mp hη).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨k, hk, ?_⟩, ?_⟩
        · have hn := binaryWalkPos_neg 0 η k
          simp only [neg_zero] at hn; omega
        · have hn := binaryWalkPos_neg 0 η (2 * n + 1)
          simp only [neg_zero] at hn; omega,
        by funext j; simp⟩)
  rw [hneg]
  have heq := Fintype.card_congr
    (reflectMaxEndpointEquiv (n := 2 * n + 1) (x := 0) (a := (h : ℤ)) (y := 1)
      (by omega) (by omega))
  simp only [Fintype.card_subtype] at heq
  rw [heq, ← card_binaryWalkPos_end_eq n (n + h)]
  congr 1; ext η
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  push_cast; omega

private lemma sum_Icc_two_mul_id (h : ℕ) :
    ∑ j ∈ Finset.Icc 1 h, (2 * (j : ℝ)) = (h : ℝ) * ((h : ℝ) + 1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ h + 1), ih]
    push_cast; ring

/-- Product expansion and sub-Gaussian upper bound for the ballot reflection ratio: for $h \le n$,
$\binom{2n + 1}{n - h} / \binom{2n + 1}{n} = \prod_{j=1}^h \frac{n + 1 - j}{n + 1 + j}
\le \exp(-h(h + 1) / (2n + 1))$. -/
theorem ballotRatio_prod_eq_and_le {n h : ℕ} (hhn : h ≤ n) :
    ((2 * n + 1).choose (n - h) : ℝ) / ((2 * n + 1).choose n : ℝ) =
      ∏ j ∈ Finset.Icc 1 h, (((n + 1 - j : ℕ) : ℝ) / ((n + 1 + j : ℕ) : ℝ)) ∧
    ∏ j ∈ Finset.Icc 1 h, (((n + 1 - j : ℕ) : ℝ) / ((n + 1 + j : ℕ) : ℝ)) ≤
      Real.exp (-(h : ℝ) * ((h : ℝ) + 1) / (2 * (n : ℝ) + 1)) := by
  have hden_pos : (0 : ℝ) < (2 * n + 1).choose n :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hprod_eq :
      ((2 * n + 1).choose (n - h) : ℝ) / ((2 * n + 1).choose n : ℝ) =
        ∏ j ∈ Finset.Icc 1 h, (((n + 1 - j : ℕ) : ℝ) / ((n + 1 + j : ℕ) : ℝ)) := by
    induction h with
    | zero => simp [div_self hden_pos.ne']
    | succ h ih =>
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ h + 1), ← ih (by omega)]
      have hstep :
          (2 * n + 1).choose (n - (h + 1) + 1) * (n - (h + 1) + 1) =
            (2 * n + 1).choose (n - (h + 1)) * (2 * n + 1 - (n - (h + 1))) :=
        Nat.choose_succ_right_eq (2 * n + 1) (n - (h + 1))
      rw [show n - (h + 1) + 1 = n - h by omega,
        show 2 * n + 1 - (n - (h + 1)) = n + 1 + (h + 1) by omega] at hstep
      have hsub : n + 1 - (h + 1) = n - h := by omega
      rw [hsub]
      have hstepR :
          ((2 * n + 1).choose (n - h) : ℝ) * ((n - h : ℕ) : ℝ) =
            ((2 * n + 1).choose (n - (h + 1)) : ℝ) * ((n + 1 + (h + 1) : ℕ) : ℝ) := by
        exact_mod_cast hstep
      have hd2 : (0 : ℝ) < ((n + 1 + (h + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_mul_div_comm, div_eq_div_iff hden_pos.ne' (mul_ne_zero hden_pos.ne' hd2.ne')]
      linear_combination -((2 * n + 1).choose n : ℝ) * hstepR
  refine ⟨hprod_eq, ?_⟩
  have h2n1 : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have hterm : ∀ j ∈ Finset.Icc 1 h,
      (((n + 1 - j : ℕ) : ℝ) / ((n + 1 + j : ℕ) : ℝ)) ≤
        Real.exp (-(2 * (j : ℝ) / (2 * (n : ℝ) + 1))) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj_le : j ≤ n + 1 := by omega
    have hdenj : (0 : ℝ) < ((n + 1 + j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden_le : ((n + 1 + j : ℕ) : ℝ) ≤ 2 * (n : ℝ) + 1 := by
      exact_mod_cast (by omega : n + 1 + j ≤ 2 * n + 1)
    have hsub_eq : (((n + 1 - j : ℕ) : ℝ) / ((n + 1 + j : ℕ) : ℝ)) =
        1 - 2 * (j : ℝ) / ((n + 1 + j : ℕ) : ℝ) := by
      rw [Nat.cast_sub hj_le]; push_cast; field_simp [hdenj.ne']; ring
    have hdiv_ge :
        2 * (j : ℝ) / (2 * (n : ℝ) + 1) ≤ 2 * (j : ℝ) / ((n + 1 + j : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hdenj hden_le
    have hexp := Real.add_one_le_exp (-(2 * (j : ℝ) / (2 * (n : ℝ) + 1)))
    linarith
  calc
    ∏ j ∈ Finset.Icc 1 h, (((n + 1 - j : ℕ) : ℝ) / ((n + 1 + j : ℕ) : ℝ))
      ≤ ∏ j ∈ Finset.Icc 1 h, Real.exp (-(2 * (j : ℝ) / (2 * (n : ℝ) + 1))) := by
        gcongr with j hj
        exact hterm j hj
    _ = Real.exp (∑ j ∈ Finset.Icc 1 h, -(2 * (j : ℝ) / (2 * (n : ℝ) + 1))) :=
        (Real.exp_sum _ _).symm
    _ = Real.exp (-(h : ℝ) * ((h : ℝ) + 1) / (2 * (n : ℝ) + 1)) := by
        congr 1
        rw [Finset.sum_neg_distrib, ← Finset.sum_div, sum_Icc_two_mul_id]
        ring

private lemma dyckMaxHeight_le_semilength (p : DyckWord) :
    dyckMaxHeight p ≤ p.semilength := by
  rw [dyckMaxHeight_le_iff]
  intro i
  rw [dyckHeight_def]
  have hle : (p.toList.take i.1).count DyckStep.U ≤ p.toList.count DyckStep.U :=
    (List.take_sublist i.1 p.toList).count_le DyckStep.U
  have hsemi : p.toList.count DyckStep.U = p.semilength := rfl
  omega

/-- Sub-Gaussian upper tail for the maximum height of a uniform Dyck word of semilength $n \ge 1$:
for every $h \ge 1$, $\mathsf{D}_n(M \ge h) \le 2 \exp(-h^2 / (18 n))$. -/
theorem dyckProb_maxHeight_ge_le {n h : ℕ} (hn : 1 ≤ n) (hh : 1 ≤ h) :
    dyckProb n (fun p ↦ h ≤ dyckMaxHeight p.1) ≤
      2 * Real.exp (-(1 / 18 : ℝ) * (h : ℝ) ^ 2 / (n : ℝ)) := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases hhn : h ≤ n
  · rcases eq_or_lt_of_le hh with rfl | hh2
    · refine (dyckProb_le_one n _).trans ?_
      have hexp := Real.add_one_le_exp (-(1 / 18 : ℝ) * (1 : ℝ) ^ 2 / (n : ℝ))
      have hge : -(1 / 18 : ℝ) ≤ -(1 / 18 : ℝ) * (1 : ℝ) ^ 2 / (n : ℝ) := by
        have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
        rw [le_div_iff₀ hn_pos]; linarith
      linarith
    · let q := (h + 1) / 2
      let q' := h + 1 - q
      have hq1 : 1 ≤ q := by omega
      have hq'1 : 1 ≤ q' := by omega
      have hqn : q ≤ n := by omega
      have hq'n : q' - 1 ≤ n := by omega
      let S := (Finset.univ.filter fun p : {p : DyckWord // p.semilength = n} ↦
        h ≤ dyckMaxHeight p.1) ×ˢ (Finset.univ : Finset (Fin (2 * n + 1)))
      let A := Finset.univ.filter fun ε : Fin (2 * n + 1) → Bool ↦
        (∃ k ≤ 2 * n + 1, (q : ℤ) ≤ binaryWalkPos 0 ε k) ∧
          binaryWalkPos 0 ε (2 * n + 1) = -1
      let B := Finset.univ.filter fun ε : Fin (2 * n + 1) → Bool ↦
        (∃ k ≤ 2 * n + 1, binaryWalkPos 0 ε k ≤ -(q' : ℤ)) ∧
          binaryWalkPos 0 ε (2 * n + 1) = -1
      have hmaps : Set.MapsTo (fun pr : {p : DyckWord // p.semilength = n} × Fin (2 * n + 1) ↦
          dyckRotateSteps pr.1 pr.2) (↑S) (↑(A ∪ B)) := by
        rintro ⟨p, r⟩ hpr
        have hp : h ≤ dyckMaxHeight p.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hpr).1).2
        obtain ⟨i, hi⟩ := le_dyckMaxHeight_iff.mp hp
        have hi_le : i.1 ≤ 2 * n := by have := i.2; have := p.2; omega
        obtain ⟨k₁, hk₁, k₂, hk₂, hosc⟩ :=
          dyckHeight_le_oscillation_dyckRotateSteps p r i.1 hi_le
        have hend := binaryWalkPos_dyckRotateSteps_end p r
        rw [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_coe]
        by_cases hmax : (q : ℤ) ≤ binaryWalkPos 0 (dyckRotateSteps p r) k₁
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨k₁, hk₁, hmax⟩, hend⟩)
        · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨k₂, hk₂, ?_⟩, hend⟩)
          dsimp only
          have hsum : (q : ℤ) + (q' : ℤ) = (h : ℤ) + 1 := by
            exact_mod_cast (by omega : q + q' = h + 1)
          have hhi : (h : ℤ) ≤ (dyckHeight p.1 i.1 : ℤ) := by exact_mod_cast hi
          linarith
      have hcard_le : S.card ≤ A.card + B.card :=
        (Finset.card_le_card_of_injOn _ hmaps
          (dyckRotateSteps_injective n).injOn).trans (Finset.card_union_le A B)
      have hScard : S.card = (2 * n + 1) *
          (Finset.univ.filter fun p : {p : DyckWord // p.semilength = n} ↦
            h ≤ dyckMaxHeight p.1).card := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
      have hAcard : A.card = (2 * n + 1).choose (n - q) := by
        rw [card_ballot_max_ge_eq n q, ← Nat.choose_symm (by omega : n + q + 1 ≤ 2 * n + 1)]
        congr 1; omega
      have hBcard : B.card = (2 * n + 1).choose (n - (q' - 1)) := by
        rw [card_ballot_min_le_eq n hq'1, ← Nat.choose_symm (by omega : n + q' ≤ 2 * n + 1)]
        congr 1; omega
      rw [hScard, hAcard, hBcard] at hcard_le
      have hchoose_cat := choose_two_mul_add_one_eq_mul_catalan n
      have hden_pos : (0 : ℝ) < (2 * n + 1).choose n :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hprob_le :
          dyckProb n (fun p ↦ h ≤ dyckMaxHeight p.1) ≤
            ((2 * n + 1).choose (n - q) : ℝ) / ((2 * n + 1).choose n : ℝ) +
              ((2 * n + 1).choose (n - (q' - 1)) : ℝ) / ((2 * n + 1).choose n : ℝ) := by
        rw [dyckProb_eq_card_filter_div, ← add_div,
          div_le_div_iff₀ (Nat.cast_pos.mpr (catalan_pos_local n)) hden_pos]
        have hcardR : ((2 * n + 1 : ℕ) : ℝ) *
            ((Finset.univ.filter fun p : {p : DyckWord // p.semilength = n} ↦
              h ≤ dyckMaxHeight p.1).card : ℝ) ≤
            ((2 * n + 1).choose (n - q) : ℝ) + ((2 * n + 1).choose (n - (q' - 1)) : ℝ) := by
          exact_mod_cast hcard_le
        have hcatR : ((2 * n + 1).choose n : ℝ) = ((2 * n + 1 : ℕ) : ℝ) * (catalan n : ℝ) := by
          exact_mod_cast hchoose_cat
        rw [hcatR]
        nlinarith [Nat.cast_pos (α := ℝ).mpr (catalan_pos_local n)]
      have hbA := (ballotRatio_prod_eq_and_le (n := n) hqn).2
      rw [← (ballotRatio_prod_eq_and_le (n := n) hqn).1] at hbA
      have hbB := (ballotRatio_prod_eq_and_le (n := n) hq'n).2
      rw [← (ballotRatio_prod_eq_and_le (n := n) hq'n).1] at hbB
      have hexpA : -(q : ℝ) * ((q : ℝ) + 1) / (2 * (n : ℝ) + 1) ≤
          -(1 / 18 : ℝ) * (h : ℝ) ^ 2 / (n : ℝ) := by
        have hq_nat : h * h ≤ 6 * (q * (q + 1)) := by
          have : 2 * q = h ∨ 2 * q = h + 1 := by omega
          rcases this with h1 | h1 <;> nlinarith
        have hqR : (h : ℝ) ^ 2 ≤ 6 * ((q : ℝ) * ((q : ℝ) + 1)) := by
          have : ((h * h : ℕ) : ℝ) ≤ ((6 * (q * (q + 1)) : ℕ) : ℝ) := Nat.cast_le.mpr hq_nat
          push_cast at this; linarith
        have h2n1 : 2 * (n : ℝ) + 1 ≤ 3 * (n : ℝ) := by
          have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith
        rw [div_le_div_iff₀ (by positivity) hn_pos]
        nlinarith [show (0 : ℝ) ≤ (q : ℝ) * ((q : ℝ) + 1) by positivity]
      have hexpB : -((q' - 1 : ℕ) : ℝ) * (((q' - 1 : ℕ) : ℝ) + 1) / (2 * (n : ℝ) + 1) ≤
          -(1 / 18 : ℝ) * (h : ℝ) ^ 2 / (n : ℝ) := by
        set r := q' - 1
        have hr_nat : h * h ≤ 6 * (r * (r + 1)) := by
          have : 2 * r = h ∨ 2 * r + 1 = h := by omega
          rcases this with h1 | h1 <;> nlinarith
        have hrR : (h : ℝ) ^ 2 ≤ 6 * ((r : ℝ) * ((r : ℝ) + 1)) := by
          have : ((h * h : ℕ) : ℝ) ≤ ((6 * (r * (r + 1)) : ℕ) : ℝ) := Nat.cast_le.mpr hr_nat
          push_cast at this; linarith
        have h2n1 : 2 * (n : ℝ) + 1 ≤ 3 * (n : ℝ) := by
          have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith
        rw [div_le_div_iff₀ (by positivity) hn_pos]
        nlinarith [show (0 : ℝ) ≤ (r : ℝ) * ((r : ℝ) + 1) by positivity]
      have hleA := hbA.trans (Real.exp_le_exp.mpr hexpA)
      have hleB := hbB.trans (Real.exp_le_exp.mpr hexpB)
      linarith
  · have hemp : (Finset.univ.filter fun p : {p : DyckWord // p.semilength = n} ↦
        h ≤ dyckMaxHeight p.1) = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_le]
      exact (dyckMaxHeight_le_semilength p.1).trans_lt (by rw [p.2]; omega)
    rw [dyckProb_eq_card_filter_div, hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

/-- Explicit sub-Gaussian upper tail for the maximum root distance of a $2n$-step tree bridge on
`regularTreeGraph D` ($D \ge 3$), valid for all $n \ge 1$ and $A \ge 0$. -/
theorem treeBridgeHeight_upper_all {D : ℕ} (hD : 3 ≤ D) {n : ℕ} (hn : 1 ≤ n) {A : ℝ}
    (hA : 0 ≤ A) :
    treeBridgeProb D n (fun w ↦ A * Real.sqrt (2 * (n : ℝ)) ≤ (treeBridgeMaxDist w : ℝ)) ≤
      128 * Real.exp (-(1 / 27 : ℝ) * A ^ 2) := by
  rcases eq_or_lt_of_le hA with rfl | hA_pos
  · simpa using (treeBridgeProb_le_one D n _).trans (by norm_num : (1 : ℝ) ≤ 128)
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqrt_pos : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    let h : ℕ := ⌈A * Real.sqrt (2 * (n : ℝ))⌉₊
    have hh1 : 1 ≤ h := Nat.ceil_pos.mpr (mul_pos hA_pos hsqrt_pos)
    have hmono : treeBridgeProb D n
          (fun w ↦ A * Real.sqrt (2 * (n : ℝ)) ≤ (treeBridgeMaxDist w : ℝ)) ≤
        treeBridgeProb D n (fun w ↦ h ≤ dyckMaxHeight (walkToDyckWord w).1) :=
      treeBridgeProb_mono fun w hw ↦ by
        rw [← treeBridgeMaxDist_eq_dyckMaxHeight]
        exact Nat.ceil_le.mpr hw
    have hhold := treeBridgeProb_le_dyckProb_holder hD n (fun p ↦ h ≤ dyckMaxHeight p.1)
    have hdyck := dyckProb_maxHeight_ge_le hn hh1
    have hpow_le :
        (2 * Real.exp (-(1 / 18 : ℝ) * (h : ℝ) ^ 2 / (n : ℝ))) ^ (1 / 3 : ℝ) ≤
          2 * Real.exp (-(1 / 27 : ℝ) * A ^ 2) := by
      rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]
      have h2 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
        calc
          (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (8 : ℝ) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
          _ = 2 := by
            rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 3,
              ← Real.rpow_mul (by norm_num)]
            norm_num
      have hceil : A * Real.sqrt (2 * (n : ℝ)) ≤ (h : ℝ) := Nat.le_ceil _
      have hsq : 2 * (n : ℝ) * A ^ 2 ≤ (h : ℝ) ^ 2 := by
        have hmul := mul_le_mul hceil hceil (by positivity) (by positivity)
        have h2n : (A * Real.sqrt (2 * (n : ℝ))) * (A * Real.sqrt (2 * (n : ℝ))) =
            2 * (n : ℝ) * A ^ 2 := by
          calc
            (A * Real.sqrt (2 * (n : ℝ))) * (A * Real.sqrt (2 * (n : ℝ)))
              = A ^ 2 * (Real.sqrt (2 * (n : ℝ))) ^ 2 := by ring
            _ = 2 * (n : ℝ) * A ^ 2 := by rw [Real.sq_sqrt (by positivity)]; ring
        linarith
      have hexp : -(1 / 18 : ℝ) * (h : ℝ) ^ 2 / (n : ℝ) * (1 / 3 : ℝ) ≤
          -(1 / 27 : ℝ) * A ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hn_pos]
        linarith
      exact mul_le_mul h2 (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le (by norm_num)
    refine hmono.trans (hhold.trans ?_)
    have hrpow := Real.rpow_le_rpow (z := (1 / 3 : ℝ)) (dyckProb_nonneg n _) hdyck (by norm_num)
    linarith [hrpow.trans hpow_le]

/-- Explicit sub-Gaussian upper tail for the maximum root distance of a $2n$-step tree bridge on
`regularTreeGraph D` ($D \ge 3$) for $n \ge 1$ and $A \ge 1$. -/
theorem treeBridgeHeight_upper {D : ℕ} (hD : 3 ≤ D) {n : ℕ} (hn : 1 ≤ n) {A : ℝ}
    (hA : 1 ≤ A) :
    treeBridgeProb D n (fun w ↦ A * Real.sqrt (2 * (n : ℝ)) ≤ (treeBridgeMaxDist w : ℝ)) ≤
      128 * Real.exp (-(1 / 27 : ℝ) * A ^ 2) :=
  treeBridgeHeight_upper_all hD hn (zero_le_one.trans hA)

/-- Sub-Gaussian upper-tail bound for the maximum root distance of a $2n$-step simple random walk
bridge on the $D$-regular tree ($D \ge 3$). -/
theorem exists_treeBridgeHeight_upper {D : ℕ} (hD : 3 ≤ D) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (A : ℝ), 1 ≤ A →
      treeBridgeProb D n (fun w ↦ A * Real.sqrt (2 * (n : ℝ)) ≤ (treeBridgeMaxDist w : ℝ)) ≤
        C * Real.exp (-c * A ^ 2) :=
  ⟨1 / 27, 128, by norm_num, by norm_num, fun _ hn _ hA ↦ by
    simpa [neg_div] using treeBridgeHeight_upper hD hn hA⟩

end UpperTail

end Papers.arxiv_2609_35213
