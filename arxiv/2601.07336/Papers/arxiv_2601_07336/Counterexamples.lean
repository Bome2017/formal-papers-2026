module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Karpov, Klas Markstrom, Soren
   Riis, Bei Zhou, "Improved lower bounds for the maximum size of Condorcet domains",
   arXiv:2601.07336, https://arxiv.org/abs/2601.07336. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07336.Constructions
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Counterexamples for literal `2N3` `S₂` and peak-pit concatenation (Section 7)

Formalizes exact, standard-axiom counterexamples clarifying two technical details in Section 7 of
`arXiv:2601.07336` (`main.tex:695-747`):

1. The literal definition of `S₂(D₁, D₂)` assigning `2N3` to every mixed triple
   (`main.tex:695-698`) excludes the reversed concatenation `vu` already at `n = 2, m = 1`, yields
   `|S₂(F₃, F₂)| ≤ 14 < 16 = 2 |F₃| |F₂|`, and falsifies literal Proposition 2 (`main.tex:730-747`)
   on `D₁ = D₂ = F₄`: `F₄` is `(k, 2^{k-1})`-abundant for all `k ≤ 4`, yet `S₂(F₄, F₄)` restricted
   to `{0, 1, 2, 4}` has size at most `7 < 8`.
2. No peak-pit domain (under any societal axis) can contain all concatenations `uv` and `vu` when
   `|A| ≥ 2`, `D₁` is ample, and `D₂` is nonempty.

## Main definitions

* `constructionS2TwoN3`: literal `2N3` construction `S₂(D₁, D₂)` (`main.tex:695-698`).

## Main results

* `not_concatFinRev_mem_constructionS2TwoN3`: `vu ∉ S₂(F₂, F₁)`.
* `isAbundant_fishburnDomain_four`: non-vacuity witness showing `F₄` is `(k, 2^{k-1})`-abundant
  for all `k ≤ 4`.
* `not_isAbundant_constructionS2TwoN3_fishburn4`: disproof of literal Proposition 2 on `(F₄, F₄)`.
* `ncard_constructionS2TwoN3_fishburn3_fishburn2_le`: `|S₂(F₃, F₂)| ≤ 14 < 16`.
* `not_satisfiesPeakPit_of_contains_both_concats`: peak-pit concatenation obstruction.
-/

public section

namespace Papers.arxiv_2601_07336

open Cslib.GameTheory.SocialChoice

section Counterexamples

private theorem ncard_le_ncard_image_of_injOn {α β : Type*} [Finite α]
    {S : Set α} {f : α → β} (hf : Set.InjOn f S) :
    S.ncard ≤ (f '' S).ncard := by
  classical
  have hfinS : S.Finite := Set.toFinite S
  have hfinIm : (f '' S).Finite := hfinS.image f
  rw [Set.ncard_eq_toFinset_card S hfinS, Set.ncard_eq_toFinset_card (f '' S) hfinIm]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro a ha
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at ha ⊢
    exact ⟨a, ha, rfl⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at ha₁ ha₂
    exact hf ha₁ ha₂ heq

/-- Literal `S₂` construction from `main.tex:695-698`: assign `2N3` (`AxisNeverRule.twoNBot`) to
every ordered triple meeting both `Fin n` and `Fin m`. -/
def constructionS2TwoN3 {n m : ℕ} (D₁ : Set (Ranking (Fin n))) (D₂ : Set (Ranking (Fin m))) :
    Set (Ranking (Fin (n + m))) :=
  { r | prefixRanking r ∈ D₁ ∧ suffixRanking r ∈ D₂ ∧
    ∀ t : OrderedTriple (Fin (n + m)), t.fst.val < n → n ≤ t.thd.val →
      SatisfiesAxisRule r t.fst t.snd t.thd AxisNeverRule.twoNBot }

/-- **Counterexample 1**: Even for `n = 2, m = 1`, the reversed concatenation `vu` fails `2N3` on
`(0, 1, 2)` and therefore does NOT belong to `constructionS2TwoN3 (fishburnDomain 2)
(fishburnDomain 1)`. -/
theorem not_concatFinRev_mem_constructionS2TwoN3 :
    concatFinRev (standardRanking (Fin 2)) (standardRanking (Fin 1)) ∉
      constructionS2TwoN3 (fishburnDomain 2) (fishburnDomain 1) := by
  intro hmem
  let t : OrderedTriple (Fin (2 + 1)) := ⟨0, 1, 2, by decide, by decide⟩
  have hsat := hmem.2.2 t (by decide) (by decide)
  rw [satisfiesAxisRule_twoNBot_iff, hasTriplePos_bot_iff] at hsat
  apply hsat
  constructor
  · exact (concatFinRev_prefers_inl (standardRanking (Fin 2)) (standardRanking (Fin 1))
      (0 : Fin 2) (1 : Fin 2)).2 (standardRanking_prefers.2 (by decide))
  · exact concatFinRev_prefers_inr_inl (standardRanking (Fin 2)) (standardRanking (Fin 1))
      (0 : Fin 1) (1 : Fin 2)

/-- Helper: a chain `a > b > c > d` of 4 distinct elements uniquely determines a
`Ranking (Fin 4)`. -/
private theorem ranking_eq_of_chain4 {r₁ r₂ : Ranking (Fin 4)} {a b c d : Fin 4}
    (hcard : ({a, b, c, d} : Finset (Fin 4)).card = 4)
    (h1ab : r₁.Prefers a b) (h1bc : r₁.Prefers b c) (h1cd : r₁.Prefers c d)
    (h2ab : r₂.Prefers a b) (h2bc : r₂.Prefers b c) (h2cd : r₂.Prefers c d) : r₁ = r₂ := by
  have h1ac := r₁.trans _ _ _ h1ab h1bc
  have h1ad := r₁.trans _ _ _ h1ac h1cd
  have h1bd := r₁.trans _ _ _ h1bc h1cd
  have h2ac := r₂.trans _ _ _ h2ab h2bc
  have h2ad := r₂.trans _ _ _ h2ac h2cd
  have h2bd := r₂.trans _ _ _ h2bc h2cd
  have hall : ∀ x : Fin 4, x = a ∨ x = b ∨ x = c ∨ x = d := by
    intro x
    have huniv : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hcard)
    have hx : x ∈ ({a, b, c, d} : Finset (Fin 4)) := by rw [huniv]; simp
    simpa using hx
  ext x y
  rcases hall x with rfl | rfl | rfl | rfl <;> rcases hall y with rfl | rfl | rfl | rfl <;>
    first
    | exact iff_of_false (r₁.irrefl _) (r₂.irrefl _)
    | exact iff_of_true (by assumption) (by assumption)
    | exact iff_of_false (fun h ↦ r₁.irrefl _ (r₁.trans _ _ _ h (by assumption)))
        (fun h ↦ r₂.irrefl _ (r₂.trans _ _ _ h (by assumption)))

/-- Helper: any ranking on `Fin 4` satisfying `2N1` on `(0, 1, 2)` and `2N3` on `(0, 1, 3)`,
`(0, 2, 3)` belongs to a set of at most `7` linear orders. -/
private theorem ncard_le_seven_of_twoN1_twoN3
    {S : Set (Ranking (Fin 4))}
    (h012 : ∀ r ∈ S, SatisfiesAxisRule r 0 1 2 AxisNeverRule.twoNOne)
    (h013 : ∀ r ∈ S, SatisfiesAxisRule r 0 1 3 AxisNeverRule.twoNBot)
    (h023 : ∀ r ∈ S, SatisfiesAxisRule r 0 2 3 AxisNeverRule.twoNBot) :
    S.ncard ≤ 7 := by
  classical
  have : Finite (Ranking (Fin 4)) := finite_ranking
  let code : Ranking (Fin 4) → Fin 7 := fun r ↦
    if r.Prefers 3 0 then
      if r.Prefers 3 2 then 0 else if r.Prefers 3 1 then 1 else 2
    else
      if r.Prefers 0 1 then
        if r.Prefers 1 2 then 3 else if r.Prefers 0 2 then 4 else 5
      else 6
  have hbot_prop : ∀ r ∈ S,
      (r.Prefers 3 0 → r.Prefers 1 0 ∧ r.Prefers 2 0 ∧ r.Prefers 2 1) ∧
      (r.Prefers 0 3 → r.Prefers 1 3 ∧ r.Prefers 2 3 ∧ (r.Prefers 0 1 ∨ r.Prefers 2 1)) := by
    intro r hr
    have hn012 : ¬ (r.Prefers 1 0 ∧ r.Prefers 1 2) := by
      have h := (satisfiesAxisRule_twoNOne_iff r 0 1 2).1 (h012 r hr)
      rwa [hasTriplePos_top_iff] at h
    have hn013 : ¬ (r.Prefers 0 1 ∧ r.Prefers 3 1) := by
      have h := (satisfiesAxisRule_twoNBot_iff r 0 1 3).1 (h013 r hr)
      rwa [hasTriplePos_bot_iff] at h
    have hn023 : ¬ (r.Prefers 0 2 ∧ r.Prefers 3 2) := by
      have h := (satisfiesAxisRule_twoNBot_iff r 0 2 3).1 (h023 r hr)
      rwa [hasTriplePos_bot_iff] at h
    constructor
    · intro h30
      have h10 : r.Prefers 1 0 := (r.total 1 0 (by decide)).resolve_right
        (fun h ↦ hn013 ⟨h, r.trans _ _ _ h30 h⟩)
      have h20 : r.Prefers 2 0 := (r.total 2 0 (by decide)).resolve_right
        (fun h ↦ hn023 ⟨h, r.trans _ _ _ h30 h⟩)
      have h21 : r.Prefers 2 1 := (r.total 2 1 (by decide)).resolve_right
        (fun h ↦ hn012 ⟨h10, h⟩)
      exact ⟨h10, h20, h21⟩
    · intro h03
      have h13 : r.Prefers 1 3 := (r.total 1 3 (by decide)).resolve_right
        (fun h ↦ hn013 ⟨r.trans _ _ _ h03 h, h⟩)
      have h23 : r.Prefers 2 3 := (r.total 2 3 (by decide)).resolve_right
        (fun h ↦ hn023 ⟨r.trans _ _ _ h03 h, h⟩)
      have h01_or_21 : r.Prefers 0 1 ∨ r.Prefers 2 1 := by
        rcases r.total 0 1 (by decide) with h | h
        · exact Or.inl h
        · rcases r.total 2 1 (by decide) with h2 | h2
          · exact Or.inr h2
          · exfalso; exact hn012 ⟨h, h2⟩
      exact ⟨h13, h23, h01_or_21⟩
  have hchar : ∀ r ∈ S,
      (code r = 0 → r.Prefers 3 2 ∧ r.Prefers 2 1 ∧ r.Prefers 1 0) ∧
      (code r = 1 → r.Prefers 2 3 ∧ r.Prefers 3 1 ∧ r.Prefers 1 0) ∧
      (code r = 2 → r.Prefers 2 1 ∧ r.Prefers 1 3 ∧ r.Prefers 3 0) ∧
      (code r = 3 → r.Prefers 0 1 ∧ r.Prefers 1 2 ∧ r.Prefers 2 3) ∧
      (code r = 4 → r.Prefers 0 2 ∧ r.Prefers 2 1 ∧ r.Prefers 1 3) ∧
      (code r = 5 → r.Prefers 2 0 ∧ r.Prefers 0 1 ∧ r.Prefers 1 3) ∧
      (code r = 6 → r.Prefers 2 1 ∧ r.Prefers 1 0 ∧ r.Prefers 0 3) := by
    intro r hr
    have hp := hbot_prop r hr
    have hnot : ∀ a b : Fin 4, a ≠ b → ¬ r.Prefers a b → r.Prefers b a :=
      fun a b hab h ↦ (r.total a b hab).resolve_left h
    dsimp only [code]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hc <;>
      split_ifs at hc with h30 h32 h31 h01 h12 h02
    all_goals try (exfalso; revert hc; decide)
    · exact ⟨h32, (hp.1 h30).2.2, (hp.1 h30).1⟩
    · exact ⟨hnot 3 2 (by decide) h32, h31, (hp.1 h30).1⟩
    · exact ⟨(hp.1 h30).2.2, hnot 3 1 (by decide) h31, h30⟩
    · exact ⟨h01, h12, (hp.2 (hnot 3 0 (by decide) h30)).2.1⟩
    · exact ⟨h02, hnot 1 2 (by decide) h12, (hp.2 (hnot 3 0 (by decide) h30)).1⟩
    · exact ⟨hnot 0 2 (by decide) h02, h01, (hp.2 (hnot 3 0 (by decide) h30)).1⟩
    · have h03 := hnot 3 0 (by decide) h30
      exact ⟨(hp.2 h03).2.2.resolve_left h01, hnot 0 1 (by decide) h01, h03⟩
  have hcode_inj : Set.InjOn code S := by
    intro r₁ hr₁ r₂ hr₂ heq
    have c1 := hchar r₁ hr₁
    have c2 := hchar r₂ hr₂
    generalize h : code r₁ = c
    fin_cases c
    · have h1 := c1.1 h; have h2 := c2.1 (heq.symm.trans h)
      exact ranking_eq_of_chain4 (by decide) h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2
    · have h1 := c1.2.1 h; have h2 := c2.2.1 (heq.symm.trans h)
      exact ranking_eq_of_chain4 (by decide) h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2
    · have h1 := c1.2.2.1 h; have h2 := c2.2.2.1 (heq.symm.trans h)
      exact ranking_eq_of_chain4 (by decide) h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2
    · have h1 := c1.2.2.2.1 h; have h2 := c2.2.2.2.1 (heq.symm.trans h)
      exact ranking_eq_of_chain4 (by decide) h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2
    · have h1 := c1.2.2.2.2.1 h; have h2 := c2.2.2.2.2.1 (heq.symm.trans h)
      exact ranking_eq_of_chain4 (by decide) h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2
    · have h1 := c1.2.2.2.2.2.1 h; have h2 := c2.2.2.2.2.2.1 (heq.symm.trans h)
      exact ranking_eq_of_chain4 (by decide) h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2
    · have h1 := c1.2.2.2.2.2.2 h; have h2 := c2.2.2.2.2.2.2 (heq.symm.trans h)
      exact ranking_eq_of_chain4 (by decide) h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2
  calc S.ncard
      ≤ (code '' S).ncard := ncard_le_ncard_image_of_injOn hcode_inj
    _ ≤ (Set.univ : Set (Fin 7)).ncard := Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = 7 := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Build a ranking on `Fin 4` from an injective position assignment `pos : Fin 4 → Fin 4`
(smaller position = ranked higher). -/
private def rankingOfPos4 (pos : Fin 4 → Fin 4) (hpos : Function.Injective pos) :
    Ranking (Fin 4) where
  Prefers x y := pos x < pos y
  irrefl _ := lt_irrefl _
  trans _ _ _ := lt_trans
  total _ _ h := lt_or_gt_of_ne (fun heq ↦ h (hpos heq))

private theorem rankingOfPos4_mem_fishburn4 (pos : Fin 4 → Fin 4) (hpos : Function.Injective pos)
    (h012 : ¬ (pos 1 < pos 0 ∧ pos 1 < pos 2))
    (h013 : ¬ (pos 1 < pos 0 ∧ pos 1 < pos 3))
    (h023 : ¬ (pos 0 < pos 2 ∧ pos 3 < pos 2))
    (h123 : ¬ (pos 1 < pos 2 ∧ pos 3 < pos 2)) :
    rankingOfPos4 pos hpos ∈ fishburnDomain 4 := by
  rw [mem_fishburnDomain_iff]
  intro t
  have ht : (t.fst = 0 ∧ t.snd = 1 ∧ t.thd = 2) ∨ (t.fst = 0 ∧ t.snd = 1 ∧ t.thd = 3) ∨
      (t.fst = 0 ∧ t.snd = 2 ∧ t.thd = 3) ∨ (t.fst = 1 ∧ t.snd = 2 ∧ t.thd = 3) := by
    rcases t with ⟨a, b, c, h1, h2⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at h1 h2 ⊢
  rcases ht with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have hrule : fishburnAssignment 4 t = AxisNeverRule.twoNOne :=
      fishburnAssignment_of_even (by simp [h2])
    rw [hrule, satisfiesAxisRule_twoNOne_iff, hasTriplePos_top_iff, h1, h2, h3]
    exact h012
  · have hrule : fishburnAssignment 4 t = AxisNeverRule.twoNOne :=
      fishburnAssignment_of_even (by simp [h2])
    rw [hrule, satisfiesAxisRule_twoNOne_iff, hasTriplePos_top_iff, h1, h2, h3]
    exact h013
  · have hrule : fishburnAssignment 4 t = AxisNeverRule.twoNBot :=
      fishburnAssignment_of_odd (by simp [h2])
    rw [hrule, satisfiesAxisRule_twoNBot_iff, hasTriplePos_bot_iff, h1, h2, h3]
    exact h023
  · have hrule : fishburnAssignment 4 t = AxisNeverRule.twoNBot :=
      fishburnAssignment_of_odd (by simp [h2])
    rw [hrule, satisfiesAxisRule_twoNBot_iff, hasTriplePos_bot_iff, h1, h2, h3]
    exact h123

private theorem rankingOfPos4_restrict_ne {S : Finset (Fin 4)}
    {p₁ p₂ : Fin 4 → Fin 4} (hp₁ : Function.Injective p₁) (hp₂ : Function.Injective p₂)
    (a b : Fin 4) (ha : a ∈ S) (hb : b ∈ S) (h1 : p₁ a < p₁ b) (h2 : ¬ p₂ a < p₂ b) :
    (rankingOfPos4 p₁ hp₁).restrict (S : Set (Fin 4)) ≠
      (rankingOfPos4 p₂ hp₂).restrict (S : Set (Fin 4)) := by
  intro heq
  have hpref := congrArg (fun r : Ranking (S : Set (Fin 4)) ↦ r.Prefers ⟨a, ha⟩ ⟨b, hb⟩) heq
  simp only [Ranking.restrict_prefers] at hpref
  exact h2 (hpref.mp h1)

/-- Non-vacuity witness: the Fishburn domain `F₄` on `Fin 4` is `(k, 2^{k-1})`-abundant for all
`k ≤ 4` (and has size `9 ≥ 8`). -/
theorem isAbundant_fishburnDomain_four :
    ∀ k ≤ 4, IsAbundant (fishburnDomain 4) k (2 ^ (k - 1)) := by
  have : Finite (Ranking (Fin 4)) := finite_ranking
  -- The 9 rankings of `F₄`, specified by each alternative's rank `0..3` (smaller = higher):
  let p0 : Fin 4 → Fin 4 := fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 -- 0>1>2>3
  let p1 : Fin 4 → Fin 4 := fun | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 -- 0>2>1>3
  let p2 : Fin 4 → Fin 4 := fun | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 2 -- 0>2>3>1
  let p3 : Fin 4 → Fin 4 := fun | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3 -- 2>0>1>3
  let p4 : Fin 4 → Fin 4 := fun | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 2 -- 2>0>3>1
  let p5 : Fin 4 → Fin 4 := fun | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1 -- 2>3>0>1
  let p6 : Fin 4 → Fin 4 := fun | 0 => 3 | 1 => 2 | 2 => 0 | 3 => 1 -- 2>3>1>0
  let p7 : Fin 4 → Fin 4 := fun | 0 => 2 | 1 => 3 | 2 => 1 | 3 => 0 -- 3>2>0>1
  let p8 : Fin 4 → Fin 4 := fun | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 -- 3>2>1>0
  have hp0 : Function.Injective p0 := by decide
  have hp1 : Function.Injective p1 := by decide
  have hp2 : Function.Injective p2 := by decide
  have hp3 : Function.Injective p3 := by decide
  have hp4 : Function.Injective p4 := by decide
  have hp5 : Function.Injective p5 := by decide
  have hp6 : Function.Injective p6 := by decide
  have hp7 : Function.Injective p7 := by decide
  have hp8 : Function.Injective p8 := by decide
  let r0 := rankingOfPos4 p0 hp0
  let r1 := rankingOfPos4 p1 hp1
  let r2 := rankingOfPos4 p2 hp2
  let r3 := rankingOfPos4 p3 hp3
  let r4 := rankingOfPos4 p4 hp4
  let r5 := rankingOfPos4 p5 hp5
  let r6 := rankingOfPos4 p6 hp6
  let r7 := rankingOfPos4 p7 hp7
  let r8 := rankingOfPos4 p8 hp8
  have h0 : r0 ∈ fishburnDomain 4 :=
    rankingOfPos4_mem_fishburn4 p0 hp0 (by decide) (by decide) (by decide) (by decide)
  have h1 : r1 ∈ fishburnDomain 4 :=
    rankingOfPos4_mem_fishburn4 p1 hp1 (by decide) (by decide) (by decide) (by decide)
  have h2 : r2 ∈ fishburnDomain 4 :=
    rankingOfPos4_mem_fishburn4 p2 hp2 (by decide) (by decide) (by decide) (by decide)
  have h3 : r3 ∈ fishburnDomain 4 :=
    rankingOfPos4_mem_fishburn4 p3 hp3 (by decide) (by decide) (by decide) (by decide)
  have h4 : r4 ∈ fishburnDomain 4 :=
    rankingOfPos4_mem_fishburn4 p4 hp4 (by decide) (by decide) (by decide) (by decide)
  have h5 : r5 ∈ fishburnDomain 4 :=
    rankingOfPos4_mem_fishburn4 p5 hp5 (by decide) (by decide) (by decide) (by decide)
  have h6 : r6 ∈ fishburnDomain 4 :=
    rankingOfPos4_mem_fishburn4 p6 hp6 (by decide) (by decide) (by decide) (by decide)
  have h7 : r7 ∈ fishburnDomain 4 :=
    rankingOfPos4_mem_fishburn4 p7 hp7 (by decide) (by decide) (by decide) (by decide)
  have h8 : r8 ∈ fishburnDomain 4 :=
    rankingOfPos4_mem_fishburn4 p8 hp8 (by decide) (by decide) (by decide) (by decide)
  intro k hk
  rw [isAbundant_iff]
  intro S hScard
  have : Finite (Ranking (S : Set (Fin 4))) := finite_ranking
  interval_cases k
  · exact (Set.ncard_pos (Set.toFinite _)).2 ⟨r0.restrict (S : Set (Fin 4)),
      mem_restrictDomain_iff.2 ⟨r0, h0, rfl⟩⟩
  · exact (Set.ncard_pos (Set.toFinite _)).2 ⟨r0.restrict (S : Set (Fin 4)),
      mem_restrictDomain_iff.2 ⟨r0, h0, rfl⟩⟩
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hScard
    let T : Set (Fin 4) := (({a, b} : Finset (Fin 4)) : Set (Fin 4))
    have hne : r0.restrict T ≠ r8.restrict T := by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · refine rankingOfPos4_restrict_ne hp0 hp8 a b (by simp) (by simp) ?_ ?_
        · have : ∀ x y : Fin 4, x < y → p0 x < p0 y := by decide
          exact this a b hlt
        · have : ∀ x y : Fin 4, x < y → ¬ p8 x < p8 y := by decide
          exact this a b hlt
      · refine rankingOfPos4_restrict_ne hp0 hp8 b a (by simp) (by simp) ?_ ?_
        · have : ∀ x y : Fin 4, x < y → p0 x < p0 y := by decide
          exact this b a hgt
        · have : ∀ x y : Fin 4, x < y → ¬ p8 x < p8 y := by decide
          exact this b a hgt
    have hsub : ({r0.restrict T, r8.restrict T} : Set (Ranking T)) ⊆
        restrictDomain (fishburnDomain 4) T := by
      intro s hs
      rw [mem_restrictDomain_iff]
      rcases hs with rfl | rfl
      · exact ⟨r0, h0, rfl⟩
      · exact ⟨r8, h8, rfl⟩
    calc (2 : ℕ) = ({r0.restrict T, r8.restrict T} : Set (Ranking T)).ncard :=
          (Set.ncard_pair hne).symm
      _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
  · have hS4 : S = {0, 1, 2} ∨ S = {0, 1, 3} ∨ S = {0, 2, 3} ∨ S = {1, 2, 3} := by
      have hcompl : Sᶜ.card = 1 := by simpa [hScard] using Finset.card_compl S
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hcompl
      have hSeq : S = ({x} : Finset (Fin 4))ᶜ := by rw [← hx, compl_compl]
      rw [hSeq]
      fin_cases x <;> decide
    have h4card : ∀ {S' : Finset (Fin 4)} (u₁ u₂ u₃ u₄ : Ranking (Fin 4)),
        u₁ ∈ fishburnDomain 4 → u₂ ∈ fishburnDomain 4 →
        u₃ ∈ fishburnDomain 4 → u₄ ∈ fishburnDomain 4 →
        u₁.restrict (S' : Set (Fin 4)) ≠ u₂.restrict (S' : Set (Fin 4)) →
        u₁.restrict (S' : Set (Fin 4)) ≠ u₃.restrict (S' : Set (Fin 4)) →
        u₁.restrict (S' : Set (Fin 4)) ≠ u₄.restrict (S' : Set (Fin 4)) →
        u₂.restrict (S' : Set (Fin 4)) ≠ u₃.restrict (S' : Set (Fin 4)) →
        u₂.restrict (S' : Set (Fin 4)) ≠ u₄.restrict (S' : Set (Fin 4)) →
        u₃.restrict (S' : Set (Fin 4)) ≠ u₄.restrict (S' : Set (Fin 4)) →
        4 ≤ (restrictDomain (fishburnDomain 4) (S' : Set (Fin 4))).ncard := by
      intro S' u₁ u₂ u₃ u₄ m1 m2 m3 m4 n12 n13 n14 n23 n24 n34
      have : Finite (Ranking (S' : Set (Fin 4))) := finite_ranking
      let Q : Set (Ranking (S' : Set (Fin 4))) :=
        {u₁.restrict (S' : Set (Fin 4)), u₂.restrict (S' : Set (Fin 4)),
         u₃.restrict (S' : Set (Fin 4)), u₄.restrict (S' : Set (Fin 4))}
      have hsub : Q ⊆ restrictDomain (fishburnDomain 4) (S' : Set (Fin 4)) := by
        intro s hs
        rw [mem_restrictDomain_iff]
        rcases hs with rfl | rfl | rfl | rfl
        · exact ⟨u₁, m1, rfl⟩
        · exact ⟨u₂, m2, rfl⟩
        · exact ⟨u₃, m3, rfl⟩
        · exact ⟨u₄, m4, rfl⟩
      have h4 : Q.ncard = 4 := by
        rw [Set.ncard_insert_of_notMem (by simp [n12, n13, n14]) (Set.toFinite _),
          Set.ncard_insert_of_notMem (by simp [n23, n24]) (Set.toFinite _),
          Set.ncard_pair n34]
      exact h4.ge.trans (Set.ncard_le_ncard hsub (Set.toFinite _))
    rcases hS4 with rfl | rfl | rfl | rfl
    · exact h4card r0 r1 r3 r8 h0 h1 h3 h8
        (rankingOfPos4_restrict_ne hp0 hp1 1 2 (by decide) (by decide) (by decide) (by decide))
        (rankingOfPos4_restrict_ne hp0 hp3 0 2 (by decide) (by decide) (by decide) (by decide))
        (rankingOfPos4_restrict_ne hp0 hp8 0 1 (by decide) (by decide) (by decide) (by decide))
        (rankingOfPos4_restrict_ne hp1 hp3 0 2 (by decide) (by decide) (by decide) (by decide))
        (rankingOfPos4_restrict_ne hp1 hp8 0 1 (by decide) (by decide) (by decide) (by decide))
        (rankingOfPos4_restrict_ne hp3 hp8 0 1 (by decide) (by decide) (by decide) (by decide))
    · exact h4card r0 r2 r7 r8 h0 h2 h7 h8
        (rankingOfPos4_restrict_ne hp0 hp2 1 3 (by decide) (by decide) (by decide) (by decide))
        (rankingOfPos4_restrict_ne hp0 hp7 0 3 (by decide) (by decide) (by decide) (by decide))
        (rankingOfPos4_restrict_ne hp0 hp8 0 1 (by decide) (by decide) (by decide) (by decide))
        (rankingOfPos4_restrict_ne hp2 hp7 0 3 (by decide) (by decide) (by decide) (by decide))
        (rankingOfPos4_restrict_ne hp2 hp8 0 1 (by decide) (by decide) (by decide) (by decide))
        (rankingOfPos4_restrict_ne hp7 hp8 0 1 (by decide) (by decide) (by decide) (by decide))
    · exact h4card r0 r3 r5 r8 h0 h3 h5 h8
        (rankingOfPos4_restrict_ne hp0 hp3 0 2 (by decide) (by decide) (by decide) (by decide))
        (rankingOfPos4_restrict_ne hp0 hp5 0 3 (by decide) (by decide) (by decide) (by decide))
        (rankingOfPos4_restrict_ne hp0 hp8 2 3 (by decide) (by decide) (by decide) (by decide))
        (rankingOfPos4_restrict_ne hp3 hp5 0 3 (by decide) (by decide) (by decide) (by decide))
        (rankingOfPos4_restrict_ne hp3 hp8 2 3 (by decide) (by decide) (by decide) (by decide))
        (rankingOfPos4_restrict_ne hp5 hp8 2 3 (by decide) (by decide) (by decide) (by decide))
    · exact h4card r0 r1 r2 r8 h0 h1 h2 h8
        (rankingOfPos4_restrict_ne hp0 hp1 1 2 (by decide) (by decide) (by decide) (by decide))
        (rankingOfPos4_restrict_ne hp0 hp2 1 3 (by decide) (by decide) (by decide) (by decide))
        (rankingOfPos4_restrict_ne hp0 hp8 2 3 (by decide) (by decide) (by decide) (by decide))
        (rankingOfPos4_restrict_ne hp1 hp2 1 3 (by decide) (by decide) (by decide) (by decide))
        (rankingOfPos4_restrict_ne hp1 hp8 2 3 (by decide) (by decide) (by decide) (by decide))
        (rankingOfPos4_restrict_ne hp2 hp8 2 3 (by decide) (by decide) (by decide) (by decide))
  · have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hScard)
    subst hSuniv
    let U : Set (Fin 4) := ((Finset.univ : Finset (Fin 4)) : Set (Fin 4))
    let f8 : Fin 8 → Ranking U := fun i ↦
      match i with
      | 0 => r0.restrict U
      | 1 => r1.restrict U
      | 2 => r2.restrict U
      | 3 => r3.restrict U
      | 4 => r4.restrict U
      | 5 => r5.restrict U
      | 6 => r6.restrict U
      | 7 => r7.restrict U
    have hf8sub : Set.range f8 ⊆ restrictDomain (fishburnDomain 4) U := by
      rintro _ ⟨i, rfl⟩
      rw [mem_restrictDomain_iff]
      fin_cases i
      · exact ⟨r0, h0, rfl⟩
      · exact ⟨r1, h1, rfl⟩
      · exact ⟨r2, h2, rfl⟩
      · exact ⟨r3, h3, rfl⟩
      · exact ⟨r4, h4, rfl⟩
      · exact ⟨r5, h5, rfl⟩
      · exact ⟨r6, h6, rfl⟩
      · exact ⟨r7, h7, rfl⟩
    have hf8inj : Function.Injective f8 := by
      intro i j hij
      by_contra hne
      have hpair_eq : ∀ a b : Fin 4, (f8 i).Prefers ⟨a, by simp [U]⟩ ⟨b, by simp [U]⟩ ↔
          (f8 j).Prefers ⟨a, by simp [U]⟩ ⟨b, by simp [U]⟩ := fun a b ↦ by rw [hij]
      fin_cases i <;> fin_cases j <;>
        first
        | exact hne rfl
        | (have h := hpair_eq 0 1; rw [Ranking.restrict_prefers, Ranking.restrict_prefers] at h
           dsimp only [f8, r0, r1, r2, r3, r4, r5, r6, r7, rankingOfPos4] at h; revert h; decide)
        | (have h := hpair_eq 0 2; rw [Ranking.restrict_prefers, Ranking.restrict_prefers] at h
           dsimp only [f8, r0, r1, r2, r3, r4, r5, r6, r7, rankingOfPos4] at h; revert h; decide)
        | (have h := hpair_eq 0 3; rw [Ranking.restrict_prefers, Ranking.restrict_prefers] at h
           dsimp only [f8, r0, r1, r2, r3, r4, r5, r6, r7, rankingOfPos4] at h; revert h; decide)
        | (have h := hpair_eq 1 2; rw [Ranking.restrict_prefers, Ranking.restrict_prefers] at h
           dsimp only [f8, r0, r1, r2, r3, r4, r5, r6, r7, rankingOfPos4] at h; revert h; decide)
        | (have h := hpair_eq 1 3; rw [Ranking.restrict_prefers, Ranking.restrict_prefers] at h
           dsimp only [f8, r0, r1, r2, r3, r4, r5, r6, r7, rankingOfPos4] at h; revert h; decide)
        | (have h := hpair_eq 2 3; rw [Ranking.restrict_prefers, Ranking.restrict_prefers] at h
           dsimp only [f8, r0, r1, r2, r3, r4, r5, r6, r7, rankingOfPos4] at h; revert h; decide)
    calc (8 : ℕ) = (Set.range f8).ncard := by
          rw [Set.ncard_range_of_injective hf8inj, Nat.card_eq_fintype_card, Fintype.card_fin]
      _ ≤ _ := Set.ncard_le_ncard hf8sub (Set.toFinite _)

/-- **Counterexample 2 (Disproof of literal Proposition 2 for `2N3` `S₂`, `main.tex:695-698,
730-747`)**: Although `fishburnDomain 4` is `(k, 2^{k-1})`-abundant for all `k ≤ 4`
(`isAbundant_fishburnDomain_four`), the literal `2N3` domain
`constructionS2TwoN3 (fishburnDomain 4) (fishburnDomain 4)` fails `(4, 8)`-abundance: its
restriction to `{0, 1, 2, 4}` has cardinality at most `7`. -/
theorem not_isAbundant_constructionS2TwoN3_fishburn4 :
    ¬ IsAbundant (constructionS2TwoN3 (fishburnDomain 4) (fishburnDomain 4)) 4 8 := by
  intro hab
  let S : Finset (Fin (4 + 4)) := {0, 1, 2, 4}
  have hScard : S.card = 4 := by decide
  have hge8 : 8 ≤ (restrictDomain (constructionS2TwoN3 (fishburnDomain 4) (fishburnDomain 4))
      (S : Set (Fin (4 + 4)))).ncard := (isAbundant_iff.1 hab) S hScard
  let e : Fin 4 ≃ (S : Set (Fin (4 + 4))) :=
    { toFun := fun i ↦ match i with
        | 0 => ⟨0, by decide⟩
        | 1 => ⟨1, by decide⟩
        | 2 => ⟨2, by decide⟩
        | 3 => ⟨4, by decide⟩
      invFun := fun x ↦
        if x.1 = 0 then 0 else if x.1 = 1 then 1 else if x.1 = 2 then 2 else 3
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨x, hx⟩ ↦ by
        have hmem : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 4 := by simpa [S] using hx
        rcases hmem with rfl | rfl | rfl | rfl <;> rfl }
  let D4 : Set (Ranking (Fin 4)) :=
    (fun s : Ranking (S : Set (Fin (4 + 4))) ↦ s.relabel e.symm) ''
      restrictDomain (constructionS2TwoN3 (fishburnDomain 4) (fishburnDomain 4))
        (S : Set (Fin (4 + 4)))
  have hrelabel_inj : Function.Injective
      (fun s : Ranking (S : Set (Fin (4 + 4))) ↦ s.relabel e.symm) := by
    intro s₁ s₂ h
    ext x y
    have := congrArg (fun r : Ranking (Fin 4) ↦ r.Prefers (e.symm x) (e.symm y)) h
    simpa [Ranking.relabel_prefers] using this
  have hcard : D4.ncard = (restrictDomain (constructionS2TwoN3 (fishburnDomain 4)
      (fishburnDomain 4)) (S : Set (Fin (4 + 4)))).ncard :=
    Set.ncard_image_of_injective _ hrelabel_inj
  have hle7 : D4.ncard ≤ 7 := by
    refine ncard_le_seven_of_twoN1_twoN3 ?_ ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      obtain ⟨r, hr, rfl⟩ := mem_restrictDomain_iff.1 hs
      have hsat := (mem_fishburnDomain_iff.1 hr.1) ⟨0, 1, 2, by decide, by decide⟩
      have hrule : fishburnAssignment 4 ⟨0, 1, 2, by decide, by decide⟩ = AxisNeverRule.twoNOne :=
        fishburnAssignment_of_even (by decide)
      rw [hrule] at hsat
      have hp : ∀ x y : Fin 4,
          (x = 0 ∨ x = 1 ∨ x = 2) → (y = 0 ∨ y = 1 ∨ y = 2) →
          ((prefixRanking r).Prefers x y ↔
            ((r.restrict (S : Set (Fin (4 + 4)))).relabel e.symm).Prefers x y) := by
        intro x y hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          simp [prefixRanking_prefers, Ranking.relabel_prefers, Ranking.restrict_prefers, e]
      exact (satisfiesAxisRule_iff_of_prefers_iff (r₁ := prefixRanking r) _
        (hp 0 1 (by decide) (by decide)) (hp 1 0 (by decide) (by decide))
        (hp 1 2 (by decide) (by decide)) (hp 2 1 (by decide) (by decide))
        (hp 0 2 (by decide) (by decide)) (hp 2 0 (by decide) (by decide))).1 hsat
    · rintro _ ⟨s, hs, rfl⟩
      obtain ⟨r, hr, rfl⟩ := mem_restrictDomain_iff.1 hs
      have hsat := hr.2.2 ⟨0, 1, 4, by decide, by decide⟩ (by decide) (by decide)
      exact (satisfiesAxisRule_iff_of_prefers_iff (r₁ := r) _
        (by simp [Ranking.relabel_prefers, Ranking.restrict_prefers, e])
        (by simp [Ranking.relabel_prefers, Ranking.restrict_prefers, e])
        (by simp [Ranking.relabel_prefers, Ranking.restrict_prefers, e])
        (by simp [Ranking.relabel_prefers, Ranking.restrict_prefers, e])
        (by simp [Ranking.relabel_prefers, Ranking.restrict_prefers, e])
        (by simp [Ranking.relabel_prefers, Ranking.restrict_prefers, e])).1 hsat
    · rintro _ ⟨s, hs, rfl⟩
      obtain ⟨r, hr, rfl⟩ := mem_restrictDomain_iff.1 hs
      have hsat := hr.2.2 ⟨0, 2, 4, by decide, by decide⟩ (by decide) (by decide)
      exact (satisfiesAxisRule_iff_of_prefers_iff (r₁ := r) _
        (by simp [Ranking.relabel_prefers, Ranking.restrict_prefers, e])
        (by simp [Ranking.relabel_prefers, Ranking.restrict_prefers, e])
        (by simp [Ranking.relabel_prefers, Ranking.restrict_prefers, e])
        (by simp [Ranking.relabel_prefers, Ranking.restrict_prefers, e])
        (by simp [Ranking.relabel_prefers, Ranking.restrict_prefers, e])
        (by simp [Ranking.relabel_prefers, Ranking.restrict_prefers, e])).1 hsat
  omega

/-- Helper: a chain `a > b > c > d > e` of 5 distinct elements uniquely determines a
`Ranking (Fin 5)`. -/
private theorem ranking_eq_of_chain5 {r₁ r₂ : Ranking (Fin 5)} {a b c d e : Fin 5}
    (hcard : ({a, b, c, d, e} : Finset (Fin 5)).card = 5)
    (h1ab : r₁.Prefers a b) (h1bc : r₁.Prefers b c) (h1cd : r₁.Prefers c d)
    (h1de : r₁.Prefers d e)
    (h2ab : r₂.Prefers a b) (h2bc : r₂.Prefers b c) (h2cd : r₂.Prefers c d)
    (h2de : r₂.Prefers d e) : r₁ = r₂ := by
  have h1ac := r₁.trans _ _ _ h1ab h1bc
  have h1ad := r₁.trans _ _ _ h1ac h1cd
  have h1ae := r₁.trans _ _ _ h1ad h1de
  have h1bd := r₁.trans _ _ _ h1bc h1cd
  have h1be := r₁.trans _ _ _ h1bd h1de
  have h1ce := r₁.trans _ _ _ h1cd h1de
  have h2ac := r₂.trans _ _ _ h2ab h2bc
  have h2ad := r₂.trans _ _ _ h2ac h2cd
  have h2ae := r₂.trans _ _ _ h2ad h2de
  have h2bd := r₂.trans _ _ _ h2bc h2cd
  have h2be := r₂.trans _ _ _ h2bd h2de
  have h2ce := r₂.trans _ _ _ h2cd h2de
  have hall : ∀ x : Fin 5, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e := by
    intro x
    have huniv : ({a, b, c, d, e} : Finset (Fin 5)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hcard)
    have hx : x ∈ ({a, b, c, d, e} : Finset (Fin 5)) := by rw [huniv]; simp
    simpa using hx
  ext x y
  rcases hall x with rfl | rfl | rfl | rfl | rfl <;>
    rcases hall y with rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact iff_of_false (r₁.irrefl _) (r₂.irrefl _)
    | exact iff_of_true (by assumption) (by assumption)
    | exact iff_of_false (fun h ↦ r₁.irrefl _ (r₁.trans _ _ _ h (by assumption)))
        (fun h ↦ r₂.irrefl _ (r₂.trans _ _ _ h (by assumption)))

/-- **Counterexample 3**: Literal `2N3` `S₂(F₃, F₂)` has cardinality at most
`14 < 16 = 2 |F₃| |F₂|`. -/
theorem ncard_constructionS2TwoN3_fishburn3_fishburn2_le :
    (constructionS2TwoN3 (fishburnDomain 3) (fishburnDomain 2)).ncard ≤ 14 := by
  classical
  have : Finite (Ranking (Fin (3 + 2))) := finite_ranking
  have : Finite (Ranking (Fin 4)) := finite_ranking
  let D := constructionS2TwoN3 (fishburnDomain 3) (fishburnDomain 2)
  let D_bot0 : Set (Ranking (Fin (3 + 2))) := { r ∈ D | r.Prefers 4 0 }
  let D_bot4 : Set (Ranking (Fin (3 + 2))) := { r ∈ D | r.Prefers 0 4 }
  have hsub_union : D ⊆ D_bot0 ∪ D_bot4 := by
    intro r hr
    rcases r.total 4 0 (by decide) with h | h
    · exact Or.inl ⟨hr, h⟩
    · exact Or.inr ⟨hr, h⟩
  have hbot4_all : ∀ r ∈ D_bot4, ∀ x : Fin 4, r.Prefers (Fin.castAdd 1 x) 4 := by
    intro r ⟨hr, h04⟩ x
    have h014 : ¬ (r.Prefers 0 1 ∧ r.Prefers 4 1) := by
      have h := (satisfiesAxisRule_twoNBot_iff r 0 1 4).1
        (hr.2.2 ⟨0, 1, 4, by decide, by decide⟩ (by decide) (by decide))
      rwa [hasTriplePos_bot_iff] at h
    have h024 : ¬ (r.Prefers 0 2 ∧ r.Prefers 4 2) := by
      have h := (satisfiesAxisRule_twoNBot_iff r 0 2 4).1
        (hr.2.2 ⟨0, 2, 4, by decide, by decide⟩ (by decide) (by decide))
      rwa [hasTriplePos_bot_iff] at h
    have h034 : ¬ (r.Prefers 0 3 ∧ r.Prefers 4 3) := by
      have h := (satisfiesAxisRule_twoNBot_iff r 0 3 4).1
        (hr.2.2 ⟨0, 3, 4, by decide, by decide⟩ (by decide) (by decide))
      rwa [hasTriplePos_bot_iff] at h
    fin_cases x
    · exact h04
    · exact (r.total 1 4 (by decide)).resolve_right (fun h ↦ h014 ⟨r.trans _ _ _ h04 h, h⟩)
    · exact (r.total 2 4 (by decide)).resolve_right (fun h ↦ h024 ⟨r.trans _ _ _ h04 h, h⟩)
    · exact (r.total 3 4 (by decide)).resolve_right (fun h ↦ h034 ⟨r.trans _ _ _ h04 h, h⟩)
  let drop4 : Ranking (Fin (3 + 2)) → Ranking (Fin 4) := fun r ↦
    { Prefers := fun a b ↦ r.Prefers (Fin.castAdd 1 a) (Fin.castAdd 1 b)
      irrefl := fun _ ↦ r.irrefl _
      trans := fun _ _ _ ↦ r.trans _ _ _
      total := fun _ _ h ↦ r.total _ _ (fun heq ↦ h (Fin.castAdd_injective 4 1 heq)) }
  have hlt4_of_ne : ∀ x : Fin (3 + 2), x ≠ 4 → x.val < 4 := by
    intro x hx
    have h4val : (4 : Fin (3 + 2)).val = 4 := rfl
    have hne : x.val ≠ 4 := fun h ↦ hx (Fin.ext (h.trans h4val.symm))
    omega
  have hdrop4_inj : Set.InjOn drop4 D_bot4 := by
    intro r₁ hr₁ r₂ hr₂ heq
    ext x y
    by_cases hx : x = 4
    · by_cases hy : y = 4
      · subst hx; subst hy; exact iff_of_false (r₁.irrefl _) (r₂.irrefl _)
      · subst hx
        have hy4 : y.val < 4 := hlt4_of_ne y hy
        have h1 := hbot4_all r₁ hr₁ ⟨y.val, hy4⟩
        have h2 := hbot4_all r₂ hr₂ ⟨y.val, hy4⟩
        have hyeq : Fin.castAdd 1 ⟨y.val, hy4⟩ = y := Fin.ext rfl
        rw [hyeq] at h1 h2
        exact iff_of_false (fun h ↦ r₁.irrefl _ (r₁.trans _ _ _ h h1))
          (fun h ↦ r₂.irrefl _ (r₂.trans _ _ _ h h2))
    · by_cases hy : y = 4
      · subst hy
        have hx4 : x.val < 4 := hlt4_of_ne x hx
        have h1 := hbot4_all r₁ hr₁ ⟨x.val, hx4⟩
        have h2 := hbot4_all r₂ hr₂ ⟨x.val, hx4⟩
        have hxeq : Fin.castAdd 1 ⟨x.val, hx4⟩ = x := Fin.ext rfl
        rw [hxeq] at h1 h2
        exact iff_of_true h1 h2
      · have hx4 : x.val < 4 := hlt4_of_ne x hx
        have hy4 : y.val < 4 := hlt4_of_ne y hy
        have hxy := congrArg (fun s : Ranking (Fin 4) ↦ s.Prefers ⟨x.val, hx4⟩ ⟨y.val, hy4⟩) heq
        simpa [drop4, Fin.ext_iff] using hxy
  have hcard4 : D_bot4.ncard ≤ 7 := by
    have hle7 : (drop4 '' D_bot4).ncard ≤ 7 := by
      refine ncard_le_seven_of_twoN1_twoN3 ?_ ?_ ?_
      · rintro _ ⟨r, hr, rfl⟩
        have hsat := (mem_fishburnDomain_iff.1 hr.1.1) ⟨0, 1, 2, by decide, by decide⟩
        have hrule : fishburnAssignment 3 ⟨0, 1, 2, by decide, by decide⟩ = AxisNeverRule.twoNOne :=
          fishburnAssignment_of_even (by decide)
        rw [hrule] at hsat
        exact (satisfiesAxisRule_iff_of_prefers_iff (r₁ := prefixRanking r) (r₂ := drop4 r) _
          (by rw [prefixRanking_prefers]; rfl) (by rw [prefixRanking_prefers]; rfl)
          (by rw [prefixRanking_prefers]; rfl) (by rw [prefixRanking_prefers]; rfl)
          (by rw [prefixRanking_prefers]; rfl) (by rw [prefixRanking_prefers]; rfl)).1 hsat
      · rintro _ ⟨r, hr, rfl⟩
        have hsat := hr.1.2.2 ⟨0, 1, 3, by decide, by decide⟩ (by decide) (by decide)
        exact (satisfiesAxisRule_iff_of_prefers_iff (r₁ := r) (r₂ := drop4 r) _
          Iff.rfl Iff.rfl Iff.rfl Iff.rfl Iff.rfl Iff.rfl).1 hsat
      · rintro _ ⟨r, hr, rfl⟩
        have hsat := hr.1.2.2 ⟨0, 2, 3, by decide, by decide⟩ (by decide) (by decide)
        exact (satisfiesAxisRule_iff_of_prefers_iff (r₁ := r) (r₂ := drop4 r) _
          Iff.rfl Iff.rfl Iff.rfl Iff.rfl Iff.rfl Iff.rfl).1 hsat
    exact (ncard_le_ncard_image_of_injOn hdrop4_inj).trans hle7
  have hbot0_prop : ∀ r ∈ D_bot0,
      r.Prefers 1 0 ∧ r.Prefers 2 0 ∧ r.Prefers 3 0 ∧ r.Prefers 4 0 ∧
      r.Prefers 2 1 ∧ (r.Prefers 3 4 ∨ r.Prefers 3 2) := by
    intro r ⟨hr, h40⟩
    have hn012 : ¬ (r.Prefers 1 0 ∧ r.Prefers 1 2) := by
      have hsat := (mem_fishburnDomain_iff.1 hr.1) ⟨0, 1, 2, by decide, by decide⟩
      have hrule : fishburnAssignment 3 ⟨0, 1, 2, by decide, by decide⟩ = AxisNeverRule.twoNOne :=
        fishburnAssignment_of_even (by decide)
      rw [hrule, satisfiesAxisRule_twoNOne_iff, hasTriplePos_top_iff, prefixRanking_prefers,
        prefixRanking_prefers] at hsat
      exact hsat
    have hn014 : ¬ (r.Prefers 0 1 ∧ r.Prefers 4 1) := by
      have h := (satisfiesAxisRule_twoNBot_iff r 0 1 4).1
        (hr.2.2 ⟨0, 1, 4, by decide, by decide⟩ (by decide) (by decide))
      rwa [hasTriplePos_bot_iff] at h
    have hn024 : ¬ (r.Prefers 0 2 ∧ r.Prefers 4 2) := by
      have h := (satisfiesAxisRule_twoNBot_iff r 0 2 4).1
        (hr.2.2 ⟨0, 2, 4, by decide, by decide⟩ (by decide) (by decide))
      rwa [hasTriplePos_bot_iff] at h
    have hn034 : ¬ (r.Prefers 0 3 ∧ r.Prefers 4 3) := by
      have h := (satisfiesAxisRule_twoNBot_iff r 0 3 4).1
        (hr.2.2 ⟨0, 3, 4, by decide, by decide⟩ (by decide) (by decide))
      rwa [hasTriplePos_bot_iff] at h
    have hn234 : ¬ (r.Prefers 2 3 ∧ r.Prefers 4 3) := by
      have h := (satisfiesAxisRule_twoNBot_iff r 2 3 4).1
        (hr.2.2 ⟨2, 3, 4, by decide, by decide⟩ (by decide) (by decide))
      rwa [hasTriplePos_bot_iff] at h
    have h10 : r.Prefers 1 0 := (r.total 1 0 (by decide)).resolve_right
      (fun h ↦ hn014 ⟨h, r.trans _ _ _ h40 h⟩)
    have h20 : r.Prefers 2 0 := (r.total 2 0 (by decide)).resolve_right
      (fun h ↦ hn024 ⟨h, r.trans _ _ _ h40 h⟩)
    have h30 : r.Prefers 3 0 := (r.total 3 0 (by decide)).resolve_right
      (fun h ↦ hn034 ⟨h, r.trans _ _ _ h40 h⟩)
    have h21 : r.Prefers 2 1 := (r.total 2 1 (by decide)).resolve_right
      (fun h ↦ hn012 ⟨h10, h⟩)
    have h34_or_32 : r.Prefers 3 4 ∨ r.Prefers 3 2 := by
      rcases r.total 3 4 (by decide) with h | h
      · exact Or.inl h
      · rcases r.total 3 2 (by decide) with h2 | h2
        · exact Or.inr h2
        · exfalso; exact hn234 ⟨h2, h⟩
    exact ⟨h10, h20, h30, h40, h21, h34_or_32⟩
  let code0 : Ranking (Fin (3 + 2)) → Fin 7 := fun r ↦
    if r.Prefers 3 4 then
      if r.Prefers 2 3 then
        if r.Prefers 1 3 then 0 else if r.Prefers 1 4 then 1 else 2
      else if r.Prefers 2 4 then
        if r.Prefers 1 4 then 3 else 4
      else 5
    else 6
  have hchar0 : ∀ r ∈ D_bot0,
      (code0 r = 0 → r.Prefers 2 1 ∧ r.Prefers 1 3 ∧ r.Prefers 3 4 ∧ r.Prefers 4 0) ∧
      (code0 r = 1 → r.Prefers 2 3 ∧ r.Prefers 3 1 ∧ r.Prefers 1 4 ∧ r.Prefers 4 0) ∧
      (code0 r = 2 → r.Prefers 2 3 ∧ r.Prefers 3 4 ∧ r.Prefers 4 1 ∧ r.Prefers 1 0) ∧
      (code0 r = 3 → r.Prefers 3 2 ∧ r.Prefers 2 1 ∧ r.Prefers 1 4 ∧ r.Prefers 4 0) ∧
      (code0 r = 4 → r.Prefers 3 2 ∧ r.Prefers 2 4 ∧ r.Prefers 4 1 ∧ r.Prefers 1 0) ∧
      (code0 r = 5 → r.Prefers 3 4 ∧ r.Prefers 4 2 ∧ r.Prefers 2 1 ∧ r.Prefers 1 0) ∧
      (code0 r = 6 → r.Prefers 4 3 ∧ r.Prefers 3 2 ∧ r.Prefers 2 1 ∧ r.Prefers 1 0) := by
    intro r hr
    have hp := hbot0_prop r hr
    have hnot : ∀ a b : Fin 5, a ≠ b → ¬ r.Prefers a b → r.Prefers b a :=
      fun a b hab h ↦ (r.total a b hab).resolve_left h
    dsimp only [code0]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hc; split_ifs at hc with h34 h23 h13
      all_goals try (exfalso; revert hc; decide)
      exact ⟨hp.2.2.2.2.1, h13, h34, hp.2.2.2.1⟩
    · intro hc; split_ifs at hc with h34 h23 h13 h14
      all_goals try (exfalso; revert hc; decide)
      exact ⟨h23, hnot 1 3 (by decide) h13, h14, hp.2.2.2.1⟩
    · intro hc; split_ifs at hc with h34 h23 h13 h14
      all_goals try (exfalso; revert hc; decide)
      exact ⟨h23, h34, hnot 1 4 (by decide) h14, hp.1⟩
    · intro hc; split_ifs at hc with h34 h23 h13 h14 h24 h14'
      all_goals try (exfalso; revert hc; decide)
      exact ⟨hnot 2 3 (by decide) h23, hp.2.2.2.2.1, h14', hp.2.2.2.1⟩
    · intro hc; split_ifs at hc with h34 h23 h13 h14 h24 h14'
      all_goals try (exfalso; revert hc; decide)
      exact ⟨hnot 2 3 (by decide) h23, h24, hnot 1 4 (by decide) h14', hp.1⟩
    · intro hc; split_ifs at hc with h34 h23 h13 h14 h24
      all_goals try (exfalso; revert hc; decide)
      exact ⟨h34, hnot 2 4 (by decide) h24, hp.2.2.2.2.1, hp.1⟩
    · intro hc; split_ifs at hc with h34
      all_goals try (exfalso; revert hc; decide)
      exact ⟨hnot 3 4 (by decide) h34, hp.2.2.2.2.2.resolve_left h34, hp.2.2.2.2.1, hp.1⟩
  have hcode0_inj : Set.InjOn code0 D_bot0 := by
    intro r₁ hr₁ r₂ hr₂ heq
    have c1 := hchar0 r₁ hr₁
    have c2 := hchar0 r₂ hr₂
    generalize h : code0 r₁ = c
    fin_cases c
    · have h1 := c1.1 h; have h2 := c2.1 (heq.symm.trans h)
      exact ranking_eq_of_chain5 (by decide) h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
        h2.1 h2.2.1 h2.2.2.1 h2.2.2.2
    · have h1 := c1.2.1 h; have h2 := c2.2.1 (heq.symm.trans h)
      exact ranking_eq_of_chain5 (by decide) h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
        h2.1 h2.2.1 h2.2.2.1 h2.2.2.2
    · have h1 := c1.2.2.1 h; have h2 := c2.2.2.1 (heq.symm.trans h)
      exact ranking_eq_of_chain5 (by decide) h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
        h2.1 h2.2.1 h2.2.2.1 h2.2.2.2
    · have h1 := c1.2.2.2.1 h; have h2 := c2.2.2.2.1 (heq.symm.trans h)
      exact ranking_eq_of_chain5 (by decide) h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
        h2.1 h2.2.1 h2.2.2.1 h2.2.2.2
    · have h1 := c1.2.2.2.2.1 h; have h2 := c2.2.2.2.2.1 (heq.symm.trans h)
      exact ranking_eq_of_chain5 (by decide) h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
        h2.1 h2.2.1 h2.2.2.1 h2.2.2.2
    · have h1 := c1.2.2.2.2.2.1 h; have h2 := c2.2.2.2.2.2.1 (heq.symm.trans h)
      exact ranking_eq_of_chain5 (by decide) h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
        h2.1 h2.2.1 h2.2.2.1 h2.2.2.2
    · have h1 := c1.2.2.2.2.2.2 h; have h2 := c2.2.2.2.2.2.2 (heq.symm.trans h)
      exact ranking_eq_of_chain5 (by decide) h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
        h2.1 h2.2.1 h2.2.2.1 h2.2.2.2
  have hcard0 : D_bot0.ncard ≤ 7 := by
    calc D_bot0.ncard
        ≤ (code0 '' D_bot0).ncard := ncard_le_ncard_image_of_injOn hcode0_inj
      _ ≤ (Set.univ : Set (Fin 7)).ncard := Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      _ = 7 := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  calc D.ncard
      ≤ (D_bot0 ∪ D_bot4).ncard := Set.ncard_le_ncard hsub_union (Set.toFinite _)
    _ ≤ D_bot0.ncard + D_bot4.ncard := Set.ncard_union_le _ _
    _ ≤ 7 + 7 := Nat.add_le_add hcard0 hcard4
    _ = 14 := rfl

/-- **Peak-pit concatenation obstruction**: No peak-pit domain (under any societal axis) on
`A ⊕ B` can contain all concatenations `uv` and reversed concatenations `vu` whenever `A` has at
least two distinct elements, `D₁` is ample, `B` is nonempty, and `D₂` is nonempty. -/
theorem not_satisfiesPeakPit_of_contains_both_concats {A B : Type*}
    {D₁ : Set (Ranking A)} {D₂ : Set (Ranking B)} {D : Set (Ranking (A ⊕ B))}
    (a₁ a₂ : A) (ha : a₁ ≠ a₂) (b : B)
    (hamp : IsAmple D₁) (hne₂ : D₂.Nonempty)
    (hcat : ∀ u ∈ D₁, ∀ v ∈ D₂, concatRanking u v ∈ D)
    (hrev : ∀ u ∈ D₁, ∀ v ∈ D₂, concatRankingRev u v ∈ D) :
    ¬ SatisfiesPeakPit D := by
  classical
  intro hpp
  obtain ⟨v, hv⟩ := hne₂
  have h2 : 2 ≤ (restrictDomain D₁ (({a₁, a₂} : Finset A) : Set A)).ncard :=
    (isAbundant_iff.1 (isAmple_iff.1 hamp)) {a₁, a₂} (Finset.card_pair ha)
  have : Finite (Ranking (({a₁, a₂} : Finset A) : Set A)) := finite_ranking
  have hpair_u : ∃ u₁ ∈ D₁, ∃ u₂ ∈ D₁, u₁.Prefers a₁ a₂ ∧ u₂.Prefers a₂ a₁ := by
    obtain ⟨s₁, hs₁, s₂, hs₂, hsne⟩ :=
      (Set.one_lt_ncard (s := restrictDomain D₁ (({a₁, a₂} : Finset A) : Set A))
        (Set.toFinite _)).1 (by omega)
    obtain ⟨u₁, hu₁, rfl⟩ := mem_restrictDomain_iff.1 hs₁
    obtain ⟨u₂, hu₂, rfl⟩ := mem_restrictDomain_iff.1 hs₂
    have hdiff : u₁.Prefers a₁ a₂ ∧ u₂.Prefers a₂ a₁ ∨ u₁.Prefers a₂ a₁ ∧ u₂.Prefers a₁ a₂ := by
      rcases u₁.total a₁ a₂ ha with h1 | h1 <;> rcases u₂.total a₁ a₂ ha with h2 | h2
      · exfalso; apply hsne; ext ⟨x, hx⟩ ⟨y, hy⟩
        simp only [Ranking.restrict_prefers]
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact iff_of_false (u₁.irrefl _) (u₂.irrefl _)
        · exact iff_of_true h1 h2
        · exact iff_of_false (fun h ↦ u₁.irrefl _ (u₁.trans _ _ _ h1 h))
            (fun h ↦ u₂.irrefl _ (u₂.trans _ _ _ h2 h))
        · exact iff_of_false (u₁.irrefl _) (u₂.irrefl _)
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exfalso; apply hsne; ext ⟨x, hx⟩ ⟨y, hy⟩
        simp only [Ranking.restrict_prefers]
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact iff_of_false (u₁.irrefl _) (u₂.irrefl _)
        · exact iff_of_false (fun h ↦ u₁.irrefl _ (u₁.trans _ _ _ h h1))
            (fun h ↦ u₂.irrefl _ (u₂.trans _ _ _ h h2))
        · exact iff_of_true h1 h2
        · exact iff_of_false (u₁.irrefl _) (u₂.irrefl _)
    rcases hdiff with h | h
    · exact ⟨u₁, hu₁, u₂, hu₂, h⟩
    · exact ⟨u₂, hu₂, u₁, hu₁, h.2, h.1⟩
  obtain ⟨u₁, hu₁, u₂, hu₂, h12, h21⟩ := hpair_u
  obtain ⟨p, hp_pp, hnev⟩ := (satisfiesPeakPit_iff.1 hpp) (Sum.inl a₁) (Sum.inl a₂) (Sum.inr b)
    (fun h ↦ ha (Sum.inl.inj h)) (fun h ↦ by cases h) (fun h ↦ by cases h)
  rcases hp_pp with rfl | rfl
  · rcases hnev with h | h | h
    · exact (satisfiesNeverOn_iff.1 h) (concatRanking u₁ v) (hcat u₁ hu₁ v hv)
        ((hasTriplePos_top_iff _ _ _ _).2
          ⟨concatRanking_prefers_inl.2 h12, concatRanking_prefers_inl_inr a₁ b⟩)
    · exact (satisfiesNeverOn_iff.1 h) (concatRanking u₂ v) (hcat u₂ hu₂ v hv)
        ((hasTriplePos_top_iff _ _ _ _).2
          ⟨concatRanking_prefers_inl.2 h21, concatRanking_prefers_inl_inr a₂ b⟩)
    · exact (satisfiesNeverOn_iff.1 h) (concatRankingRev u₁ v) (hrev u₁ hu₁ v hv)
        ((hasTriplePos_top_iff _ _ _ _).2
          ⟨concatRankingRev_prefers_inr_inl b a₁, concatRankingRev_prefers_inr_inl b a₂⟩)
  · rcases hnev with h | h | h
    · exact (satisfiesNeverOn_iff.1 h) (concatRankingRev u₂ v) (hrev u₂ hu₂ v hv)
        ((hasTriplePos_bot_iff _ _ _ _).2
          ⟨concatRankingRev_prefers_inl.2 h21, concatRankingRev_prefers_inr_inl b a₁⟩)
    · exact (satisfiesNeverOn_iff.1 h) (concatRankingRev u₁ v) (hrev u₁ hu₁ v hv)
        ((hasTriplePos_bot_iff _ _ _ _).2
          ⟨concatRankingRev_prefers_inl.2 h12, concatRankingRev_prefers_inr_inl b a₂⟩)
    · exact (satisfiesNeverOn_iff.1 h) (concatRanking u₁ v) (hcat u₁ hu₁ v hv)
        ((hasTriplePos_bot_iff _ _ _ _).2
          ⟨concatRanking_prefers_inl_inr a₁ b, concatRanking_prefers_inl_inr a₂ b⟩)

end Counterexamples

end Papers.arxiv_2601_07336
