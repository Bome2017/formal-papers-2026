module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Blekanov I., Gubar E., Fan X., "Bridging
   Semantics and Behavior: An Agent-Based Evolutionary Model of Topic Competition with
   BERTopic", arXiv:2608.20996 (v1), https://arxiv.org/abs/2608.20996v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.DeriveFintype

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Post Engagement Deciles and Interaction-Weighted Topic Payoffs

Formalization of the post-processing payoff module (Section 3.3) and the interaction-dimension
weighting analysis (Section 4.4) from Blekanov, Gubar, and Fan, *Bridging Semantics and Behavior:
An Agent-Based Evolutionary Model of Topic Competition with BERTopic* (`arXiv:2608.20996v1`).

Each social-media post is stratified across likes, comments, and reposts into ten engagement decile
tiers $\{1, \dots, 10\}$ (`PostRanks`), inducing an equal-weight individual post payoff $q \in
[1, 10]$ (`postPayoff`), an average topic payoff $p_i \in [1, 10]$ (`topicPayoff`), and their
interaction-weighted generalizations $\tilde{q}$ (`weightedPostPayoff`) and $\tilde{p}_i$
(`weightedTopicPayoff`) parameterized by $(\beta, \gamma, \delta) \in [1, 3]^3$
(`IsInteractionWeightTriple`). We establish sharp interval bounds, extremal characterizations,
mean-decile linear decomposition, strict additive and multiplicative comparison bounds explaining
the payoff shifts under $(\beta, \gamma, \delta) = (1, 3/2, 5/2)$ and $(1, 5/2, 3/2)$, and an
explicit Euclidean-division post corpus realization (`balancedDecileFin10`,
`canonicalTopicCorpus`) attaining arbitrary feasible integer decile sums.

## Main declarations

* `Papers.arxiv_2608_20996.PostRanks`, `Papers.arxiv_2608_20996.minPostRanks`,
  `Papers.arxiv_2608_20996.maxPostRanks`, `Papers.arxiv_2608_20996.card_postRanks`:
  decile-tier carrier (`1000` configurations) and extremal post rank profiles.
* `Papers.arxiv_2608_20996.PostRanks.likesDecile`,
  `Papers.arxiv_2608_20996.PostRanks.commentsDecile`,
  `Papers.arxiv_2608_20996.PostRanks.repostsDecile`: $1$-indexed decile tiers in
  $\{1, \dots, 10\}$ (exported into `Papers.arxiv_2608_20996`).
* `Papers.arxiv_2608_20996.postPayoff`, `Papers.arxiv_2608_20996.postPayoff_mem_Icc`,
  `Papers.arxiv_2608_20996.postPayoff_eq_one_iff`,
  `Papers.arxiv_2608_20996.postPayoff_eq_ten_iff`,
  `Papers.arxiv_2608_20996.postPayoff_mono`: individual post payoff $q = (R_l + R_c + R_r) / 3$,
  sharp $[1, 10]$ bounds, extremal characterizations, and componentwise monotonicity.
* `Papers.arxiv_2608_20996.topicPayoff`, `Papers.arxiv_2608_20996.topicPayoff_mem_Icc`,
  `Papers.arxiv_2608_20996.topicPayoff_eq_one_iff`,
  `Papers.arxiv_2608_20996.topicPayoff_eq_ten_iff`: average topic payoff over a finite post set.
* `Papers.arxiv_2608_20996.IsInteractionWeightTriple`,
  `Papers.arxiv_2608_20996.weightedPostPayoff`,
  `Papers.arxiv_2608_20996.weightedTopicPayoff`,
  `Papers.arxiv_2608_20996.meanLikesDecile`,
  `Papers.arxiv_2608_20996.meanCommentsDecile`,
  `Papers.arxiv_2608_20996.meanRepostsDecile`,
  `Papers.arxiv_2608_20996.weightedTopicPayoff_eq_linear_meanDeciles`: interaction-weighted
  post and topic payoffs, base-case specialization at $(1, 1, 1)$, sharp $[1, 30]$ bounds, and
  linear decomposition into topic mean deciles.
* `Papers.arxiv_2608_20996.topicPayoff_add_le_weightedTopicPayoff`,
  `Papers.arxiv_2608_20996.weightedTopicPayoff_le_max_mul_topicPayoff`,
  `Papers.arxiv_2608_20996.weightedTopicPayoff_one_le_max_mul_sub`,
  `Papers.arxiv_2608_20996.topicPayoff_add_two_thirds_le_repost_heavy`,
  `Papers.arxiv_2608_20996.topicPayoff_lt_repost_heavy`,
  `Papers.arxiv_2608_20996.topicPayoff_add_two_thirds_le_comment_heavy`,
  `Papers.arxiv_2608_20996.topicPayoff_lt_comment_heavy`: additive and multiplicative shift
  bounds between unweighted and interaction-weighted topic payoffs.
* `Papers.arxiv_2608_20996.balancedDecileFin10`,
  `Papers.arxiv_2608_20996.sum_balancedDecileFin10_add_one`,
  `Papers.arxiv_2608_20996.canonicalTopicCorpus`,
  `Papers.arxiv_2608_20996.topicPayoff_canonicalTopicCorpus`,
  `Papers.arxiv_2608_20996.weightedTopicPayoff_canonicalTopicCorpus`: exact $N$-post corpus
  realization for arbitrary feasible integer decile sums $(s_L, s_C, s_R) \in [N, 10 N]^3$.

## Source correspondence

* Section 3.3, Equation `\label{post_payoff}`: `postPayoff`, `postPayoff_mem_Icc`,
  `postPayoff_eq_one_iff`, `postPayoff_eq_ten_iff`.
* Section 3.3, Equation `\label{topic_payoff}`: `topicPayoff`, `topicPayoff_mem_Icc`,
  `topicPayoff_eq_one_iff`, `topicPayoff_eq_ten_iff`.
* Section 3.3, Equations `\label{eq:payoff_weighted}` and `\label{eq:weighted_topic_payoff}`:
  `IsInteractionWeightTriple`, `weightedPostPayoff`, `weightedTopicPayoff`,
  `weightedPostPayoff_one_one_one`, `weightedTopicPayoff_one_one_one`,
  `weightedTopicPayoff_eq_linear_meanDeciles`, `weightedTopicPayoff_mem_Icc`.
* Section 4.4, Table `\label{tab:payoff_weighting_comparison}` and interaction weightings
  $(\beta, \gamma, \delta) = (1, 1.5, 2.5)$ and $(1, 2.5, 1.5)$:
  `isInteractionWeightTriple_repost_heavy`, `isInteractionWeightTriple_comment_heavy`,
  `topicPayoff_add_two_thirds_le_repost_heavy`, `repost_heavy_le_five_halves_mul_sub_half`,
  `topicPayoff_lt_repost_heavy`, `topicPayoff_add_two_thirds_le_comment_heavy`,
  `comment_heavy_le_five_halves_mul_sub_half`, `topicPayoff_lt_comment_heavy`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_20996

/-! ### 1. Decile-ranked post engagement carrier -/

/-- Engagement decile tier triple $(R_l, R_c, R_r)$ of an individual social-media post across
likes, comments, and reposts, stored as $0$-indexed `Fin 10` coordinates corresponding to the
$1$-indexed tiers $\{1, \dots, 10\}$ ($0$ represents tier $1$, $9$ represents tier $10$). -/
@[ext]
structure PostRanks where
  /-- Zero-indexed likes decile tier ($0 \mapsto 1$, $\dots$, $9 \mapsto 10$). -/
  likes : Fin 10
  /-- Zero-indexed comments decile tier ($0 \mapsto 1$, $\dots$, $9 \mapsto 10$). -/
  comments : Fin 10
  /-- Zero-indexed reposts decile tier ($0 \mapsto 1$, $\dots$, $9 \mapsto 10$). -/
  reposts : Fin 10
  deriving DecidableEq, Fintype

/-- Lowest-tier post engagement profile $(1, 1, 1)$ (`⟨0, 0, 0⟩` in $0$-indexed `Fin 10` tiers). -/
def minPostRanks : PostRanks := ⟨0, 0, 0⟩

/-- Definitional unfolding of `minPostRanks`. -/
theorem minPostRanks_def : minPostRanks = ⟨0, 0, 0⟩ := rfl

@[simp, grind =]
theorem minPostRanks_likes : minPostRanks.likes = 0 := rfl

@[simp, grind =]
theorem minPostRanks_comments : minPostRanks.comments = 0 := rfl

@[simp, grind =]
theorem minPostRanks_reposts : minPostRanks.reposts = 0 := rfl

/-- Highest-tier post engagement profile $(10, 10, 10)$ (`⟨9, 9, 9⟩` in $0$-indexed `Fin 10`
tiers). -/
def maxPostRanks : PostRanks := ⟨9, 9, 9⟩

/-- Definitional unfolding of `maxPostRanks`. -/
theorem maxPostRanks_def : maxPostRanks = ⟨9, 9, 9⟩ := rfl

@[simp, grind =]
theorem maxPostRanks_likes : maxPostRanks.likes = 9 := rfl

@[simp, grind =]
theorem maxPostRanks_comments : maxPostRanks.comments = 9 := rfl

@[simp, grind =]
theorem maxPostRanks_reposts : maxPostRanks.reposts = 9 := rfl

/-- Default inhabitant of `PostRanks`, given by `minPostRanks`. -/
instance instInhabitedPostRanks : Inhabited PostRanks := ⟨minPostRanks⟩

/-- Canonical equivalence between `PostRanks` and `Fin 10 × Fin 10 × Fin 10`. -/
def postRanksEquiv : PostRanks ≃ Fin 10 × Fin 10 × Fin 10 where
  toFun p := (p.likes, p.comments, p.reposts)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv p := by cases p; rfl
  right_inv t := by rcases t with ⟨_, _, _⟩; rfl

@[simp, grind =]
theorem postRanksEquiv_apply (p : PostRanks) :
    postRanksEquiv p = (p.likes, p.comments, p.reposts) := rfl

@[simp, grind =]
theorem postRanksEquiv_symm_apply (t : Fin 10 × Fin 10 × Fin 10) :
    postRanksEquiv.symm t = ⟨t.1, t.2.1, t.2.2⟩ := rfl

/-- There are exactly $10^3 = 1000$ distinct post decile-rank profiles. -/
@[simp]
theorem card_postRanks : Fintype.card PostRanks = 1000 := by
  rw [Fintype.card_congr postRanksEquiv]
  simp

namespace PostRanks

/-- One-indexed likes decile rank $R_l \in \{1, \dots, 10\}$ of a post. -/
def likesDecile (p : PostRanks) : ℕ := p.likes.val + 1

/-- One-indexed comments decile rank $R_c \in \{1, \dots, 10\}$ of a post. -/
def commentsDecile (p : PostRanks) : ℕ := p.comments.val + 1

/-- One-indexed reposts decile rank $R_r \in \{1, \dots, 10\}$ of a post. -/
def repostsDecile (p : PostRanks) : ℕ := p.reposts.val + 1

/-- Definitional equation for `likesDecile`. -/
theorem likesDecile_def : likesDecile = fun p ↦ p.likes.val + 1 := rfl

/-- Definitional equation for `commentsDecile`. -/
theorem commentsDecile_def : commentsDecile = fun p ↦ p.comments.val + 1 := rfl

/-- Definitional equation for `repostsDecile`. -/
theorem repostsDecile_def : repostsDecile = fun p ↦ p.reposts.val + 1 := rfl

@[simp, grind =]
theorem likesDecile_apply (p : PostRanks) : p.likesDecile = p.likes.val + 1 := rfl

@[simp, grind =]
theorem commentsDecile_apply (p : PostRanks) : p.commentsDecile = p.comments.val + 1 := rfl

@[simp, grind =]
theorem repostsDecile_apply (p : PostRanks) : p.repostsDecile = p.reposts.val + 1 := rfl

/-- Every post has likes decile rank at least $1$. -/
theorem one_le_likesDecile (p : PostRanks) : 1 ≤ p.likesDecile :=
  Nat.succ_le_succ (Nat.zero_le _)

/-- Every post has likes decile rank at most $10$. -/
theorem likesDecile_le_ten (p : PostRanks) : p.likesDecile ≤ 10 :=
  Nat.succ_le_of_lt p.likes.isLt

/-- The likes decile rank of a post lies in the integer interval $[1, 10]$. -/
theorem likesDecile_mem_Icc_one_ten (p : PostRanks) : p.likesDecile ∈ Set.Icc 1 10 :=
  ⟨p.one_le_likesDecile, p.likesDecile_le_ten⟩

/-- Every post has comments decile rank at least $1$. -/
theorem one_le_commentsDecile (p : PostRanks) : 1 ≤ p.commentsDecile :=
  Nat.succ_le_succ (Nat.zero_le _)

/-- Every post has comments decile rank at most $10$. -/
theorem commentsDecile_le_ten (p : PostRanks) : p.commentsDecile ≤ 10 :=
  Nat.succ_le_of_lt p.comments.isLt

/-- The comments decile rank of a post lies in the integer interval $[1, 10]$. -/
theorem commentsDecile_mem_Icc_one_ten (p : PostRanks) : p.commentsDecile ∈ Set.Icc 1 10 :=
  ⟨p.one_le_commentsDecile, p.commentsDecile_le_ten⟩

/-- Every post has reposts decile rank at least $1$. -/
theorem one_le_repostsDecile (p : PostRanks) : 1 ≤ p.repostsDecile :=
  Nat.succ_le_succ (Nat.zero_le _)

/-- Every post has reposts decile rank at most $10$. -/
theorem repostsDecile_le_ten (p : PostRanks) : p.repostsDecile ≤ 10 :=
  Nat.succ_le_of_lt p.reposts.isLt

/-- The reposts decile rank of a post lies in the integer interval $[1, 10]$. -/
theorem repostsDecile_mem_Icc_one_ten (p : PostRanks) : p.repostsDecile ∈ Set.Icc 1 10 :=
  ⟨p.one_le_repostsDecile, p.repostsDecile_le_ten⟩

end PostRanks

export PostRanks (likesDecile commentsDecile repostsDecile
  likesDecile_def commentsDecile_def repostsDecile_def
  likesDecile_apply commentsDecile_apply repostsDecile_apply
  one_le_likesDecile likesDecile_le_ten likesDecile_mem_Icc_one_ten
  one_le_commentsDecile commentsDecile_le_ten commentsDecile_mem_Icc_one_ten
  one_le_repostsDecile repostsDecile_le_ten repostsDecile_mem_Icc_one_ten)

/-! ### 2. Individual post payoff -/

/-- Unweighted individual post payoff $q = (R_l + R_c + R_r) / 3$, defined as the arithmetic mean
of the post's $1$-indexed decile ranks across likes, comments, and reposts. -/
noncomputable def postPayoff (p : PostRanks) : ℝ :=
  ((p.likesDecile : ℝ) + (p.commentsDecile : ℝ) + (p.repostsDecile : ℝ)) / 3

/-- Definitional unfolding of `postPayoff`. -/
theorem postPayoff_def (p : PostRanks) :
    postPayoff p =
      ((p.likesDecile : ℝ) + (p.commentsDecile : ℝ) + (p.repostsDecile : ℝ)) / 3 := rfl

/-- The lowest-tier post profile `minPostRanks` has individual payoff $1$. -/
@[simp]
theorem postPayoff_minPostRanks : postPayoff minPostRanks = 1 := by
  rw [postPayoff_def]
  simp only [likesDecile_apply, commentsDecile_apply, repostsDecile_apply,
    minPostRanks_likes, minPostRanks_comments, minPostRanks_reposts, Fin.val_zero]
  norm_num

/-- The highest-tier post profile `maxPostRanks` has individual payoff $10$. -/
@[simp]
theorem postPayoff_maxPostRanks : postPayoff maxPostRanks = 10 := by
  rw [postPayoff_def]
  simp only [likesDecile_apply, commentsDecile_apply, repostsDecile_apply,
    maxPostRanks_likes, maxPostRanks_comments, maxPostRanks_reposts]
  norm_num

private lemma nat_deciles_real_bounds (p : PostRanks) :
    (1 : ℝ) ≤ p.likesDecile ∧ (p.likesDecile : ℝ) ≤ 10 ∧
    (1 : ℝ) ≤ p.commentsDecile ∧ (p.commentsDecile : ℝ) ≤ 10 ∧
    (1 : ℝ) ≤ p.repostsDecile ∧ (p.repostsDecile : ℝ) ≤ 10 :=
  ⟨by exact_mod_cast p.one_le_likesDecile, by exact_mod_cast p.likesDecile_le_ten,
   by exact_mod_cast p.one_le_commentsDecile, by exact_mod_cast p.commentsDecile_le_ten,
   by exact_mod_cast p.one_le_repostsDecile, by exact_mod_cast p.repostsDecile_le_ten⟩

/-- Every individual post payoff is at least $1$. -/
theorem one_le_postPayoff (p : PostRanks) : 1 ≤ postPayoff p := by
  obtain ⟨hl, _, hc, _, hr, _⟩ := nat_deciles_real_bounds p
  rw [postPayoff_def]
  linarith

/-- Every individual post payoff is at most $10$. -/
theorem postPayoff_le_ten (p : PostRanks) : postPayoff p ≤ 10 := by
  obtain ⟨_, hl, _, hc, _, hr⟩ := nat_deciles_real_bounds p
  rw [postPayoff_def]
  linarith

/-- Every individual post payoff lies in the closed interval $[1, 10]$. -/
theorem postPayoff_mem_Icc (p : PostRanks) : postPayoff p ∈ Set.Icc 1 10 :=
  ⟨one_le_postPayoff p, postPayoff_le_ten p⟩

/-- Every individual post payoff is strictly positive. -/
theorem postPayoff_pos (p : PostRanks) : 0 < postPayoff p :=
  lt_of_lt_of_le zero_lt_one (one_le_postPayoff p)

/-- An individual post payoff equals the lower bound $1$ if and only if all three deciles are
minimal (`p = minPostRanks`). -/
theorem postPayoff_eq_one_iff (p : PostRanks) : postPayoff p = 1 ↔ p = minPostRanks := by
  constructor
  · intro h
    rw [postPayoff_def] at h
    have hsum_real : (p.likesDecile + p.commentsDecile + p.repostsDecile : ℕ) = (3 : ℝ) := by
      push_cast
      linarith
    have hsum : p.likesDecile + p.commentsDecile + p.repostsDecile = 3 := by
      exact_mod_cast hsum_real
    simp only [likesDecile_apply, commentsDecile_apply, repostsDecile_apply] at hsum
    ext <;> simp <;> omega
  · rintro rfl
    exact postPayoff_minPostRanks

/-- An individual post payoff equals the upper bound $10$ if and only if all three deciles are
maximal (`p = maxPostRanks`). -/
theorem postPayoff_eq_ten_iff (p : PostRanks) : postPayoff p = 10 ↔ p = maxPostRanks := by
  constructor
  · intro h
    rw [postPayoff_def] at h
    have hsum_real : (p.likesDecile + p.commentsDecile + p.repostsDecile : ℕ) = (30 : ℝ) := by
      push_cast
      linarith
    have hsum : p.likesDecile + p.commentsDecile + p.repostsDecile = 30 := by
      exact_mod_cast hsum_real
    simp only [likesDecile_apply, commentsDecile_apply, repostsDecile_apply] at hsum
    have hl := p.likes.isLt
    have hc := p.comments.isLt
    have hr := p.reposts.isLt
    ext <;> simp <;> omega
  · rintro rfl
    exact postPayoff_maxPostRanks

private lemma decile_real_le_of_fin_le {a b : Fin 10} (h : a ≤ b) :
    ((a.val + 1 : ℕ) : ℝ) ≤ ((b.val + 1 : ℕ) : ℝ) := by
  exact_mod_cast Nat.succ_le_succ (Fin.le_def.mp h)

private lemma decile_real_lt_of_fin_lt {a b : Fin 10} (h : a < b) :
    ((a.val + 1 : ℕ) : ℝ) < ((b.val + 1 : ℕ) : ℝ) := by
  exact_mod_cast Nat.succ_lt_succ (Fin.lt_def.mp h)

/-- `postPayoff` is monotone with respect to each of the three engagement decile coordinates. -/
theorem postPayoff_mono {p q : PostRanks} (hl : p.likes ≤ q.likes)
    (hc : p.comments ≤ q.comments) (hr : p.reposts ≤ q.reposts) :
    postPayoff p ≤ postPayoff q := by
  have hl' := decile_real_le_of_fin_le hl
  have hc' := decile_real_le_of_fin_le hc
  have hr' := decile_real_le_of_fin_le hr
  rw [postPayoff_def, postPayoff_def]
  simp only [likesDecile_apply, commentsDecile_apply, repostsDecile_apply]
  linarith

/-- Increasing the likes tier strictly increases `postPayoff` whenever comments and reposts tiers do
not decrease. -/
theorem postPayoff_lt_of_likes_lt {p q : PostRanks} (hl : p.likes < q.likes)
    (hc : p.comments ≤ q.comments) (hr : p.reposts ≤ q.reposts) :
    postPayoff p < postPayoff q := by
  have hl' := decile_real_lt_of_fin_lt hl
  have hc' := decile_real_le_of_fin_le hc
  have hr' := decile_real_le_of_fin_le hr
  rw [postPayoff_def, postPayoff_def]
  simp only [likesDecile_apply, commentsDecile_apply, repostsDecile_apply]
  linarith

/-- Increasing the comments tier strictly increases `postPayoff` whenever likes and reposts tiers do
not decrease. -/
theorem postPayoff_lt_of_comments_lt {p q : PostRanks} (hl : p.likes ≤ q.likes)
    (hc : p.comments < q.comments) (hr : p.reposts ≤ q.reposts) :
    postPayoff p < postPayoff q := by
  have hl' := decile_real_le_of_fin_le hl
  have hc' := decile_real_lt_of_fin_lt hc
  have hr' := decile_real_le_of_fin_le hr
  rw [postPayoff_def, postPayoff_def]
  simp only [likesDecile_apply, commentsDecile_apply, repostsDecile_apply]
  linarith

/-- Increasing the reposts tier strictly increases `postPayoff` whenever likes and comments tiers do
not decrease. -/
theorem postPayoff_lt_of_reposts_lt {p q : PostRanks} (hl : p.likes ≤ q.likes)
    (hc : p.comments ≤ q.comments) (hr : p.reposts < q.reposts) :
    postPayoff p < postPayoff q := by
  have hl' := decile_real_le_of_fin_le hl
  have hc' := decile_real_le_of_fin_le hc
  have hr' := decile_real_lt_of_fin_lt hr
  rw [postPayoff_def, postPayoff_def]
  simp only [likesDecile_apply, commentsDecile_apply, repostsDecile_apply]
  linarith

/-! ### Private averaging helpers on nonempty finite sets -/

private lemma finset_le_avg {κ : Type*} {T : Finset κ} (hT : T.Nonempty) {f : κ → ℝ} {a : ℝ}
    (ha : ∀ k ∈ T, a ≤ f k) : a ≤ (∑ k ∈ T, f k) / (T.card : ℝ) := by
  have hpos : (0 : ℝ) < T.card := Nat.cast_pos.mpr hT.card_pos
  rw [le_div_iff₀ hpos, mul_comm]
  simpa [nsmul_eq_mul] using Finset.card_nsmul_le_sum T f a ha

private lemma finset_avg_le {κ : Type*} {T : Finset κ} (hT : T.Nonempty) {f : κ → ℝ} {b : ℝ}
    (hb : ∀ k ∈ T, f k ≤ b) : (∑ k ∈ T, f k) / (T.card : ℝ) ≤ b := by
  have hpos : (0 : ℝ) < T.card := Nat.cast_pos.mpr hT.card_pos
  rw [div_le_iff₀ hpos, mul_comm]
  simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul T f b hb

private lemma finset_avg_eq_lower_iff {κ : Type*} {T : Finset κ} (hT : T.Nonempty) {f : κ → ℝ}
    {a : ℝ} (ha : ∀ k ∈ T, a ≤ f k) :
    (∑ k ∈ T, f k) / (T.card : ℝ) = a ↔ ∀ k ∈ T, f k = a := by
  have hpos : (0 : ℝ) < T.card := Nat.cast_pos.mpr hT.card_pos
  rw [div_eq_iff hpos.ne', mul_comm]
  have hconst : (T.card : ℝ) * a = ∑ _k ∈ T, a := by simp
  rw [hconst, eq_comm]
  simpa [eq_comm] using (Finset.sum_eq_sum_iff_of_le (s := T) (f := fun _ ↦ a) (g := f) ha)

private lemma finset_avg_eq_upper_iff {κ : Type*} {T : Finset κ} (hT : T.Nonempty) {f : κ → ℝ}
    {b : ℝ} (hb : ∀ k ∈ T, f k ≤ b) :
    (∑ k ∈ T, f k) / (T.card : ℝ) = b ↔ ∀ k ∈ T, f k = b := by
  have hpos : (0 : ℝ) < T.card := Nat.cast_pos.mpr hT.card_pos
  rw [div_eq_iff hpos.ne', mul_comm]
  have hconst : (T.card : ℝ) * b = ∑ _k ∈ T, b := by simp
  rw [hconst]
  exact Finset.sum_eq_sum_iff_of_le hb

/-! ### 3. Average topic payoff -/

/-- Unweighted average topic payoff $p_i = \frac{1}{|T|} \sum_{k \in T} q_k$ across a finite post
collection $T$. -/
noncomputable def topicPayoff {κ : Type*} (T : Finset κ) (posts : κ → PostRanks) : ℝ :=
  (∑ k ∈ T, postPayoff (posts k)) / (T.card : ℝ)

/-- Definitional unfolding of `topicPayoff`. -/
theorem topicPayoff_def {κ : Type*} (T : Finset κ) (posts : κ → PostRanks) :
    topicPayoff T posts = (∑ k ∈ T, postPayoff (posts k)) / (T.card : ℝ) := rfl

@[simp]
theorem topicPayoff_empty {κ : Type*} (posts : κ → PostRanks) :
    topicPayoff (∅ : Finset κ) posts = 0 := by
  simp [topicPayoff_def]

@[simp]
theorem topicPayoff_singleton {κ : Type*} (k : κ) (posts : κ → PostRanks) :
    topicPayoff {k} posts = postPayoff (posts k) := by
  simp [topicPayoff_def]

/-- On a nonempty topic whose posts all have rank profile `p`, the average topic payoff equals
`postPayoff p`. -/
theorem topicPayoff_const {κ : Type*} {T : Finset κ} (hT : T.Nonempty) (p : PostRanks) :
    topicPayoff T (fun _ ↦ p) = postPayoff p := by
  have hne : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.card_ne_zero
  rw [topicPayoff_def, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hne]

/-- Every nonempty topic has average payoff at least $1$. -/
theorem one_le_topicPayoff {κ : Type*} {T : Finset κ} (hT : T.Nonempty)
    (posts : κ → PostRanks) : 1 ≤ topicPayoff T posts :=
  finset_le_avg hT fun k _ ↦ one_le_postPayoff (posts k)

/-- Every nonempty topic has average payoff at most $10$. -/
theorem topicPayoff_le_ten {κ : Type*} {T : Finset κ} (hT : T.Nonempty)
    (posts : κ → PostRanks) : topicPayoff T posts ≤ 10 :=
  finset_avg_le hT fun k _ ↦ postPayoff_le_ten (posts k)

/-- For any nonempty topic $T$, the average topic payoff lies in $[1, 10]$. -/
theorem topicPayoff_mem_Icc {κ : Type*} {T : Finset κ} (hT : T.Nonempty)
    (posts : κ → PostRanks) : topicPayoff T posts ∈ Set.Icc 1 10 :=
  ⟨one_le_topicPayoff hT posts, topicPayoff_le_ten hT posts⟩

/-- Every nonempty topic has strictly positive average payoff. -/
theorem topicPayoff_pos {κ : Type*} {T : Finset κ} (hT : T.Nonempty)
    (posts : κ → PostRanks) : 0 < topicPayoff T posts :=
  lt_of_lt_of_le zero_lt_one (one_le_topicPayoff hT posts)

/-- A nonempty topic has average payoff $1$ if and only if every post in the topic has minimal
engagement ranks `minPostRanks`. -/
theorem topicPayoff_eq_one_iff {κ : Type*} {T : Finset κ} (hT : T.Nonempty)
    (posts : κ → PostRanks) :
    topicPayoff T posts = 1 ↔ ∀ k ∈ T, posts k = minPostRanks := by
  rw [topicPayoff_def, finset_avg_eq_lower_iff hT (fun k _ ↦ one_le_postPayoff (posts k))]
  exact forall₂_congr fun k _ ↦ postPayoff_eq_one_iff (posts k)

/-- A nonempty topic has average payoff $10$ if and only if every post in the topic has maximal
engagement ranks `maxPostRanks`. -/
theorem topicPayoff_eq_ten_iff {κ : Type*} {T : Finset κ} (hT : T.Nonempty)
    (posts : κ → PostRanks) :
    topicPayoff T posts = 10 ↔ ∀ k ∈ T, posts k = maxPostRanks := by
  rw [topicPayoff_def, finset_avg_eq_upper_iff hT (fun k _ ↦ postPayoff_le_ten (posts k))]
  exact forall₂_congr fun k _ ↦ postPayoff_eq_ten_iff (posts k)

/-! ### 4. Interaction-weighted post and topic payoffs -/

/-- Admissibility predicate $(\beta, \gamma, \delta) \in [1, 3]^3$ for the likes, comments, and
reposts interaction dimension weights. -/
def IsInteractionWeightTriple (β γ δ : ℝ) : Prop :=
  β ∈ Set.Icc 1 3 ∧ γ ∈ Set.Icc 1 3 ∧ δ ∈ Set.Icc 1 3

/-- Definitional unfolding of `IsInteractionWeightTriple`. -/
theorem isInteractionWeightTriple_def (β γ δ : ℝ) :
    IsInteractionWeightTriple β γ δ =
      (β ∈ Set.Icc 1 3 ∧ γ ∈ Set.Icc 1 3 ∧ δ ∈ Set.Icc 1 3) := rfl

@[simp, grind =]
theorem isInteractionWeightTriple_iff (β γ δ : ℝ) :
    IsInteractionWeightTriple β γ δ ↔
      (1 ≤ β ∧ β ≤ 3) ∧ (1 ≤ γ ∧ γ ≤ 3) ∧ (1 ≤ δ ∧ δ ≤ 3) := by
  simp [IsInteractionWeightTriple]

/-- Equal-weight baseline $(\beta, \gamma, \delta) = (1, 1, 1) \in [1, 3]^3$. -/
theorem isInteractionWeightTriple_one_one_one : IsInteractionWeightTriple 1 1 1 := by
  simp

/-- Repost-emphasized interaction weights $(\beta, \gamma, \delta) = (1, 3/2, 5/2) \in [1, 3]^3$. -/
theorem isInteractionWeightTriple_repost_heavy :
    IsInteractionWeightTriple 1 (3 / 2) (5 / 2) := by
  rw [isInteractionWeightTriple_iff]
  norm_num

/-- Comment-emphasized interaction weights $(\beta, \gamma, \delta) = (1, 5/2, 3/2) \in
[1, 3]^3$. -/
theorem isInteractionWeightTriple_comment_heavy :
    IsInteractionWeightTriple 1 (5 / 2) (3 / 2) := by
  rw [isInteractionWeightTriple_iff]
  norm_num

/-- Maximal admissible interaction weights $(\beta, \gamma, \delta) = (3, 3, 3) \in [1, 3]^3$. -/
theorem isInteractionWeightTriple_three_three_three : IsInteractionWeightTriple 3 3 3 := by
  simp

/-- Interaction-weighted individual post payoff
$\tilde{q} = (\beta R_l + \gamma R_c + \delta R_r) / 3$. -/
noncomputable def weightedPostPayoff (β γ δ : ℝ) (p : PostRanks) : ℝ :=
  (β * (p.likesDecile : ℝ) + γ * (p.commentsDecile : ℝ) + δ * (p.repostsDecile : ℝ)) / 3

/-- Definitional unfolding of `weightedPostPayoff`. -/
theorem weightedPostPayoff_def (β γ δ : ℝ) (p : PostRanks) :
    weightedPostPayoff β γ δ p =
      (β * (p.likesDecile : ℝ) + γ * (p.commentsDecile : ℝ) +
        δ * (p.repostsDecile : ℝ)) / 3 := rfl

/-- Interaction-weighted average topic payoff
$\tilde{p}_i = \frac{1}{|T|} \sum_{k \in T} \tilde{q}_k$. -/
noncomputable def weightedTopicPayoff {κ : Type*} (β γ δ : ℝ) (T : Finset κ)
    (posts : κ → PostRanks) : ℝ :=
  (∑ k ∈ T, weightedPostPayoff β γ δ (posts k)) / (T.card : ℝ)

/-- Definitional unfolding of `weightedTopicPayoff`. -/
theorem weightedTopicPayoff_def {κ : Type*} (β γ δ : ℝ) (T : Finset κ)
    (posts : κ → PostRanks) :
    weightedTopicPayoff β γ δ T posts =
      (∑ k ∈ T, weightedPostPayoff β γ δ (posts k)) / (T.card : ℝ) := rfl

@[simp]
theorem weightedTopicPayoff_empty {κ : Type*} (β γ δ : ℝ) (posts : κ → PostRanks) :
    weightedTopicPayoff β γ δ (∅ : Finset κ) posts = 0 := by
  simp [weightedTopicPayoff_def]

@[simp]
theorem weightedTopicPayoff_singleton {κ : Type*} (β γ δ : ℝ) (k : κ) (posts : κ → PostRanks) :
    weightedTopicPayoff β γ δ {k} posts = weightedPostPayoff β γ δ (posts k) := by
  simp [weightedTopicPayoff_def]

/-- On a nonempty topic whose posts all have rank profile `p`, the weighted topic payoff equals
`weightedPostPayoff β γ δ p`. -/
theorem weightedTopicPayoff_const {κ : Type*} {T : Finset κ} (hT : T.Nonempty)
    (β γ δ : ℝ) (p : PostRanks) :
    weightedTopicPayoff β γ δ T (fun _ ↦ p) = weightedPostPayoff β γ δ p := by
  have hne : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.card_ne_zero
  rw [weightedTopicPayoff_def, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hne]

/-- At equal weights $(\beta, \gamma, \delta) = (1, 1, 1)$, `weightedPostPayoff` reduces to
`postPayoff`. -/
@[simp]
theorem weightedPostPayoff_one_one_one (p : PostRanks) :
    weightedPostPayoff 1 1 1 p = postPayoff p := by
  simp [weightedPostPayoff_def, postPayoff_def]

/-- At equal weights $(\beta, \gamma, \delta) = (1, 1, 1)$, `weightedTopicPayoff` reduces to
`topicPayoff`. -/
@[simp]
theorem weightedTopicPayoff_one_one_one {κ : Type*} (T : Finset κ) (posts : κ → PostRanks) :
    weightedTopicPayoff 1 1 1 T posts = topicPayoff T posts := by
  simp [weightedTopicPayoff_def, topicPayoff_def]

/-- Weighted payoff of `minPostRanks` equals $(\beta + \gamma + \delta) / 3$. -/
theorem weightedPostPayoff_minPostRanks (β γ δ : ℝ) :
    weightedPostPayoff β γ δ minPostRanks = (β + γ + δ) / 3 := by
  rw [weightedPostPayoff_def]
  simp

/-- Weighted payoff of `maxPostRanks` equals $10 (\beta + \gamma + \delta) / 3$. -/
theorem weightedPostPayoff_maxPostRanks (β γ δ : ℝ) :
    weightedPostPayoff β γ δ maxPostRanks = 10 * (β + γ + δ) / 3 := by
  rw [weightedPostPayoff_def]
  simp only [likesDecile_apply, commentsDecile_apply, repostsDecile_apply,
    maxPostRanks_likes, maxPostRanks_comments, maxPostRanks_reposts]
  norm_num
  ring

/-- At maximal admissible weights $(3, 3, 3)$ and maximal post ranks `maxPostRanks`, the weighted
post payoff attains $30$. -/
@[simp]
theorem weightedPostPayoff_three_three_three_maxPostRanks :
    weightedPostPayoff 3 3 3 maxPostRanks = 30 := by
  rw [weightedPostPayoff_maxPostRanks]
  norm_num

/-! ### Mean deciles and linear decomposition -/

/-- Mean likes decile $\frac{1}{|T|} \sum_{k \in T} R_{l, k}$ of a topic $T$. -/
noncomputable def meanLikesDecile {κ : Type*} (T : Finset κ) (posts : κ → PostRanks) : ℝ :=
  (∑ k ∈ T, ((posts k).likesDecile : ℝ)) / (T.card : ℝ)

/-- Mean comments decile $\frac{1}{|T|} \sum_{k \in T} R_{c, k}$ of a topic $T$. -/
noncomputable def meanCommentsDecile {κ : Type*} (T : Finset κ) (posts : κ → PostRanks) : ℝ :=
  (∑ k ∈ T, ((posts k).commentsDecile : ℝ)) / (T.card : ℝ)

/-- Mean reposts decile $\frac{1}{|T|} \sum_{k \in T} R_{r, k}$ of a topic $T$. -/
noncomputable def meanRepostsDecile {κ : Type*} (T : Finset κ) (posts : κ → PostRanks) : ℝ :=
  (∑ k ∈ T, ((posts k).repostsDecile : ℝ)) / (T.card : ℝ)

/-- Definitional unfolding of `meanLikesDecile`. -/
theorem meanLikesDecile_def {κ : Type*} (T : Finset κ) (posts : κ → PostRanks) :
    meanLikesDecile T posts = (∑ k ∈ T, ((posts k).likesDecile : ℝ)) / (T.card : ℝ) := rfl

/-- Definitional unfolding of `meanCommentsDecile`. -/
theorem meanCommentsDecile_def {κ : Type*} (T : Finset κ) (posts : κ → PostRanks) :
    meanCommentsDecile T posts = (∑ k ∈ T, ((posts k).commentsDecile : ℝ)) / (T.card : ℝ) := rfl

/-- Definitional unfolding of `meanRepostsDecile`. -/
theorem meanRepostsDecile_def {κ : Type*} (T : Finset κ) (posts : κ → PostRanks) :
    meanRepostsDecile T posts = (∑ k ∈ T, ((posts k).repostsDecile : ℝ)) / (T.card : ℝ) := rfl

/-- On any topic $T$ (including $T = \emptyset$), `meanLikesDecile` is nonnegative. -/
theorem meanLikesDecile_nonneg {κ : Type*} (T : Finset κ) (posts : κ → PostRanks) :
    0 ≤ meanLikesDecile T posts :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- On any topic $T$ (including $T = \emptyset$), `meanCommentsDecile` is nonnegative. -/
theorem meanCommentsDecile_nonneg {κ : Type*} (T : Finset κ) (posts : κ → PostRanks) :
    0 ≤ meanCommentsDecile T posts :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- On any topic $T$ (including $T = \emptyset$), `meanRepostsDecile` is nonnegative. -/
theorem meanRepostsDecile_nonneg {κ : Type*} (T : Finset κ) (posts : κ → PostRanks) :
    0 ≤ meanRepostsDecile T posts :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- On a nonempty topic, the mean likes decile is at least $1$. -/
theorem one_le_meanLikesDecile {κ : Type*} {T : Finset κ} (hT : T.Nonempty)
    (posts : κ → PostRanks) : 1 ≤ meanLikesDecile T posts :=
  finset_le_avg hT fun k _ ↦ (nat_deciles_real_bounds (posts k)).1

/-- On a nonempty topic, the mean likes decile is at most $10$. -/
theorem meanLikesDecile_le_ten {κ : Type*} {T : Finset κ} (hT : T.Nonempty)
    (posts : κ → PostRanks) : meanLikesDecile T posts ≤ 10 :=
  finset_avg_le hT fun k _ ↦ (nat_deciles_real_bounds (posts k)).2.1

/-- On a nonempty topic, `meanLikesDecile` lies in $[1, 10]$. -/
theorem meanLikesDecile_mem_Icc {κ : Type*} {T : Finset κ} (hT : T.Nonempty)
    (posts : κ → PostRanks) : meanLikesDecile T posts ∈ Set.Icc 1 10 :=
  ⟨one_le_meanLikesDecile hT posts, meanLikesDecile_le_ten hT posts⟩

/-- On a nonempty topic, the mean comments decile is at least $1$. -/
theorem one_le_meanCommentsDecile {κ : Type*} {T : Finset κ} (hT : T.Nonempty)
    (posts : κ → PostRanks) : 1 ≤ meanCommentsDecile T posts :=
  finset_le_avg hT fun k _ ↦ (nat_deciles_real_bounds (posts k)).2.2.1

/-- On a nonempty topic, the mean comments decile is at most $10$. -/
theorem meanCommentsDecile_le_ten {κ : Type*} {T : Finset κ} (hT : T.Nonempty)
    (posts : κ → PostRanks) : meanCommentsDecile T posts ≤ 10 :=
  finset_avg_le hT fun k _ ↦ (nat_deciles_real_bounds (posts k)).2.2.2.1

/-- On a nonempty topic, `meanCommentsDecile` lies in $[1, 10]$. -/
theorem meanCommentsDecile_mem_Icc {κ : Type*} {T : Finset κ} (hT : T.Nonempty)
    (posts : κ → PostRanks) : meanCommentsDecile T posts ∈ Set.Icc 1 10 :=
  ⟨one_le_meanCommentsDecile hT posts, meanCommentsDecile_le_ten hT posts⟩

/-- On a nonempty topic, the mean reposts decile is at least $1$. -/
theorem one_le_meanRepostsDecile {κ : Type*} {T : Finset κ} (hT : T.Nonempty)
    (posts : κ → PostRanks) : 1 ≤ meanRepostsDecile T posts :=
  finset_le_avg hT fun k _ ↦ (nat_deciles_real_bounds (posts k)).2.2.2.2.1

/-- On a nonempty topic, the mean reposts decile is at most $10$. -/
theorem meanRepostsDecile_le_ten {κ : Type*} {T : Finset κ} (hT : T.Nonempty)
    (posts : κ → PostRanks) : meanRepostsDecile T posts ≤ 10 :=
  finset_avg_le hT fun k _ ↦ (nat_deciles_real_bounds (posts k)).2.2.2.2.2

/-- On a nonempty topic, `meanRepostsDecile` lies in $[1, 10]$. -/
theorem meanRepostsDecile_mem_Icc {κ : Type*} {T : Finset κ} (hT : T.Nonempty)
    (posts : κ → PostRanks) : meanRepostsDecile T posts ∈ Set.Icc 1 10 :=
  ⟨one_le_meanRepostsDecile hT posts, meanRepostsDecile_le_ten hT posts⟩

/-- Linear decomposition of `weightedTopicPayoff` in terms of the topic's three mean engagement
deciles. -/
theorem weightedTopicPayoff_eq_linear_meanDeciles {κ : Type*} (β γ δ : ℝ) (T : Finset κ)
    (posts : κ → PostRanks) :
    weightedTopicPayoff β γ δ T posts =
      (β * meanLikesDecile T posts + γ * meanCommentsDecile T posts +
        δ * meanRepostsDecile T posts) / 3 := by
  simp only [weightedTopicPayoff_def, weightedPostPayoff_def, meanLikesDecile_def,
    meanCommentsDecile_def, meanRepostsDecile_def, ← Finset.sum_div, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

/-- Linear decomposition of unweighted `topicPayoff` as the arithmetic mean of the three topic mean
deciles. -/
theorem topicPayoff_eq_meanDeciles {κ : Type*} (T : Finset κ) (posts : κ → PostRanks) :
    topicPayoff T posts =
      (meanLikesDecile T posts + meanCommentsDecile T posts + meanRepostsDecile T posts) / 3 := by
  simpa using weightedTopicPayoff_eq_linear_meanDeciles 1 1 1 T posts

/-! ### Monotonicity and sharp $[1, 30]$ bounds for weighted payoffs -/

/-- `weightedPostPayoff` is monotone with respect to the weight triple $(\beta, \gamma, \delta)$. -/
theorem weightedPostPayoff_mono_weights {β₁ β₂ γ₁ γ₂ δ₁ δ₂ : ℝ}
    (hβ : β₁ ≤ β₂) (hγ : γ₁ ≤ γ₂) (hδ : δ₁ ≤ δ₂) (p : PostRanks) :
    weightedPostPayoff β₁ γ₁ δ₁ p ≤ weightedPostPayoff β₂ γ₂ δ₂ p := by
  have hl : (0 : ℝ) ≤ p.likesDecile := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ p.commentsDecile := Nat.cast_nonneg _
  have hr : (0 : ℝ) ≤ p.repostsDecile := Nat.cast_nonneg _
  have h1 : β₁ * (p.likesDecile : ℝ) ≤ β₂ * (p.likesDecile : ℝ) :=
    mul_le_mul_of_nonneg_right hβ hl
  have h2 : γ₁ * (p.commentsDecile : ℝ) ≤ γ₂ * (p.commentsDecile : ℝ) :=
    mul_le_mul_of_nonneg_right hγ hc
  have h3 : δ₁ * (p.repostsDecile : ℝ) ≤ δ₂ * (p.repostsDecile : ℝ) :=
    mul_le_mul_of_nonneg_right hδ hr
  rw [weightedPostPayoff_def, weightedPostPayoff_def]
  linarith

/-- `weightedTopicPayoff` is monotone in the weight triple $(\beta, \gamma, \delta)$. -/
theorem weightedTopicPayoff_mono_weights {κ : Type*} {β₁ β₂ γ₁ γ₂ δ₁ δ₂ : ℝ}
    (hβ : β₁ ≤ β₂) (hγ : γ₁ ≤ γ₂) (hδ : δ₁ ≤ δ₂)
    (T : Finset κ) (posts : κ → PostRanks) :
    weightedTopicPayoff β₁ γ₁ δ₁ T posts ≤ weightedTopicPayoff β₂ γ₂ δ₂ T posts := by
  rw [weightedTopicPayoff_def, weightedTopicPayoff_def]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun k _ ↦ weightedPostPayoff_mono_weights hβ hγ hδ (posts k))
    (Nat.cast_nonneg _)

/-- For nonnegative interaction weights, `weightedPostPayoff` is monotone in all three post decile
coordinates. -/
theorem weightedPostPayoff_mono_ranks {β γ δ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    {p q : PostRanks} (hl : p.likes ≤ q.likes) (hc : p.comments ≤ q.comments)
    (hr : p.reposts ≤ q.reposts) :
    weightedPostPayoff β γ δ p ≤ weightedPostPayoff β γ δ q := by
  have hl' : β * (p.likesDecile : ℝ) ≤ β * (q.likesDecile : ℝ) :=
    mul_le_mul_of_nonneg_left (decile_real_le_of_fin_le hl) hβ
  have hc' : γ * (p.commentsDecile : ℝ) ≤ γ * (q.commentsDecile : ℝ) :=
    mul_le_mul_of_nonneg_left (decile_real_le_of_fin_le hc) hγ
  have hr' : δ * (p.repostsDecile : ℝ) ≤ δ * (q.repostsDecile : ℝ) :=
    mul_le_mul_of_nonneg_left (decile_real_le_of_fin_le hr) hδ
  rw [weightedPostPayoff_def, weightedPostPayoff_def]
  linarith

/-- Under `IsInteractionWeightTriple β γ δ`, every individual weighted post payoff is at least
$1$. -/
theorem one_le_weightedPostPayoff {β γ δ : ℝ} (hw : IsInteractionWeightTriple β γ δ)
    (p : PostRanks) : 1 ≤ weightedPostPayoff β γ δ p := by
  rw [isInteractionWeightTriple_iff] at hw
  calc (1 : ℝ) ≤ postPayoff p := one_le_postPayoff p
    _ = weightedPostPayoff 1 1 1 p := (weightedPostPayoff_one_one_one p).symm
    _ ≤ weightedPostPayoff β γ δ p := weightedPostPayoff_mono_weights hw.1.1 hw.2.1.1 hw.2.2.1 p

/-- Under `IsInteractionWeightTriple β γ δ`, every individual weighted post payoff is at most
$30$. -/
theorem weightedPostPayoff_le_thirty {β γ δ : ℝ} (hw : IsInteractionWeightTriple β γ δ)
    (p : PostRanks) : weightedPostPayoff β γ δ p ≤ 30 := by
  rw [isInteractionWeightTriple_iff] at hw
  have htop : p.likes ≤ maxPostRanks.likes ∧ p.comments ≤ maxPostRanks.comments ∧
      p.reposts ≤ maxPostRanks.reposts := by
    simp only [maxPostRanks_likes, maxPostRanks_comments, maxPostRanks_reposts, Fin.le_def]
    exact ⟨Nat.le_of_lt_succ p.likes.isLt, Nat.le_of_lt_succ p.comments.isLt,
      Nat.le_of_lt_succ p.reposts.isLt⟩
  calc weightedPostPayoff β γ δ p
      ≤ weightedPostPayoff 3 3 3 p := weightedPostPayoff_mono_weights hw.1.2 hw.2.1.2 hw.2.2.2 p
    _ ≤ weightedPostPayoff 3 3 3 maxPostRanks :=
        weightedPostPayoff_mono_ranks (by norm_num) (by norm_num) (by norm_num)
          htop.1 htop.2.1 htop.2.2
    _ = 30 := weightedPostPayoff_three_three_three_maxPostRanks

/-- Under `IsInteractionWeightTriple β γ δ`, `weightedPostPayoff β γ δ p` lies in $[1, 30]$. -/
theorem weightedPostPayoff_mem_Icc {β γ δ : ℝ} (hw : IsInteractionWeightTriple β γ δ)
    (p : PostRanks) : weightedPostPayoff β γ δ p ∈ Set.Icc 1 30 :=
  ⟨one_le_weightedPostPayoff hw p, weightedPostPayoff_le_thirty hw p⟩

/-- Under `IsInteractionWeightTriple β γ δ`, `weightedPostPayoff β γ δ p = 1` holds if and only if
$(\beta, \gamma, \delta) = (1, 1, 1)$ and `p = minPostRanks`. -/
theorem weightedPostPayoff_eq_one_iff_of_isInteractionWeightTriple {β γ δ : ℝ}
    (hw : IsInteractionWeightTriple β γ δ) (p : PostRanks) :
    weightedPostPayoff β γ δ p = 1 ↔ β = 1 ∧ γ = 1 ∧ δ = 1 ∧ p = minPostRanks := by
  rw [isInteractionWeightTriple_iff] at hw
  obtain ⟨⟨hβ, _⟩, ⟨hγ, _⟩, ⟨hδ, _⟩⟩ := hw
  constructor
  · intro h
    obtain ⟨hl, _, hc, _, hr, _⟩ := nat_deciles_real_bounds p
    rw [weightedPostPayoff_def] at h
    have hmulL : 1 * (p.likesDecile : ℝ) ≤ β * (p.likesDecile : ℝ) :=
      mul_le_mul_of_nonneg_right hβ (by linarith)
    have hmulC : 1 * (p.commentsDecile : ℝ) ≤ γ * (p.commentsDecile : ℝ) :=
      mul_le_mul_of_nonneg_right hγ (by linarith)
    have hmulR : 1 * (p.repostsDecile : ℝ) ≤ δ * (p.repostsDecile : ℝ) :=
      mul_le_mul_of_nonneg_right hδ (by linarith)
    have hL1 : (p.likesDecile : ℝ) = 1 := by linarith
    have hC1 : (p.commentsDecile : ℝ) = 1 := by linarith
    have hR1 : (p.repostsDecile : ℝ) = 1 := by linarith
    have hp : p = minPostRanks := by
      rw [← postPayoff_eq_one_iff, postPayoff_def, hL1, hC1, hR1]
      norm_num
    rw [hL1, hC1, hR1] at h
    exact ⟨by linarith, by linarith, by linarith, hp⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    simp

/-- Under `IsInteractionWeightTriple β γ δ`, `weightedPostPayoff β γ δ p = 30` holds if and only if
$(\beta, \gamma, \delta) = (3, 3, 3)$ and `p = maxPostRanks`. -/
theorem weightedPostPayoff_eq_thirty_iff_of_isInteractionWeightTriple {β γ δ : ℝ}
    (hw : IsInteractionWeightTriple β γ δ) (p : PostRanks) :
    weightedPostPayoff β γ δ p = 30 ↔ β = 3 ∧ γ = 3 ∧ δ = 3 ∧ p = maxPostRanks := by
  rw [isInteractionWeightTriple_iff] at hw
  obtain ⟨⟨hβ0, hβ⟩, ⟨hγ0, hγ⟩, ⟨hδ0, hδ⟩⟩ := hw
  constructor
  · intro h
    obtain ⟨hl0, hl, hc0, hc, hr0, hr⟩ := nat_deciles_real_bounds p
    rw [weightedPostPayoff_def] at h
    have hmulL : β * (p.likesDecile : ℝ) ≤ 3 * (p.likesDecile : ℝ) :=
      mul_le_mul_of_nonneg_right hβ (by linarith)
    have hmulC : γ * (p.commentsDecile : ℝ) ≤ 3 * (p.commentsDecile : ℝ) :=
      mul_le_mul_of_nonneg_right hγ (by linarith)
    have hmulR : δ * (p.repostsDecile : ℝ) ≤ 3 * (p.repostsDecile : ℝ) :=
      mul_le_mul_of_nonneg_right hδ (by linarith)
    have hL10 : (p.likesDecile : ℝ) = 10 := by linarith
    have hC10 : (p.commentsDecile : ℝ) = 10 := by linarith
    have hR10 : (p.repostsDecile : ℝ) = 10 := by linarith
    have hp : p = maxPostRanks := by
      rw [← postPayoff_eq_ten_iff, postPayoff_def, hL10, hC10, hR10]
      norm_num
    rw [hL10, hC10, hR10] at h
    exact ⟨by linarith, by linarith, by linarith, hp⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact weightedPostPayoff_three_three_three_maxPostRanks

/-- Under `IsInteractionWeightTriple β γ δ`, every nonempty topic has weighted average payoff at
least $1$. -/
theorem one_le_weightedTopicPayoff {κ : Type*} {β γ δ : ℝ} (hw : IsInteractionWeightTriple β γ δ)
    {T : Finset κ} (hT : T.Nonempty) (posts : κ → PostRanks) :
    1 ≤ weightedTopicPayoff β γ δ T posts :=
  finset_le_avg hT fun k _ ↦ one_le_weightedPostPayoff hw (posts k)

/-- Under `IsInteractionWeightTriple β γ δ`, every nonempty topic has weighted average payoff at
most $30$. -/
theorem weightedTopicPayoff_le_thirty {κ : Type*} {β γ δ : ℝ}
    (hw : IsInteractionWeightTriple β γ δ) {T : Finset κ} (hT : T.Nonempty)
    (posts : κ → PostRanks) : weightedTopicPayoff β γ δ T posts ≤ 30 :=
  finset_avg_le hT fun k _ ↦ weightedPostPayoff_le_thirty hw (posts k)

/-- Under `IsInteractionWeightTriple β γ δ`, the weighted average payoff of any nonempty topic lies
in $[1, 30]$. -/
theorem weightedTopicPayoff_mem_Icc {κ : Type*} {β γ δ : ℝ} (hw : IsInteractionWeightTriple β γ δ)
    {T : Finset κ} (hT : T.Nonempty) (posts : κ → PostRanks) :
    weightedTopicPayoff β γ δ T posts ∈ Set.Icc 1 30 :=
  ⟨one_le_weightedTopicPayoff hw hT posts, weightedTopicPayoff_le_thirty hw hT posts⟩

/-- Under `IsInteractionWeightTriple β γ δ`, a nonempty topic attains the lower bound
`weightedTopicPayoff β γ δ T posts = 1` if and only if $(\beta, \gamma, \delta) = (1, 1, 1)$ and
every post in $T$ equals `minPostRanks`. -/
theorem weightedTopicPayoff_eq_one_iff_of_isInteractionWeightTriple {κ : Type*} {β γ δ : ℝ}
    (hw : IsInteractionWeightTriple β γ δ) {T : Finset κ} (hT : T.Nonempty)
    (posts : κ → PostRanks) :
    weightedTopicPayoff β γ δ T posts = 1 ↔
      β = 1 ∧ γ = 1 ∧ δ = 1 ∧ ∀ k ∈ T, posts k = minPostRanks := by
  rw [weightedTopicPayoff_def,
    finset_avg_eq_lower_iff hT (fun k _ ↦ one_le_weightedPostPayoff hw (posts k))]
  obtain ⟨k₀, hk₀⟩ := hT
  constructor
  · intro hall
    obtain ⟨rfl, rfl, rfl, _⟩ :=
      (weightedPostPayoff_eq_one_iff_of_isInteractionWeightTriple hw (posts k₀)).mp (hall k₀ hk₀)
    refine ⟨rfl, rfl, rfl, fun k hk ↦ ?_⟩
    exact ((weightedPostPayoff_eq_one_iff_of_isInteractionWeightTriple hw (posts k)).mp
      (hall k hk)).2.2.2
  · rintro ⟨rfl, rfl, rfl, hall⟩ k hk
    rw [hall k hk]
    simp

/-- Under `IsInteractionWeightTriple β γ δ`, a nonempty topic attains the upper bound
`weightedTopicPayoff β γ δ T posts = 30` if and only if $(\beta, \gamma, \delta) = (3, 3, 3)$ and
every post in $T$ equals `maxPostRanks`. -/
theorem weightedTopicPayoff_eq_thirty_iff_of_isInteractionWeightTriple {κ : Type*} {β γ δ : ℝ}
    (hw : IsInteractionWeightTriple β γ δ) {T : Finset κ} (hT : T.Nonempty)
    (posts : κ → PostRanks) :
    weightedTopicPayoff β γ δ T posts = 30 ↔
      β = 3 ∧ γ = 3 ∧ δ = 3 ∧ ∀ k ∈ T, posts k = maxPostRanks := by
  rw [weightedTopicPayoff_def,
    finset_avg_eq_upper_iff hT (fun k _ ↦ weightedPostPayoff_le_thirty hw (posts k))]
  obtain ⟨k₀, hk₀⟩ := hT
  constructor
  · intro hall
    obtain ⟨rfl, rfl, rfl, _⟩ :=
      (weightedPostPayoff_eq_thirty_iff_of_isInteractionWeightTriple hw (posts k₀)).mp (hall k₀ hk₀)
    refine ⟨rfl, rfl, rfl, fun k hk ↦ ?_⟩
    exact ((weightedPostPayoff_eq_thirty_iff_of_isInteractionWeightTriple hw (posts k)).mp
      (hall k hk)).2.2.2
  · rintro ⟨rfl, rfl, rfl, hall⟩ k hk
    rw [hall k hk, weightedPostPayoff_three_three_three_maxPostRanks]

/-! ### Additive and multiplicative comparison bounds for weighted topic payoffs -/

/-- Additive lower bound: when $\beta, \gamma, \delta \ge 1$ and $T$ is nonempty, weighting shifts
the average topic payoff upward by at least $((\beta - 1) + (\gamma - 1) + (\delta - 1)) / 3$. -/
theorem topicPayoff_add_le_weightedTopicPayoff {κ : Type*} {β γ δ : ℝ}
    (hβ : 1 ≤ β) (hγ : 1 ≤ γ) (hδ : 1 ≤ δ) {T : Finset κ} (hT : T.Nonempty)
    (posts : κ → PostRanks) :
    topicPayoff T posts + ((β - 1) + (γ - 1) + (δ - 1)) / 3 ≤
      weightedTopicPayoff β γ δ T posts := by
  have hL : 1 ≤ meanLikesDecile T posts := one_le_meanLikesDecile hT posts
  have hC : 1 ≤ meanCommentsDecile T posts := one_le_meanCommentsDecile hT posts
  have hR : 1 ≤ meanRepostsDecile T posts := one_le_meanRepostsDecile hT posts
  have hmL : 0 ≤ (β - 1) * (meanLikesDecile T posts - 1) :=
    mul_nonneg (sub_nonneg.mpr hβ) (sub_nonneg.mpr hL)
  have hmC : 0 ≤ (γ - 1) * (meanCommentsDecile T posts - 1) :=
    mul_nonneg (sub_nonneg.mpr hγ) (sub_nonneg.mpr hC)
  have hmR : 0 ≤ (δ - 1) * (meanRepostsDecile T posts - 1) :=
    mul_nonneg (sub_nonneg.mpr hδ) (sub_nonneg.mpr hR)
  rw [weightedTopicPayoff_eq_linear_meanDeciles, topicPayoff_eq_meanDeciles]
  linarith

/-- Multiplicative upper bound: for any real weights $(\beta, \gamma, \delta)$ and any finite topic
$T$, `weightedTopicPayoff β γ δ T posts` never exceeds $\max(\beta, \max(\gamma, \delta))$ times
`topicPayoff T posts`. -/
theorem weightedTopicPayoff_le_max_mul_topicPayoff {κ : Type*} (β γ δ : ℝ) (T : Finset κ)
    (posts : κ → PostRanks) :
    weightedTopicPayoff β γ δ T posts ≤ max β (max γ δ) * topicPayoff T posts := by
  set M := max β (max γ δ)
  have hβ : β ≤ M := le_max_left β (max γ δ)
  have hγ : γ ≤ M := le_trans (le_max_left γ δ) (le_max_right β (max γ δ))
  have hδ : δ ≤ M := le_trans (le_max_right γ δ) (le_max_right β (max γ δ))
  have hmL : β * meanLikesDecile T posts ≤ M * meanLikesDecile T posts :=
    mul_le_mul_of_nonneg_right hβ (meanLikesDecile_nonneg T posts)
  have hmC : γ * meanCommentsDecile T posts ≤ M * meanCommentsDecile T posts :=
    mul_le_mul_of_nonneg_right hγ (meanCommentsDecile_nonneg T posts)
  have hmR : δ * meanRepostsDecile T posts ≤ M * meanRepostsDecile T posts :=
    mul_le_mul_of_nonneg_right hδ (meanRepostsDecile_nonneg T posts)
  rw [weightedTopicPayoff_eq_linear_meanDeciles, topicPayoff_eq_meanDeciles]
  linarith

/-- Two-sided additive/multiplicative comparison sandwich for `weightedTopicPayoff` when
$\beta, \gamma, \delta \ge 1$ and $T$ is nonempty. -/
theorem topicPayoff_comparison_bounds {κ : Type*} {β γ δ : ℝ}
    (hβ : 1 ≤ β) (hγ : 1 ≤ γ) (hδ : 1 ≤ δ) {T : Finset κ} (hT : T.Nonempty)
    (posts : κ → PostRanks) :
    topicPayoff T posts + ((β - 1) + (γ - 1) + (δ - 1)) / 3 ≤
        weightedTopicPayoff β γ δ T posts ∧
      weightedTopicPayoff β γ δ T posts ≤ max β (max γ δ) * topicPayoff T posts :=
  ⟨topicPayoff_add_le_weightedTopicPayoff hβ hγ hδ hT posts,
    weightedTopicPayoff_le_max_mul_topicPayoff β γ δ T posts⟩

/-- Refined multiplicative-additive upper bound when likes carry unit weight $\beta = 1$ and
$\max(\gamma, \delta) \ge 1$: because `meanLikesDecile T posts ≥ 1` on any nonempty topic $T$,
`weightedTopicPayoff 1 γ δ T posts ≤ max γ δ * topicPayoff T posts - (max γ δ - 1) / 3`. -/
theorem weightedTopicPayoff_one_le_max_mul_sub {κ : Type*} {γ δ : ℝ}
    (hmax : 1 ≤ max γ δ) {T : Finset κ} (hT : T.Nonempty) (posts : κ → PostRanks) :
    weightedTopicPayoff 1 γ δ T posts ≤
      max γ δ * topicPayoff T posts - (max γ δ - 1) / 3 := by
  set M := max γ δ
  have hL : 1 ≤ meanLikesDecile T posts := one_le_meanLikesDecile hT posts
  have hmL : 0 ≤ (M - 1) * (meanLikesDecile T posts - 1) :=
    mul_nonneg (sub_nonneg.mpr hmax) (sub_nonneg.mpr hL)
  have hmC : γ * meanCommentsDecile T posts ≤ M * meanCommentsDecile T posts :=
    mul_le_mul_of_nonneg_right (le_max_left γ δ) (meanCommentsDecile_nonneg T posts)
  have hmR : δ * meanRepostsDecile T posts ≤ M * meanRepostsDecile T posts :=
    mul_le_mul_of_nonneg_right (le_max_right γ δ) (meanRepostsDecile_nonneg T posts)
  rw [weightedTopicPayoff_eq_linear_meanDeciles, topicPayoff_eq_meanDeciles]
  linarith

/-- Two-sided sharp sandwich for unit-likes weighting $(\beta = 1, \gamma \ge 1, \delta \ge 1)$ on
any nonempty topic $T$. -/
theorem weightedTopicPayoff_one_comparison_bounds {κ : Type*} {γ δ : ℝ}
    (hγ : 1 ≤ γ) (hδ : 1 ≤ δ) {T : Finset κ} (hT : T.Nonempty) (posts : κ → PostRanks) :
    topicPayoff T posts + ((γ - 1) + (δ - 1)) / 3 ≤ weightedTopicPayoff 1 γ δ T posts ∧
      weightedTopicPayoff 1 γ δ T posts ≤
        max γ δ * topicPayoff T posts - (max γ δ - 1) / 3 := by
  refine ⟨?_, weightedTopicPayoff_one_le_max_mul_sub (le_trans hγ (le_max_left γ δ)) hT posts⟩
  have h := topicPayoff_add_le_weightedTopicPayoff le_rfl hγ hδ hT posts
  linarith

/-- Under the repost-heavy weighting $(\beta, \gamma, \delta) = (1, 3/2, 5/2)$, every nonempty
topic's payoff increases by at least $2/3$. -/
theorem topicPayoff_add_two_thirds_le_repost_heavy {κ : Type*} {T : Finset κ} (hT : T.Nonempty)
    (posts : κ → PostRanks) :
    topicPayoff T posts + 2 / 3 ≤ weightedTopicPayoff 1 (3 / 2) (5 / 2) T posts := by
  have h :=
    topicPayoff_add_le_weightedTopicPayoff (β := 1) (γ := 3 / 2) (δ := 5 / 2)
      le_rfl (by norm_num) (by norm_num) hT posts
  linarith

/-- Under the repost-heavy weighting $(\beta, \gamma, \delta) = (1, 3/2, 5/2)$, every nonempty
topic's weighted payoff is bounded above by $(5/2)\,p_i - 1/2$. -/
theorem repost_heavy_le_five_halves_mul_sub_half {κ : Type*} {T : Finset κ} (hT : T.Nonempty)
    (posts : κ → PostRanks) :
    weightedTopicPayoff 1 (3 / 2) (5 / 2) T posts ≤ (5 / 2) * topicPayoff T posts - 1 / 2 := by
  have hmax : max (3 / 2 : ℝ) (5 / 2) = 5 / 2 := max_eq_right (by norm_num)
  have h :=
    weightedTopicPayoff_one_le_max_mul_sub (γ := 3 / 2) (δ := 5 / 2)
      (by rw [hmax]; norm_num) hT posts
  rw [hmax] at h
  linarith

/-- Under the repost-heavy weighting $(\beta, \gamma, \delta) = (1, 3/2, 5/2)$, every nonempty
topic's weighted payoff strictly exceeds its unweighted baseline payoff. -/
theorem topicPayoff_lt_repost_heavy {κ : Type*} {T : Finset κ} (hT : T.Nonempty)
    (posts : κ → PostRanks) :
    topicPayoff T posts < weightedTopicPayoff 1 (3 / 2) (5 / 2) T posts := by
  linarith [topicPayoff_add_two_thirds_le_repost_heavy hT posts]

/-- Under the comment-heavy weighting $(\beta, \gamma, \delta) = (1, 5/2, 3/2)$, every nonempty
topic's payoff increases by at least $2/3$. -/
theorem topicPayoff_add_two_thirds_le_comment_heavy {κ : Type*} {T : Finset κ} (hT : T.Nonempty)
    (posts : κ → PostRanks) :
    topicPayoff T posts + 2 / 3 ≤ weightedTopicPayoff 1 (5 / 2) (3 / 2) T posts := by
  have h :=
    topicPayoff_add_le_weightedTopicPayoff (β := 1) (γ := 5 / 2) (δ := 3 / 2)
      le_rfl (by norm_num) (by norm_num) hT posts
  linarith

/-- Under the comment-heavy weighting $(\beta, \gamma, \delta) = (1, 5/2, 3/2)$, every nonempty
topic's weighted payoff is bounded above by $(5/2)\,p_i - 1/2$. -/
theorem comment_heavy_le_five_halves_mul_sub_half {κ : Type*} {T : Finset κ} (hT : T.Nonempty)
    (posts : κ → PostRanks) :
    weightedTopicPayoff 1 (5 / 2) (3 / 2) T posts ≤ (5 / 2) * topicPayoff T posts - 1 / 2 := by
  have hmax : max (5 / 2 : ℝ) (3 / 2) = 5 / 2 := max_eq_left (by norm_num)
  have h :=
    weightedTopicPayoff_one_le_max_mul_sub (γ := 5 / 2) (δ := 3 / 2)
      (by rw [hmax]; norm_num) hT posts
  rw [hmax] at h
  linarith

/-- Under the comment-heavy weighting $(\beta, \gamma, \delta) = (1, 5/2, 3/2)$, every nonempty
topic's weighted payoff strictly exceeds its unweighted baseline payoff. -/
theorem topicPayoff_lt_comment_heavy {κ : Type*} {T : Finset κ} (hT : T.Nonempty)
    (posts : κ → PostRanks) :
    topicPayoff T posts < weightedTopicPayoff 1 (5 / 2) (3 / 2) T posts := by
  linarith [topicPayoff_add_two_thirds_le_comment_heavy hT posts]

/-! ### 5. Exact integer decile-sum corpus realization -/

/-- Balanced $0$-indexed decile assignment in `Fin 10` across $N > 0$ posts whose $1$-indexed decile
tiers sum to a prescribed integer $S \in [N, 10 N]$, constructed via Euclidean division
$S - N = q N + r$ by assigning tier $q + 1$ to the first $r$ posts and tier $q$ to the remaining
$N - r$ posts. -/
def balancedDecileFin10 (N S : ℕ) (hN : 0 < N) (hlo : N ≤ S) (hhi : S ≤ 10 * N)
    (k : Fin N) : Fin 10 :=
  ⟨if k.val < (S - N) % N then (S - N) / N + 1 else (S - N) / N, by
    have hdiv_mod := Nat.div_add_mod (S - N) N
    have hlt10 : S - N < N * 10 :=
      calc S - N < (S - N) + N := Nat.lt_add_of_pos_right hN
        _ = S := Nat.sub_add_cancel hlo
        _ ≤ 10 * N := hhi
        _ = N * 10 := Nat.mul_comm 10 N
    split_ifs with hkr
    · have hlt9 : N * ((S - N) / N) < N * 9 := by
        have hsub9 : S - N ≤ N * 9 := by
          calc S - N = S - N := rfl
            _ ≤ 10 * N - N := Nat.sub_le_sub_right hhi N
            _ = N * 9 := by omega
        omega
      exact Nat.succ_lt_succ (Nat.lt_of_mul_lt_mul_left hlt9)
    · have hlt_mul : N * ((S - N) / N) < N * 10 := by omega
      exact Nat.lt_of_mul_lt_mul_left hlt_mul⟩

/-- Definitional unfolding of `balancedDecileFin10`. -/
theorem balancedDecileFin10_def (N S : ℕ) (hN : 0 < N) (hlo : N ≤ S) (hhi : S ≤ 10 * N)
    (k : Fin N) :
    (balancedDecileFin10 N S hN hlo hhi k).val =
      if k.val < (S - N) % N then (S - N) / N + 1 else (S - N) / N := rfl

@[simp, grind =]
theorem val_balancedDecileFin10 (N S : ℕ) (hN : 0 < N) (hlo : N ≤ S) (hhi : S ≤ 10 * N)
    (k : Fin N) :
    (balancedDecileFin10 N S hN hlo hhi k).val =
      if k.val < (S - N) % N then (S - N) / N + 1 else (S - N) / N := rfl

private lemma sum_ite_fin_lt_eq (N r : ℕ) (hr : r ≤ N) :
    (∑ k : Fin N, if k.val < r then 1 else 0) = r := by
  rw [Finset.sum_boole, Nat.cast_id, ← Fintype.card_coe]
  let e : {k : Fin N // k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val < r)} ≃ Fin r :=
    { toFun := fun x ↦ ⟨x.1.val, (Finset.mem_filter.mp x.2).2⟩
      invFun := fun j ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hr⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩⟩
      left_inv := fun x ↦ by ext; rfl
      right_inv := fun j ↦ by ext; rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_fin r)

/-- The $1$-indexed decile tiers of `balancedDecileFin10 N S hN hlo hhi` sum over `Fin N` to the
exact target integer $S$. -/
theorem sum_balancedDecileFin10_add_one (N S : ℕ) (hN : 0 < N) (hlo : N ≤ S)
    (hhi : S ≤ 10 * N) :
    (∑ k : Fin N, ((balancedDecileFin10 N S hN hlo hhi k).val + 1)) = S := by
  have hpoint : ∀ k : Fin N,
      (balancedDecileFin10 N S hN hlo hhi k).val + 1 =
        ((S - N) / N + 1) + (if k.val < (S - N) % N then 1 else 0) := by
    intro k
    rw [val_balancedDecileFin10]
    split_ifs <;> omega
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.mul_add, mul_one,
    sum_ite_fin_lt_eq N ((S - N) % N) (Nat.le_of_lt (Nat.mod_lt (S - N) hN))]
  have hdiv := Nat.div_add_mod (S - N) N
  omega

/-- Canonical $N$-post topic corpus realizing prescribed integer decile sums
$(s_L, s_C, s_R) \in [N, 10 N]^3$ across likes, comments, and reposts via coordinatewise
`balancedDecileFin10`. -/
def canonicalTopicCorpus (N sL sC sR : ℕ) (hN : 0 < N)
    (hL : N ≤ sL ∧ sL ≤ 10 * N) (hC : N ≤ sC ∧ sC ≤ 10 * N) (hR : N ≤ sR ∧ sR ≤ 10 * N)
    (k : Fin N) : PostRanks where
  likes := balancedDecileFin10 N sL hN hL.1 hL.2 k
  comments := balancedDecileFin10 N sC hN hC.1 hC.2 k
  reposts := balancedDecileFin10 N sR hN hR.1 hR.2 k

/-- Definitional unfolding of `canonicalTopicCorpus`. -/
theorem canonicalTopicCorpus_def (N sL sC sR : ℕ) (hN : 0 < N)
    (hL : N ≤ sL ∧ sL ≤ 10 * N) (hC : N ≤ sC ∧ sC ≤ 10 * N) (hR : N ≤ sR ∧ sR ≤ 10 * N)
    (k : Fin N) :
    canonicalTopicCorpus N sL sC sR hN hL hC hR k =
      ⟨balancedDecileFin10 N sL hN hL.1 hL.2 k,
       balancedDecileFin10 N sC hN hC.1 hC.2 k,
       balancedDecileFin10 N sR hN hR.1 hR.2 k⟩ := rfl

@[simp, grind =]
theorem canonicalTopicCorpus_likes (N sL sC sR : ℕ) (hN : 0 < N)
    (hL : N ≤ sL ∧ sL ≤ 10 * N) (hC : N ≤ sC ∧ sC ≤ 10 * N) (hR : N ≤ sR ∧ sR ≤ 10 * N)
    (k : Fin N) :
    (canonicalTopicCorpus N sL sC sR hN hL hC hR k).likes =
      balancedDecileFin10 N sL hN hL.1 hL.2 k := rfl

@[simp, grind =]
theorem canonicalTopicCorpus_comments (N sL sC sR : ℕ) (hN : 0 < N)
    (hL : N ≤ sL ∧ sL ≤ 10 * N) (hC : N ≤ sC ∧ sC ≤ 10 * N) (hR : N ≤ sR ∧ sR ≤ 10 * N)
    (k : Fin N) :
    (canonicalTopicCorpus N sL sC sR hN hL hC hR k).comments =
      balancedDecileFin10 N sC hN hC.1 hC.2 k := rfl

@[simp, grind =]
theorem canonicalTopicCorpus_reposts (N sL sC sR : ℕ) (hN : 0 < N)
    (hL : N ≤ sL ∧ sL ≤ 10 * N) (hC : N ≤ sC ∧ sC ≤ 10 * N) (hR : N ≤ sR ∧ sR ≤ 10 * N)
    (k : Fin N) :
    (canonicalTopicCorpus N sL sC sR hN hL hC hR k).reposts =
      balancedDecileFin10 N sR hN hR.1 hR.2 k := rfl

/-- Total likes decile sum of `canonicalTopicCorpus` equals $s_L$. -/
theorem sum_likesDecile_canonicalTopicCorpus (N sL sC sR : ℕ) (hN : 0 < N)
    (hL : N ≤ sL ∧ sL ≤ 10 * N) (hC : N ≤ sC ∧ sC ≤ 10 * N) (hR : N ≤ sR ∧ sR ≤ 10 * N) :
    (∑ k : Fin N, (canonicalTopicCorpus N sL sC sR hN hL hC hR k).likesDecile) = sL := by
  simp only [likesDecile_apply, canonicalTopicCorpus_likes]
  exact sum_balancedDecileFin10_add_one N sL hN hL.1 hL.2

/-- Total comments decile sum of `canonicalTopicCorpus` equals $s_C$. -/
theorem sum_commentsDecile_canonicalTopicCorpus (N sL sC sR : ℕ) (hN : 0 < N)
    (hL : N ≤ sL ∧ sL ≤ 10 * N) (hC : N ≤ sC ∧ sC ≤ 10 * N) (hR : N ≤ sR ∧ sR ≤ 10 * N) :
    (∑ k : Fin N, (canonicalTopicCorpus N sL sC sR hN hL hC hR k).commentsDecile) = sC := by
  simp only [commentsDecile_apply, canonicalTopicCorpus_comments]
  exact sum_balancedDecileFin10_add_one N sC hN hC.1 hC.2

/-- Total reposts decile sum of `canonicalTopicCorpus` equals $s_R$. -/
theorem sum_repostsDecile_canonicalTopicCorpus (N sL sC sR : ℕ) (hN : 0 < N)
    (hL : N ≤ sL ∧ sL ≤ 10 * N) (hC : N ≤ sC ∧ sC ≤ 10 * N) (hR : N ≤ sR ∧ sR ≤ 10 * N) :
    (∑ k : Fin N, (canonicalTopicCorpus N sL sC sR hN hL hC hR k).repostsDecile) = sR := by
  simp only [repostsDecile_apply, canonicalTopicCorpus_reposts]
  exact sum_balancedDecileFin10_add_one N sR hN hR.1 hR.2

private lemma real_avg_balancedDecileFin10 (N S : ℕ) (hN : 0 < N) (hlo : N ≤ S)
    (hhi : S ≤ 10 * N) :
    (∑ k : Fin N, (((balancedDecileFin10 N S hN hlo hhi k).val + 1 : ℕ) : ℝ)) / (N : ℝ) =
      (S : ℝ) / (N : ℝ) := by
  rw [← Nat.cast_sum, sum_balancedDecileFin10_add_one]

/-- Mean likes decile of `canonicalTopicCorpus` equals $s_L / N$. -/
@[simp]
theorem meanLikesDecile_canonicalTopicCorpus (N sL sC sR : ℕ) (hN : 0 < N)
    (hL : N ≤ sL ∧ sL ≤ 10 * N) (hC : N ≤ sC ∧ sC ≤ 10 * N) (hR : N ≤ sR ∧ sR ≤ 10 * N) :
    meanLikesDecile Finset.univ (canonicalTopicCorpus N sL sC sR hN hL hC hR) =
      (sL : ℝ) / (N : ℝ) := by
  rw [meanLikesDecile_def, Finset.card_univ, Fintype.card_fin]
  exact real_avg_balancedDecileFin10 N sL hN hL.1 hL.2

/-- Mean comments decile of `canonicalTopicCorpus` equals $s_C / N$. -/
@[simp]
theorem meanCommentsDecile_canonicalTopicCorpus (N sL sC sR : ℕ) (hN : 0 < N)
    (hL : N ≤ sL ∧ sL ≤ 10 * N) (hC : N ≤ sC ∧ sC ≤ 10 * N) (hR : N ≤ sR ∧ sR ≤ 10 * N) :
    meanCommentsDecile Finset.univ (canonicalTopicCorpus N sL sC sR hN hL hC hR) =
      (sC : ℝ) / (N : ℝ) := by
  rw [meanCommentsDecile_def, Finset.card_univ, Fintype.card_fin]
  exact real_avg_balancedDecileFin10 N sC hN hC.1 hC.2

/-- Mean reposts decile of `canonicalTopicCorpus` equals $s_R / N$. -/
@[simp]
theorem meanRepostsDecile_canonicalTopicCorpus (N sL sC sR : ℕ) (hN : 0 < N)
    (hL : N ≤ sL ∧ sL ≤ 10 * N) (hC : N ≤ sC ∧ sC ≤ 10 * N) (hR : N ≤ sR ∧ sR ≤ 10 * N) :
    meanRepostsDecile Finset.univ (canonicalTopicCorpus N sL sC sR hN hL hC hR) =
      (sR : ℝ) / (N : ℝ) := by
  rw [meanRepostsDecile_def, Finset.card_univ, Fintype.card_fin]
  exact real_avg_balancedDecileFin10 N sR hN hR.1 hR.2

/-- Exact closed-form unweighted topic payoff of `canonicalTopicCorpus`:
$(s_L + s_C + s_R) / (3 N)$. -/
@[simp]
theorem topicPayoff_canonicalTopicCorpus (N sL sC sR : ℕ) (hN : 0 < N)
    (hL : N ≤ sL ∧ sL ≤ 10 * N) (hC : N ≤ sC ∧ sC ≤ 10 * N) (hR : N ≤ sR ∧ sR ≤ 10 * N) :
    topicPayoff Finset.univ (canonicalTopicCorpus N sL sC sR hN hL hC hR) =
      ((sL : ℝ) + (sC : ℝ) + (sR : ℝ)) / (3 * (N : ℝ)) := by
  rw [topicPayoff_eq_meanDeciles, meanLikesDecile_canonicalTopicCorpus,
    meanCommentsDecile_canonicalTopicCorpus, meanRepostsDecile_canonicalTopicCorpus]
  ring

/-- Exact closed-form interaction-weighted topic payoff of `canonicalTopicCorpus`:
$(\beta s_L + \gamma s_C + \delta s_R) / (3 N)$. -/
@[simp]
theorem weightedTopicPayoff_canonicalTopicCorpus (β γ δ : ℝ) (N sL sC sR : ℕ) (hN : 0 < N)
    (hL : N ≤ sL ∧ sL ≤ 10 * N) (hC : N ≤ sC ∧ sC ≤ 10 * N) (hR : N ≤ sR ∧ sR ≤ 10 * N) :
    weightedTopicPayoff β γ δ Finset.univ (canonicalTopicCorpus N sL sC sR hN hL hC hR) =
      (β * (sL : ℝ) + γ * (sC : ℝ) + δ * (sR : ℝ)) / (3 * (N : ℝ)) := by
  rw [weightedTopicPayoff_eq_linear_meanDeciles, meanLikesDecile_canonicalTopicCorpus,
    meanCommentsDecile_canonicalTopicCorpus, meanRepostsDecile_canonicalTopicCorpus]
  ring

end Papers.arxiv_2608_20996

end
