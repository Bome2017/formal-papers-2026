module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ottavio Khalifa, "Consistency of Optimal
   Matching-based Clustering for Mixtures of Markov Chains", arXiv:2609.21985 (v1),
   https://arxiv.org/abs/2609.21985. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21985.OMMetricAndPerturbations
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# OM-Induced Alignment Score and Distance-Score Identity

This module formalizes the Optimal Matching alignment score `L_s(x, y)` induced by a metric OM
cost scheme `(cSub, \delta)` (`lem:OM-score-properties`), attainment of `L_s`, its linear upper
bound `0 \le L_s(x, y) \le F_s \min(p, q)`, symmetry, and the exact identity relating rectangular
OM distance to `L_s` (`\eqref{eq:OM-score-identity}`).

## Main declarations

- `scoreFn`, `maxScore`, `maxScoreDiff`: pairwise alignment score `s(a, b) = \delta(a) + \delta(b)
  - cSub(a, b)` and sensitivity constants `F_s`, `A_s`.
- `IsIncreasingMatching`, `matchingScore`, `scoreOM`, `exists_optimal_matching`: strictly
  increasing matchings on `Fin p \times Fin q`, alignment score `L_s`, and attainment.
- `scoreOM_nonneg`, `scoreOM_le_maxScore_mul_min`, `scoreOM_symm`: nonnegativity, linear upper
  bound, and symmetry.
- `omDistRect`, `omDistRect_eq_sum_delta_sub_scoreOM`, `omDistVec_eq_sum_delta_sub_scoreOM`:
  exact identity between OM distance and alignment score.

## Source correspondence

- `main.tex` (Section 2.3 and Section 6.1):
  - Lemma `lem:OM-score-properties` (i), (iii), and `\eqref{eq:OM-score-identity}`:
    `scoreFn`, `scoreOM`, `omDistRect_eq_sum_delta_sub_scoreOM`,
    `omDistVec_eq_sum_delta_sub_scoreOM`, `scoreOM_le_maxScore_mul_min`.

-/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace Papers.arxiv_2609_21985

/-! ### 1. Pairwise Score Function and Sensitivity Constants -/

section ScoreFunction

variable {α : Type*}

/-- Alignment score `s(a, b) = \delta(a) + \delta(b) - c_{\mathrm{sub}}(a, b)` induced by a
metric OM cost scheme. -/
def scoreFn (cSub : α → α → ℝ) (δ : α → ℝ) (a b : α) : ℝ :=
  δ a + δ b - cSub a b

/-- Unfolding formula for `scoreFn`. -/
@[simp, grind =]
theorem scoreFn_def (cSub : α → α → ℝ) (δ : α → ℝ) (a b : α) :
    scoreFn cSub δ a b = δ a + δ b - cSub a b := rfl

/-- Under a metric OM cost scheme, `scoreFn` is nonnegative. -/
theorem scoreFn_nonneg {cSub : α → α → ℝ} {δ : α → ℝ}
    (h : IsMetricOMCost cSub δ δ) (a b : α) : 0 ≤ scoreFn cSub δ a b := by
  simp only [scoreFn_def]; linarith [h.sub_le_ins_add_ins a b]

/-- Under a metric OM cost scheme, `scoreFn` is symmetric. -/
theorem scoreFn_symm {cSub : α → α → ℝ} {δ : α → ℝ}
    (h : IsMetricOMCost cSub δ δ) (a b : α) : scoreFn cSub δ a b = scoreFn cSub δ b a := by
  simp only [scoreFn_def, h.sub_symm a b]; ring

/-- Maximum pairwise score `F_s = \max_{a, b \in \Sigma} s(a, b)` over a finite alphabet. -/
noncomputable def maxScore [Fintype α] (cSub : α → α → ℝ) (δ : α → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (α × α)).Nonempty then
    Finset.univ.sup' h (fun p ↦ scoreFn cSub δ p.1 p.2)
  else 0

/-- Supremum formula for `maxScore`. -/
theorem maxScore_def [Fintype α] (cSub : α → α → ℝ) (δ : α → ℝ) :
    maxScore cSub δ = sSup (Set.range fun p : α × α ↦ scoreFn cSub δ p.1 p.2) := by
  unfold maxScore
  split_ifs with h
  · apply le_antisymm
    · exact (Finset.sup'_le_iff _ _).mpr fun p _ ↦
        le_csSup (Set.toFinite _).bddAbove ⟨p, rfl⟩
    · obtain ⟨p₀, _⟩ := h
      refine csSup_le ⟨scoreFn cSub δ p₀.1 p₀.2, p₀, rfl⟩ ?_
      rintro _ ⟨p, rfl⟩
      exact Finset.le_sup' (fun q : α × α ↦ scoreFn cSub δ q.1 q.2) (Finset.mem_univ p)
  · have : IsEmpty (α × α) := ⟨fun p ↦ h ⟨p, Finset.mem_univ p⟩⟩
    simp [Set.range_eq_empty]

/-- Pointwise bound `scoreFn cSub δ a b ≤ maxScore cSub δ`. -/
theorem scoreFn_le_maxScore [Fintype α] (cSub : α → α → ℝ) (δ : α → ℝ) (a b : α) :
    scoreFn cSub δ a b ≤ maxScore cSub δ := by
  rw [maxScore_def]
  exact le_csSup (Set.toFinite _).bddAbove ⟨(a, b), rfl⟩

/-- Nonnegativity of `maxScore cSub δ` under `IsMetricOMCost`. -/
theorem maxScore_nonneg [Fintype α] {cSub : α → α → ℝ} {δ : α → ℝ}
    (h : IsMetricOMCost cSub δ δ) : 0 ≤ maxScore cSub δ := by
  by_cases hne : Nonempty α
  · obtain ⟨a⟩ := hne; exact (scoreFn_nonneg h a a).trans (scoreFn_le_maxScore cSub δ a a)
  · rw [not_nonempty_iff] at hne; simp [maxScore_def, Set.range_eq_empty]

/-- Maximum one-coordinate score sensitivity
`A_s = \max_{a, a', b \in \Sigma} |s(a, b) - s(a', b)|`. -/
noncomputable def maxScoreDiff [Fintype α] (cSub : α → α → ℝ) (δ : α → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (α × α × α)).Nonempty then
    Finset.univ.sup' h (fun t ↦ |scoreFn cSub δ t.1 t.2.2 - scoreFn cSub δ t.2.1 t.2.2|)
  else 0

/-- Supremum formula for `maxScoreDiff`. -/
theorem maxScoreDiff_def [Fintype α] (cSub : α → α → ℝ) (δ : α → ℝ) :
    maxScoreDiff cSub δ =
      sSup (Set.range fun t : α × α × α ↦
        |scoreFn cSub δ t.1 t.2.2 - scoreFn cSub δ t.2.1 t.2.2|) := by
  unfold maxScoreDiff
  split_ifs with h
  · apply le_antisymm
    · exact (Finset.sup'_le_iff _ _).mpr fun t _ ↦
        le_csSup (Set.toFinite _).bddAbove ⟨t, rfl⟩
    · obtain ⟨t₀, _⟩ := h
      refine csSup_le ⟨_, t₀, rfl⟩ ?_
      rintro _ ⟨t, rfl⟩
      exact Finset.le_sup' (fun q : α × α × α ↦
        |scoreFn cSub δ q.1 q.2.2 - scoreFn cSub δ q.2.1 q.2.2|) (Finset.mem_univ t)
  · have : IsEmpty (α × α × α) := ⟨fun t ↦ h ⟨t, Finset.mem_univ t⟩⟩
    simp [Set.range_eq_empty]

/-- Left-coordinate sensitivity bound `|s(a, b) - s(a', b)| ≤ A_s`. -/
theorem abs_scoreFn_sub_left_le [Fintype α] (cSub : α → α → ℝ) (δ : α → ℝ) (a a' b : α) :
    |scoreFn cSub δ a b - scoreFn cSub δ a' b| ≤ maxScoreDiff cSub δ := by
  rw [maxScoreDiff_def]
  exact le_csSup (Set.toFinite _).bddAbove ⟨(a, a', b), rfl⟩

/-- Right-coordinate sensitivity bound `|s(a, b) - s(a, b')| ≤ A_s` under `IsMetricOMCost`. -/
theorem abs_scoreFn_sub_right_le [Fintype α] {cSub : α → α → ℝ} {δ : α → ℝ}
    (h : IsMetricOMCost cSub δ δ) (a b b' : α) :
    |scoreFn cSub δ a b - scoreFn cSub δ a b'| ≤ maxScoreDiff cSub δ := by
  rw [scoreFn_symm h a b, scoreFn_symm h a b']
  exact abs_scoreFn_sub_left_le cSub δ b b' a

/-- Nonnegativity of `maxScoreDiff cSub δ`. -/
theorem maxScoreDiff_nonneg [Fintype α] (cSub : α → α → ℝ) (δ : α → ℝ) :
    0 ≤ maxScoreDiff cSub δ := by
  by_cases hne : Nonempty α
  · obtain ⟨a⟩ := hne
    exact (abs_nonneg _).trans (abs_scoreFn_sub_left_le cSub δ a a a)
  · rw [not_nonempty_iff] at hne; simp [maxScoreDiff_def, Set.range_eq_empty]

end ScoreFunction

/-! ### 2. Increasing Matchings and Optimal Alignment Score -/

section AlignmentScore

variable {α : Type*}

/-- Strictly increasing matching `1 \le i_1 < \dots < i_r \le p`, `1 \le j_1 < \dots < j_r \le q`
represented in 0-based coordinates on `Fin p \times Fin q`. -/
def IsIncreasingMatching {p q : ℕ} (M : List (Fin p × Fin q)) : Prop :=
  M.Pairwise fun u v : Fin p × Fin q ↦ u.1 < v.1 ∧ u.2 < v.2

lemma isIncreasingMatching_def {p q : ℕ} (M : List (Fin p × Fin q)) :
    IsIncreasingMatching M = M.Pairwise (fun u v : Fin p × Fin q ↦ u.1 < v.1 ∧ u.2 < v.2) :=
  rfl

@[simp]
lemma isIncreasingMatching_nil {p q : ℕ} :
    IsIncreasingMatching ([] : List (Fin p × Fin q)) := List.Pairwise.nil

private lemma pairwise_nodup_of_irrefl {β : Type*} {R : β → β → Prop} (hirr : ∀ x, ¬ R x x) :
    ∀ L : List β, L.Pairwise R → L.Nodup
  | [], _ => List.nodup_nil
  | a :: rest, h => List.nodup_cons.mpr ⟨fun ha ↦ hirr a ((List.pairwise_cons.mp h).1 a ha),
      pairwise_nodup_of_irrefl hirr rest (List.pairwise_cons.mp h).2⟩

lemma isIncreasingMatching_nodup {p q : ℕ} {M : List (Fin p × Fin q)}
    (hM : IsIncreasingMatching M) : M.Nodup :=
  pairwise_nodup_of_irrefl (fun _ h ↦ lt_irrefl _ h.1) M hM

lemma isIncreasingMatching_length_le_min {p q : ℕ} {M : List (Fin p × Fin q)}
    (hM : IsIncreasingMatching M) : M.length ≤ min p q := by
  have hp : (M.map Prod.fst).Nodup := (hM.map Prod.fst fun _ _ h ↦ Fin.ne_of_lt h.1).nodup
  have hq : (M.map Prod.snd).Nodup := (hM.map Prod.snd fun _ _ h ↦ Fin.ne_of_lt h.2).nodup
  have h1 : M.length ≤ p := by simpa using hp.length_le_card
  have h2 : M.length ≤ q := by simpa using hq.length_le_card
  exact le_min h1 h2

/-- Total score `\sum_h s(x_{i_h}, y_{j_h})` of a matching `M`. -/
def matchingScore (cSub : α → α → ℝ) (δ : α → ℝ) {p q : ℕ}
    (x : Fin p → α) (y : Fin q → α) (M : List (Fin p × Fin q)) : ℝ :=
  (M.map fun uv ↦ scoreFn cSub δ (x uv.1) (y uv.2)).sum

lemma matchingScore_def (cSub : α → α → ℝ) (δ : α → ℝ) {p q : ℕ}
    (x : Fin p → α) (y : Fin q → α) (M : List (Fin p × Fin q)) :
    matchingScore cSub δ x y M = (M.map fun uv ↦ scoreFn cSub δ (x uv.1) (y uv.2)).sum := rfl

@[simp]
lemma matchingScore_nil (cSub : α → α → ℝ) (δ : α → ℝ) {p q : ℕ}
    (x : Fin p → α) (y : Fin q → α) :
    matchingScore cSub δ x y [] = 0 := rfl

@[simp]
lemma matchingScore_cons (cSub : α → α → ℝ) (δ : α → ℝ) {p q : ℕ}
    (x : Fin p → α) (y : Fin q → α) (uv : Fin p × Fin q) (M : List (Fin p × Fin q)) :
    matchingScore cSub δ x y (uv :: M) =
      scoreFn cSub δ (x uv.1) (y uv.2) + matchingScore cSub δ x y M := rfl

lemma matchingScore_nonneg {cSub : α → α → ℝ} {δ : α → ℝ}
    (h : IsMetricOMCost cSub δ δ) {p q : ℕ} (x : Fin p → α) (y : Fin q → α)
    (M : List (Fin p × Fin q)) : 0 ≤ matchingScore cSub δ x y M := by
  induction M with
  | nil => simp
  | cons uv M ih =>
    simp only [matchingScore_cons]
    exact add_nonneg (scoreFn_nonneg h (x uv.1) (y uv.2)) ih

lemma matchingScore_le_maxScore_mul_length [Fintype α] {cSub : α → α → ℝ} {δ : α → ℝ}
    {p q : ℕ} (x : Fin p → α) (y : Fin q → α) (M : List (Fin p × Fin q)) :
    matchingScore cSub δ x y M ≤ maxScore cSub δ * M.length := by
  induction M with
  | nil => simp
  | cons uv M ih =>
    simp only [matchingScore_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 := scoreFn_le_maxScore cSub δ (x uv.1) (y uv.2)
    linarith

/-- Optimal matching score `L_s(x, y) = \max \{ \sum_h s(x_{i_h}, y_{j_h}) : M \text{ increasing}
\}` between finite sequences `x : Fin p \to \alpha` and `y : Fin q \to \alpha`. -/
def scoreOM (cSub : α → α → ℝ) (δ : α → ℝ) {p q : ℕ}
    (x : Fin p → α) (y : Fin q → α) : ℝ :=
  sSup {r : ℝ | ∃ M : List (Fin p × Fin q),
    IsIncreasingMatching M ∧ matchingScore cSub δ x y M = r}

lemma scoreOM_def (cSub : α → α → ℝ) (δ : α → ℝ) {p q : ℕ}
    (x : Fin p → α) (y : Fin q → α) :
    scoreOM cSub δ x y = sSup {r : ℝ | ∃ M : List (Fin p × Fin q),
      IsIncreasingMatching M ∧ matchingScore cSub δ x y M = r} := rfl

/-- Every finite pair `(x, y)` admits an increasing matching attaining `scoreOM cSub δ x y`. -/
theorem exists_optimal_matching (cSub : α → α → ℝ) (δ : α → ℝ) {p q : ℕ}
    (x : Fin p → α) (y : Fin q → α) :
    ∃ M : List (Fin p × Fin q),
      IsIncreasingMatching M ∧ matchingScore cSub δ x y M = scoreOM cSub δ x y := by
  classical
  let S : Set ℝ := {r : ℝ | ∃ M : List (Fin p × Fin q),
    IsIncreasingMatching M ∧ matchingScore cSub δ x y M = r}
  let finIm : Finset ℝ :=
    (Finset.univ : Finset (Finset (Fin p × Fin q))).image
      (fun F ↦ ∑ uv ∈ F, scoreFn cSub δ (x uv.1) (y uv.2))
  have hS_sub : S ⊆ (finIm : Set ℝ) := by
    rintro r ⟨M, hM, rfl⟩
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨M.toFinset, Finset.mem_univ _, ?_⟩)
    rw [matchingScore, List.sum_toFinset _ (isIncreasingMatching_nodup hM)]
  have hS_fin : S.Finite := finIm.finite_toSet.subset hS_sub
  have hS_ne : (hS_fin.toFinset).Nonempty :=
    ⟨0, hS_fin.mem_toFinset.mpr ⟨[], isIncreasingMatching_nil, rfl⟩⟩
  have hmem := Finset.Nonempty.csSup_mem hS_ne
  rwa [hS_fin.coe_toFinset, hS_fin.mem_toFinset] at hmem

lemma matchingScore_le_scoreOM (cSub : α → α → ℝ) (δ : α → ℝ) {p q : ℕ}
    (x : Fin p → α) (y : Fin q → α) {M : List (Fin p × Fin q)}
    (hM : IsIncreasingMatching M) :
    matchingScore cSub δ x y M ≤ scoreOM cSub δ x y := by
  classical
  let finIm : Finset ℝ :=
    (Finset.univ : Finset (Finset (Fin p × Fin q))).image
      (fun F ↦ ∑ uv ∈ F, scoreFn cSub δ (x uv.1) (y uv.2))
  have hbdd : BddAbove {r : ℝ | ∃ M' : List (Fin p × Fin q),
      IsIncreasingMatching M' ∧ matchingScore cSub δ x y M' = r} := by
    refine ⟨finIm.max' (Finset.Nonempty.image Finset.univ_nonempty _), ?_⟩
    rintro r ⟨M', hM', rfl⟩
    exact Finset.le_max' finIm _ (Finset.mem_image.mpr ⟨M'.toFinset, Finset.mem_univ _,
      by rw [matchingScore, List.sum_toFinset _ (isIncreasingMatching_nodup hM')]⟩)
  exact le_csSup hbdd ⟨M, hM, rfl⟩

lemma scoreOM_symm {cSub : α → α → ℝ} {δ : α → ℝ} (h : IsMetricOMCost cSub δ δ)
    {p q : ℕ} (x : Fin p → α) (y : Fin q → α) :
    scoreOM cSub δ x y = scoreOM cSub δ y x := by
  have hdir : ∀ {a b : ℕ} (u : Fin a → α) (v : Fin b → α),
      scoreOM cSub δ u v ≤ scoreOM cSub δ v u := by
    intro a b u v
    obtain ⟨M, hM, hs⟩ := exists_optimal_matching cSub δ u v
    have hMs : IsIncreasingMatching (M.map Prod.swap) :=
      (List.pairwise_map).2 (hM.imp fun hp ↦ ⟨hp.2, hp.1⟩)
    have hsc : matchingScore cSub δ v u (M.map Prod.swap) = matchingScore cSub δ u v M := by
      simp only [matchingScore, List.map_map, Function.comp_def]
      exact congrArg List.sum (List.map_congr_left fun uv _ ↦ scoreFn_symm h (v uv.2) (u uv.1))
    rw [← hs, ← hsc]
    exact matchingScore_le_scoreOM cSub δ v u hMs
  exact le_antisymm (hdir x y) (hdir y x)

lemma scoreOM_nonneg (cSub : α → α → ℝ) (δ : α → ℝ) {p q : ℕ}
    (x : Fin p → α) (y : Fin q → α) :
    0 ≤ scoreOM cSub δ x y := by
  simpa using matchingScore_le_scoreOM cSub δ x y (M := []) isIncreasingMatching_nil

/-- Nonnegativity and linear upper bound `0 \le L_s(x, y) \le F_s \min(p, q)`
(`lem:OM-score-properties` (iii)). -/
theorem scoreOM_nonneg_and_le [Fintype α] {cSub : α → α → ℝ} {δ : α → ℝ}
    (h : IsMetricOMCost cSub δ δ) {p q : ℕ} (x : Fin p → α) (y : Fin q → α) :
    0 ≤ scoreOM cSub δ x y ∧ scoreOM cSub δ x y ≤ maxScore cSub δ * min p q := by
  refine ⟨scoreOM_nonneg cSub δ x y, ?_⟩
  obtain ⟨M, hM, hscore⟩ := exists_optimal_matching cSub δ x y
  rw [← hscore]
  have hlen : (M.length : ℝ) ≤ min p q := by exact_mod_cast isIncreasingMatching_length_le_min hM
  exact (matchingScore_le_maxScore_mul_length x y M).trans
    (mul_le_mul_of_nonneg_left hlen (maxScore_nonneg h))

lemma scoreOM_le_maxScore_mul_min [Fintype α] {cSub : α → α → ℝ} {δ : α → ℝ}
    (h : IsMetricOMCost cSub δ δ) {p q : ℕ} (x : Fin p → α) (y : Fin q → α) :
    scoreOM cSub δ x y ≤ maxScore cSub δ * min p q :=
  (scoreOM_nonneg_and_le h x y).2

end AlignmentScore

/-! ### 3. Identity Relating Rectangular and Equal-Length OM Distance to Alignment Score -/

section ScoreIdentity

variable {α : Type*}

/-- Rectangular OM dissimilarity on vectors `x : Fin p \to \alpha` and `y : Fin q \to \alpha` of
possibly distinct lengths. -/
def omDistRect (cSub : α → α → ℝ) (cIns cDel : α → ℝ) {p q : ℕ}
    (x : Fin p → α) (y : Fin q → α) : ℝ :=
  omDissim cSub cIns cDel (List.ofFn x) (List.ofFn y)

@[simp]
lemma omDistRect_eq_omDistVec (cSub : α → α → ℝ) (cIns cDel : α → ℝ) {n : ℕ}
    (x y : Fin n → α) :
    omDistRect cSub cIns cDel x y = omDistVec cSub cIns cDel x y := rfl

private def NatMatching (p q : ℕ) (M : List (ℕ × ℕ)) : Prop :=
  M.Pairwise (fun u v ↦ u.1 < v.1 ∧ u.2 < v.2) ∧ ∀ u ∈ M, u.1 < p ∧ u.2 < q

private lemma natMatching_cons_iff {p q : ℕ} (u : ℕ × ℕ) (M : List (ℕ × ℕ)) :
    NatMatching p q (u :: M) ↔
      (u.1 < p ∧ u.2 < q) ∧ (∀ v ∈ M, u.1 < v.1 ∧ u.2 < v.2) ∧ NatMatching p q M := by
  simp only [NatMatching, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]; tauto

private def listMatchingScore (cSub : α → α → ℝ) (δ : α → ℝ)
    (ux uy : List α) (M : List (ℕ × ℕ)) : ℝ :=
  (M.map fun u ↦ (ux[u.1]?).elim 0 fun a ↦ (uy[u.2]?).elim 0 fun b ↦ scoreFn cSub δ a b).sum

private lemma listMatchingScore_map_succ {cSub : α → α → ℝ} {δ : α → ℝ}
    (a b : α) (ux uy : List α) (M : List (ℕ × ℕ)) :
    listMatchingScore cSub δ (a :: ux) (b :: uy) (M.map fun u ↦ (u.1 + 1, u.2 + 1)) =
      listMatchingScore cSub δ ux uy M := by
  induction M with
  | nil => simp [listMatchingScore]
  | cons u M ih =>
    simp only [listMatchingScore, List.map_cons, List.sum_cons, List.getElem?_cons_succ] at ih ⊢
    rw [ih]

private lemma listMatchingScore_map_left {cSub : α → α → ℝ} {δ : α → ℝ}
    (a : α) (ux uy : List α) (M : List (ℕ × ℕ)) :
    listMatchingScore cSub δ (a :: ux) uy (M.map fun u ↦ (u.1 + 1, u.2)) =
      listMatchingScore cSub δ ux uy M := by
  induction M with
  | nil => simp [listMatchingScore]
  | cons u M ih =>
    simp only [listMatchingScore, List.map_cons, List.sum_cons, List.getElem?_cons_succ] at ih ⊢
    rw [ih]

private lemma listMatchingScore_map_right {cSub : α → α → ℝ} {δ : α → ℝ}
    (b : α) (ux uy : List α) (M : List (ℕ × ℕ)) :
    listMatchingScore cSub δ ux (b :: uy) (M.map fun u ↦ (u.1, u.2 + 1)) =
      listMatchingScore cSub δ ux uy M := by
  induction M with
  | nil => simp [listMatchingScore]
  | cons u M ih =>
    simp only [listMatchingScore, List.map_cons, List.sum_cons, List.getElem?_cons_succ] at ih ⊢
    rw [ih]

private def alignToNatMatch : List (Option α) → List (Option α) → List (ℕ × ℕ)
  | some _ :: ax, some _ :: ay =>
    (0, 0) :: (alignToNatMatch ax ay).map fun u ↦ (u.1 + 1, u.2 + 1)
  | some _ :: ax, none :: ay =>
    (alignToNatMatch ax ay).map fun u ↦ (u.1 + 1, u.2)
  | none :: ax, some _ :: ay =>
    (alignToNatMatch ax ay).map fun u ↦ (u.1, u.2 + 1)
  | _, _ => []

private lemma alignToNatMatch_spec (cSub : α → α → ℝ) (δ : α → ℝ) :
    ∀ ax ay : List (Option α), ax.length = ay.length →
      (∀ p ∈ List.zip ax ay, p ≠ (none, none)) →
      NatMatching (ax.filterMap id).length (ay.filterMap id).length (alignToNatMatch ax ay) ∧
      alignmentCost cSub δ ax ay +
        listMatchingScore cSub δ (ax.filterMap id) (ay.filterMap id) (alignToNatMatch ax ay) =
        ((ax.filterMap id).map δ).sum + ((ay.filterMap id).map δ).sum
  | [], ay, hlen, _ => by
    obtain rfl : ay = [] := List.eq_nil_of_length_eq_zero hlen.symm
    simp [NatMatching, alignToNatMatch, listMatchingScore]
  | _ :: _, [], hlen, _ => by simp at hlen
  | a :: ax, b :: ay, hlen, hndg => by
    have hlen' : ax.length = ay.length := Nat.succ.inj hlen
    have hndg' : ∀ p ∈ List.zip ax ay, p ≠ (none, none) := fun p hp ↦
      hndg p (List.mem_cons_of_mem _ hp)
    obtain ⟨hm, hsum⟩ := alignToNatMatch_spec cSub δ ax ay hlen' hndg'
    cases a with
    | none =>
      cases b with
      | none => exact absurd rfl (hndg (none, none) List.mem_cons_self)
      | some b₀ =>
        simp only [alignToNatMatch, List.filterMap_cons, id_eq, List.length_cons,
          alignmentCost_cons, dBar_none_some, listMatchingScore_map_right]
        have hsum_y : ((b₀ :: ay.filterMap id).map δ).sum =
            δ b₀ + ((ay.filterMap id).map δ).sum := by rw [List.map_cons, List.sum_cons]
        change alignmentCost cSub δ ax ay +
            listMatchingScore cSub δ (ax.filterMap id) (ay.filterMap id)
              (alignToNatMatch ax ay) =
            ((ax.filterMap id).map δ).sum + ((ay.filterMap id).map δ).sum at hsum
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [List.pairwise_map]
          exact hm.1.imp fun h ↦ ⟨h.1, Nat.succ_lt_succ h.2⟩
        · intro u hu; obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
          exact ⟨(hm.2 v hv).1, Nat.succ_lt_succ (hm.2 v hv).2⟩
        · change (δ b₀ + alignmentCost cSub δ ax ay) +
              listMatchingScore cSub δ (ax.filterMap id) (ay.filterMap id)
                (alignToNatMatch ax ay) =
              ((ax.filterMap id).map δ).sum + ((b₀ :: ay.filterMap id).map δ).sum
          rw [hsum_y]; linarith
    | some a₀ =>
      cases b with
      | none =>
        simp only [alignToNatMatch, List.filterMap_cons, id_eq, List.length_cons,
          alignmentCost_cons, dBar_some_none, listMatchingScore_map_left]
        have hsum_x : ((a₀ :: ax.filterMap id).map δ).sum =
            δ a₀ + ((ax.filterMap id).map δ).sum := by rw [List.map_cons, List.sum_cons]
        change alignmentCost cSub δ ax ay +
            listMatchingScore cSub δ (ax.filterMap id) (ay.filterMap id)
              (alignToNatMatch ax ay) =
            ((ax.filterMap id).map δ).sum + ((ay.filterMap id).map δ).sum at hsum
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [List.pairwise_map]
          exact hm.1.imp fun h ↦ ⟨Nat.succ_lt_succ h.1, h.2⟩
        · intro u hu; obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
          exact ⟨Nat.succ_lt_succ (hm.2 v hv).1, (hm.2 v hv).2⟩
        · change (δ a₀ + alignmentCost cSub δ ax ay) +
              listMatchingScore cSub δ (ax.filterMap id) (ay.filterMap id)
                (alignToNatMatch ax ay) =
              ((a₀ :: ax.filterMap id).map δ).sum + ((ay.filterMap id).map δ).sum
          rw [hsum_x]; linarith
      | some b₀ =>
        simp only [alignToNatMatch, List.filterMap_cons, id_eq, List.length_cons,
          alignmentCost_cons, dBar_some_some]
        have hcons_score : listMatchingScore cSub δ (a₀ :: ax.filterMap id)
            (b₀ :: ay.filterMap id)
            ((0, 0) :: (alignToNatMatch ax ay).map fun u ↦ (u.1 + 1, u.2 + 1)) =
            scoreFn cSub δ a₀ b₀ +
              listMatchingScore cSub δ (ax.filterMap id) (ay.filterMap id)
                (alignToNatMatch ax ay) := by
          rw [listMatchingScore, List.map_cons, List.sum_cons, List.getElem?_cons_zero,
            Option.elim_some]
          exact congrArg (scoreFn cSub δ a₀ b₀ + ·) (listMatchingScore_map_succ a₀ b₀ _ _ _)
        have hsum_x : ((a₀ :: ax.filterMap id).map δ).sum =
            δ a₀ + ((ax.filterMap id).map δ).sum := by rw [List.map_cons, List.sum_cons]
        have hsum_y : ((b₀ :: ay.filterMap id).map δ).sum =
            δ b₀ + ((ay.filterMap id).map δ).sum := by rw [List.map_cons, List.sum_cons]
        change alignmentCost cSub δ ax ay +
            listMatchingScore cSub δ (ax.filterMap id) (ay.filterMap id)
              (alignToNatMatch ax ay) =
            ((ax.filterMap id).map δ).sum + ((ay.filterMap id).map δ).sum at hsum
        refine ⟨(natMatching_cons_iff (0, 0) _).2 ⟨⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _⟩,
          fun v hv ↦ by
            obtain ⟨w, _, rfl⟩ := List.mem_map.1 hv
            exact ⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _⟩,
          ⟨(List.pairwise_map).2 (hm.1.imp fun h ↦
              ⟨Nat.succ_lt_succ h.1, Nat.succ_lt_succ h.2⟩),
            fun u hu ↦ by
              obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
              exact ⟨Nat.succ_lt_succ (hm.2 w hw).1, Nat.succ_lt_succ (hm.2 w hw).2⟩⟩⟩, ?_⟩
        change (cSub a₀ b₀ + alignmentCost cSub δ ax ay) +
            listMatchingScore cSub δ (a₀ :: ax.filterMap id) (b₀ :: ay.filterMap id)
              ((0, 0) :: (alignToNatMatch ax ay).map fun u ↦ (u.1 + 1, u.2 + 1)) =
            ((a₀ :: ax.filterMap id).map δ).sum + ((b₀ :: ay.filterMap id).map δ).sum
        rw [hcons_score, scoreFn_def, hsum_x, hsum_y]; linarith

private lemma alignmentCost_trivialAlignment (cSub : α → α → ℝ) (δ : α → ℝ) :
    ∀ ux uy : List α,
      alignmentCost cSub δ (trivialAlignment ux uy).1 (trivialAlignment ux uy).2 =
        (ux.map δ).sum + (uy.map δ).sum
  | [], [] => by simp [trivialAlignment_def]
  | [], b :: uy => by
    have ih := alignmentCost_trivialAlignment cSub δ [] uy
    simp only [trivialAlignment_def, List.map_nil, List.nil_append, List.length_nil,
      List.replicate_zero] at ih
    simp only [trivialAlignment_def, List.map_nil, List.nil_append, List.length_nil,
      List.replicate_zero, List.length_cons, List.replicate_succ, List.map_cons,
      alignmentCost_cons, dBar_none_some, List.sum_cons]
    linarith
  | a :: ux, uy => by
    have ih := alignmentCost_trivialAlignment cSub δ ux uy
    simp only [trivialAlignment_def] at ih ⊢
    simp only [List.length_cons, List.map_cons, List.cons_append, List.replicate_succ,
      alignmentCost_cons, dBar_some_none, List.sum_cons]
    linarith

private lemma listMatchingScore_congr (cSub : α → α → ℝ) (δ : α → ℝ)
    (ux₁ ux₂ uy₁ uy₂ : List α) :
    ∀ M : List (ℕ × ℕ),
      (∀ u ∈ M, ux₁[u.1]? = ux₂[u.1]? ∧ uy₁[u.2]? = uy₂[u.2]?) →
      listMatchingScore cSub δ ux₁ uy₁ M = listMatchingScore cSub δ ux₂ uy₂ M
  | [], _ => rfl
  | u :: rs, h => by
    have hu := h u List.mem_cons_self
    simp only [listMatchingScore, List.map_cons, List.sum_cons, hu.1, hu.2]
    exact congrArg _ (listMatchingScore_congr cSub δ ux₁ ux₂ uy₁ uy₂ rs
      fun w hw ↦ h w (List.mem_cons_of_mem _ hw))

private def natMatchToAlign : List (ℕ × ℕ) → List α → List α → List (Option α) × List (Option α)
  | [], ux, uy => trivialAlignment ux uy
  | (0, 0) :: rest, a :: ux, b :: uy =>
    let r := natMatchToAlign (rest.map fun u ↦ (u.1 - 1, u.2 - 1)) ux uy
    (some a :: r.1, some b :: r.2)
  | (0, j + 1) :: rest, ux, b :: uy =>
    let r := natMatchToAlign ((0, j) :: rest.map fun u ↦ (u.1, u.2 - 1)) ux uy
    (none :: r.1, some b :: r.2)
  | (i + 1, j) :: rest, a :: ux, uy =>
    let r := natMatchToAlign ((i, j) :: rest.map fun u ↦ (u.1 - 1, u.2)) ux uy
    (some a :: r.1, none :: r.2)
  | _, ux, uy => trivialAlignment ux uy
termination_by _ ux uy => ux.length + uy.length

private lemma natMatchToAlign_spec_aux (cSub : α → α → ℝ) (δ : α → ℝ) :
    ∀ (k : ℕ) (ux uy : List α) (M : List (ℕ × ℕ)),
      ux.length + uy.length ≤ k → NatMatching ux.length uy.length M →
      IsAlignment ux uy (natMatchToAlign M ux uy).1 (natMatchToAlign M ux uy).2 ∧
      alignmentCost cSub δ (natMatchToAlign M ux uy).1 (natMatchToAlign M ux uy).2 +
        listMatchingScore cSub δ ux uy M = (ux.map δ).sum + (uy.map δ).sum := by
  intro k; induction k with
  | zero =>
    intro ux uy M hlen hM
    obtain ⟨rfl, rfl⟩ : ux = [] ∧ uy = [] :=
      ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩
    obtain rfl : M = [] := by
      cases M with
      | nil => rfl
      | cons u _ => have := (hM.2 u List.mem_cons_self).1; simp at this
    refine ⟨?_, by simp [natMatchToAlign, alignmentCost_trivialAlignment, listMatchingScore]⟩
    rw [natMatchToAlign]; exact isAlignment_trivialAlignment [] []
  | succ k ih =>
    intro ux uy M hlen hM
    cases M with
    | nil =>
      rw [natMatchToAlign]
      exact ⟨isAlignment_trivialAlignment ux uy,
        by simp [listMatchingScore, alignmentCost_trivialAlignment]⟩
    | cons u rest =>
      rcases u with ⟨i, j⟩
      rcases (natMatching_cons_iff (i, j) rest).1 hM with ⟨⟨hi, hj⟩, hlt, hm⟩
      cases i with
      | zero =>
        cases j with
        | zero =>
          cases ux with
          | nil => simp at hi
          | cons a ux =>
            cases uy with
            | nil => simp at hj
            | cons b uy =>
              let rest' := rest.map fun u : ℕ × ℕ ↦ (u.1 - 1, u.2 - 1)
              have hm' : NatMatching ux.length uy.length rest' := by
                refine ⟨(List.pairwise_map).2
                  (hm.1.imp_of_mem fun {u v} hu _ huv ↦ ?_), fun w hw ↦ ?_⟩
                · have h0 := hlt u hu
                  exact ⟨by omega, by omega⟩
                · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
                  have hv1 := hm.2 v hv; have hv2 := hlt v hv
                  simp only [List.length_cons] at hv1
                  exact ⟨by omega, by omega⟩
              have hlen' : ux.length + uy.length ≤ k := by simp at hlen; omega
              obtain ⟨ha, hc⟩ := ih ux uy rest' hlen' hm'
              have hsc : listMatchingScore cSub δ (a :: ux) (b :: uy) ((0, 0) :: rest) =
                  scoreFn cSub δ a b + listMatchingScore cSub δ ux uy rest' := by
                rw [listMatchingScore, List.map_cons, List.sum_cons, List.getElem?_cons_zero,
                  Option.elim_some]
                congr 1
                rw [listMatchingScore, List.map_map]
                dsimp only [Function.comp_def, rest']
                congr 1; refine List.map_congr_left fun w hw ↦ ?_
                have hw' := hlt w hw
                rcases w with ⟨_ | w1, _ | w2⟩
                · exact absurd hw'.1 (lt_irrefl 0)
                · exact absurd hw'.1 (lt_irrefl 0)
                · exact absurd hw'.2 (lt_irrefl 0)
                · simp only [List.getElem?_cons_succ, Nat.add_sub_cancel]
              obtain ⟨ax', ay', hr⟩ : ∃ ax' ay', natMatchToAlign rest' ux uy = (ax', ay') :=
                ⟨_, _, rfl⟩
              rw [hr] at ha hc; dsimp only at ha hc
              have hstep : natMatchToAlign ((0, 0) :: rest) (a :: ux) (b :: uy) =
                  (some a :: ax', some b :: ay') := by simp [natMatchToAlign, rest', hr]
              rw [hstep]
              refine ⟨⟨by simp [ha.length_eq], fun p hp ↦ ?_, ?_, ?_⟩, ?_⟩
              · rw [List.zip_cons_cons, List.mem_cons] at hp
                rcases hp with rfl | hp; exacts [by simp, ha.no_double_gap p hp]
              · have hfm : List.filterMap id ax' = ux := ha.filterMap_left
                rw [List.filterMap_cons, id_eq, hfm]
              · have hfm : List.filterMap id ay' = uy := ha.filterMap_right
                rw [List.filterMap_cons, id_eq, hfm]
              · simp only [alignmentCost_cons, dBar_some_some, hsc, scoreFn_def,
                  List.map_cons, List.sum_cons]
                linarith
        | succ j =>
          cases uy with
          | nil => simp at hj
          | cons b uy =>
            let rest' := rest.map fun u : ℕ × ℕ ↦ (u.1, u.2 - 1)
            have hm' : NatMatching ux.length uy.length ((0, j) :: rest') := by
              refine (natMatching_cons_iff (0, j) rest').2 ⟨⟨hi, Nat.succ_lt_succ_iff.1 hj⟩,
                fun v hv ↦ ?_, ⟨(List.pairwise_map).2 (hm.1.imp_of_mem fun {u v} hu _ huv ↦ ?_),
                  fun v hv ↦ ?_⟩⟩
              · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
                exact ⟨(hlt w hw).1, by have := (hlt w hw).2; omega⟩
              · have h0 := (hlt u hu).2; exact ⟨huv.1, by omega⟩
              · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
                have hw1 := hm.2 w hw; have hw2 := (hlt w hw).2
                simp only [List.length_cons] at hw1
                exact ⟨hw1.1, by omega⟩
            have hlen' : ux.length + uy.length ≤ k := by simp at hlen; omega
            obtain ⟨ha, hc⟩ := ih ux uy ((0, j) :: rest') hlen' hm'
            have hsc : listMatchingScore cSub δ ux (b :: uy) ((0, j + 1) :: rest) =
                listMatchingScore cSub δ ux uy ((0, j) :: rest') := by
              rw [listMatchingScore, listMatchingScore, List.map_cons, List.map_cons,
                List.sum_cons, List.sum_cons, List.getElem?_cons_succ]
              congr 2; rw [List.map_map]; dsimp only [Function.comp_def, rest']
              refine List.map_congr_left fun w hw ↦ ?_
              have hw' := hlt w hw
              rcases w with ⟨w1, _ | w2⟩
              · exact absurd hw'.2 (Nat.not_lt_zero _)
              · simp only [List.getElem?_cons_succ, Nat.add_sub_cancel]
            obtain ⟨ax', ay', hr⟩ :
                ∃ ax' ay', natMatchToAlign ((0, j) :: rest') ux uy = (ax', ay') :=
              ⟨_, _, rfl⟩
            rw [hr] at ha hc; dsimp only at ha hc
            have hrun : natMatchToAlign ((0, j + 1) :: rest) ux (b :: uy) =
                (none :: ax', some b :: ay') := by
              cases ux <;> simp [natMatchToAlign, rest', hr]
            rw [hrun]
            refine ⟨⟨by simp [ha.length_eq], fun p hp ↦ ?_, ?_, ?_⟩, ?_⟩
            · rw [List.zip_cons_cons, List.mem_cons] at hp
              rcases hp with rfl | hp; exacts [by simp, ha.no_double_gap p hp]
            · have hfm : List.filterMap id ax' = ux := ha.filterMap_left
              rw [List.filterMap_cons, id_eq, hfm]
            · have hfm : List.filterMap id ay' = uy := ha.filterMap_right
              rw [List.filterMap_cons, id_eq, hfm]
            · simp only [alignmentCost_cons, dBar_none_some, hsc, List.map_cons, List.sum_cons]
              linarith
      | succ i =>
        cases ux with
        | nil => simp at hi
        | cons a ux =>
          let rest' := rest.map fun u : ℕ × ℕ ↦ (u.1 - 1, u.2)
          have hm' : NatMatching ux.length uy.length ((i, j) :: rest') := by
            refine (natMatching_cons_iff (i, j) rest').2 ⟨⟨Nat.succ_lt_succ_iff.1 hi, hj⟩,
              fun v hv ↦ ?_, ⟨(List.pairwise_map).2 (hm.1.imp_of_mem fun {u v} hu _ huv ↦ ?_),
                fun v hv ↦ ?_⟩⟩
            · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
              exact ⟨by have := (hlt w hw).1; omega, (hlt w hw).2⟩
            · have h0 := (hlt u hu).1; exact ⟨by omega, huv.2⟩
            · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
              have hw1 := hm.2 w hw; have hw2 := (hlt w hw).1
              simp only [List.length_cons] at hw1
              exact ⟨by omega, hw1.2⟩
          have hlen' : ux.length + uy.length ≤ k := by simp at hlen; omega
          obtain ⟨ha, hc⟩ := ih ux uy ((i, j) :: rest') hlen' hm'
          have hsc : listMatchingScore cSub δ (a :: ux) uy ((i + 1, j) :: rest) =
              listMatchingScore cSub δ ux uy ((i, j) :: rest') := by
            rw [listMatchingScore, listMatchingScore, List.map_cons, List.map_cons,
              List.sum_cons, List.sum_cons, List.getElem?_cons_succ]
            congr 2; rw [List.map_map]; dsimp only [Function.comp_def, rest']
            refine List.map_congr_left fun w hw ↦ ?_
            have hw' := hlt w hw
            rcases w with ⟨_ | w1, w2⟩
            · exact absurd hw'.1 (Nat.not_lt_zero _)
            · simp only [List.getElem?_cons_succ, Nat.add_sub_cancel]
          obtain ⟨ax', ay', hr⟩ :
              ∃ ax' ay', natMatchToAlign ((i, j) :: rest') ux uy = (ax', ay') :=
            ⟨_, _, rfl⟩
          rw [hr] at ha hc; dsimp only at ha hc
          have hrun : natMatchToAlign ((i + 1, j) :: rest) (a :: ux) uy =
              (some a :: ax', none :: ay') := by simp [natMatchToAlign, rest', hr]
          rw [hrun]
          refine ⟨⟨by simp [ha.length_eq], fun p hp ↦ ?_, ?_, ?_⟩, ?_⟩
          · rw [List.zip_cons_cons, List.mem_cons] at hp
            rcases hp with rfl | hp; exacts [by simp, ha.no_double_gap p hp]
          · have hfm : List.filterMap id ax' = ux := ha.filterMap_left
            rw [List.filterMap_cons, id_eq, hfm]
          · have hfm : List.filterMap id ay' = uy := ha.filterMap_right
            rw [List.filterMap_cons, id_eq, hfm]
          · simp only [alignmentCost_cons, dBar_some_none, hsc, List.map_cons, List.sum_cons]
            linarith

private lemma sum_map_ofFn {n : ℕ} (f : Fin n → ℝ) :
    ((List.ofFn f).map id).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.map_cons, id_eq, List.sum_cons, Fin.sum_univ_succ]
    congr 1; exact ih (fun i ↦ f i.succ)

private lemma sum_map_delta_ofFn (δ : α → ℝ) {n : ℕ} (x : Fin n → α) :
    ((List.ofFn x).map δ).sum = ∑ i : Fin n, δ (x i) := by
  simpa [List.map_map, Function.comp_def] using sum_map_ofFn (fun i : Fin n ↦ δ (x i))

private lemma listMatchingScore_ofFn (cSub : α → α → ℝ) (δ : α → ℝ) {p q : ℕ}
    (x : Fin p → α) (y : Fin q → α) (M : List (Fin p × Fin q)) :
    listMatchingScore cSub δ (List.ofFn x) (List.ofFn y) (M.map fun uv ↦ (uv.1.1, uv.2.1)) =
      matchingScore cSub δ x y M := by
  induction M with
  | nil => simp [listMatchingScore, matchingScore]
  | cons uv rs ih =>
    simp only [listMatchingScore, matchingScore, List.map_cons, List.sum_cons,
      List.getElem?_ofFn, Fin.is_lt, ↓reduceDIte, Fin.eta, Option.elim_some] at ih ⊢
    rw [ih]

private def natMatchToFin {p q : ℕ} :
    (L : List (ℕ × ℕ)) → (∀ u ∈ L, u.1 < p ∧ u.2 < q) → List (Fin p × Fin q)
  | [], _ => []
  | u :: rs, h =>
    (⟨u.1, (h u List.mem_cons_self).1⟩, ⟨u.2, (h u List.mem_cons_self).2⟩) ::
      natMatchToFin rs (fun w hw ↦ h w (List.mem_cons_of_mem _ hw))

private lemma natMatchToFin_map_val {p q : ℕ} :
    ∀ (L : List (ℕ × ℕ)) (h : ∀ u ∈ L, u.1 < p ∧ u.2 < q),
      (natMatchToFin L h).map (fun uv ↦ (uv.1.1, uv.2.1)) = L
  | [], _ => rfl
  | _ :: rs, _ => congrArg (_ :: ·) (natMatchToFin_map_val rs _)

private lemma natMatchToFin_mem {p q : ℕ} :
    ∀ (L : List (ℕ × ℕ)) (h : ∀ u ∈ L, u.1 < p ∧ u.2 < q) (uv : Fin p × Fin q),
      uv ∈ natMatchToFin L h → (uv.1.1, uv.2.1) ∈ L
  | [], _, _, hu => by simp [natMatchToFin] at hu
  | u :: rs, _, uv, hu => by
    rw [natMatchToFin, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (natMatchToFin_mem rs _ uv hu)

private lemma natMatchToFin_increasing {p q : ℕ} :
    ∀ (L : List (ℕ × ℕ)) (h : ∀ u ∈ L, u.1 < p ∧ u.2 < q),
      L.Pairwise (fun u v : ℕ × ℕ ↦ u.1 < v.1 ∧ u.2 < v.2) →
      IsIncreasingMatching (natMatchToFin L h)
  | [], _, _ => isIncreasingMatching_nil
  | u :: rs, h, hp => by
    rw [List.pairwise_cons] at hp
    rw [natMatchToFin, isIncreasingMatching_def, List.pairwise_cons]
    refine ⟨fun v hv ↦ ?_, natMatchToFin_increasing rs _ hp.2⟩
    exact hp.1 _ (natMatchToFin_mem rs _ v hv)

/-- Fundamental identity relating rectangular OM distance and the alignment score `L_s`
(`lem:OM-score-properties` (i), `\eqref{eq:OM-score-identity}`):
`d_{OM}(x, y) = \sum_i \delta(x_i) + \sum_j \delta(y_j) - L_s(x, y)`. -/
theorem omDistRect_eq_sum_delta_sub_scoreOM {cSub : α → α → ℝ} {δ : α → ℝ}
    (h : IsMetricOMCost cSub δ δ) {p q : ℕ} (x : Fin p → α) (y : Fin q → α) :
    omDistRect cSub δ δ x y =
      (∑ i : Fin p, δ (x i)) + (∑ j : Fin q, δ (y j)) - scoreOM cSub δ x y := by
  have h1 : (∑ i : Fin p, δ (x i)) + (∑ j : Fin q, δ (y j)) - scoreOM cSub δ x y ≤
      omDistRect cSub δ δ x y := by
    rw [omDistRect]
    obtain ⟨ax, ay, halign, hcost⟩ := exists_optimal_alignment h (List.ofFn x) (List.ofFn y)
    rw [← hcost]
    obtain ⟨hm, hsum⟩ := alignToNatMatch_spec cSub δ ax ay halign.length_eq halign.no_double_gap
    rw [halign.filterMap_left, halign.filterMap_right, List.length_ofFn, List.length_ofFn]
      at hm
    rw [halign.filterMap_left, halign.filterMap_right] at hsum
    let M : List (Fin p × Fin q) := natMatchToFin (alignToNatMatch ax ay) hm.2
    have hM_inc : IsIncreasingMatching M := natMatchToFin_increasing _ hm.2 hm.1
    have hM_score : matchingScore cSub δ x y M =
        listMatchingScore cSub δ (List.ofFn x) (List.ofFn y) (alignToNatMatch ax ay) := by
      rw [← listMatchingScore_ofFn cSub δ x y M, natMatchToFin_map_val]
    have hle := matchingScore_le_scoreOM cSub δ x y hM_inc
    rw [hM_score] at hle
    rw [sum_map_delta_ofFn δ x, sum_map_delta_ofFn δ y] at hsum
    linarith
  have h2 : omDistRect cSub δ δ x y ≤
      (∑ i : Fin p, δ (x i)) + (∑ j : Fin q, δ (y j)) - scoreOM cSub δ x y := by
    rw [omDistRect]
    obtain ⟨M, hM, hscore⟩ := exists_optimal_matching cSub δ x y
    let M' : List (ℕ × ℕ) := M.map fun uv ↦ (uv.1.1, uv.2.1)
    have hm' : NatMatching p q M' :=
      ⟨(List.pairwise_map).2 (hM.imp fun huv ↦ huv), fun w hw ↦ by
        obtain ⟨uv, _, rfl⟩ := List.mem_map.1 hw; exact ⟨uv.1.2, uv.2.2⟩⟩
    have hm'' : NatMatching (List.ofFn x).length (List.ofFn y).length M' := by
      simpa [List.length_ofFn] using hm'
    obtain ⟨halign, hsum⟩ :=
      natMatchToAlign_spec_aux cSub δ _ (List.ofFn x) (List.ofFn y) M' le_rfl hm''
    have hM_score : listMatchingScore cSub δ (List.ofFn x) (List.ofFn y) M' =
        matchingScore cSub δ x y M :=
      listMatchingScore_ofFn cSub δ x y M
    have hle : omDissim cSub δ δ (List.ofFn x) (List.ofFn y) ≤
        alignmentCost cSub δ (natMatchToAlign M' (List.ofFn x) (List.ofFn y)).1
          (natMatchToAlign M' (List.ofFn x) (List.ofFn y)).2 := by
      rw [omDissim_eq_sInf_alignmentCost h]
      have hbdd : BddBelow {r : ℝ | ∃ ax ay, IsAlignment (List.ofFn x) (List.ofFn y) ax ay ∧
          alignmentCost cSub δ ax ay = r} :=
        ⟨0, fun _ ⟨ax', ay', _, h'⟩ ↦ h' ▸ alignmentCost_nonneg h ax' ay'⟩
      exact csInf_le hbdd ⟨_, _, halign, rfl⟩
    rw [hM_score, hscore, sum_map_delta_ofFn δ x, sum_map_delta_ofFn δ y] at hsum
    linarith
  exact le_antisymm h2 h1

/-- Equal-length specialization of `omDistRect_eq_sum_delta_sub_scoreOM`
(`\eqref{eq:OM-score-identity}`). -/
theorem omDistVec_eq_sum_delta_sub_scoreOM {cSub : α → α → ℝ} {δ : α → ℝ}
    (h : IsMetricOMCost cSub δ δ) {n : ℕ} (x y : Fin n → α) :
    omDistVec cSub δ δ x y =
      (∑ i : Fin n, δ (x i)) + (∑ j : Fin n, δ (y j)) - scoreOM cSub δ x y :=
  omDistRect_eq_sum_delta_sub_scoreOM h x y

end ScoreIdentity

end Papers.arxiv_2609_21985
