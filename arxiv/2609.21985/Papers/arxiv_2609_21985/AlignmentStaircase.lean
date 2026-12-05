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

public import Papers.arxiv_2609_21985.AlignmentScore

/-!
# Sub-Interval Alignment Scores, Bounded Differences, and Staircase Partition

This module formalizes sub-interval alignment scores `sliceScoreOM`, superadditivity and
monotonicity (`lem:OM-score-properties` (ii)), single-coordinate bounded differences
(`lem:OM-score-properties` (iv)), and the deterministic Houdré–Kerchev staircase partition
inequality on `[0, m^2) \times [0, m^2)`.

## Main declarations

- `sliceScoreOM`, `sliceScoreOM_zero`, `sliceScoreOM_split_le`, `sliceScoreOM_mono`:
  sub-interval alignment score `L_s(x_{a+1:a'}, y_{b+1:b'})`, superadditivity across cuts, and
  monotonicity under interval inclusion (`lem:OM-score-properties` (ii)).
- `abs_scoreOM_sub_le_left`, `abs_scoreOM_sub_le_right`: one-coordinate bounded differences
  `|L_s(x, y) - L_s(x', y)| \le A_s` and `|L_s(x, y) - L_s(x, y')| \le A_s`
  (`lem:OM-score-properties` (iv)).
- `exists_staircase_partition_scoreOM`: deterministic decomposition of the `[0, m^2)^2` square
  alignment score into `2m` antidiagonal strip rectangles of total side length `m` plus `2m`
  boundary terms `F_s`.

## Source correspondence

- `main.tex` (Section 2.3 and Section 6.1):
  - Lemma `lem:OM-score-properties` (ii) and (iv): `sliceScoreOM_split_le`, `sliceScoreOM_mono`,
    `abs_scoreOM_sub_le_left`, `abs_scoreOM_sub_le_right`.
  - Proposition `prop:diagonal-rate` staircase partition: `exists_staircase_partition_scoreOM`.

-/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace Papers.arxiv_2609_21985

/-! ### 1. Sub-Interval Superadditivity, Monotonicity, and Bounded Differences -/

section SubintervalsAndBoundedDiff

variable {α : Type*}

/-- Sub-interval alignment score `L_s(x_{a+1:a'}, y_{b+1:b'})` for sequences `x, y : \mathbb{N} \to
\alpha` and half-open intervals `[a, a')`, `[b, b')`. -/
def sliceScoreOM (cSub : α → α → ℝ) (δ : α → ℝ) (x y : ℕ → α) (a a' b b' : ℕ) : ℝ :=
  scoreOM cSub δ (fun i : Fin (a' - a) ↦ x (a + i.1)) (fun j : Fin (b' - b) ↦ y (b + j.1))

lemma sliceScoreOM_def (cSub : α → α → ℝ) (δ : α → ℝ) (x y : ℕ → α) (a a' b b' : ℕ) :
    sliceScoreOM cSub δ x y a a' b b' =
      scoreOM cSub δ (fun i : Fin (a' - a) ↦ x (a + i.1))
        (fun j : Fin (b' - b) ↦ y (b + j.1)) := rfl

@[simp]
lemma sliceScoreOM_zero (cSub : α → α → ℝ) (δ : α → ℝ) (x y : ℕ → α) (p q : ℕ) :
    sliceScoreOM cSub δ x y 0 p 0 q =
      scoreOM cSub δ (fun i : Fin p ↦ x i.1) (fun j : Fin q ↦ y j.1) := by
  simp [sliceScoreOM_def]

/-- Superadditivity of `sliceScoreOM` across an intermediate cut point `(a', b')`
(`lem:OM-score-properties` (ii)). -/
theorem sliceScoreOM_split_le (cSub : α → α → ℝ) (δ : α → ℝ) (x y : ℕ → α)
    {a a' a'' b b' b'' : ℕ} (ha : a ≤ a') (ha' : a' ≤ a'') (hb : b ≤ b') (hb' : b' ≤ b'') :
    sliceScoreOM cSub δ x y a a' b b' + sliceScoreOM cSub δ x y a' a'' b' b'' ≤
      sliceScoreOM cSub δ x y a a'' b b'' := by
  obtain ⟨M₁, hM₁, hs₁⟩ := exists_optimal_matching cSub δ
    (fun i : Fin (a' - a) ↦ x (a + i.1)) (fun j : Fin (b' - b) ↦ y (b + j.1))
  obtain ⟨M₂, hM₂, hs₂⟩ := exists_optimal_matching cSub δ
    (fun i : Fin (a'' - a') ↦ x (a' + i.1)) (fun j : Fin (b'' - b') ↦ y (b' + j.1))
  let map₁ : Fin (a' - a) × Fin (b' - b) → Fin (a'' - a) × Fin (b'' - b) :=
    fun u ↦ (⟨u.1.1, by omega⟩, ⟨u.2.1, by omega⟩)
  let map₂ : Fin (a'' - a') × Fin (b'' - b') → Fin (a'' - a) × Fin (b'' - b) :=
    fun u ↦ (⟨(a' - a) + u.1.1, by omega⟩, ⟨(b' - b) + u.2.1, by omega⟩)
  let M := M₁.map map₁ ++ M₂.map map₂
  have hM_inc : IsIncreasingMatching M := by
    rw [isIncreasingMatching_def, List.pairwise_append]
    refine ⟨(List.pairwise_map).2 (hM₁.imp fun huv ↦ huv),
      (List.pairwise_map).2 (hM₂.imp fun {u v} huv ↦
        ⟨Fin.mk_lt_mk.2 (Nat.add_lt_add_left (Fin.mk_lt_mk.1 huv.1) _),
         Fin.mk_lt_mk.2 (Nat.add_lt_add_left (Fin.mk_lt_mk.1 huv.2) _)⟩),
      fun u hu v hv ↦ ?_⟩
    obtain ⟨u', _, rfl⟩ := List.mem_map.1 hu; obtain ⟨v', _, rfl⟩ := List.mem_map.1 hv
    exact ⟨by simp only [Fin.mk_lt_mk, map₁, map₂]; omega,
      by simp only [Fin.mk_lt_mk, map₁, map₂]; omega⟩
  have hsc : matchingScore cSub δ (fun i : Fin (a'' - a) ↦ x (a + i.1))
      (fun j : Fin (b'' - b) ↦ y (b + j.1)) M =
      matchingScore cSub δ (fun i : Fin (a' - a) ↦ x (a + i.1))
        (fun j : Fin (b' - b) ↦ y (b + j.1)) M₁ +
      matchingScore cSub δ (fun i : Fin (a'' - a') ↦ x (a' + i.1))
        (fun j : Fin (b'' - b') ↦ y (b' + j.1)) M₂ := by
    rw [matchingScore_def, List.map_append, List.sum_append]
    congr 1
    · rw [List.map_map]; rfl
    · rw [List.map_map, matchingScore_def]
      congr 1; exact List.map_congr_left fun u _ ↦ by
        have ha_id : a + ((a' - a) + u.1.1) = a' + u.1.1 := by omega
        have hb_id : b + ((b' - b) + u.2.1) = b' + u.2.1 := by omega
        simp [map₂, ha_id, hb_id]
  rw [sliceScoreOM, sliceScoreOM, sliceScoreOM, ← hs₁, ← hs₂, ← hsc]
  exact matchingScore_le_scoreOM cSub δ _ _ hM_inc

/-- Monotonicity of `sliceScoreOM` under sub-interval inclusion
(`lem:OM-score-properties` (ii)). -/
theorem sliceScoreOM_mono (cSub : α → α → ℝ) (δ : α → ℝ) (x y : ℕ → α)
    {a₁ a₂ a'₁ a'₂ b₁ b₂ b'₁ b'₂ : ℕ}
    (ha : a₂ ≤ a₁) (ha' : a'₁ ≤ a'₂) (hb : b₂ ≤ b₁) (hb' : b'₁ ≤ b'₂) :
    sliceScoreOM cSub δ x y a₁ a'₁ b₁ b'₁ ≤ sliceScoreOM cSub δ x y a₂ a'₂ b₂ b'₂ := by
  obtain ⟨M, hM, hs⟩ := exists_optimal_matching cSub δ
    (fun i : Fin (a'₁ - a₁) ↦ x (a₁ + i.1)) (fun j : Fin (b'₁ - b₁) ↦ y (b₁ + j.1))
  let f : Fin (a'₁ - a₁) × Fin (b'₁ - b₁) → Fin (a'₂ - a₂) × Fin (b'₂ - b₂) :=
    fun u ↦ (⟨(a₁ - a₂) + u.1.1, by omega⟩, ⟨(b₁ - b₂) + u.2.1, by omega⟩)
  have hM' : IsIncreasingMatching (M.map f) :=
    (List.pairwise_map).2 (hM.imp fun {u v} huv ↦
      ⟨Fin.mk_lt_mk.2 (Nat.add_lt_add_left (Fin.mk_lt_mk.1 huv.1) _),
       Fin.mk_lt_mk.2 (Nat.add_lt_add_left (Fin.mk_lt_mk.1 huv.2) _)⟩)
  have hsc : matchingScore cSub δ (fun i : Fin (a'₂ - a₂) ↦ x (a₂ + i.1))
      (fun j : Fin (b'₂ - b₂) ↦ y (b₂ + j.1)) (M.map f) =
      matchingScore cSub δ (fun i : Fin (a'₁ - a₁) ↦ x (a₁ + i.1))
        (fun j : Fin (b'₁ - b₁) ↦ y (b₁ + j.1)) M := by
    rw [matchingScore_def, List.map_map, matchingScore_def]
    congr 1; exact List.map_congr_left fun u _ ↦ by
      have ha_id : a₂ + ((a₁ - a₂) + u.1.1) = a₁ + u.1.1 := by omega
      have hb_id : b₂ + ((b₁ - b₂) + u.2.1) = b₁ + u.2.1 := by omega
      simp [f, ha_id, hb_id]
  rw [sliceScoreOM, sliceScoreOM, ← hs, ← hsc]
  exact matchingScore_le_scoreOM cSub δ _ _ hM'

private lemma matchingScore_sub_le_of_agree_ne [Fintype α]
    (cSub : α → α → ℝ) (δ : α → ℝ) {p q : ℕ}
    (x x' : Fin p → α) (y : Fin q → α) (i₀ : Fin p) (hdiff : ∀ i ≠ i₀, x i = x' i) :
    ∀ M : List (Fin p × Fin q), IsIncreasingMatching M →
      matchingScore cSub δ x y M ≤ matchingScore cSub δ x' y M + maxScoreDiff cSub δ
  | [], _ => by simpa using maxScoreDiff_nonneg cSub δ
  | uv :: rest, hM => by
    rcases List.pairwise_cons.1 hM with ⟨hhead, hrest⟩
    simp only [matchingScore_cons]
    by_cases hi : uv.1 = i₀
    · have hrest_eq : matchingScore cSub δ x y rest = matchingScore cSub δ x' y rest := by
        simp only [matchingScore_def]
        congr 1; exact List.map_congr_left fun w hw ↦ by
          rw [hdiff w.1 (hi ▸ (hhead w hw).1.ne')]
      have h1 : scoreFn cSub δ (x uv.1) (y uv.2) - scoreFn cSub δ (x' uv.1) (y uv.2) ≤
          maxScoreDiff cSub δ :=
        (le_abs_self _).trans (abs_scoreFn_sub_left_le cSub δ _ _ _)
      linarith
    · have ih := matchingScore_sub_le_of_agree_ne cSub δ x x' y i₀ hdiff rest hrest
      rw [hdiff uv.1 hi]; linarith

/-- Left one-coordinate bounded difference for `scoreOM`:
`|L_s(x, y) - L_s(x', y)| \le A_s` (`lem:OM-score-properties` (iv)). -/
theorem abs_scoreOM_sub_le_left [Fintype α] (cSub : α → α → ℝ) (δ : α → ℝ) {p q : ℕ}
    (x x' : Fin p → α) (y : Fin q → α) (i₀ : Fin p) (hdiff : ∀ i ≠ i₀, x i = x' i) :
    |scoreOM cSub δ x y - scoreOM cSub δ x' y| ≤ maxScoreDiff cSub δ := by
  have h1 : ∀ u u' : Fin p → α, (∀ i ≠ i₀, u i = u' i) →
      scoreOM cSub δ u y ≤ scoreOM cSub δ u' y + maxScoreDiff cSub δ := by
    intro u u' hu
    obtain ⟨M, hM, hs⟩ := exists_optimal_matching cSub δ u y
    rw [← hs]
    exact (matchingScore_sub_le_of_agree_ne cSub δ u u' y i₀ hu M hM).trans
      (add_le_add_left (matchingScore_le_scoreOM cSub δ u' y hM) _)
  rw [abs_sub_le_iff]
  exact ⟨by linarith [h1 x x' hdiff], by linarith [h1 x' x fun i hi ↦ (hdiff i hi).symm]⟩

/-- Right one-coordinate bounded difference for `scoreOM`:
`|L_s(x, y) - L_s(x, y')| \le A_s` (`lem:OM-score-properties` (iv)). -/
theorem abs_scoreOM_sub_le_right [Fintype α] {cSub : α → α → ℝ} {δ : α → ℝ}
    (h : IsMetricOMCost cSub δ δ) {p q : ℕ}
    (x : Fin p → α) (y y' : Fin q → α) (j₀ : Fin q) (hdiff : ∀ j ≠ j₀, y j = y' j) :
    |scoreOM cSub δ x y - scoreOM cSub δ x y'| ≤ maxScoreDiff cSub δ := by
  rw [scoreOM_symm h x y, scoreOM_symm h x y']
  exact abs_scoreOM_sub_le_left cSub δ y y' x j₀ hdiff

end SubintervalsAndBoundedDiff

/-! ### 2. Houdré–Kerchev Staircase Partition Inequality -/

section StaircasePartition

variable {α : Type*}

private lemma sum_filter_partition {β : Type*} {N : ℕ} (g : β → ℝ) (hg : ∀ b, 0 ≤ g b)
    (P : Fin N → β → Bool) :
    ∀ L : List β, (∀ b ∈ L, ∃ r : Fin N, P r b = true) →
      (L.map g).sum ≤ ∑ r : Fin N, ((L.filter (P r)).map g).sum
  | [], _ => by simp
  | b :: L, hcov => by
    obtain ⟨r₀, hr₀⟩ := hcov b List.mem_cons_self
    have ih := sum_filter_partition g hg P L fun w hw ↦ hcov w (List.mem_cons_of_mem _ hw)
    have hstep : ∑ r : Fin N, (((b :: L).filter (P r)).map g).sum =
        (∑ r : Fin N, if P r b = true then g b else 0) +
          ∑ r : Fin N, ((L.filter (P r)).map g).sum := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [List.filter_cons]; cases hpr : P r b <;> simp [add_comm]
    have hb_le : g b ≤ ∑ r : Fin N, (if P r b = true then g b else 0) := by
      have hs := Finset.single_le_sum
        (f := fun r : Fin N ↦ if P r b = true then g b else 0)
        (fun r (_ : r ∈ (Finset.univ : Finset (Fin N))) ↦ by
          split_ifs
          · exact hg b
          · exact le_rfl)
        (Finset.mem_univ r₀)
      simpa [hr₀] using hs
    simp only [List.map_cons, List.sum_cons]
    linarith

private lemma isIncreasingMatching_bounds {p q : ℕ} :
    ∀ (u : Fin p × Fin q) (rest : List (Fin p × Fin q)),
      IsIncreasingMatching (u :: rest) →
      ∀ w ∈ u :: rest,
        u.1 ≤ w.1 ∧ w.1 ≤ ((u :: rest).getLast (List.cons_ne_nil u rest)).1 ∧
        u.2 ≤ w.2 ∧ w.2 ≤ ((u :: rest).getLast (List.cons_ne_nil u rest)).2
  | u, [], _, w, hw => by
    simp only [List.mem_singleton] at hw; subst hw; exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  | u, v :: rest, hM, w, hw => by
    rcases List.pairwise_cons.1 hM with ⟨hhead, hrest⟩
    have ih := isIncreasingMatching_bounds v rest hrest
    have huv := hhead v List.mem_cons_self
    have hlast := ih ((v :: rest).getLast (List.cons_ne_nil v rest))
      (List.getLast_mem (List.cons_ne_nil v rest))
    have hgetlast : (u :: v :: rest).getLast (List.cons_ne_nil u (v :: rest)) =
        (v :: rest).getLast (List.cons_ne_nil v rest) :=
      List.getLast_cons (List.cons_ne_nil v rest)
    rw [hgetlast]
    rcases List.mem_cons.1 hw with rfl | hw'
    · exact ⟨le_rfl, (huv.1.trans_le hlast.1).le, le_rfl, (huv.2.trans_le hlast.2.2.1).le⟩
    · have hw'' := ih w hw'
      exact ⟨(huv.1.trans_le hw''.1).le, hw''.2.1, (huv.2.trans_le hw''.2.2.1).le, hw''.2.2.2⟩

private lemma exists_strip_bounds [Fintype α] {cSub : α → α → ℝ} {δ : α → ℝ}
    (h : IsMetricOMCost cSub δ δ) {m : ℕ} (x y : ℕ → α)
    (r : Fin (2 * m)) (B : List (Fin (m * m) × Fin (m * m)))
    (hB_inc : IsIncreasingMatching B)
    (hB_strip : ∀ q ∈ B, r.1 * m < q.1.1 + q.2.1 + 2 ∧ q.1.1 + q.2.1 + 2 ≤ (r.1 + 1) * m) :
    ∃ a b a' b' : ℕ,
      (a + b = r.1 * m ∧ a' + b' = (r.1 + 1) * m ∧
        a ≤ a' ∧ a' ≤ m * m ∧ b ≤ b' ∧ b' ≤ m * m) ∧
      matchingScore cSub δ (fun i : Fin (m * m) ↦ x i.1)
        (fun j : Fin (m * m) ↦ y j.1) B ≤
        sliceScoreOM cSub δ x y a a' b b' + maxScore cSub δ := by
  let K := m * m
  let s₀ := r.1 * m
  let s₁ := (r.1 + 1) * m
  have hs01 : s₀ ≤ s₁ := Nat.mul_le_mul_right m (Nat.le_succ r.1)
  have hrK : s₁ ≤ 2 * K := by
    change (r.1 + 1) * m ≤ 2 * (m * m)
    calc (r.1 + 1) * m ≤ (2 * m) * m := Nat.mul_le_mul_right m r.2
      _ = 2 * (m * m) := by ring
  rcases B with _ | ⟨p₀, _ | ⟨p₁, rs⟩⟩
  · refine ⟨min K s₀, s₀ - min K s₀, min K s₁, s₁ - min K s₁,
      ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, ?_⟩
    rw [matchingScore_nil]
    have hnn : 0 ≤ sliceScoreOM cSub δ x y (min K s₀) (min K s₁)
        (s₀ - min K s₀) (s₁ - min K s₁) := by
      simpa [sliceScoreOM] using scoreOM_nonneg cSub δ
        (fun i : Fin (min K s₁ - min K s₀) ↦ x (min K s₀ + i.1))
        (fun j : Fin (s₁ - min K s₁ - (s₀ - min K s₀)) ↦ y (s₀ - min K s₀ + j.1))
    linarith [maxScore_nonneg h (cSub := cSub) (δ := δ)]
  · refine ⟨min K s₀, s₀ - min K s₀, min K s₁, s₁ - min K s₁,
      ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, ?_⟩
    rw [matchingScore_cons, matchingScore_nil, add_zero]
    have h1 := scoreFn_le_maxScore cSub δ (x p₀.1.1) (y p₀.2.1)
    have hnn : 0 ≤ sliceScoreOM cSub δ x y (min K s₀) (min K s₁)
        (s₀ - min K s₀) (s₁ - min K s₁) := by
      simpa [sliceScoreOM] using scoreOM_nonneg cSub δ
        (fun i : Fin (min K s₁ - min K s₀) ↦ x (min K s₀ + i.1))
        (fun j : Fin (s₁ - min K s₁ - (s₀ - min K s₀)) ↦ y (s₀ - min K s₀ + j.1))
    linarith
  ·   let rest' := p₁ :: rs
      let plast := rest'.getLast (List.cons_ne_nil p₁ rs)
      have hB_inc' : (p₀ :: p₁ :: rs).Pairwise fun u v ↦ u.1 < v.1 ∧ u.2 < v.2 := hB_inc
      have hB_cons := List.pairwise_cons.1 hB_inc'
      have hp01 := hB_cons.1 p₁ List.mem_cons_self
      have hp0_strip := hB_strip p₀ List.mem_cons_self
      have hplast_strip := hB_strip plast (List.mem_cons_of_mem _ (List.getLast_mem _))
      have hbounds := isIncreasingMatching_bounds p₁ rs hB_cons.2
      have hp1_le : s₀ ≤ p₁.1.1 + p₁.2.1 := by
        change r.1 * m < p₀.1.1 + p₀.2.1 + 2 ∧ _ at hp0_strip
        change p₀.1.1 < p₁.1.1 ∧ p₀.2.1 < p₁.2.1 at hp01
        omega
      have hp1_lt1 : p₁.1.1 < K := p₁.1.2
      have hp1_lt2 : p₁.2.1 < K := p₁.2.2
      have hplast_lt1 : plast.1.1 < K := plast.1.2
      have hplast_lt2 : plast.2.1 < K := plast.2.2
      have hp1_last := hbounds plast (List.getLast_mem _)
      have hp1_le1 : p₁.1.1 ≤ plast.1.1 := hp1_last.1
      have hp1_le2 : p₁.2.1 ≤ plast.2.1 := hp1_last.2.2.1
      have hplast_sum : plast.1.1 + plast.2.1 + 2 ≤ s₁ := hplast_strip.2
      let a := min p₁.1.1 s₀
      let b := s₀ - a
      let a' := min K (s₁ - (plast.2.1 + 1))
      let b' := s₁ - a'
      have hplast_le1 : plast.1.1 + 1 ≤ a' := by
        change min K (s₁ - (plast.2.1 + 1)) ≥ plast.1.1 + 1; omega
      have hplast_le2 : plast.2.1 + 1 ≤ b' := by
        have : a' ≤ s₁ - (plast.2.1 + 1) := min_le_right _ _
        omega
      have ha_le_p1 : a ≤ p₁.1.1 := min_le_left _ _
      have hb_le_p1 : b ≤ p₁.2.1 := by
        have : p₁.1.1 ≤ a ∨ s₀ ≤ a := by omega
        omega
      have harith : a + b = s₀ ∧ a' + b' = s₁ ∧
          a ≤ a' ∧ a' ≤ K ∧ b ≤ b' ∧ b' ≤ K := by omega
      refine ⟨a, b, a', b', harith, ?_⟩
      let f : ∀ q : Fin K × Fin K, q ∈ rest' → Fin (a' - a) × Fin (b' - b) := fun q hq ↦
        let hq' := hbounds q hq
        have hq1_le : q.1.1 ≤ plast.1.1 := hq'.2.1
        have hq2_le : q.2.1 ≤ plast.2.1 := hq'.2.2.2
        (⟨q.1.1 - a, by omega⟩, ⟨q.2.1 - b, by omega⟩)
      let M_sub : List (Fin (a' - a) × Fin (b' - b)) := rest'.pmap f (fun _ hq ↦ hq)
      have hM_sub_inc : IsIncreasingMatching M_sub := by
        rw [isIncreasingMatching_def, List.pairwise_pmap]
        exact hB_cons.2.imp fun {u v} huv hu hv ↦ by
          have hu' := hbounds u hu
          have hv' := hbounds v hv
          dsimp only [f]
          exact ⟨Nat.sub_lt_sub_right (by omega) huv.1,
            Nat.sub_lt_sub_right (by omega) huv.2⟩
      have hM_sub_score : matchingScore cSub δ (fun i : Fin (a' - a) ↦ x (a + i.1))
          (fun j : Fin (b' - b) ↦ y (b + j.1)) M_sub =
          matchingScore cSub δ (fun i : Fin K ↦ x i.1) (fun j : Fin K ↦ y j.1) rest' := by
        have hsub_bounds : ∀ q ∈ rest', a ≤ q.1.1 ∧ b ≤ q.2.1 := fun q hq ↦ by
          have hq' := hbounds q hq; exact ⟨by omega, by omega⟩
        have hgen : ∀ (L : List (Fin K × Fin K)) (hL : ∀ q ∈ L, q ∈ rest'),
            matchingScore cSub δ (fun i : Fin (a' - a) ↦ x (a + i.1))
              (fun j : Fin (b' - b) ↦ y (b + j.1)) (L.pmap f hL) =
            matchingScore cSub δ (fun i : Fin K ↦ x i.1) (fun j : Fin K ↦ y j.1) L := by
          intro L hL
          induction L with
          | nil => simp [matchingScore_nil]
          | cons u us ih =>
            have hu := hsub_bounds u (hL u List.mem_cons_self)
            simp only [List.pmap_cons, matchingScore_cons]
            refine congrArg₂ (· + ·) ?_ (ih fun w hw ↦ hL w (List.mem_cons_of_mem _ hw))
            simp only [f, scoreFn_def]
            have ha1 : a + (u.1.1 - a) = u.1.1 := by omega
            have hb1 : b + (u.2.1 - b) = u.2.1 := by omega
            rw [ha1, hb1]
        exact hgen rest' (fun _ hq ↦ hq)
      have hrest_le : matchingScore cSub δ (fun i : Fin K ↦ x i.1) (fun j : Fin K ↦ y j.1) rest' ≤
          sliceScoreOM cSub δ x y a a' b b' := by
        rw [sliceScoreOM, ← hM_sub_score]
        exact matchingScore_le_scoreOM cSub δ _ _ hM_sub_inc
      have hp0_le : scoreFn cSub δ (x p₀.1.1) (y p₀.2.1) ≤ maxScore cSub δ :=
        scoreFn_le_maxScore cSub δ (x p₀.1.1) (y p₀.2.1)
      change scoreFn cSub δ (x p₀.1.1) (y p₀.2.1) +
        matchingScore cSub δ (fun i : Fin K ↦ x i.1) (fun j : Fin K ↦ y j.1) rest' ≤
        sliceScoreOM cSub δ x y a a' b b' + maxScore cSub δ
      linarith

/-- **Deterministic Houdré–Kerchev staircase partition inequality**: for any `m \ge 1` and any
sequences `x, y : \mathbb{N} \to \alpha`, the alignment score on `[0, m^2) \times [0, m^2)` is
bounded above by the sum of alignment scores over `2m` antidiagonal strip rectangles of total
side length `m` plus `2m` boundary error terms `F_s`. -/
theorem exists_staircase_partition_scoreOM [Fintype α] {cSub : α → α → ℝ} {δ : α → ℝ}
    (h : IsMetricOMCost cSub δ δ) (m : ℕ) (hm : 1 ≤ m) (x y : ℕ → α) :
    ∃ a b a' b' : Fin (2 * m) → ℕ,
      (∀ r : Fin (2 * m),
        a r + b r = r.1 * m ∧ a' r + b' r = (r.1 + 1) * m ∧
        a r ≤ a' r ∧ a' r ≤ m * m ∧ b r ≤ b' r ∧ b' r ≤ m * m) ∧
      sliceScoreOM cSub δ x y 0 (m * m) 0 (m * m) ≤
        ∑ r : Fin (2 * m),
          (sliceScoreOM cSub δ x y (a r) (a' r) (b r) (b' r) + maxScore cSub δ) := by
  set K := m * m
  obtain ⟨M, hM, hM_score⟩ := exists_optimal_matching cSub δ
    (fun i : Fin K ↦ x i.1) (fun j : Fin K ↦ y j.1)
  let P : Fin (2 * m) → (Fin K × Fin K) → Bool := fun r p ↦
    decide (r.1 * m < p.1.1 + p.2.1 + 2 ∧ p.1.1 + p.2.1 + 2 ≤ (r.1 + 1) * m)
  have hcov : ∀ p ∈ M, ∃ r : Fin (2 * m), P r p = true := by
    intro p _
    let s := p.1.1 + p.2.1 + 1
    have hs_lt : s < (2 * m) * m := by
      have h1 : p.1.1 < K := p.1.2
      have h2 : p.2.1 < K := p.2.2
      have hk : (2 * m) * m = 2 * K := by ring
      omega
    have hr_lt : s / m < 2 * m := (Nat.div_lt_iff_lt_mul (by omega)).2 hs_lt
    refine ⟨⟨s / m, hr_lt⟩, ?_⟩
    simp only [P, decide_eq_true_eq]
    have hlo : (s / m) * m ≤ s := Nat.div_mul_le_self s m
    have hhi : s < (s / m + 1) * m := by
      have h1 := Nat.lt_mul_div_succ s (by omega : 0 < m)
      nlinarith
    omega
  have hpart := sum_filter_partition
    (fun p : Fin K × Fin K ↦ scoreFn cSub δ (x p.1.1) (y p.2.1))
    (fun p ↦ scoreFn_nonneg h (x p.1.1) (y p.2.1)) P M hcov
  have hstrip : ∀ r : Fin (2 * m), ∃ a b a' b' : ℕ,
      (a + b = r.1 * m ∧ a' + b' = (r.1 + 1) * m ∧
        a ≤ a' ∧ a' ≤ K ∧ b ≤ b' ∧ b' ≤ K) ∧
      matchingScore cSub δ (fun i : Fin K ↦ x i.1)
        (fun j : Fin K ↦ y j.1) (M.filter (P r)) ≤
        sliceScoreOM cSub δ x y a a' b b' + maxScore cSub δ := fun r ↦
    exists_strip_bounds h x y r (M.filter (P r)) (hM.sublist List.filter_sublist)
      (fun q hq ↦ by simpa [P] using (List.mem_filter.1 hq).2)
  choose a b a' b' harith hle using hstrip
  refine ⟨a, b, a', b', harith, ?_⟩
  rw [sliceScoreOM_zero, ← hM_score]
  exact hpart.trans (Finset.sum_le_sum fun r _ ↦ hle r)

end StaircasePartition

end Papers.arxiv_2609_21985
