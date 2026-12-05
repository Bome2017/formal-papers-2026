module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binh-Minh Bui-Xuan, Nhat-Minh Nguyen,
   Mélissa Setbel, Sébastien Tixeuil, Yukiko Yamauchi, "The Price of Universal Temporal
   Reachability", arXiv:2603.15176, https://arxiv.org/abs/2603.15176. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15176.K2mRefutation

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structural Uniqueness (`4 ≤ n ≤ 7`) and Strict `PoS > 1` Refutations (`main.tex:363, 389`)

This module completes the refutation of `PoS(α, n) = 1` for `α > 2` in `Lemma lemma:basic`
(`main.tex:389`) and `Theorem theorem:shortest` (`main.tex:363`):

- `exists_isK2mGraph_of_opt_lt_eight`: for `4 ≤ n ≤ 7`, every simple-labelled temporally connected
  temporal graph with `2 n - 4` edges and temporal diameter `≤ 2` is isomorphic to `K_{2, n-2}`.
- `not_isOutNash_of_socialOptimum_seven` / `one_lt_priceOfStabilityOut_seven`: for every `α > 4`,
  no socially optimal strategy profile on `7` players is an out-Nash equilibrium, and
  `1 < priceOfStabilityOut α (Fin 7)`.
- `not_isInNash_of_socialOptimum_five` / `priceOfStabilityIn_five_ne_one`: for every `α > 2`, no
  socially optimal strategy profile on `5` players is an in-Nash equilibrium, and
  `priceOfStabilityIn α (Fin 5) ≠ 1`.
-/

public section

namespace Papers.arxiv_2603_15176

open Finset SimpleGraph
open scoped BigOperators ENNReal

section StructuralUniquenessAndPoS

/-- **Structural uniqueness for `4 ≤ n ≤ 7`**: every simple-labelled temporally connected temporal
graph with `2 n - 4` edges and diameter `≤ 2` is isomorphic to `K_{2, n-2}`. -/
theorem exists_isK2mGraph_of_opt_lt_eight {V : Type*} [Fintype V] [DecidableEq V]
    (hn4 : 4 ≤ Fintype.card V) (hn7 : Fintype.card V ≤ 7)
    {G : TemporalGraph V} [DecidableRel G.graph.Adj]
    (hconn : G.TemporallyConnected) (hsimp : G.IsSimpleLabelling)
    (hedge : G.graph.edgeFinset.card = 2 * Fintype.card V - 4)
    (hdiam : ∀ u v : V, temporalDist G u v ≤ 2) :
    ∃ a b : V, IsK2mGraph G.graph a b := by
  -- Step 1: `∑ v, deg v = 2 |E| = 4 n - 8 < 3 n` (since `n ≤ 7`), so some `v₀` has `deg v₀ ≤ 2`.
  have h2e := SimpleGraph.sum_degrees_eq_twice_card_edges G.graph
  have hex_deg2 : ∃ v₀ : V, G.graph.degree v₀ ≤ 2 := by
    by_contra hall3
    push Not at hall3
    have hsum : 3 * Fintype.card V ≤ ∑ v : V, G.graph.degree v := by
      calc 3 * Fintype.card V = ∑ _v : V, 3 := by simp [Finset.sum_const, mul_comm]
        _ ≤ ∑ v : V, G.graph.degree v := Finset.sum_le_sum fun v _ ↦ hall3 v
    omega
  rcases hex_deg2 with ⟨v₀, hv0_deg⟩
  -- Helper: if two non-adjacent vertices `u ≠ w` have at most ONE common neighbor `z` in `G`, then
  -- simple labelling forbids BOTH `u ↝ w` and `w ↝ u` of length `2`.
  have htwo_common : ∀ {u w : V}, u ≠ w → ¬ G.graph.Adj u w →
      ∀ z : V, (∀ y : V, G.graph.Adj u y → G.graph.Adj y w → y = z) → False := by
    intro u w huw hnadj z huniq
    have h2hop_z : ∀ {p q : V}, p ≠ q → ¬ G.graph.Adj p q →
        (∀ y : V, G.graph.Adj p y → G.graph.Adj y q → y = z) →
        ∃ t₁ t₂ : ℕ, t₁ < t₂ ∧ t₁ ∈ G.labels s(p, z) ∧ t₂ ∈ G.labels s(z, q) := by
      intro p q hpq hnpq hu
      obtain ⟨P, hP⟩ := exists_temporalPath_length_eq_temporalDist (hconn p q)
      have hlen2 : P.length = 2 := by
        have := two_le_temporalDist_of_not_adj (hconn p q) hpq hnpq
        have := hdiam p q
        omega
      cases hsteps : P.steps with
      | nil => simp [TemporalPath.length_eq_steps_length, hsteps] at hlen2
      | cons hd1 tl1 =>
        rcases hd1 with ⟨y, t₁⟩
        cases tl1 with
        | nil => simp [TemporalPath.length_eq_steps_length, hsteps] at hlen2
        | cons hd2 tl2 =>
          rcases hd2 with ⟨q', t₂⟩
          cases tl2 with
          | nil =>
            have hq' : q' = q := by
              have hend := P.end_eq; rw [hsteps] at hend; exact hend
            subst hq'
            have hv := P.valid; rw [hsteps] at hv
            have hyz : y = z := hu y (G.adj_of_mem_labels hv.1) (G.adj_of_mem_labels hv.2.1)
            subst hyz
            have hst := P.strict_times
            rw [hsteps, walkTimes_cons, walkTimes_cons, List.pairwise_cons] at hst
            exact ⟨t₁, t₂, hst.1 t₂ List.mem_cons_self, hv.1, hv.2.1⟩
          | cons _ _ => simp [TemporalPath.length_eq_steps_length, hsteps] at hlen2
    obtain ⟨t₁, t₂, hlt1, h1, h2⟩ := h2hop_z huw hnadj huniq
    obtain ⟨t₃, t₄, hlt2, h3, h4⟩ := h2hop_z huw.symm (fun h ↦ hnadj h.symm)
      (fun y hwy hyu ↦ huniq y hyu.symm hwy.symm)
    have heq1 : t₁ = t₄ := Finset.card_le_one.mp (hsimp s(u, z) (G.adj_of_mem_labels h1)).le
      t₁ h1 t₄ (by simpa [Sym2.eq_swap] using h4)
    have heq2 : t₂ = t₃ := Finset.card_le_one.mp (hsimp s(z, w) (G.adj_of_mem_labels h2)).le
      t₂ h2 t₃ (by simpa [Sym2.eq_swap] using h3)
    omega
  -- Step 2: `G.graph.degree v₀ = 2` (cannot be `0` or `1`).
  have hv0_ge2 : 2 ≤ G.graph.degree v₀ := by
    by_contra hlt2
    have hle1 : (G.graph.neighborFinset v₀).card ≤ 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
    have hex_w : ∃ w : V, w ≠ v₀ ∧ ¬ G.graph.Adj v₀ w := by
      by_contra hno
      push Not at hno
      have hsub : Finset.univ.erase v₀ ⊆ G.graph.neighborFinset v₀ := fun w hw ↦
        (G.graph.mem_neighborFinset v₀ w).mpr (hno w (Finset.ne_of_mem_erase hw))
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ] at hcard
      omega
    rcases hex_w with ⟨w, hwv0, hnadj⟩
    by_cases hemp : (G.graph.neighborFinset v₀) = ∅
    · exact htwo_common hwv0.symm hnadj v₀ fun y hy _ ↦ by
        have : y ∈ G.graph.neighborFinset v₀ := (G.graph.mem_neighborFinset v₀ y).mpr hy
        simp [hemp] at this
    · obtain ⟨z, hz⟩ := Finset.card_eq_one.mp
        (le_antisymm hle1 (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hemp)))
      exact htwo_common hwv0.symm hnadj z fun y hy _ ↦ by
        have : y ∈ G.graph.neighborFinset v₀ := (G.graph.mem_neighborFinset v₀ y).mpr hy
        rw [hz, Finset.mem_singleton] at this
        exact this
  have hv0_eq2 : (G.graph.neighborFinset v₀).card = 2 := by
    change G.graph.degree v₀ = 2; omega
  obtain ⟨a, b, hab, hnb_v0⟩ := Finset.card_eq_two.mp hv0_eq2
  -- Step 3: Every `w ∉ {a, b}` is adjacent to BOTH `a` and `b`.
  have hall_adj : ∀ w : V, w ∉ ({a, b} : Finset V) → G.graph.Adj a w ∧ G.graph.Adj b w := by
    intro w hwnot
    by_cases hwv0 : w = v₀
    · subst w
      have ha : G.graph.Adj v₀ a := (G.graph.mem_neighborFinset v₀ a).mp (by rw [hnb_v0]; simp)
      have hb : G.graph.Adj v₀ b := (G.graph.mem_neighborFinset v₀ b).mp (by rw [hnb_v0]; simp)
      exact ⟨ha.symm, hb.symm⟩
    · have hnadj_v0w : ¬ G.graph.Adj v₀ w := by
        intro hadj
        have hmem : w ∈ G.graph.neighborFinset v₀ := (G.graph.mem_neighborFinset v₀ w).mpr hadj
        rw [hnb_v0] at hmem
        exact hwnot hmem
      have hadj_a : G.graph.Adj a w := by
        by_contra hna
        exact htwo_common (Ne.symm hwv0) hnadj_v0w b fun y hv0y hyw ↦ by
          have hym : y ∈ G.graph.neighborFinset v₀ := (G.graph.mem_neighborFinset v₀ y).mpr hv0y
          rw [hnb_v0, Finset.mem_insert, Finset.mem_singleton] at hym
          rcases hym with rfl | rfl
          · exact absurd hyw hna
          · rfl
      have hadj_b : G.graph.Adj b w := by
        by_contra hnb
        exact htwo_common (Ne.symm hwv0) hnadj_v0w a fun y hv0y hyw ↦ by
          have hym : y ∈ G.graph.neighborFinset v₀ := (G.graph.mem_neighborFinset v₀ y).mpr hv0y
          rw [hnb_v0, Finset.mem_insert, Finset.mem_singleton] at hym
          rcases hym with rfl | rfl
          · rfl
          · exact absurd hyw hnb
      exact ⟨hadj_a, hadj_b⟩
  -- Step 4: Those `2 (n - 2)` edges already exhaust all `2 n - 4` edges of `G.graph`.
  let S : Finset V := Finset.univ \ {a, b}
  have hS_card : S.card = Fintype.card V - 2 := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({a, b} : Finset V))
    rw [Finset.card_pair hab, Finset.card_univ] at h1
    change S.card + 2 = Fintype.card V at h1
    omega
  let E_k2m : Finset (Sym2 V) := S.image (fun w ↦ s(a, w)) ∪ S.image (fun w ↦ s(b, w))
  have hdisj_E : Disjoint (S.image (fun w ↦ s(a, w))) (S.image (fun w ↦ s(b, w))) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rw [Finset.mem_image] at h1 h2
    rcases h1 with ⟨w₁, hw₁, rfl⟩
    rcases h2 with ⟨w₂, hw₂, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hba, _⟩ | ⟨hbw, _⟩
    · exact hab hba.symm
    · exact (Finset.mem_sdiff.mp hw₁).2 (by rw [← hbw]; simp)
  have hE_card : E_k2m.card = 2 * Fintype.card V - 4 := by
    rw [Finset.card_union_of_disjoint hdisj_E]
    have h1 : (S.image (fun w ↦ s(a, w))).card = S.card := by
      refine Finset.card_image_of_injOn fun w₁ hw₁ w₂ hw₂ heq ↦ ?_
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨_, h2⟩
      · exact h
      · exact absurd (by simp [h2]) (Finset.mem_sdiff.mp (Finset.mem_coe.mp hw₁)).2
    have h2 : (S.image (fun w ↦ s(b, w))).card = S.card := by
      refine Finset.card_image_of_injOn fun w₁ hw₁ w₂ hw₂ heq ↦ ?_
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨_, h2⟩
      · exact h
      · exact absurd (by simp [h2]) (Finset.mem_sdiff.mp (Finset.mem_coe.mp hw₁)).2
    omega
  have hE_sub : E_k2m ⊆ G.graph.edgeFinset := by
    intro e he
    rw [Finset.mem_union] at he
    rcases he with h | h <;> (rw [Finset.mem_image] at h; rcases h with ⟨w, hw, rfl⟩)
    · exact SimpleGraph.mem_edgeFinset.mpr (hall_adj w (Finset.mem_sdiff.mp hw).2).1
    · exact SimpleGraph.mem_edgeFinset.mpr (hall_adj w (Finset.mem_sdiff.mp hw).2).2
  have hE_eq : E_k2m = G.graph.edgeFinset :=
    Finset.eq_of_subset_of_card_le hE_sub (by omega)
  refine ⟨a, b, hab, fun u v ↦ ?_⟩
  have hadj_iff : G.graph.Adj u v ↔ s(u, v) ∈ G.graph.edgeFinset :=
    (SimpleGraph.mem_edgeFinset (G := G.graph) (e := s(u, v))).symm
  rw [hadj_iff, ← hE_eq]
  simp only [E_k2m, Finset.mem_union, Finset.mem_image, S, Finset.mem_sdiff, Finset.mem_univ,
    true_and, Sym2.eq_iff]
  constructor
  · rintro (⟨w, hw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨w, hw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Or.inl ⟨by simp, hw⟩
    · exact Or.inr ⟨by simp, hw⟩
    · exact Or.inl ⟨by simp, hw⟩
    · exact Or.inr ⟨by simp, hw⟩
  · rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact Or.inl ⟨v, hv, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨v, hv, Or.inl ⟨rfl, rfl⟩⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact Or.inl ⟨u, hu, Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨u, hu, Or.inr ⟨rfl, rfl⟩⟩

/-- Helper: any simple-labelled temporally connected profile on `Fin n` (`4 ≤ n`, `2 < α`) whose
social cost is strictly below `optSocialCost α (Fin n) + min (α - 2) 1` must have
`|E| = 2 n - 4` and temporal diameter `≤ 2`. -/
private lemma eq_opt_structure_of_lt_gap {α : ℝ} (hα : 2 < α) {n : ℕ} (hn : 4 ≤ n)
    {s : Profile (Fin n)} [DecidableRel (commTemporalGraph s).graph.Adj]
    (hconn : (commTemporalGraph s).TemporallyConnected)
    (hloop : s.NoSelfLoops) (hdbl : s.NoDoubleBought)
    (hsimp : (commTemporalGraph s).IsSimpleLabelling)
    (hlt : socialCost α s < optSocialCost α (Fin n) + min (α - 2) 1) :
    (commTemporalGraph s).graph.edgeFinset.card = 2 * n - 4 ∧
      ∀ u v : Fin n, temporalDist (commTemporalGraph s) u v ≤ 2 := by
  have hopt := optSocialCost_of_two_le (α := α) (by linarith) hn
  rw [socialCost_eq_graphCost hloop hdbl, graphCost_eq] at hlt
  have htot_eq := (commTemporalGraph s).totalLabels_eq_card_edgeFinset_of_simple hsimp
  have hlb := two_mul_card_sub_four_le_totalLabels (by simpa using hn) hconn
  rw [Fintype.card_fin, htot_eq] at hlb
  have hsum_ge := sum_temporalDist_ge hconn
  rw [Fintype.card_fin, ← (commTemporalGraph s).graph.coe_edgeFinset,
    Set.ncard_coe_finset, Nat.cast_sub (by omega : 1 ≤ n)] at hsum_ge
  push_cast at hsum_ge
  have he_eq : (commTemporalGraph s).graph.edgeFinset.card = 2 * n - 4 := by
    by_contra hne
    have hge1 : 2 * n - 4 + 1 ≤ (commTemporalGraph s).graph.edgeFinset.card := by omega
    have hge1R : 2 * (n : ℝ) - 4 + 1 ≤ ((commTemporalGraph s).graph.edgeFinset.card : ℝ) := by
      have hc : ((2 * n - 4 + 1 : ℕ) : ℝ) ≤ ((commTemporalGraph s).graph.edgeFinset.card : ℝ) := by
        exact_mod_cast hge1
      rw [Nat.cast_add, Nat.cast_sub (by omega : 4 ≤ 2 * n)] at hc
      push_cast at hc; linarith
    have hmin : min (α - 2) 1 ≤ α - 2 := min_le_left _ _
    rw [htot_eq, hopt] at hlt
    nlinarith
  refine ⟨he_eq, ?_⟩
  refine (sum_temporalDist_eq_iff_diam_le_two hconn).mp ?_
  rw [Fintype.card_fin, ← (commTemporalGraph s).graph.coe_edgeFinset,
    Set.ncard_coe_finset, Nat.cast_sub (by omega : 1 ≤ n)]
  push_cast
  by_contra hne_sum
  -- Both sides are natural-number casts, so strict inequality in `ℝ` gives a gap of at least `1`.
  have hsum_nat : (∑ u : Fin n, ∑ v : Fin n, (temporalDist (commTemporalGraph s) u v : ℝ)) =
      ((∑ u : Fin n, ∑ v : Fin n, temporalDist (commTemporalGraph s) u v : ℕ) : ℝ) := by
    push_cast; rfl
  have he_le : 2 * (commTemporalGraph s).graph.edgeFinset.card ≤ 2 * n * (n - 1) := by
    rw [he_eq]
    have h1 : 2 ≤ n - 1 := by omega
    have h2 : 2 * (2 * n) ≤ 2 * n * (n - 1) := by nlinarith
    omega
  have hM_cast : 2 * (n : ℝ) * ((n : ℝ) - 1) -
      2 * ((commTemporalGraph s).graph.edgeFinset.card : ℝ) =
      ((2 * n * (n - 1) - 2 * (commTemporalGraph s).graph.edgeFinset.card : ℕ) : ℝ) := by
    rw [Nat.cast_sub he_le, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast; ring
  have hlt_R : ((2 * n * (n - 1) - 2 * (commTemporalGraph s).graph.edgeFinset.card : ℕ) : ℝ) <
      ((∑ u : Fin n, ∑ v : Fin n, temporalDist (commTemporalGraph s) u v : ℕ) : ℝ) := by
    rw [← hM_cast, ← hsum_nat]
    exact lt_of_le_of_ne hsum_ge (Ne.symm hne_sum)
  have hlt_nat : 2 * n * (n - 1) - 2 * (commTemporalGraph s).graph.edgeFinset.card <
      ∑ u : Fin n, ∑ v : Fin n, temporalDist (commTemporalGraph s) u v :=
    Nat.cast_lt.mp hlt_R
  have hge_sum1R : 2 * (n : ℝ) * ((n : ℝ) - 1) -
      2 * ((commTemporalGraph s).graph.edgeFinset.card : ℝ) + 1 ≤
      ∑ u : Fin n, ∑ v : Fin n, (temporalDist (commTemporalGraph s) u v : ℝ) := by
    rw [hM_cast, hsum_nat]
    exact_mod_cast Nat.succ_le_of_lt hlt_nat
  have heR : ((commTemporalGraph s).graph.edgeFinset.card : ℝ) = 2 * (n : ℝ) - 4 := by
    rw [he_eq, Nat.cast_sub (by omega : 4 ≤ 2 * n)]; push_cast; rfl
  have hmin : min (α - 2) 1 ≤ 1 := min_le_right _ _
  rw [htot_eq, heR, hopt] at hlt
  linarith

/-- **Refutation (`main.tex:363, 389`, out-reachability `c⁺`)**: for EVERY `α > 4`, NO
socially optimal strategy profile on `7` players is an out-Nash equilibrium. -/
theorem not_isOutNash_of_socialOptimum_seven {α : ℝ} (hα : 4 < α)
    {s : Profile (Fin 7)} (hopt : IsSocialOptimum α s) :
    ¬ IsOutNash α s := by
  intro hne
  classical
  have hconn := hne.temporallyConnected
  have hsc_eq : socialCost α s = optSocialCost α (Fin 7) := by
    have heq : socialECost α s = optSocialECost α (Fin 7) :=
      le_antisymm (le_optSocialECost hopt) (optSocialECost_le α s)
    rw [optSocialCost_eq_toReal, ← heq, socialECost_eq_ofReal (by linarith) hconn,
      ENNReal.toReal_ofReal (socialCost_nonneg (by linarith) s)]
  have hgap : 0 < min (α - 2) 1 := lt_min (by linarith) (by norm_num)
  have ⟨hedge, hdiam⟩ := eq_opt_structure_of_lt_gap (α := α) (by linarith) (by omega : 4 ≤ 7)
    hconn (hne.noSelfLoops (by linarith)) (hne.noDoubleBought (by linarith))
    (hne.isSimpleLabelling (by linarith)) (by linarith)
  obtain ⟨a, b, hk2m⟩ := exists_isK2mGraph_of_opt_lt_eight (by decide) (by decide)
    hconn (hne.isSimpleLabelling (by linarith)) (by simpa using hedge) hdiam
  exact not_isOutNash_of_k2m_diam_le_two hα (by decide) hk2m hdiam hne

/-- **Refutation (`main.tex:363, 389`, in-reachability `c⁻`)**: for EVERY `α > 2`, NO
socially optimal strategy profile on `5` players is an in-Nash equilibrium. -/
theorem not_isInNash_of_socialOptimum_five {α : ℝ} (hα : 2 < α)
    {s : Profile (Fin 5)} (hopt : IsSocialOptimum α s) :
    ¬ IsInNash α s := by
  intro hne
  classical
  have hconn := hne.temporallyConnected
  have hsc_eq : socialCost α s = optSocialCost α (Fin 5) := by
    have heq : socialECost α s = optSocialECost α (Fin 5) :=
      le_antisymm (le_optSocialECost hopt) (optSocialECost_le α s)
    rw [optSocialCost_eq_toReal, ← heq, socialECost_eq_ofReal (by linarith) hconn,
      ENNReal.toReal_ofReal (socialCost_nonneg (by linarith) s)]
  have hgap : 0 < min (α - 2) 1 := lt_min (by linarith) (by norm_num)
  have ⟨hedge, hdiam⟩ := eq_opt_structure_of_lt_gap hα (by omega : 4 ≤ 5)
    hconn (hne.noSelfLoops (by linarith)) (hne.noDoubleBought (by linarith))
    (hne.isSimpleLabelling (by linarith)) (by linarith)
  obtain ⟨a, b, hk2m⟩ := exists_isK2mGraph_of_opt_lt_eight (by decide) (by decide)
    hconn (hne.isSimpleLabelling (by linarith)) (by simpa using hedge) hdiam
  exact not_isInNash_of_k2m_diam_le_two hα (by decide) hk2m hdiam hne

/-- **Headline Refutation of `PoS(α, n) = 1` (`main.tex:363, 389`, out-reachability `c⁺`)**:
for EVERY `α > 4`, `1 < priceOfStabilityOut α (Fin 7)` (strictly greater than `1`). -/
theorem one_lt_priceOfStabilityOut_seven {α : ℝ} (hα : 4 < α) :
    1 < priceOfStabilityOut α (Fin 7) := by
  have hopt_pos : 0 < optSocialCost α (Fin 7) := optSocialCost_pos (by linarith) (by decide)
  have hgap : 0 < min (α - 2) 1 := lt_min (by linarith) (by norm_num)
  have hlb : ENNReal.ofReal (optSocialCost α (Fin 7) + min (α - 2) 1) ≤
      bestOutNashECost α (Fin 7) := by
    refine le_bestOutNashECost fun s hne ↦ ?_
    classical
    rw [socialECost_eq_ofReal (by linarith) hne.temporallyConnected]
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra hlt
    have ⟨hedge, hdiam⟩ := eq_opt_structure_of_lt_gap (α := α) (by linarith) (by omega : 4 ≤ 7)
      hne.temporallyConnected (hne.noSelfLoops (by linarith)) (hne.noDoubleBought (by linarith))
      (hne.isSimpleLabelling (by linarith)) (not_le.mp hlt)
    obtain ⟨a, b, hk2m⟩ := exists_isK2mGraph_of_opt_lt_eight (by decide) (by decide)
      hne.temporallyConnected (hne.isSimpleLabelling (by linarith)) (by simpa using hedge) hdiam
    exact not_isOutNash_of_k2m_diam_le_two hα (by decide) hk2m hdiam hne
  have hbest_ne_top : bestOutNashECost α (Fin 7) ≠ ⊤ := by
    have hle := bestOutNashECost_le (isOutNash_allZeroComplete (α := α) (by linarith) 7)
    rw [socialECost_eq_ofReal (by linarith) (temporallyConnected_allZeroComplete 7)] at hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hr := ENNReal.toReal_mono hbest_ne_top hlb
  rw [ENNReal.toReal_ofReal (by linarith)] at hr
  rw [priceOfStabilityOut_eq, one_lt_div hopt_pos]
  linarith

/-- **Headline Refutation of `PoS(α, n) = 1` (`main.tex:363, 389`, in-reachability `c⁻`)**:
for EVERY `α > 2`, `priceOfStabilityIn α (Fin 5) ≠ 1`. -/
theorem priceOfStabilityIn_five_ne_one {α : ℝ} (hα : 2 < α) :
    priceOfStabilityIn α (Fin 5) ≠ 1 := by
  have hopt_pos : 0 < optSocialCost α (Fin 5) := optSocialCost_pos (by linarith) (by decide)
  have hgap : 0 < min (α - 2) 1 := lt_min (by linarith) (by norm_num)
  by_cases htop : bestInNashECost α (Fin 5) = ⊤
  · rw [priceOfStabilityIn_eq, htop, ENNReal.toReal_top, zero_div]
    norm_num
  · have hlb : ENNReal.ofReal (optSocialCost α (Fin 5) + min (α - 2) 1) ≤
        bestInNashECost α (Fin 5) := by
      refine le_bestInNashECost fun s hne ↦ ?_
      classical
      rw [socialECost_eq_ofReal (by linarith) hne.temporallyConnected]
      refine ENNReal.ofReal_le_ofReal ?_
      by_contra hlt
      have ⟨hedge, hdiam⟩ := eq_opt_structure_of_lt_gap hα (by omega : 4 ≤ 5)
        hne.temporallyConnected (hne.noSelfLoops (by linarith)) (hne.noDoubleBought (by linarith))
        (hne.isSimpleLabelling (by linarith)) (not_le.mp hlt)
      obtain ⟨a, b, hk2m⟩ := exists_isK2mGraph_of_opt_lt_eight (by decide) (by decide)
        hne.temporallyConnected (hne.isSimpleLabelling (by linarith)) (by simpa using hedge) hdiam
      exact not_isInNash_of_k2m_diam_le_two hα (by decide) hk2m hdiam hne
    have hr := ENNReal.toReal_mono htop hlb
    rw [ENNReal.toReal_ofReal (by linarith)] at hr
    have hgt : 1 < priceOfStabilityIn α (Fin 5) := by
      rw [priceOfStabilityIn_eq, one_lt_div hopt_pos]; linarith
    exact ne_of_gt hgt

end StructuralUniquenessAndPoS

end Papers.arxiv_2603_15176
