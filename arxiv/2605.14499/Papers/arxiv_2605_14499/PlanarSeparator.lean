module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajiv Raman, Siddhartha Sarkar, Jatin
   Yadav, "Hitting Axis-Parallel Segments with Weighted Points", arXiv:2605.14499,
   https://arxiv.org/abs/2605.14499. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Papers.arxiv_2605_14499.PlanarSeparatorCore
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Linarith

/-!
# Weighted Lipton–Tarjan Planar Separator Theorem

Proves the weighted Lipton–Tarjan planar separator theorem (`exists_weighted_planar_separator`)
for every finite Wagner-planar simple graph under standard Lean axioms via BFS layering,
contraction of inner layers, and the fundamental-cycle `1/2`-separator on triangulated planar
maps (`PlanarSeparatorCore.lean`).
-/

public section

namespace Papers.arxiv_2605_14499

open scoped BigOperators
open SimpleGraph

/-! ### 5. BFS Layering and Full Weighted Lipton–Tarjan Planar Separator Theorem -/

section WeightedPlanarSeparator

/-- Pigeonhole lemma: among `d` disjoint subsets of a finite set of size `N`, at least one has
cardinality at most `N / d`. -/
private theorem exists_small_layer {V : Type*} [Fintype V] (layer : ℕ → Finset V)
    (hdisj : ∀ i j, i ≠ j → Disjoint (layer i) (layer j)) (a d : ℕ) (hd : 0 < d) :
    ∃ l ∈ Finset.Ico a (a + d), (layer l).card * d ≤ Fintype.card V := by
  classical
  have hne : (Finset.Ico a (a + d)).Nonempty := ⟨a, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨l, hl, hmin⟩ :=
    Finset.exists_min_image (Finset.Ico a (a + d)) (fun i => (layer i).card) hne
  refine ⟨l, hl, ?_⟩
  have h1 : (layer l).card * d ≤ ∑ i ∈ Finset.Ico a (a + d), (layer i).card := by
    calc (layer l).card * d
        = (Finset.Ico a (a + d)).card * (layer l).card := by
            rw [Nat.card_Ico, show a + d - a = d by omega, mul_comm]
      _ = ∑ _i ∈ Finset.Ico a (a + d), (layer l).card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ Finset.Ico a (a + d), (layer i).card := Finset.sum_le_sum hmin
  have h2 : ∑ i ∈ Finset.Ico a (a + d), (layer i).card ≤ Fintype.card V := by
    rw [← Finset.card_biUnion (fun i _ j _ hne => hdisj i j hne)]
    exact Finset.card_le_univ _
  exact h1.trans h2

/-- Helper: rewriting the weight sum over a component's support to the filtered vertex sum. -/
private theorem sum_compSupp_eq_sum_filter {V : Type*} [Fintype V]
    {G : SimpleGraph V} {S : Finset V}
    (C : (G.induce ((S : Set V)ᶜ)).ConnectedComponent)
    [DecidablePred fun v : V =>
      ∃ hv : v ∉ S, (G.induce ((S : Set V)ᶜ)).connectedComponentMk ⟨v, hv⟩ = C] (w : V → ℕ) :
    ∑ v ∈ (Set.toFinite C.supp).toFinset, w v.1 =
      ∑ v ∈ Finset.univ.filter (fun v : V =>
        ∃ hv : v ∉ S, (G.induce ((S : Set V)ᶜ)).connectedComponentMk ⟨v, hv⟩ = C), w v := by
  refine Finset.sum_bij (fun v _ => v.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2, (Set.Finite.mem_toFinset _).mp hv⟩
  · intro v₁ _ v₂ _ h; exact Subtype.ext h
  · intro v hv
    obtain ⟨hvS, hvC⟩ := (Finset.mem_filter.mp hv).2
    exact ⟨⟨v, hvS⟩, (Set.Finite.mem_toFinset _).mpr hvC, rfl⟩

/-- Helper: weighted separator on a **connected** finite Wagner-planar graph. -/
private theorem exists_weighted_planar_separator_connected {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (hW : G.IsWagnerPlanar) (w : V → ℕ) :
    ∃ S : Finset V,
      (S.card : ℝ) ≤ 14 * Real.sqrt (Fintype.card V : ℝ) ∧
      ∀ C : (G.induce ((S : Set V)ᶜ)).ConnectedComponent,
        3 * (∑ v ∈ (Set.toFinite C.supp).toFinset, w v.1) ≤ 2 * (∑ v : V, w v) := by
  classical
  let N : ℕ := Fintype.card V
  let W : ℕ := ∑ v : V, w v
  have hNpos : 0 < N := Fintype.card_pos_iff.mpr hconn.nonempty
  by_cases hN3 : N ≤ 3
  · refine ⟨Finset.univ, ?_, fun C => ?_⟩
    · have hsq : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hNpos)
      have hNr : (N : ℝ) ≤ 3 := by exact_mod_cast hN3
      rw [Finset.card_univ]; linarith
    · obtain ⟨⟨v, hv⟩, _⟩ := C.exists_rep
      exact (hv (Finset.mem_univ v)).elim
  · -- `N ≥ 4`: perform BFS layering from an arbitrary root `r : V`.
    obtain ⟨r⟩ := hconn.nonempty
    let L : ℕ → Finset V := fun i => Finset.univ.filter fun v => G.dist r v = i
    have hL_disj : ∀ i j, i ≠ j → Disjoint (L i) (L j) := fun i j hij =>
      Finset.disjoint_left.mpr fun v h1 h2 =>
        hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hdist_lt : ∀ v : V, G.dist r v < N := by
      intro v
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist r v
      have hlen : p.toPath.val.length < N := by
        have hnd := p.toPath.property.support_nodup
        have hc : p.toPath.val.support.length ≤ N := by
          rw [← List.toFinset_card_of_nodup hnd]; exact Finset.card_le_univ _
        rw [Walk.length_support] at hc; omega
      have := G.dist_le p.toPath.val; omega
    -- Cumulative weight `cum i = ∑_{j ≤ i} w(L j)`.
    let cum : ℕ → ℕ := fun i => ∑ v ∈ Finset.univ.filter (fun v => G.dist r v ≤ i), w v
    have hcum_all : cum N = W := by
      dsimp only [cum, W]; congr 1; ext v; simp [le_of_lt (hdist_lt v)]
    have hex_med : ∃ i : ℕ, 2 * cum i ≥ W := ⟨N, by rw [hcum_all]; omega⟩
    let l1 : ℕ := Nat.find hex_med
    have hl1_ge : W ≤ 2 * cum l1 := Nat.find_spec hex_med
    have hl1_below : ∀ i < l1, 2 * cum i < W := fun i hi => by
      have := Nat.find_min hex_med hi; omega
    let d : ℕ := Nat.sqrt N + 1
    have hd_pos : 0 < d := by omega
    have hsqrt_le_d : Real.sqrt (N : ℝ) ≤ (d : ℝ) := by
      have hlt : N < d * d := Nat.lt_succ_sqrt N
      have hlt' : (N : ℝ) ≤ (d : ℝ) ^ 2 := by rw [sq]; exact_mod_cast le_of_lt hlt
      calc Real.sqrt (N : ℝ) ≤ Real.sqrt ((d : ℝ) ^ 2) := Real.sqrt_le_sqrt hlt'
        _ = (d : ℝ) := Real.sqrt_sq (by positivity)
    have hd_le_sqrt : (d : ℝ) ≤ Real.sqrt (N : ℝ) + 1 := by
      have hle : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
        have h1 : (Nat.sqrt N : ℝ) ^ 2 ≤ (N : ℝ) := by rw [sq]; exact_mod_cast Nat.sqrt_le N
        calc (Nat.sqrt N : ℝ) = Real.sqrt ((Nat.sqrt N : ℝ) ^ 2) :=
              (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt h1
      push_cast [d]; linarith
    -- Pick thin upper cut layer `l2 ∈ [l1 + 1, l1 + d]`.
    obtain ⟨l2, hl2_mem, hl2_card⟩ := exists_small_layer L hL_disj (l1 + 1) d hd_pos
    have hl2_lo : l1 + 1 ≤ l2 := (Finset.mem_Ico.mp hl2_mem).1
    have hl2_hi : l2 < l1 + 1 + d := (Finset.mem_Ico.mp hl2_mem).2
    have hl2_le_sqrt : (L l2).card ≤ Nat.sqrt N := by
      by_contra hgt; push Not at hgt
      have h1 : (Nat.sqrt N + 1) * d ≤ (L l2).card * d := Nat.mul_le_mul_right d hgt
      have h2 : N < (Nat.sqrt N + 1) * d := Nat.lt_succ_sqrt N
      omega
    -- Pick thin lower cut layer `l0` if `d ≤ l1`, else no lower cut.
    have hex_l0 : ∃ S_lo : Finset V, ∃ lo_bound : ℕ,
        S_lo.card ≤ Nat.sqrt N ∧
        (∀ v ∈ S_lo, G.dist r v < l2) ∧
        (lo_bound = 0 ∧ S_lo = ∅ ∨
          ∃ l0 : ℕ, l0 ≤ l1 ∧ l1 < l0 + d ∧ lo_bound = l0 + 1 ∧ S_lo = L l0) ∧
        (l2 - lo_bound ≤ 2 * d) ∧
        (2 * ∑ v ∈ Finset.univ.filter (fun v => G.dist r v < lo_bound ∧ v ∉ S_lo), w v ≤ W) := by
      by_cases hl1_small : l1 < d
      · refine ⟨∅, 0, by simp, by simp, Or.inl ⟨rfl, rfl⟩, by omega, by simp⟩
      · obtain ⟨l0, hl0_mem, hl0_card⟩ :=
          exists_small_layer L hL_disj (l1 + 1 - d) d hd_pos
        have hl0_lo : l1 + 1 - d ≤ l0 := (Finset.mem_Ico.mp hl0_mem).1
        have hl0_hi : l0 ≤ l1 := by have := (Finset.mem_Ico.mp hl0_mem).2; omega
        have hl0_le_sqrt : (L l0).card ≤ Nat.sqrt N := by
          by_contra hgt; push Not at hgt
          have h1 : (Nat.sqrt N + 1) * d ≤ (L l0).card * d := Nat.mul_le_mul_right d hgt
          have h2 : N < (Nat.sqrt N + 1) * d := Nat.lt_succ_sqrt N
          omega
        refine ⟨L l0, l0 + 1, hl0_le_sqrt, fun v hv => by
            have := (Finset.mem_filter.mp hv).2; omega,
          Or.inr ⟨l0, hl0_hi, by omega, rfl, rfl⟩, by omega, ?_⟩
        by_cases hl0_zero : l0 = 0
        · subst hl0_zero
          have hemp : (Finset.univ.filter fun v : V => G.dist r v < 1 ∧ v ∉ L 0) = ∅ := by
            ext v; simp [L]; omega
          rw [hemp]; simp
        · have hsub : (Finset.univ.filter fun v : V => G.dist r v < l0 + 1 ∧ v ∉ L l0) ⊆
              Finset.univ.filter fun v : V => G.dist r v ≤ l0 - 1 := by
            intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and, L] at hv ⊢
            omega
          have hle := Finset.sum_le_sum_of_subset (f := w) hsub
          have hlt := hl1_below (l0 - 1) (by omega)
          change 2 * ∑ v ∈ Finset.univ.filter (fun v => G.dist r v < l0 + 1 ∧ v ∉ L l0), w v ≤ W
          dsimp only [cum] at hlt
          omega
    obtain ⟨S_lo, lo_bound, hSlo_card, _, hlo_cases, hband_depth, hlo_weight⟩ := hex_l0
    let S0 : Finset V := S_lo ∪ L l2
    have hS0_card : S0.card ≤ 2 * Nat.sqrt N :=
      (Finset.card_union_le _ _).trans (by omega)
    let Below : Finset V := Finset.univ.filter fun v => G.dist r v < lo_bound ∧ v ∉ S_lo
    let Mid : Finset V := Finset.univ.filter fun v => lo_bound ≤ G.dist r v ∧ G.dist r v < l2
    let Above : Finset V := Finset.univ.filter fun v => l2 < G.dist r v
    have hAbove_weight : 2 * ∑ v ∈ Above, w v ≤ W := by
      have hdisj : Disjoint (Finset.univ.filter fun v => G.dist r v ≤ l1) Above :=
        Finset.disjoint_left.mpr fun v h1 h2 => by
          have := (Finset.mem_filter.mp h1).2
          have := (Finset.mem_filter.mp h2).2
          omega
      have hsub : (Finset.univ.filter fun v => G.dist r v ≤ l1) ∪ Above ⊆ Finset.univ :=
        Finset.subset_univ _
      have hsum := Finset.sum_le_sum_of_subset (f := w) hsub
      rw [Finset.sum_union hdisj] at hsum
      change 2 * ∑ v ∈ Above, w v ≤ W
      dsimp only [cum] at hl1_ge
      omega
    -- Edges of `G` change `G.dist r` by at most `1`, so no edge crosses `S0` between
    -- `Below`, `Mid`, and `Above`!
    have hadj_dist : ∀ u v : V, G.Adj u v →
        G.dist r u ≤ G.dist r v + 1 ∧ G.dist r v ≤ G.dist r u + 1 := fun u v huv => by
      constructor
      · obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist r v
        simpa [hq] using G.dist_le (q.concat huv.symm)
      · obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist r u
        simpa [hq] using G.dist_le (q.concat huv)
    have hno_cross_l2 : ∀ u v : V, G.Adj u v → G.dist r u < l2 → l2 < G.dist r v → False := by
      intro u v huv h1 h2; have := (hadj_dist u v huv).2; omega
    have hno_cross_lo : ∀ u v : V, G.Adj u v → u ∈ Below → v ∈ Mid → False := by
      intro u v huv hu hv
      rcases hlo_cases with ⟨rfl, _⟩ | ⟨l0, _, _, rfl, rfl⟩
      · simp [Below] at hu
      · simp only [Below, Mid, L, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
        have := (hadj_dist u v huv).2; omega
    have hpart_compl : ∀ v : V, v ∉ S0 → v ∈ Below ∨ v ∈ Mid ∨ v ∈ Above := by
      intro v hvS0
      have hv_lo : v ∉ S_lo := fun h => hvS0 (Finset.mem_union_left _ h)
      have hv_l2 : G.dist r v ≠ l2 := fun h =>
        hvS0 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      by_cases h1 : G.dist r v < lo_bound
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hv_lo⟩)
      · by_cases h2 : G.dist r v < l2
        · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, h2⟩))
        · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))
    -- Case 1: `Mid` already has weight `≤ (2/3) * W` → `S = S0` works directly!
    by_cases hMid_small : 3 * (∑ v ∈ Mid, w v) ≤ 2 * W
    · refine ⟨S0, ?_, fun C => ?_⟩
      · have hle : (S0.card : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
          have h1 : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
            calc (Nat.sqrt N : ℝ) = Real.sqrt ((Nat.sqrt N : ℝ) ^ 2) :=
                  (Real.sqrt_sq (by positivity)).symm
              _ ≤ Real.sqrt (N : ℝ) :=
                  Real.sqrt_le_sqrt (by rw [sq]; exact_mod_cast Nat.sqrt_le N)
          have h2 : (S0.card : ℝ) ≤ 2 * (Nat.sqrt N : ℝ) := by exact_mod_cast hS0_card
          linarith
        have hnn : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
        linarith
      · rw [sum_compSupp_eq_sum_filter]
        obtain ⟨⟨v₀, hv₀⟩, hCv₀⟩ := C.exists_rep
        let Cset := Finset.univ.filter fun v : V =>
          ∃ hv : v ∉ S0, (G.induce ((S0 : Set V)ᶜ)).connectedComponentMk ⟨v, hv⟩ = C
        have hstay : ∀ {Tset : Finset V},
            (∀ a b : V, G.Adj a b → a ∉ S0 → b ∉ S0 → a ∈ Tset → b ∈ Tset) →
            v₀ ∈ Tset → Cset ⊆ Tset := by
          intro Tset hcl hv₀T v hv
          obtain ⟨hvS0, hvC⟩ := (Finset.mem_filter.mp hv).2
          obtain ⟨p⟩ := ConnectedComponent.eq.mp (hCv₀.trans hvC.symm)
          have hwalk : ∀ {a b : {x : V // x ∉ S0}} (q : (G.induce ((S0 : Set V)ᶜ)).Walk a b),
              a.1 ∈ Tset → b.1 ∈ Tset := by
            intro a b q
            induction q with
            | nil => exact id
            | @cons x y z hxy _ ih => intro hx; exact ih (hcl x.1 y.1 hxy x.2 y.2 hx)
          exact hwalk p hv₀T
        rcases hpart_compl v₀ hv₀ with hB | hM | hA
        · have hsub : Cset ⊆ Below := hstay (fun a b hab _ hb ha => by
            rcases hpart_compl b hb with h | h | h
            · exact h
            · exact (hno_cross_lo a b hab ha h).elim
            · have ha1 : G.dist r a < l2 := by
                have := (Finset.mem_filter.mp ha).2.1
                rcases hlo_cases with ⟨rfl, _⟩ | ⟨l0, hl0, _, rfl, _⟩ <;> omega
              exact (hno_cross_l2 a b hab ha1 (Finset.mem_filter.mp h).2).elim) hB
          have := Finset.sum_le_sum_of_subset (f := w) hsub
          change 2 * ∑ v ∈ Below, w v ≤ W at hlo_weight
          change 3 * ∑ v ∈ Cset, w v ≤ 2 * W
          omega
        · have hsub : Cset ⊆ Mid := hstay (fun a b hab _ hb ha => by
            rcases hpart_compl b hb with h | h | h
            · exact (hno_cross_lo b a hab.symm h ha).elim
            · exact h
            · exact (hno_cross_l2 a b hab (Finset.mem_filter.mp ha).2.2
                (Finset.mem_filter.mp h).2).elim) hM
          have := Finset.sum_le_sum_of_subset (f := w) hsub
          change 3 * ∑ v ∈ Cset, w v ≤ 2 * W
          omega
        · have hsub : Cset ⊆ Above := hstay (fun a b hab _ hb ha => by
            rcases hpart_compl b hb with h | h | h
            · have hb1 : G.dist r b < l2 := by
                have := (Finset.mem_filter.mp h).2.1
                rcases hlo_cases with ⟨rfl, _⟩ | ⟨l0, hl0, _, rfl, _⟩ <;> omega
              exact (hno_cross_l2 b a hab.symm hb1 (Finset.mem_filter.mp ha).2).elim
            · exact (hno_cross_l2 b a hab.symm (Finset.mem_filter.mp h).2.2
                (Finset.mem_filter.mp ha).2).elim
            · exact h) hA
          have := Finset.sum_le_sum_of_subset (f := w) hsub
          change 3 * ∑ v ∈ Cset, w v ≤ 2 * W
          omega
    · -- Case 2: `3 * w(Mid) > 2 * W` → contract all layers `< lo_bound` into a single root `none`
      -- (or keep `r` when `lo_bound = 0`) and apply `exists_triangulated_planarMap_separator`!
      -- Unified representation: `V' := Option ↥Mid` where `none` represents the contracted inner
      -- region (when `lo_bound > 0`) or an auxiliary root adjacent to `r` (when `lo_bound = 0`)!
      -- Wait: if `lo_bound = 0`, contracting `{r}` gives `none` adjacent to `r`'s neighbors in
      -- `Mid`!
      -- Even simpler: let `Inner := {v : V | G.dist r v < lo_bound}` when `lo_bound > 0`, and
      -- `Inner := {r}` when `lo_bound = 0`, and `Mid' := Mid \ Inner`!
      let Inner : Finset V :=
        if lo_bound = 0 then {r} else Finset.univ.filter fun v => G.dist r v < lo_bound
      let Mid' : Finset V := Mid \ Inner
      have hr_Inner : r ∈ Inner := by
        dsimp only [Inner]; split_ifs with h0
        · exact Finset.mem_singleton_self r
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩
      have hInner_conn : (G.induce (Inner : Set V)).Connected := by
        refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) ⟨⟨r, hr_Inner⟩⟩
        have hto_r : ∀ x : (Inner : Set V),
            (G.induce (Inner : Set V)).Reachable ⟨r, hr_Inner⟩ x := by
          intro x
          dsimp only [Inner] at x
          by_cases h0 : lo_bound = 0
          · have hxr : x.1 = r := by simpa [h0] using x.2
            have hxeq : x = ⟨r, hr_Inner⟩ := Subtype.ext hxr
            rw [hxeq]
          · have hxlt : G.dist r x.1 < lo_bound := by simpa [h0] using x.2
            obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist r x.1
            have hall_in : ∀ z ∈ p.support, z ∈ (Inner : Set V) := by
              intro z hz
              have hdz : G.dist r z ≤ G.dist r x.1 := by
                have h1 := G.dist_le (p.takeUntil z hz)
                have h2 : (p.takeUntil z hz).length ≤ p.length := by
                  have := congrArg Walk.length (p.take_spec hz)
                  rw [Walk.length_append] at this; omega
                omega
              change z ∈ Inner
              dsimp only [Inner]; rw [ite_eq_right h0]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt hdz hxlt⟩
            have liftIn : ∀ {a b : V} (q : G.Walk a b)
                (hq : ∀ z ∈ q.support, z ∈ (Inner : Set V)),
                (G.induce (Inner : Set V)).Reachable ⟨a, hq a (Walk.start_mem_support q)⟩
                  ⟨b, hq b (Walk.end_mem_support q)⟩ := by
              intro a b q
              induction q with
              | nil => intro _; exact Reachable.refl _
              | @cons u_start v_mid _ hab rest ih =>
                intro hq
                have hq' : ∀ z ∈ rest.support, z ∈ (Inner : Set V) := fun z hz =>
                  hq z (List.mem_cons_of_mem _ hz)
                have hadj : (G.induce (Inner : Set V)).Adj
                    ⟨u_start, hq u_start (Walk.start_mem_support _)⟩
                    ⟨v_mid, hq' v_mid (Walk.start_mem_support rest)⟩ := hab
                exact (Adj.reachable hadj).trans (ih hq')
            exact liftIn p hall_in
        exact (hto_r a).symm.trans (hto_r b)
      -- Define contracted graph `G'` on `V' := Option ↥Mid'`.
      let G' : SimpleGraph (Option ↥Mid') :=
        { Adj := fun x y =>
            match x, y with
            | none, none => False
            | none, some v => ∃ a ∈ Inner, G.Adj a v.1
            | some u, none => ∃ a ∈ Inner, G.Adj u.1 a
            | some u, some v => G.Adj u.1 v.1
          symm := ⟨fun x y h => by
            cases x <;> cases y
            · exact h
            · rcases h with ⟨a, ha, hab⟩; exact ⟨a, ha, hab.symm⟩
            · rcases h with ⟨a, ha, hab⟩; exact ⟨a, ha, hab.symm⟩
            · exact h.symm⟩
          loopless := ⟨fun x h => by
            cases x with
            | none => exact h
            | some u => exact G.loopless.irrefl u.1 h⟩ }
      -- `G'` is a minor of `G` via branch sets `none ↦ Inner`, `some v ↦ {v.1}`.
      have hG'_minor : IsMinor G' G := by
        rw [isMinor_iff]
        let B : Option ↥Mid' → Set V
          | none => (Inner : Set V)
          | some v => {v.1}
        refine ⟨B, (isMinorModel_iff G' G B).mpr ⟨?_, ?_, ?_, ?_⟩⟩
        · intro x; cases x with
          | none => exact ⟨r, hr_Inner⟩
          | some v => exact ⟨v.1, rfl⟩
        · intro x; cases x with
          | none => exact hInner_conn
          | some v =>
            exact @SimpleGraph.Connected.mk _ _ (fun a b => by
              have : a = b := Subtype.ext (a.2.trans b.2.symm)
              subst this; exact Reachable.refl _) ⟨⟨v.1, rfl⟩⟩
        · intro x y hxy
          cases x <;> cases y
          · exact (hxy rfl).elim
          · rename_i v
            exact Set.disjoint_left.mpr fun z hzI hzv =>
              (Finset.mem_sdiff.mp v.2).2 (hzv ▸ hzI)
          · rename_i u
            exact Set.disjoint_left.mpr fun z hzu hzI =>
              (Finset.mem_sdiff.mp u.2).2 (hzu ▸ hzI)
          · rename_i u v
            exact Set.disjoint_singleton.mpr fun h => hxy (congrArg some (Subtype.ext h))
        · intro x y hxy
          cases x <;> cases y
          · exact hxy.elim
          · rcases hxy with ⟨a, ha, hab⟩; exact ⟨a, ha, _, rfl, hab⟩
          · rcases hxy with ⟨a, ha, hab⟩; exact ⟨_, rfl, a, ha, hab⟩
          · exact ⟨_, rfl, _, rfl, hxy⟩
      have hG'_W : G'.IsWagnerPlanar :=
        ⟨fun h5 => hW.1 (h5.trans hG'_minor), fun h33 => hW.2 (h33.trans hG'_minor)⟩
      -- Every vertex of `G'` has distance `≤ 2 * d` from `none` by strong induction on `G.dist r`.
      let k_base : ℕ := if lo_bound = 0 then 0 else lo_bound - 1
      have hG'_walk : ∀ (m : ℕ) (v : ↥Mid'), G.dist r v.1 = m →
          ∃ w : G'.Walk none (some v), w.length ≤ m - k_base := by
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ih =>
          intro v hmv
          have hvMid : v.1 ∈ Mid := (Finset.mem_sdiff.mp v.2).1
          have hvNotIn : v.1 ∉ Inner := (Finset.mem_sdiff.mp v.2).2
          have hv_ne_r : v.1 ≠ r := fun h => hvNotIn (h ▸ hr_Inner)
          have hm_pos : 0 < m := by
            by_contra h0
            have : G.dist r v.1 = 0 := by omega
            exact hv_ne_r (hconn.dist_eq_zero_iff.mp this).symm
          have hm_gt_base : k_base < m := by
            have hv_lo : lo_bound ≤ G.dist r v.1 := (Finset.mem_filter.mp hvMid).2.1
            dsimp only [k_base]; split_ifs <;> omega
          -- Take a predecessor `a` of `v.1` along a shortest path from `r` to `v.1`.
          obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist r v.1
          have hstep : ∃ a : V, G.Adj v.1 a ∧
              ∃ rest : G.Walk a r, p.reverse.length = rest.length + 1 := by
            generalize hu : v.1 = u at p hp hv_ne_r ⊢
            cases hrev : p.reverse with
            | nil => exact (hv_ne_r rfl).elim
            | @cons _ a _ hva rest => exact ⟨a, hva, rest, rfl⟩
          obtain ⟨a, hva, rest, hlen_rev⟩ := hstep
          have hda : G.dist r a = m - 1 := by
            have hlen_rest : rest.length + 1 = m := by
              rw [Walk.length_reverse] at hlen_rev
              omega
            have hle1 : G.dist r a ≤ rest.length := by rw [G.dist_comm]; exact G.dist_le rest
            have hle2 : G.dist r v.1 ≤ G.dist r a + 1 := (hadj_dist v.1 a hva).1
            omega
          by_cases haIn : a ∈ Inner
          · have hadj : G'.Adj none (some v) := ⟨a, haIn, hva.symm⟩
            exact ⟨Walk.cons hadj Walk.nil, by simp; omega⟩
          · have haMid' : a ∈ Mid' := by
              have ha_lt_l2 : G.dist r a < l2 := by
                have := (Finset.mem_filter.mp hvMid).2.2; omega
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
                ha_lt_l2⟩, haIn⟩
              by_cases h0 : lo_bound = 0
              · omega
              · by_contra hlt; push Not at hlt
                exact haIn (by
                  dsimp only [Inner]; rw [ite_eq_right h0]
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
            obtain ⟨w, hw⟩ := ih (m - 1) (by omega) ⟨a, haMid'⟩ hda
            have hadj : G'.Adj (some ⟨a, haMid'⟩) (some v) := hva.symm
            exact ⟨w.concat hadj, by rw [Walk.length_concat]; omega⟩
      have hG'_conn : G'.Connected := by
        refine ⟨fun x y => ?_⟩
        have hto : ∀ z : Option ↥Mid', G'.Reachable none z := fun z => by
          cases z with
          | none => exact Reachable.refl _
          | some v => obtain ⟨w, _⟩ := hG'_walk (G.dist r v.1) v rfl; exact ⟨w⟩
        exact (hto x).symm.trans (hto y)
      have hG'_dist : ∀ x : Option ↥Mid', G'.dist none x ≤ 2 * d := fun x => by
        cases x with
        | none => simp
        | some v =>
          obtain ⟨w, hw⟩ := hG'_walk (G.dist r v.1) v rfl
          have hv_lt : G.dist r v.1 < l2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp v.2).1).2.2
          have hstep : G.dist r v.1 - k_base ≤ 2 * d := by
            dsimp only [k_base]; split_ifs <;> omega
          exact (G'.dist_le w).trans (hw.trans hstep)
      -- Define weights `w'` on `Option ↥Mid'` (`none ↦ 0`, `some v ↦ w v.1`) and get a
      -- `1/2`-separator `S'` of `G'` containing `none` with `S'.card ≤ 6 * d + 1`!
      let w' : Option ↥Mid' → ℕ
        | none => 0
        | some v => w v.1
      have hw'_sum : ∑ x : Option ↥Mid', w' x ≤ W := by
        rw [Fintype.sum_option]
        simp only [w', zero_add]
        calc ∑ v : ↥Mid', w v.1 = ∑ v ∈ Mid', w v := (Finset.sum_coe_sort Mid' w)
          _ ≤ ∑ v : V, w v := Finset.sum_le_sum_of_subset (Finset.subset_univ Mid')
      have hex_S' : ∃ S' : Finset (Option ↥Mid'), none ∈ S' ∧ S'.card ≤ 6 * d + 1 ∧
          ∀ C' : (G'.induce ((S' : Set (Option ↥Mid'))ᶜ)).ConnectedComponent,
            2 * (∑ x ∈ Finset.univ.filter (fun x : Option ↥Mid' =>
              ∃ hx : x ∉ S',
                (G'.induce ((S' : Set (Option ↥Mid'))ᶜ)).connectedComponentMk ⟨x, hx⟩ = C'),
              w' x) ≤ ∑ x : Option ↥Mid', w' x := by
        by_cases hcard3 : Fintype.card (Option ↥Mid') ≤ 3
        · refine ⟨Finset.univ, Finset.mem_univ _, by rw [Finset.card_univ]; omega, fun C' => ?_⟩
          obtain ⟨⟨x, hx⟩, _⟩ := C'.exists_rep
          exact (hx (Finset.mem_univ x)).elim
        · obtain ⟨H', M', hG'H', h2H', htriH'⟩ :=
            exists_triangulated_planarMap (by omega : 3 ≤ Fintype.card (Option ↥Mid')) hG'_W
          have hH'_dist : ∀ x : Option ↥Mid', H'.dist none x ≤ 2 * d := fun x => by
            obtain ⟨p, hp⟩ := hG'_conn.exists_walk_length_eq_dist none x
            have hle := H'.dist_le (p.map (SimpleGraph.Hom.ofLE hG'H'))
            rw [Walk.length_map, hp] at hle
            exact hle.trans (hG'_dist x)
          obtain ⟨S', hnone_S', hS'_card, hS'_bal⟩ :=
            exists_triangulated_planarMap_separator h2H' M' htriH' none hH'_dist w'
          refine ⟨S', hnone_S', by omega, fun C' => ?_⟩
          obtain ⟨x₀, hx₀⟩ := C'.exists_rep
          let CH := (H'.induce ((S' : Set (Option ↥Mid'))ᶜ)).connectedComponentMk x₀
          have hsub :
              (Finset.univ.filter fun x : Option ↥Mid' =>
                ∃ hx : x ∉ S',
                  (G'.induce ((S' : Set (Option ↥Mid'))ᶜ)).connectedComponentMk ⟨x, hx⟩ = C') ⊆
              (Finset.univ.filter fun x : Option ↥Mid' =>
                ∃ hx : x ∉ S',
                  (H'.induce ((S' : Set (Option ↥Mid'))ᶜ)).connectedComponentMk ⟨x, hx⟩ = CH) := by
            intro x hx
            obtain ⟨hxS', hxC'⟩ := (Finset.mem_filter.mp hx).2
            obtain ⟨q⟩ := ConnectedComponent.eq.mp (hxC'.trans hx₀.symm)
            have hqH : (H'.induce ((S' : Set (Option ↥Mid'))ᶜ)).Reachable ⟨x, hxS'⟩ x₀ :=
              ⟨q.map (SimpleGraph.Hom.ofLE (G₁ := G'.induce ((S' : Set (Option ↥Mid'))ᶜ))
                (G₂ := H'.induce ((S' : Set (Option ↥Mid'))ᶜ)) fun _ _ hab => hG'H' hab)⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS',
              ConnectedComponent.eq.mpr hqH⟩
          have hle := Finset.sum_le_sum_of_subset (f := w') hsub
          have hbal := hS'_bal CH
          rw [sum_compSupp_eq_sum_filter] at hbal
          omega
      obtain ⟨S', hnone_S', hS'_card, hS'_bal⟩ := hex_S'
      -- Lift `S'` back to `V`: `S := S0 ∪ {r} ∪ {v ∈ Mid' | some v ∈ S'}`.
      let S_mid : Finset V := Finset.univ.filter fun v : V =>
        ∃ hv : v ∈ Mid', (some ⟨v, hv⟩ : Option ↥Mid') ∈ S'
      let S : Finset V := S0 ∪ insert r S_mid
      have hS_mid_card : S_mid.card ≤ 6 * d := by
        have h1 : S_mid.card ≤ (S'.erase none).card := by
          refine Finset.card_le_card_of_injOn
            (fun v => if hv : v ∈ Mid' then some ⟨v, hv⟩ else none) ?_ ?_
          · intro v hv
            obtain ⟨hvM, hvs⟩ := (Finset.mem_filter.mp hv).2
            simp only [Finset.mem_coe, dite_eq_left hvM]
            exact Finset.mem_erase.mpr ⟨by simp, hvs⟩
          · intro v₁ hv₁ v₂ hv₂ heq
            obtain ⟨hv₁M, _⟩ := (Finset.mem_filter.mp hv₁).2
            obtain ⟨hv₂M, _⟩ := (Finset.mem_filter.mp hv₂).2
            simp only [dite_eq_left hv₁M, dite_eq_left hv₂M, Option.some.injEq,
              Subtype.mk.injEq] at heq
            exact heq
        have h2 := Finset.card_erase_of_mem hnone_S'
        omega
      have hS_card : (S.card : ℝ) ≤ 14 * Real.sqrt (N : ℝ) := by
        have hS_nat : S.card ≤ 2 * Nat.sqrt N + 6 * d + 1 := by
          have h1 := Finset.card_union_le S0 (insert r S_mid)
          have h2 := Finset.card_insert_le r S_mid
          dsimp only [S]
          omega
        have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 4 ≤ N by omega)
        have hsq_ge2 : (2 : ℝ) ≤ Real.sqrt (N : ℝ) :=
          (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
        have hnsq_le : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
          calc (Nat.sqrt N : ℝ) = Real.sqrt ((Nat.sqrt N : ℝ) ^ 2) :=
                (Real.sqrt_sq (by positivity)).symm
            _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt (by rw [sq]; exact_mod_cast Nat.sqrt_le N)
        have hS_r : (S.card : ℝ) ≤ 2 * (Nat.sqrt N : ℝ) + 6 * (d : ℝ) + 1 := by
          exact_mod_cast hS_nat
        linarith
      refine ⟨S, hS_card, fun C => ?_⟩
      rw [sum_compSupp_eq_sum_filter]
      obtain ⟨⟨v₀, hv₀⟩, hCv₀⟩ := C.exists_rep
      have hv₀_S0 : v₀ ∉ S0 := fun h => hv₀ (Finset.mem_union_left _ h)
      let Cset := Finset.univ.filter fun v : V =>
        ∃ hv : v ∉ S, (G.induce ((S : Set V)ᶜ)).connectedComponentMk ⟨v, hv⟩ = C
      have hstay : ∀ {Tset : Finset V},
          (∀ a b : V, G.Adj a b → a ∉ S → b ∉ S → a ∈ Tset → b ∈ Tset) →
          v₀ ∈ Tset → Cset ⊆ Tset := by
        intro Tset hcl hv₀T v hv
        obtain ⟨hvS, hvC⟩ := (Finset.mem_filter.mp hv).2
        obtain ⟨p⟩ := ConnectedComponent.eq.mp (hCv₀.trans hvC.symm)
        have hwalk : ∀ {a b : {x : V // x ∉ S}} (q : (G.induce ((S : Set V)ᶜ)).Walk a b),
            a.1 ∈ Tset → b.1 ∈ Tset := by
          intro a b q
          induction q with
          | nil => exact id
          | @cons x y z hxy _ ih => intro hx; exact ih (hcl x.1 y.1 hxy x.2 y.2 hx)
        exact hwalk p hv₀T
      rcases hpart_compl v₀ hv₀_S0 with hB | hM | hA
      · have hsub : Cset ⊆ Below := hstay (fun a b hab _ hb ha => by
          have hb0 : b ∉ S0 := fun h => hb (Finset.mem_union_left _ h)
          rcases hpart_compl b hb0 with h | h | h
          · exact h
          · exact (hno_cross_lo a b hab ha h).elim
          · have ha1 : G.dist r a < l2 := by
              have := (Finset.mem_filter.mp ha).2.1
              rcases hlo_cases with ⟨rfl, _⟩ | ⟨l0, hl0, _, rfl, _⟩ <;> omega
            exact (hno_cross_l2 a b hab ha1 (Finset.mem_filter.mp h).2).elim) hB
        have := Finset.sum_le_sum_of_subset (f := w) hsub
        change 2 * ∑ v ∈ Below, w v ≤ W at hlo_weight
        change 3 * ∑ v ∈ Cset, w v ≤ 2 * W
        omega
      · -- `v₀ ∈ Mid`: since `r ∈ S` and `v₀ ∉ S`, every vertex of `Cset` lies in `Mid' \ S_mid`,
        -- hence lifts to a single connected component of `G' - S'`!
        have hv₀_Mid' : v₀ ∈ Mid' := by
          refine Finset.mem_sdiff.mpr ⟨hM, ?_⟩
          dsimp only [Inner]; split_ifs with h0
          · simp only [Finset.mem_singleton]
            intro hr; exact hv₀ (Finset.mem_union_right _ (hr ▸ Finset.mem_insert_self _ _))
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have := (Finset.mem_filter.mp hM).2.1; omega
        have hsub_Mid' : Cset ⊆ Mid' := by
          have hsubM : Cset ⊆ Mid := hstay (fun a b hab _ hb ha => by
            have hb0 : b ∉ S0 := fun h => hb (Finset.mem_union_left _ h)
            rcases hpart_compl b hb0 with h | h | h
            · exact (hno_cross_lo b a hab.symm h ha).elim
            · exact h
            · exact (hno_cross_l2 a b hab (Finset.mem_filter.mp ha).2.2
                (Finset.mem_filter.mp h).2).elim) hM
          intro v hv
          have hvM := hsubM hv
          obtain ⟨hvS, _⟩ := (Finset.mem_filter.mp hv).2
          refine Finset.mem_sdiff.mpr ⟨hvM, ?_⟩
          dsimp only [Inner]; split_ifs with h0
          · simp only [Finset.mem_singleton]
            intro hr; exact hvS (Finset.mem_union_right _ (hr ▸ Finset.mem_insert_self _ _))
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have := (Finset.mem_filter.mp hvM).2.1; omega
        have hv₀_notS' : (some ⟨v₀, hv₀_Mid'⟩ : Option ↥Mid') ∉ S' := fun h =>
          hv₀ (Finset.mem_union_right _ (Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀_Mid', h⟩)))
        let C' := (G'.induce ((S' : Set (Option ↥Mid'))ᶜ)).connectedComponentMk
          ⟨some ⟨v₀, hv₀_Mid'⟩, hv₀_notS'⟩
        let C'set := Finset.univ.filter fun x : Option ↥Mid' =>
          ∃ hx : x ∉ S',
            (G'.induce ((S' : Set (Option ↥Mid'))ᶜ)).connectedComponentMk ⟨x, hx⟩ = C'
        have hsum_C_le : ∑ v ∈ Cset, w v ≤ ∑ x ∈ C'set, w' x := by
          have hmap_in : ∀ v ∈ Cset,
              (if hv : v ∈ Mid' then (some ⟨v, hv⟩ : Option ↥Mid') else none) ∈ C'set := by
            intro v hv
            have hvM : v ∈ Mid' := hsub_Mid' hv
            obtain ⟨hvS, hvC⟩ := (Finset.mem_filter.mp hv).2
            have hv_notS' : (some ⟨v, hvM⟩ : Option ↥Mid') ∉ S' := fun h =>
              hvS (Finset.mem_union_right _ (Finset.mem_insert_of_mem
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvM, h⟩)))
            simp only [dite_eq_left hvM]
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_notS', ?_⟩
            obtain ⟨p⟩ := ConnectedComponent.eq.mp (hvC.trans hCv₀.symm)
            have hp_in_Cset : ∀ z ∈ p.support, z.1 ∈ Cset := fun z hz => by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2, ?_⟩
              rw [← hvC]
              exact ConnectedComponent.eq.mpr ⟨(p.takeUntil z hz).reverse⟩
            have liftG' : ∀ {a b : {x : V // x ∉ S}}
                (q : (G.induce ((S : Set V)ᶜ)).Walk a b)
                (hq : ∀ z ∈ q.support, z.1 ∈ Cset),
                (G'.induce ((S' : Set (Option ↥Mid'))ᶜ)).Reachable
                  ⟨some ⟨a.1, hsub_Mid' (hq a (Walk.start_mem_support q))⟩, fun h =>
                    a.2 (Finset.mem_union_right _ (Finset.mem_insert_of_mem
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, h⟩)))⟩
                  ⟨some ⟨b.1, hsub_Mid' (hq b (Walk.end_mem_support q))⟩, fun h =>
                    b.2 (Finset.mem_union_right _ (Finset.mem_insert_of_mem
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, h⟩)))⟩ := by
              intro a b q
              induction q with
              | nil => intro _; exact Reachable.refl _
              | @cons u_start v_mid _ hab r1 ih =>
                intro hq
                have hq' : ∀ z ∈ r1.support, z.1 ∈ Cset := fun z hz =>
                  hq z (List.mem_cons_of_mem _ hz)
                have hadj : (G'.induce ((S' : Set (Option ↥Mid'))ᶜ)).Adj
                    ⟨some ⟨u_start.1, hsub_Mid' (hq u_start (Walk.start_mem_support _))⟩, fun h =>
                      u_start.2 (Finset.mem_union_right _ (Finset.mem_insert_of_mem
                        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, h⟩)))⟩
                    ⟨some ⟨v_mid.1, hsub_Mid' (hq' v_mid (Walk.start_mem_support r1))⟩, fun h =>
                      v_mid.2 (Finset.mem_union_right _ (Finset.mem_insert_of_mem
                        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, h⟩)))⟩ := hab
                exact (Adj.reachable hadj).trans (ih hq')
            exact ConnectedComponent.eq.mpr (liftG' p hp_in_Cset)
          have hinj : Set.InjOn
              (fun v : V => if hv : v ∈ Mid' then (some ⟨v, hv⟩ : Option ↥Mid') else none)
              (Cset : Set V) := by
            intro v₁ hv₁ v₂ hv₂ heq
            have h1 := hsub_Mid' hv₁; have h2 := hsub_Mid' hv₂
            simp only [dite_eq_left h1, dite_eq_left h2, Option.some.injEq, Subtype.mk.injEq] at heq
            exact heq
          calc ∑ v ∈ Cset, w v
              = ∑ v ∈ Cset,
                  w' (if hv : v ∈ Mid' then (some ⟨v, hv⟩ : Option ↥Mid') else none) := by
                refine Finset.sum_congr rfl fun v hv => ?_
                simp [dite_eq_left (hsub_Mid' hv), w']
            _ = ∑ x ∈ Cset.image
                  (fun v : V => if hv : v ∈ Mid' then (some ⟨v, hv⟩ : Option ↥Mid') else none),
                  w' x := (Finset.sum_image hinj).symm
            _ ≤ ∑ x ∈ C'set, w' x :=
                Finset.sum_le_sum_of_subset fun x hx => by
                  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
                  exact hmap_in v hv
        have hbal := hS'_bal C'
        change 2 * ∑ x ∈ C'set, w' x ≤ ∑ x, w' x at hbal
        change 3 * ∑ v ∈ Cset, w v ≤ 2 * W
        omega
      · have hsub : Cset ⊆ Above := hstay (fun a b hab _ hb ha => by
          have hb0 : b ∉ S0 := fun h => hb (Finset.mem_union_left _ h)
          rcases hpart_compl b hb0 with h | h | h
          · have hb1 : G.dist r b < l2 := by
              have := (Finset.mem_filter.mp h).2.1
              rcases hlo_cases with ⟨rfl, _⟩ | ⟨l0, hl0, _, rfl, _⟩ <;> omega
            exact (hno_cross_l2 b a hab.symm hb1 (Finset.mem_filter.mp ha).2).elim
          · exact (hno_cross_l2 b a hab.symm (Finset.mem_filter.mp h).2.2
              (Finset.mem_filter.mp ha).2).elim
          · exact h) hA
        have := Finset.sum_le_sum_of_subset (f := w) hsub
        change 3 * ∑ v ∈ Cset, w v ≤ 2 * W
        omega

/-- **Weighted Lipton–Tarjan Planar Separator Theorem**: every finite Wagner-planar simple graph
`G` with vertex weights `w : V → ℕ` admits a vertex separator `S` of size at most `14 * √|V|` such
that every connected component of `G - S` has total `w`-weight at most `(2 / 3) * ∑ v, w v`. -/
theorem exists_weighted_planar_separator {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hW : G.IsWagnerPlanar) (w : V → ℕ) :
    ∃ S : Finset V,
      (S.card : ℝ) ≤ 14 * Real.sqrt (Fintype.card V : ℝ) ∧
      ∀ C : (G.induce ((S : Set V)ᶜ)).ConnectedComponent,
        3 * (∑ v ∈ (Set.toFinite C.supp).toFinset, w v.1) ≤ 2 * (∑ v : V, w v) := by
  classical
  let W : ℕ := ∑ v : V, w v
  -- If every connected component of `G` already has weight `≤ (2/3) * W`, `S = ∅` works!
  by_cases hheavy : ∃ K : G.ConnectedComponent,
      2 * W < 3 * (∑ v ∈ Finset.univ.filter (fun v : V => G.connectedComponentMk v = K), w v)
  · obtain ⟨K, hK_heavy⟩ := hheavy
    let GK := K.toSimpleGraph
    have hGK_conn : GK.Connected := K.connected_toSimpleGraph
    have hGK_minor : IsMinor GK G :=
      IsMinor.of_injective_of_adj Subtype.val_injective fun _ _ h => h
    have hGK_W : GK.IsWagnerPlanar :=
      ⟨fun h5 => hW.1 (h5.trans hGK_minor), fun h33 => hW.2 (h33.trans hGK_minor)⟩
    obtain ⟨SK, hSK_card, hSK_bal⟩ :=
      exists_weighted_planar_separator_connected GK hGK_conn hGK_W (fun v : K.supp => w v.1)
    let S : Finset V := SK.image Subtype.val
    have hS_card : (S.card : ℝ) ≤ 14 * Real.sqrt (Fintype.card V : ℝ) := by
      have h1 : S.card = SK.card := Finset.card_image_of_injective SK Subtype.val_injective
      have h2 : Fintype.card ↥K ≤ Fintype.card V :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      have hsq : Real.sqrt (Fintype.card ↥K : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast h2)
      rw [h1]; linarith
    refine ⟨S, hS_card, fun C => ?_⟩
    rw [sum_compSupp_eq_sum_filter]
    obtain ⟨⟨v₀, hv₀⟩, hCv₀⟩ := C.exists_rep
    let Cset := Finset.univ.filter fun v : V =>
      ∃ hv : v ∉ S, (G.induce ((S : Set V)ᶜ)).connectedComponentMk ⟨v, hv⟩ = C
    by_cases hv₀K : G.connectedComponentMk v₀ = K
    · -- Component `C` lies inside `K`, so it lifts to a component `CK` of `GK - SK`!
      have hC_in_K : ∀ v ∈ Cset, G.connectedComponentMk v = K := by
        intro v hv
        obtain ⟨hvS, hvC⟩ := (Finset.mem_filter.mp hv).2
        obtain ⟨p⟩ := ConnectedComponent.eq.mp (hvC.trans hCv₀.symm)
        have hreach : G.Reachable v v₀ := ⟨p.map (Embedding.induce ((S : Set V)ᶜ)).toHom⟩
        exact (ConnectedComponent.eq.mpr hreach).trans hv₀K
      have hv₀_notSK : (⟨v₀, hv₀K⟩ : K.supp) ∉ SK := fun h =>
        hv₀ (Finset.mem_image_of_mem Subtype.val h)
      let CK := (GK.induce ((SK : Set K.supp)ᶜ)).connectedComponentMk ⟨⟨v₀, hv₀K⟩, hv₀_notSK⟩
      let CKset := Finset.univ.filter fun u : K.supp =>
        ∃ hu : u ∉ SK, (GK.induce ((SK : Set K.supp)ᶜ)).connectedComponentMk ⟨u, hu⟩ = CK
      have hsum_le : ∑ v ∈ Cset, w v ≤ ∑ u ∈ CKset, w u.1 := by
        have himg : Cset ⊆ CKset.image Subtype.val := by
          intro v hv
          have hvK : v ∈ K.supp := hC_in_K v hv
          obtain ⟨hvS, hvC⟩ := (Finset.mem_filter.mp hv).2
          have hv_notSK : (⟨v, hvK⟩ : K.supp) ∉ SK := fun h =>
            hvS (Finset.mem_image_of_mem Subtype.val h)
          refine Finset.mem_image.mpr ⟨⟨v, hvK⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hv_notSK, ?_⟩, rfl⟩
          obtain ⟨p⟩ := ConnectedComponent.eq.mp (hvC.trans hCv₀.symm)
          have hpK : ∀ z ∈ p.support, z.1 ∈ K.supp := fun z hz =>
            hC_in_K z.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2, by
              rw [← hvC]; exact ConnectedComponent.eq.mpr ⟨(p.takeUntil z hz).reverse⟩⟩)
          have liftK : ∀ {a b : {x : V // x ∉ S}}
              (q : (G.induce ((S : Set V)ᶜ)).Walk a b)
              (hq : ∀ z ∈ q.support, z.1 ∈ K.supp),
              (GK.induce ((SK : Set K.supp)ᶜ)).Reachable
                ⟨⟨a.1, hq a (Walk.start_mem_support q)⟩, fun h =>
                  a.2 (Finset.mem_image_of_mem Subtype.val h)⟩
                ⟨⟨b.1, hq b (Walk.end_mem_support q)⟩, fun h =>
                  b.2 (Finset.mem_image_of_mem Subtype.val h)⟩ := by
            intro a b q
            induction q with
            | nil => intro _; exact Reachable.refl _
            | @cons u_start v_mid _ hab r1 ih =>
              intro hq
              have hq' : ∀ z ∈ r1.support, z.1 ∈ K.supp := fun z hz =>
                hq z (List.mem_cons_of_mem _ hz)
              have hadj : (GK.induce ((SK : Set K.supp)ᶜ)).Adj
                  ⟨⟨u_start.1, hq u_start (Walk.start_mem_support _)⟩, fun h =>
                    u_start.2 (Finset.mem_image_of_mem Subtype.val h)⟩
                  ⟨⟨v_mid.1, hq' v_mid (Walk.start_mem_support r1)⟩, fun h =>
                    v_mid.2 (Finset.mem_image_of_mem Subtype.val h)⟩ := hab
              exact (Adj.reachable hadj).trans (ih hq')
          exact ConnectedComponent.eq.mpr (liftK p hpK)
        calc ∑ v ∈ Cset, w v ≤ ∑ v ∈ CKset.image Subtype.val, w v :=
              Finset.sum_le_sum_of_subset himg
          _ = ∑ u ∈ CKset, w u.1 := Finset.sum_image fun _ _ _ _ h => Subtype.ext h
      have hK_sum_le : ∑ u : K.supp, w u.1 ≤ W := by
        calc ∑ u : K.supp, w u.1
            = ∑ v ∈ (Finset.univ : Finset K.supp).image Subtype.val, w v :=
              (Finset.sum_image fun _ _ _ _ h => Subtype.ext h).symm
          _ ≤ ∑ v : V, w v := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have hbal := hSK_bal CK
      rw [sum_compSupp_eq_sum_filter (w := fun u : K.supp => w u.1)] at hbal
      change 3 * ∑ u ∈ CKset, w u.1 ≤ 2 * ∑ u : K.supp, w u.1 at hbal
      change 3 * ∑ v ∈ Cset, w v ≤ 2 * W
      omega
    · -- Component `C` is disjoint from the heavy component `K`, so its weight is `< W / 3`.
      have hdisj : Disjoint Cset (Finset.univ.filter fun v : V => G.connectedComponentMk v =
        K) := by
        refine Finset.disjoint_left.mpr fun v hvC hvK => ?_
        obtain ⟨_, hv_eq⟩ := (Finset.mem_filter.mp hvC).2
        obtain ⟨p⟩ := ConnectedComponent.eq.mp (hv_eq.trans hCv₀.symm)
        have hreach : G.Reachable v v₀ := ⟨p.map (Embedding.induce ((S : Set V)ᶜ)).toHom⟩
        exact hv₀K ((ConnectedComponent.eq.mpr hreach.symm).trans (Finset.mem_filter.mp hvK).2)
      have hsum_le :
          ∑ v ∈ Cset, w v +
            ∑ v ∈ Finset.univ.filter (fun v : V => G.connectedComponentMk v = K), w v ≤ W := by
        rw [← Finset.sum_union hdisj]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      change 3 * ∑ v ∈ Cset, w v ≤ 2 * W
      omega
  · push Not at hheavy
    refine ⟨∅, by simp [Real.sqrt_nonneg], fun C => ?_⟩
    rw [sum_compSupp_eq_sum_filter]
    obtain ⟨⟨v₀, hv₀⟩, hCv₀⟩ := C.exists_rep
    let K := G.connectedComponentMk v₀
    have hsub :
        (Finset.univ.filter fun v : V =>
          ∃ hv : v ∉ (∅ : Finset V),
            (G.induce (((∅ : Finset V) : Set V)ᶜ)).connectedComponentMk ⟨v, hv⟩ = C) ⊆
        Finset.univ.filter (fun v : V => G.connectedComponentMk v = K) := by
      intro v hv
      obtain ⟨_, hvC⟩ := (Finset.mem_filter.mp hv).2
      obtain ⟨p⟩ := ConnectedComponent.eq.mp (hvC.trans hCv₀.symm)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ConnectedComponent.eq.mpr ⟨p.map (Embedding.induce _).toHom⟩⟩
    have hle := Finset.sum_le_sum_of_subset (f := w) hsub
    have hK := hheavy K
    omega

end WeightedPlanarSeparator

end Papers.arxiv_2605_14499

