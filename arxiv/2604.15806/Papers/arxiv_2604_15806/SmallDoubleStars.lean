module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ping Hu, Ting Lan, "On the Turán number of
   double stars", arXiv:2604.15806, https://arxiv.org/abs/2604.15806. Original paper copyright
   (c) 2026 Ping Hu, Ting Lan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.DoubleStarTuran
public import Papers.arxiv_2604_15806.Defs
import PaperLib.Combinatorics.Ramsey.DoubleStar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Turán Number and Exact Turán Numbers for Small Double Stars

This module formalizes the cited generalized Turán theorem for cliques forbidding a double star,
the exact edge Turán numbers of $S_{1,b}$ and $S_{2,b}$, and the connected extremal graph
characterization for $a \in \{1, 2\}$ from Ping Hu and Ting Lan, *On the Turán number of double
stars*, `arXiv:2604.15806`.

All edge-extremal results (`rem_connected_a_one_or_two`, `thm_a_eq_one`, and `thm_a_eq_two`) are
proved from first principles under standard Lean axioms; `thm_generalized` specializes the
registered Gerbner generalized Turán theorem
`SimpleGraph.gerbner_generalizedExtremalNumber_clique_doubleStar` for $k \ge 3$.

## Source correspondence (`main0417.tex`)

* Introduction (`main0417.tex:136–173`):
  - `\label{thm:generalized}` (`thm_generalized`): $\mathrm{ex}(n, K_k, S_{a,b}) =
    p \binom{a+b+1}{k} + \binom{q}{k}$ for $n = p(a+b+1) + q$, $q \le a+b$, and $k \ge 3$.
  - `\label{thm:a=1}` (`thm_a_eq_one`): exact formula for $\mathrm{ex}(n, S_{1,b})$ when
    $n \ge b + 3 \ge 5$.
  - `\label{thm:a=2}` (`thm_a_eq_two`): exact formula for $\mathrm{ex}(n, S_{2,b})$ when
    $n \ge b + 3 \ge 4$.
* Section 5, Concluding remarks (`main0417.tex:1074–1080`):
  - Remark part (i) (`rem_connected_a_one_or_two`): every connected extremal $S_{a,b}$-free graph
    on $n \ge a + b + 2$ vertices with $a \in \{1, 2\}$ and $a < b$ has maximum degree $b$ and is
    near $b$-regular.
-/

public section

namespace Papers.arxiv_2604_15806

open SimpleGraph Finset

/-! ### 1. Generalized Turán Number for Cliques Forbidding a Double Star -/

/-- Exact generalized Turán number $\mathrm{ex}(n, K_k, S_{a,b})$ for $k \ge 3$: when
$n = p(a + b + 1) + q$ with $q \le a + b$, the maximum number of $k$-cliques in an $n$-vertex
$S_{a,b}$-free simple graph is $p \binom{a+b+1}{k} + \binom{q}{k}$. -/
theorem thm_generalized {n p q a b k : ℕ} (hn : n = p * (a + b + 1) + q)
    (hq : q ≤ a + b) (hk : 3 ≤ k) :
    generalizedExtremalNumber n (⊤ : SimpleGraph (Fin k)) (doubleStar a b) =
      p * (a + b + 1).choose k + q.choose k :=
  gerbner_generalizedExtremalNumber_clique_doubleStar hn hq hk

/-! ### 2. Component Decomposition and Extremal Merging Helpers -/

private lemma two_mul_choose_two_add (x : ℕ) : 2 * x.choose 2 + x = x * x := by
  rw [Nat.choose_two_right]; rcases x with _ | m; · simp
  have h : (m + 1) * m % 2 = 0 :=
    Nat.even_iff.mp (mul_comm m (m + 1) ▸ Nat.even_mul_succ_self m)
  have hdiv : 2 * ((m + 1) * m / 2) = (m + 1) * m := by omega
  simp only [Nat.add_sub_cancel]; nlinarith only [hdiv]

private lemma div_mod_of_eq_mul_add {n p m q : ℕ} (hn : n = p * m + q) (hq : q < m) :
    n / m = p ∧ n % m = q := by
  have hm : 0 < m := by omega
  rw [hn, mul_comm p m]
  exact ⟨by rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hq, add_zero],
    by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hq]⟩

private lemma pos_and_mul_pred {n p m q : ℕ} (hn : n = p * m + q) (hq : q < m) (hm : m ≤ n)
    (c : ℕ) : 1 ≤ p ∧ p * c = (p - 1) * c + c := by
  have hp : 1 ≤ p := by
    rcases eq_or_ne p 0 with rfl | hnz; · rw [zero_mul, zero_add] at hn; omega
    exact Nat.pos_of_ne_zero hnz
  exact ⟨hp, by calc p * c = (p - 1 + 1) * c := by rw [Nat.sub_add_cancel hp]
    _ = (p - 1) * c + c := by ring⟩

private lemma doubleStar_ne_bot (a b : ℕ) : doubleStar a b ≠ ⊥ := by
  intro h; have hadj : (doubleStar a b).Adj (.inl none) (.inr none) := by simp
  rw [h] at hadj; exact hadj

private lemma card_coe_finset_set {V : Type*} (D : Finset V) [Fintype (D : Set V)] :
    Fintype.card (D : Set V) = D.card := by simp

private lemma card_insert_neighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (insert v (G.neighborFinset v)).card = G.degree v + 1 := by
  rw [card_insert_of_notMem (G.notMem_neighborFinset_self v), G.card_neighborFinset_eq_degree]

private lemma degreeOn_sdiff_insert_neighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    degreeOn G (Finset.univ \ insert v (G.neighborFinset v)) v = 0 := by
  rw [degreeOn_eq_card_filter, card_eq_zero, filter_eq_empty_iff]
  exact fun y hy h ↦ (mem_sdiff.mp hy).2 (mem_insert_of_mem ((G.mem_neighborFinset v y).mpr h))

private lemma two_mul_induce_add_crossEdges_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    2 * (#(G.induce (U : Set V)).edgeFinset + crossEdges G U (Finset.univ \ U)) =
      ∑ x ∈ U, (G.degree x + degreeOn G (Finset.univ \ U) x) := by
  have h1 := two_mul_card_edgeFinset_induce_eq_sum_degreeOn G U
  have h2 : ∑ x ∈ U, (G.degree x + degreeOn G (Finset.univ \ U) x) =
      (∑ x ∈ U, degreeOn G U x) + 2 * crossEdges G U (Finset.univ \ U) := by
    rw [crossEdges_apply, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ ↦ by have := degreeOn_add_degreeOn_sdiff G U x; omega
  omega

private lemma two_mul_card_edgeFinset_induce_of_closed {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Finset V}
    (hclosed : ∀ u ∈ D, ∀ v ∉ D, ¬ G.Adj u v) :
    2 * #(G.induce (D : Set V)).edgeFinset = ∑ u ∈ D, G.degree u := by
  classical
  rw [two_mul_card_edgeFinset_induce_eq_sum_degreeOn]; refine sum_congr rfl fun u hu ↦ ?_
  have hzero : degreeOn G (Finset.univ \ D) u = 0 := by
    rw [degreeOn_eq_card_filter, card_eq_zero, filter_eq_empty_iff]
    exact fun v hv ↦ hclosed u hu v (mem_sdiff.mp hv).2
  have hadd := degreeOn_add_degreeOn_sdiff G D u; omega

private def doubleStarMaxFormula (m b n : ℕ) : ℕ :=
  if m + 1 ≤ n ∧ 1 ≤ n % m then
    max (n / m * m.choose 2 + (n % m).choose 2) ((n / m - 1) * m.choose 2 + b * (m + n % m) / 2)
  else n / m * m.choose 2 + (n % m).choose 2

private lemma doubleStarMaxFormula_le_extremalNumber {m a b : ℕ} (hm : m = a + b + 1) (n : ℕ) :
    doubleStarMaxFormula m b n ≤ extremalNumber n (doubleStar a b) := by
  dsimp only [doubleStarMaxFormula]
  have hpq : n = n / m * m + n % m := (Nat.div_add_mod' n m).symm
  have hq_lt : n % m < m := Nat.mod_lt n (by omega)
  have hclq : n / m * m.choose 2 + (n % m).choose 2 ≤ extremalNumber n (doubleStar a b) :=
    cliquePlusClique_le_extremalNumber_doubleStar (by omega) (by omega) hpq
  split_ifs with hcond
  · obtain ⟨_, hmul⟩ := pos_and_mul_pred hpq hq_lt (by omega) m
    exact max_le hclq
      (cliquePlusHarary_le_extremalNumber_doubleStar (by omega) le_rfl (by omega) (by omega))
  · exact hclq

private lemma extremalNumber_eq_choose_two_of_le {n a b : ℕ} (hn : n ≤ a + b + 1) :
    extremalNumber n (doubleStar a b) = n.choose 2 := by
  refine le_antisymm ?_ ?_
  · rw [← Fintype.card_fin n, extremalNumber_le_iff]; intro G _ _
    have h := card_le_card (edgeFinset_subset_edgeFinset.mpr (le_top : G ≤ ⊤))
    rwa [card_edgeFinset_top_eq_card_choose_two] at h
  · simpa using cliquePlusClique_le_extremalNumber_doubleStar (n := n) (p := 0) (m := a + b + 1)
      (q := n) le_rfl hn (by simp)

private lemma connected_induce_comp {n : ℕ} (G : SimpleGraph (Fin n)) (c : G.ConnectedComponent)
    [DecidablePred (fun v ↦ G.connectedComponentMk v = c)] :
    (G.induce ((Finset.univ.filter (fun v ↦ G.connectedComponentMk v = c) : Finset (Fin n)) :
      Set (Fin n))).Connected := by
  let S := Finset.univ.filter fun v ↦ G.connectedComponentMk v = c
  obtain ⟨v₀, hv₀_eq⟩ := c.exists_rep; rw [connected_iff]
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_, ⟨⟨v₀, mem_coe.mpr (mem_filter.mpr ⟨mem_univ v₀, hv₀_eq⟩)⟩⟩⟩
  have hu_eq : G.connectedComponentMk u = c := (mem_filter.mp (mem_coe.mp hu)).2
  have hv_eq : G.connectedComponentMk v = c := (mem_filter.mp (mem_coe.mp hv)).2
  obtain ⟨p⟩ := ConnectedComponent.eq.mp (hu_eq.trans hv_eq.symm)
  have hwalk : ∀ {x y : Fin n} (q : G.Walk x y), G.connectedComponentMk x = c →
      ∀ z ∈ q.support, z ∈ (S : Set (Fin n)) := by
    intro x y q hxc z hz; induction q with
    | nil =>
      simp only [Walk.support_nil, List.mem_singleton] at hz
      exact hz ▸ mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hxc⟩)
    | @cons x w y hxw _ ih =>
      simp only [Walk.support_cons, List.mem_cons] at hz
      exact hz.elim (fun h ↦ h ▸ mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hxc⟩))
        (ih ((ConnectedComponent.eq.mpr hxw.reachable.symm).trans hxc))
  exact ⟨p.induce (S : Set (Fin n)) (hwalk p hu_eq)⟩

private lemma extremalNumber_le_doubleStarMaxFormula_of_connected {m a b n : ℕ}
    (hm : m = a + b + 1) (ha : 1 ≤ a) (hb : 2 ≤ b)
    (hconn_bound : ∀ {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      m + 1 ≤ Fintype.card W → Fintype.card W ≤ n → H.Connected →
      H.IsExtremal (doubleStar a b).Free →
      Fintype.card W < 2 * m ∧ #H.edgeFinset = b * Fintype.card W / 2) :
    extremalNumber n (doubleStar a b) ≤ doubleStarMaxFormula m b n := by
  classical
  have hm_pos : 0 < m := by omega
  by_cases hsmall : n ≤ m
  · rw [extremalNumber_eq_choose_two_of_le (by omega)]; dsimp only [doubleStarMaxFormula]
    split_ifs with hcond; · omega
    rcases hsmall.eq_or_lt with rfl | hlt
    · simp [Nat.div_self hm_pos]
    · rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]; simp
  push Not at hsmall
  obtain ⟨G, _, hG⟩ := exists_isExtremal_free (V := Fin n) (doubleStar_ne_bot a b)
  have hG_edges : #G.edgeFinset = extremalNumber n (doubleStar a b) := by
    simpa using card_edgeFinset_of_isExtremal_free hG
  rw [← hG_edges]
  let comp : G.ConnectedComponent → Finset (Fin n) :=
    fun c ↦ Finset.univ.filter fun v ↦ G.connectedComponentMk v = c
  have hmem_comp : ∀ {c v}, v ∈ comp c ↔ G.connectedComponentMk v = c := by simp [comp]
  have hcomp_ne : ∀ c, (comp c).Nonempty := fun c ↦ by
    obtain ⟨v, rfl⟩ := c.exists_rep; exact ⟨v, hmem_comp.mpr rfl⟩
  have hcomp_cl : ∀ c, ∀ u ∈ comp c, ∀ v ∉ comp c, ¬ G.Adj u v := fun c u hu v hv hadj ↦
    hv (hmem_comp.mpr ((ConnectedComponent.eq.mpr hadj.reachable.symm).trans (hmem_comp.mp hu)))
  let sz : G.ConnectedComponent → ℕ := fun c ↦ (comp c).card
  let ec : G.ConnectedComponent → ℕ :=
    fun c ↦ #(G.induce ((comp c : Finset (Fin n)) : Set (Fin n))).edgeFinset
  have hdisj :
      (↑(Finset.univ : Finset G.ConnectedComponent) : Set G.ConnectedComponent).PairwiseDisjoint
        comp := fun c₁ _ c₂ _ hne ↦
    disjoint_left.mpr fun _ hv₁ hv₂ ↦ hne ((hmem_comp.mp hv₁).symm.trans (hmem_comp.mp hv₂))
  have hbiU : (Finset.univ : Finset G.ConnectedComponent).biUnion comp = Finset.univ := by
    ext v; simp [comp]
  have hsz_pos : ∀ c, 1 ≤ sz c := fun c ↦ card_pos.mpr (hcomp_ne c)
  have hsz_sum : ∑ c : G.ConnectedComponent, sz c = n := by
    have hc := congrArg Finset.card hbiU
    rwa [card_biUnion hdisj, card_univ, Fintype.card_fin] at hc
  have hsz_le_n : ∀ c, sz c ≤ n := fun c ↦
    hsz_sum ▸ single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ c)
  have hec_sum : ∑ c : G.ConnectedComponent, ec c = #G.edgeFinset := by
    have h2 : 2 * ∑ c : G.ConnectedComponent, ec c = 2 * #G.edgeFinset := by
      rw [mul_sum]
      calc ∑ c : G.ConnectedComponent, 2 * ec c
          = ∑ c : G.ConnectedComponent, ∑ v ∈ comp c, G.degree v :=
            sum_congr rfl fun c _ ↦ two_mul_card_edgeFinset_induce_of_closed (hcomp_cl c)
        _ = ∑ v : Fin n, G.degree v := by rw [← sum_biUnion hdisj, hbiU]
        _ = 2 * #G.edgeFinset := G.sum_degrees_eq_twice_card_edges
    omega
  have hec_val : ∀ c, (sz c ≤ m → ec c = (sz c).choose 2) ∧
      (m + 1 ≤ sz c → sz c < 2 * m ∧ ec c = b * sz c / 2) := fun c ↦ by
    have hext_c := isExtremal_induce_of_closed hG (comp c) (hcomp_cl c)
    have hcard_coe : Fintype.card ((comp c : Finset (Fin n)) : Set (Fin n)) = sz c :=
      card_coe_finset_set (comp c)
    refine ⟨fun hle ↦ ?_, fun hge ↦ ?_⟩
    · have hex := card_edgeFinset_of_isExtremal_free hext_c
      rwa [hcard_coe, extremalNumber_eq_choose_two_of_le (by omega)] at hex
    · have hbnd := hconn_bound _ (hcard_coe.symm ▸ hge) (hcard_coe.symm ▸ hsz_le_n c)
        (connected_induce_comp G c) hext_c
      rwa [hcard_coe] at hbnd
  have hpair : ∀ {c₁ c₂ : G.ConnectedComponent}, c₁ ≠ c₂ →
      ec c₁ + ec c₂ = extremalNumber (sz c₁ + sz c₂) (doubleStar a b) := fun {c₁ c₂} hne ↦ by
    let D := comp c₁ ∪ comp c₂
    have hdisj12 : Disjoint (comp c₁) (comp c₂) := hdisj (mem_univ c₁) (mem_univ c₂) hne
    have hD_cl : ∀ u ∈ D, ∀ v ∉ D, ¬ G.Adj u v := fun u hu v hv hadj ↦
      (mem_union.mp hu).elim
        (fun h1 ↦ hcomp_cl c₁ u h1 v (fun hv1 ↦ hv (mem_union_left _ hv1)) hadj)
        (fun h2 ↦ hcomp_cl c₂ u h2 v (fun hv2 ↦ hv (mem_union_right _ hv2)) hadj)
    have hexD := card_edgeFinset_of_isExtremal_free (isExtremal_induce_of_closed hG D hD_cl)
    have hcardD : Fintype.card (D : Set (Fin n)) = sz c₁ + sz c₂ :=
      (card_coe_finset_set D).trans (card_union_of_disjoint hdisj12)
    rw [hcardD] at hexD
    have h2D := two_mul_card_edgeFinset_induce_of_closed hD_cl
    have h2c₁ := two_mul_card_edgeFinset_induce_of_closed (hcomp_cl c₁)
    have h2c₂ := two_mul_card_edgeFinset_induce_of_closed (hcomp_cl c₂)
    have hsumD : ∑ v ∈ D, G.degree v = (∑ v ∈ comp c₁, G.degree v) + ∑ v ∈ comp c₂, G.degree v :=
      sum_union hdisj12
    dsimp only [ec]; omega
  let S_lt := (Finset.univ : Finset G.ConnectedComponent).filter fun c ↦ sz c < m
  let S_eq := (Finset.univ : Finset G.ConnectedComponent).filter fun c ↦ sz c = m
  let S_gt := (Finset.univ : Finset G.ConnectedComponent).filter fun c ↦ m < sz c
  have hS_gt_le : S_gt.card ≤ 1 := by
    by_contra hgt2
    obtain ⟨c₁, c₂, hc₁, hc₂, hne⟩ := one_lt_card_iff.mp (by omega : 1 < S_gt.card)
    have hs₁ : m + 1 ≤ sz c₁ := by have := (mem_filter.mp hc₁).2; omega
    have hs₂ : m + 1 ≤ sz c₂ := by have := (mem_filter.mp hc₂).2; omega
    have he₁ := ((hec_val c₁).2 hs₁).2; have he₂ := ((hec_val c₂).2 hs₂).2; have hp12 := hpair hne
    have hlow := cliquePlusHarary_le_extremalNumber_doubleStar (n := sz c₁ + sz c₂) (p := 1)
      (m := m) (d := b) (r := sz c₁ + sz c₂ - m) (a := a) (b := b) (by omega) le_rfl (by omega)
      (by simp; omega)
    have htwo_m := two_mul_choose_two_add m
    have hmul_m : 2 * m.choose 2 = b * m + a * m := by nlinarith only [htwo_m, hm]
    have ham : 4 ≤ a * m := by have : 1 * 4 ≤ a * m := Nat.mul_le_mul ha (by omega); omega
    have hsub_b : b * (sz c₁ + sz c₂ - m) + b * m = b * sz c₁ + b * sz c₂ := by
      rw [← mul_add, Nat.sub_add_cancel (by omega)]; ring
    have hdiv1 := Nat.mul_div_le (b * sz c₁) 2; have hdiv2 := Nat.mul_div_le (b * sz c₂) 2
    have hdiv3 : b * (sz c₁ + sz c₂ - m) ≤ 2 * (b * (sz c₁ + sz c₂ - m) / 2) + 1 := by omega
    simp only [one_mul] at hlow; omega
  have hS_lt_le : S_lt.card ≤ 1 := by
    by_contra hlt2
    obtain ⟨c₁, c₂, hc₁, hc₂, hne⟩ := one_lt_card_iff.mp (by omega : 1 < S_lt.card)
    have hs₁ := (mem_filter.mp hc₁).2; have hs₂ := (mem_filter.mp hc₂).2
    have he₁ := (hec_val c₁).1 hs₁.le; have he₂ := (hec_val c₂).1 hs₂.le; have hp12 := hpair hne
    by_cases hsum_le : sz c₁ + sz c₂ ≤ m
    · have hlt_sum := lem_n1n2_sum (hsz_pos c₁) (hsz_pos c₂)
      have hlow := cliquePlusClique_le_extremalNumber_doubleStar (n := sz c₁ + sz c₂) (p := 0)
        (m := m) (q := sz c₁ + sz c₂) (a := a) (b := b) (by omega) (by omega) (by simp)
      omega
    · have hlt_split := lem_n1n2_split (n := m + 1) (n₁ := sz c₁) (n₂ := sz c₂)
        (by omega) (by omega) (by omega)
      have hlow := cliquePlusClique_le_extremalNumber_doubleStar (n := sz c₁ + sz c₂) (p := 1)
        (m := m) (q := sz c₁ + sz c₂ - m) (a := a) (b := b) (by omega) (by omega) (by simp; omega)
      simp only [Nat.add_sub_cancel] at hlt_split
      rw [show sz c₁ + sz c₂ + 1 - (m + 1) = sz c₁ + sz c₂ - m by omega] at hlt_split
      simp only [one_mul] at hlow; omega
  have hno_both : S_gt.Nonempty → S_lt = ∅ := by
    rintro ⟨c₂, hc₂⟩; by_contra hne_emp
    obtain ⟨c₁, hc₁⟩ := nonempty_iff_ne_empty.mpr hne_emp
    have hs₁ := (mem_filter.mp hc₁).2
    have hs₂ : m + 1 ≤ sz c₂ := by have := (mem_filter.mp hc₂).2; omega
    have he₁ := (hec_val c₁).1 hs₁.le; have he₂ := ((hec_val c₂).2 hs₂).2
    have hp12 := hpair (c₁ := c₁) (c₂ := c₂) (fun h ↦ by subst h; omega)
    have htwo₁ := two_mul_choose_two_add (sz c₁); have hp₁ := hsz_pos c₁
    by_cases hle_b : sz c₁ ≤ b
    · have hlow := eq_lowerbound_extremalNumber_doubleStar (n := sz c₁ + sz c₂) (a := a) (b := b)
        (by omega)
      have hprod : sz c₁ * sz c₁ ≤ b * sz c₁ := Nat.mul_le_mul_right (sz c₁) hle_b
      have h2e₁ : 2 * ec c₁ + 2 ≤ b * sz c₁ := by
        rcases eq_or_ne (sz c₁) 1 with hs1 | hs1; · rw [he₁, hs1]; simp; omega
        have hs2 : 2 ≤ sz c₁ := by omega
        rw [he₁]; nlinarith only [htwo₁, hprod, hs2]
      have hdiv2 := Nat.mul_div_le (b * sz c₂) 2
      have hdiv3 : b * (sz c₁ + sz c₂) ≤ 2 * (b * (sz c₁ + sz c₂) / 2) + 1 := by omega
      have hadd_b : b * (sz c₁ + sz c₂) = b * sz c₁ + b * sz c₂ := by ring
      omega
    · have hlow := cliquePlusHarary_le_extremalNumber_doubleStar (n := sz c₁ + sz c₂) (p := 1)
        (m := m) (d := b) (r := sz c₁ + sz c₂ - m) (a := a) (b := b) (by omega) le_rfl (by omega)
        (by simp; omega)
      have htwo_m := two_mul_choose_two_add m; set d := sz c₁ - (b + 1)
      have hd_eq : sz c₁ = b + 1 + d := by omega
      have hsd_le : sz c₁ * d ≤ (a + b) * (a - 1) :=
        Nat.mul_le_mul (by omega : sz c₁ ≤ a + b) (by omega : d ≤ a - 1)
      have ha1 : a - 1 + 1 = a := by omega
      have hgap : (a + b) * (a - 1) + 2 * a + b = a * m := by nlinarith only [hm, ha1]
      have hquad : 2 * (sz c₁).choose 2 = b * sz c₁ + sz c₁ * d := by
        nlinarith only [htwo₁, hd_eq]
      have hmul_m : 2 * m.choose 2 = b * m + a * m := by nlinarith only [htwo_m, hm]
      have hsub_b : b * (sz c₁ + sz c₂ - m) + b * m = b * sz c₁ + b * sz c₂ := by
        rw [← mul_add, Nat.sub_add_cancel (by omega)]; ring
      have hdiv2 := Nat.mul_div_le (b * sz c₂) 2
      have hdiv3 : b * (sz c₁ + sz c₂ - m) ≤ 2 * (b * (sz c₁ + sz c₂ - m) / 2) + 1 := by omega
      simp only [one_mul] at hlow; omega
  have hpart_sum : ∀ f : G.ConnectedComponent → ℕ, ∑ c : G.ConnectedComponent, f c =
      (∑ c ∈ S_lt, f c) + (∑ c ∈ S_eq, f c) + ∑ c ∈ S_gt, f c := fun f ↦ by
    have hd1 : Disjoint S_lt S_eq := disjoint_left.mpr fun c h1 h2 ↦ by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hd2 : Disjoint (S_lt ∪ S_eq) S_gt := disjoint_left.mpr fun c h1 h2 ↦ by
      rcases mem_union.mp h1 with h1 | h1 <;>
        (have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega)
    have hu : S_lt ∪ S_eq ∪ S_gt = Finset.univ := by
      ext c; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true, S_lt, S_eq, S_gt]
      omega
    rw [← hu, sum_union hd2, sum_union hd1]
  have hS_eq_sz : ∑ c ∈ S_eq, sz c = S_eq.card * m := by
    calc ∑ c ∈ S_eq, sz c = ∑ _c ∈ S_eq, m := sum_congr rfl fun c hc ↦ (mem_filter.mp hc).2
      _ = S_eq.card * m := by simp
  have hS_eq_ec : ∑ c ∈ S_eq, ec c = S_eq.card * m.choose 2 := by
    calc ∑ c ∈ S_eq, ec c = ∑ _c ∈ S_eq, m.choose 2 := sum_congr rfl fun c hc ↦ by
          have heq := (mem_filter.mp hc).2; rw [(hec_val c).1 heq.le, heq]
      _ = S_eq.card * m.choose 2 := by simp
  rw [← hec_sum, hpart_sum ec, hS_eq_ec]
  have hn_split := hpart_sum sz; rw [hsz_sum, hS_eq_sz] at hn_split
  dsimp only [doubleStarMaxFormula]
  by_cases hgt_ne : S_gt.Nonempty
  · have hlt_emp := hno_both hgt_ne
    obtain ⟨c₀, hc₀_eq⟩ := card_eq_one.mp (le_antisymm hS_gt_le (card_pos.mpr hgt_ne))
    have hc₀_mem : c₀ ∈ S_gt := hc₀_eq ▸ mem_singleton_self c₀
    obtain ⟨hs₀_lt, he₀⟩ := (hec_val c₀).2 (by have := (mem_filter.mp hc₀_mem).2; omega)
    rw [hlt_emp, hc₀_eq, sum_empty, sum_singleton] at hn_split ⊢; let q' := sz c₀ - m
    have hq'_pos : 1 ≤ q' := by have := (mem_filter.mp hc₀_mem).2; omega
    have hn_eq : n = (S_eq.card + 1) * m + q' := by
      have : (S_eq.card + 1) * m = S_eq.card * m + m := by ring
      omega
    obtain ⟨hdiv, hmod⟩ := div_mod_of_eq_mul_add hn_eq (by omega : q' < m)
    rw [hdiv, hmod, ite_eq_left_iff.mpr (by omega), he₀]
    rw [show sz c₀ = m + q' by omega, Nat.add_sub_cancel, zero_add]; exact le_max_right _ _
  · rw [not_nonempty_iff_eq_empty] at hgt_ne; rw [hgt_ne, sum_empty, add_zero] at hn_split ⊢
    by_cases hlt_ne : S_lt.Nonempty
    · obtain ⟨c₀, hc₀_eq⟩ := card_eq_one.mp (le_antisymm hS_lt_le (card_pos.mpr hlt_ne))
      have hc₀_mem : c₀ ∈ S_lt := hc₀_eq ▸ mem_singleton_self c₀
      have hs₀_lt : sz c₀ < m := (mem_filter.mp hc₀_mem).2; have hs₀_pos := hsz_pos c₀
      rw [hc₀_eq, sum_singleton] at hn_split ⊢; rw [(hec_val c₀).1 hs₀_lt.le]
      obtain ⟨hdiv, hmod⟩ := div_mod_of_eq_mul_add (by omega : n = S_eq.card * m + sz c₀) hs₀_lt
      rw [hdiv, hmod, ite_eq_left_iff.mpr (by omega), add_comm]; exact le_max_left _ _
    · rw [not_nonempty_iff_eq_empty] at hlt_ne; rw [hlt_ne, sum_empty, zero_add] at hn_split ⊢
      obtain ⟨hdiv, hmod⟩ := div_mod_of_eq_mul_add (by omega : n = S_eq.card * m + 0) hm_pos
      rw [hdiv, hmod]; simp

/-! ### 3. Connected Extremal Characterization for `a = 1` and `a = 2` -/

private lemma isNearlyRegular_and_card_lt_of_maxDegree_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : ℕ} (ha : 1 ≤ a)
    (hn : b + 1 ≤ Fintype.card V) (hG : G.IsExtremal (doubleStar a b).Free)
    (hmax : G.maxDegree = b) :
    G.IsNearlyRegular b ∧ Fintype.card V < 2 * (a + b + 1) := by
  have hdeg : ∀ v : V, G.degree v ≤ b := fun v ↦ (G.degree_le_maxDegree v).trans hmax.le
  have hsum : ∑ v : V, G.degree v ≤ b * Fintype.card V := by
    calc ∑ v : V, G.degree v ≤ ∑ _v : V, b := sum_le_sum fun v _ ↦ hdeg v
      _ = b * Fintype.card V := by simp [mul_comm]
  have hhand := G.sum_degrees_eq_twice_card_edges
  have he_ge : b * Fintype.card V / 2 ≤ #G.edgeFinset := by
    rw [card_edgeFinset_of_isExtremal_free hG]; exact eq_lowerbound_extremalNumber_doubleStar hn
  have he_eq : #G.edgeFinset = b * Fintype.card V / 2 := le_antisymm (by omega) he_ge
  refine ⟨isNearlyRegular_iff_forall_degree_le_and_card_edgeFinset_eq.mpr ⟨hdeg, he_eq⟩, ?_⟩
  by_contra hge2; set n := Fintype.card V; set m := a + b + 1
  have hpq : n = n / m * m + n % m := (Nat.div_add_mod' n m).symm
  have hq_lt : n % m < m := Nat.mod_lt n (by omega)
  have hp2 : 2 ≤ n / m := by
    match hdiv_m : n / m with
    | 0 => rw [hdiv_m, zero_mul, zero_add] at hpq; omega
    | 1 => rw [hdiv_m, one_mul] at hpq; omega
    | _ + 2 => omega
  obtain ⟨_, hmul⟩ := pos_and_mul_pred hpq hq_lt (by omega) m
  have hn' : n = (n / m - 1) * m + (m + n % m) := by omega
  have hhar := cliquePlusHarary_le_extremalNumber_doubleStar (p := n / m - 1) (m := m) (d := b)
    (r := m + n % m) (a := a) (b := b) le_rfl le_rfl (by omega) hn'
  rw [← card_edgeFinset_of_isExtremal_free hG, he_eq] at hhar
  have htwo := two_mul_choose_two_add m; have hm_def : m = a + b + 1 := rfl
  have hm2 : 2 * m.choose 2 = (b + a) * m := by nlinarith only [htwo, hm_def]
  have hmul_p : 2 * ((n / m - 1) * m.choose 2) =
      b * ((n / m - 1) * m) + a * ((n / m - 1) * m) := by
    calc 2 * ((n / m - 1) * m.choose 2) = (n / m - 1) * (2 * m.choose 2) := by ring
      _ = (n / m - 1) * ((b + a) * m) := by rw [hm2]
      _ = b * ((n / m - 1) * m) + a * ((n / m - 1) * m) := by ring
  have hap : 2 ≤ a * ((n / m - 1) * m) := by
    have := Nat.mul_le_mul ha (Nat.mul_le_mul (by omega : 1 ≤ n / m - 1) (by omega : 2 ≤ m))
    omega
  have hb_dist : b * ((n / m - 1) * m) + b * (m + n % m) = b * n := by rw [← mul_add, ← hn']
  have hdiv1 := Nat.mul_div_le (b * n) 2
  have hdiv2 : b * (m + n % m) ≤ 2 * (b * (m + n % m) / 2) + 1 := by omega
  omega

private lemma degreeOn_le_one_of_adj_of_free_doubleStar_two {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {b : ℕ}
    (hfree : (doubleStar 2 b).Free G) {u v : V} (huv : G.Adj u v) (hdv : G.degree v = b + 1)
    {S W : Finset V} (hSW : Disjoint S W) (hvS : insert v (G.neighborFinset v) ⊆ S) :
    degreeOn G W u ≤ 1 := by
  by_contra hgt1
  have h1lt : 1 < (G.neighborFinset u ∩ W).card := by rw [← degreeOn_apply]; omega
  obtain ⟨z₁, z₂, hz₁, hz₂, hz12⟩ := one_lt_card_iff.mp h1lt
  obtain ⟨hz₁u, hz₁W⟩ := mem_inter.mp hz₁; obtain ⟨hz₂u, hz₂W⟩ := mem_inter.mp hz₂
  have hz₁_notS := disjoint_right.mp hSW hz₁W; have hz₂_notS := disjoint_right.mp hSW hz₂W
  have hvS_mem : v ∈ S := hvS (mem_insert_self v _)
  have hdu3 : 3 ≤ G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    have hsub3 : ({v, z₁, z₂} : Finset V) ⊆ G.neighborFinset u := fun y hy ↦ by
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact (G.mem_neighborFinset u y).mpr huv
      · exact hz₁u
      · exact hz₂u
    have hcard3 : ({v, z₁, z₂} : Finset V).card = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · exact notMem_singleton.mpr hz12
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h ↦ hz₁_notS (h ▸ hvS_mem), fun h ↦ hz₂_notS (h ▸ hvS_mem)⟩
    exact hcard3 ▸ card_le_card hsub3
  let D₀ := insert v (G.neighborFinset v)
  have hD₀_card : D₀.card = b + 2 := by rw [show D₀ = _ from rfl, card_insert_neighborFinset, hdv]
  have hunion : 2 + b + 2 ≤ (G.neighborFinset u ∪ G.neighborFinset v).card := by
    have hsub : insert z₁ (insert z₂ D₀) ⊆ G.neighborFinset u ∪ G.neighborFinset v :=
      fun y hy ↦ by
      rcases mem_insert.mp hy with rfl | hy'; · exact mem_union_left _ hz₁u
      rcases mem_insert.mp hy' with rfl | hyD₀; · exact mem_union_left _ hz₂u
      rcases mem_insert.mp hyD₀ with hyv | hynb
      · subst y; exact mem_union_left _ ((G.mem_neighborFinset u v).mpr huv)
      · exact mem_union_right _ hynb
    have hz₂_notD₀ : z₂ ∉ D₀ := fun h ↦ hz₂_notS (hvS h)
    have hz₁_not : z₁ ∉ insert z₂ D₀ := by
      simp only [mem_insert, not_or]; exact ⟨hz12, fun h ↦ hz₁_notS (hvS h)⟩
    have hcard : (insert z₁ (insert z₂ D₀)).card = b + 4 := by
      rw [card_insert_of_notMem hz₁_not, card_insert_of_notMem hz₂_notD₀, hD₀_card]
    exact (by omega : 2 + b + 2 ≤ (insert z₁ (insert z₂ D₀)).card).trans (card_le_card hsub)
  exact hfree (doubleStar_isContained_iff_exists_adj_degree_card_union.mpr
    ⟨u, v, huv, hdu3, by omega, hunion⟩)

private lemma degree_le_b_of_adj_of_isExtremal_doubleStar_two {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {b : ℕ}
    (hG : G.IsExtremal (doubleStar 2 b).Free) (hdeg_le_all : ∀ x : V, G.degree x ≤ b + 1)
    {v₀ w₀ : V} (hv₀_deg : G.degree v₀ = b + 1) (hw₀ : w₀ ∈ G.neighborFinset v₀)
    (hw₀_pos : 1 ≤ degreeOn G (Finset.univ \ insert v₀ (G.neighborFinset v₀)) w₀) :
    G.degree w₀ ≤ b := by
  by_contra hw₀_gt
  let N₀ := G.neighborFinset v₀; let V₁ := insert v₀ N₀; let V₂ := Finset.univ \ V₁
  have hv₀_notMem : v₀ ∉ N₀ := G.notMem_neighborFinset_self v₀
  have hN₀_card : N₀.card = b + 1 := by rw [G.card_neighborFinset_eq_degree, hv₀_deg]
  have hV₁_card : V₁.card = b + 2 := by
    rw [show V₁ = _ from rfl, card_insert_neighborFinset, hv₀_deg]
  have hv₀_V₂ : degreeOn G V₂ v₀ = 0 := degreeOn_sdiff_insert_neighborFinset G v₀
  have hN₀_degV₂_le : ∀ w ∈ N₀, degreeOn G V₂ w ≤ 1 := fun w hw ↦
    degreeOn_le_one_of_adj_of_free_doubleStar_two hG.1
      (((G.mem_neighborFinset v₀ w).mp hw).symm) hv₀_deg disjoint_sdiff_self_right Subset.rfl
  have hw₀_deg : G.degree w₀ = b + 1 := by have := hdeg_le_all w₀; omega
  have hw₀_V₂ : (G.neighborFinset w₀ ∩ V₂).card = 1 := by
    have := hN₀_degV₂_le w₀ hw₀; have : 1 ≤ degreeOn G V₂ w₀ := hw₀_pos
    rw [← degreeOn_apply]; omega
  obtain ⟨u₁, hu₁_eq⟩ := card_eq_one.mp hw₀_V₂
  obtain ⟨hu₁_nb, hu₁V₂⟩ := mem_inter.mp (hu₁_eq ▸ mem_singleton_self u₁)
  have hw₀u₁ : G.Adj w₀ u₁ := (G.mem_neighborFinset w₀ u₁).mp hu₁_nb
  let V_S : Finset V := insert u₁ V₁; let W : Finset V := V₂ \ {u₁}
  have hV_S_card : V_S.card = b + 3 := by
    rw [card_insert_of_notMem (mem_sdiff.mp hu₁V₂).2, hV₁_card]
  have hW_eq_sdiff : W = Finset.univ \ V_S := by
    ext y; simp only [W, V_S, V₂, mem_sdiff, mem_univ, true_and, mem_singleton, mem_insert]; tauto
  have hw₀_closed_sub : insert w₀ (G.neighborFinset w₀) ⊆ V_S := fun y hy ↦ by
    rcases mem_insert.mp hy with rfl | hy_nb
    · exact mem_insert_of_mem (mem_insert_of_mem hw₀)
    · by_cases hyV₁ : y ∈ V₁
      · exact mem_insert_of_mem hyV₁
      · have hy_inter : y ∈ G.neighborFinset w₀ ∩ V₂ :=
          mem_inter.mpr ⟨hy_nb, mem_sdiff.mpr ⟨mem_univ y, hyV₁⟩⟩
        rw [hu₁_eq, mem_singleton] at hy_inter; exact mem_insert.mpr (Or.inl hy_inter)
  have hu₁W_le : degreeOn G W u₁ ≤ 1 :=
    degreeOn_le_one_of_adj_of_free_doubleStar_two hG.1 hw₀u₁.symm hw₀_deg
      (hW_eq_sdiff ▸ disjoint_sdiff_self_right) hw₀_closed_sub
  have h2V₁ := two_mul_induce_add_crossEdges_eq_sum G V₁
  have hsumV₁ : ∑ x ∈ V₁, (G.degree x + degreeOn G V₂ x) ≤ (b + 1) + (b + 1) * (b + 2) := by
    rw [sum_insert hv₀_notMem]
    have hrest : ∑ x ∈ N₀, (G.degree x + degreeOn G V₂ x) ≤ ∑ _x ∈ N₀, (b + 2) :=
      sum_le_sum fun x hx ↦ by have := hdeg_le_all x; have := hN₀_degV₂_le x hx; omega
    rw [sum_const, hN₀_card, smul_eq_mul] at hrest; omega
  have hpartV₂ := card_edgeFinset_sdiff_partition G (singleton_subset_iff.mpr hu₁V₂)
  have hu₁_ind : #(G.induce (({u₁} : Finset V) : Set V)).edgeFinset = 0 := by
    have h0 := two_mul_card_edgeFinset_induce_eq_sum_degreeOn G {u₁}
    have hle0 := degreeOn_not_mem_le G (mem_singleton_self u₁)
    rw [sum_singleton] at h0; rw [card_singleton] at hle0; omega
  have hu₁_cross : crossEdges G {u₁} W ≤ 1 := by
    rw [crossEdges_apply, sum_singleton]; exact hu₁W_le
  have hpartG := card_edgeFinset_eq_partition G V₁
  have hsurg := card_edgeFinset_le_choose_add_induce_sdiff hG V_S (by omega)
  have htwo_b3 := two_mul_choose_two_add (b + 3)
  have hlt_quad : (b + 1) + (b + 1) * (b + 2) + 2 < 2 * (b + 3).choose 2 := by
    nlinarith only [htwo_b3]
  rw [hV_S_card, ← hW_eq_sdiff] at hsurg
  dsimp only [W] at hu₁_cross hsurg; dsimp only [V₂] at h2V₁ hsumV₁ hpartV₂ hu₁_cross hsurg; omega

private lemma connected_a_eq_two_step {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {b : ℕ} (hb : 2 < b) (hn : b + 4 ≤ Fintype.card V)
    (hconn : G.Connected) (hG : G.IsExtremal (doubleStar 2 b).Free)
    (ih : ∀ k < Fintype.card V,
      extremalNumber k (doubleStar 2 b) ≤ doubleStarMaxFormula (b + 3) b k) :
    G.maxDegree = b ∧ G.IsNearlyRegular b ∧ Fintype.card V < 2 * (b + 3) := by
  classical
  have hlow := lem_maxdegree_lower (by omega) hG
  have hup := maxDegree_le_of_connected_of_isExtremal_doubleStar (by omega) hb (by omega) hconn hG
  have hmax : G.maxDegree = b := by
    by_contra hne_b; have hmax1 : G.maxDegree = b + 1 := by omega
    have _ : Nonempty V := hconn.nonempty
    obtain ⟨v₀, hv₀_max⟩ := G.exists_maximal_degree_vertex
    have hv₀_deg : G.degree v₀ = b + 1 := hv₀_max.symm.trans hmax1
    let N₀ : Finset V := G.neighborFinset v₀; let V₁ : Finset V := insert v₀ N₀
    let V₂ : Finset V := Finset.univ \ V₁
    have hV₁_card : V₁.card = b + 2 := by
      rw [show V₁ = _ from rfl, card_insert_neighborFinset, hv₀_deg]
    have hdeg_le_all : ∀ x : V, G.degree x ≤ b + 1 := fun x ↦
      (G.degree_le_maxDegree x).trans hmax1.le
    have hv₀_V₂ : degreeOn G V₂ v₀ = 0 := degreeOn_sdiff_insert_neighborFinset G v₀
    have hN₀_degV₂_le : ∀ w ∈ N₀, degreeOn G V₂ w ≤ 1 := fun w hw ↦
      degreeOn_le_one_of_adj_of_free_doubleStar_two hG.1
        (((G.mem_neighborFinset v₀ w).mp hw).symm) hv₀_deg disjoint_sdiff_self_right Subset.rfl
    have hV₁_bound : #(G.induce (V₁ : Set V)).edgeFinset + crossEdges G V₁ V₂ ≤
        (b + 2).choose 2 := by
      have h2V₁ := two_mul_induce_add_crossEdges_eq_sum G V₁
      have hpt : ∀ x ∈ V₁, G.degree x + degreeOn G V₂ x ≤ b + 1 := fun x hx ↦ by
        rcases mem_insert.mp hx with rfl | hxN; · omega
        by_cases hpos : 1 ≤ degreeOn G V₂ x
        · have h1 := degree_le_b_of_adj_of_isExtremal_doubleStar_two hG hdeg_le_all hv₀_deg hxN
            hpos
          have h2 := hN₀_degV₂_le x hxN; omega
        · have := hdeg_le_all x; omega
      have hsum : ∑ x ∈ V₁, (G.degree x + degreeOn G V₂ x) ≤ (b + 2) * (b + 1) := by
        calc ∑ x ∈ V₁, (G.degree x + degreeOn G V₂ x) ≤ ∑ _x ∈ V₁, (b + 1) := sum_le_sum hpt
          _ = (b + 2) * (b + 1) := by rw [sum_const, hV₁_card, smul_eq_mul]
      have htwo_b2 := two_mul_choose_two_add (b + 2)
      have heq_quad : (b + 2) * (b + 1) = 2 * (b + 2).choose 2 := by nlinarith only [htwo_b2]
      dsimp only [V₂] at hsum ⊢; omega
    have hpartG := card_edgeFinset_eq_partition G V₁
    have hG_ext := card_edgeFinset_of_isExtremal_free hG
    set n_tot := Fintype.card V; set p := n_tot / (b + 3); set q := n_tot % (b + 3)
    have hpq : n_tot = p * (b + 3) + q := (Nat.div_add_mod' n_tot (b + 3)).symm
    have hq_lt : q < b + 3 := Nat.mod_lt n_tot (by omega)
    obtain ⟨hp_pos, hp_mul⟩ := pos_and_mul_pred hpq hq_lt (by omega) (b + 3)
    have hV₂_card : V₂.card = n_tot - (b + 2) := by
      rw [card_sdiff_of_subset (subset_univ V₁), card_univ, hV₁_card]
    by_cases hq_max : q = b + 2
    · have hV₂_p : V₂.card = p * (b + 3) := by omega
      have h2V₂ := two_mul_card_edgeFinset_induce_eq_sum_degreeOn G V₂
      have hsumV₂ : ∑ z ∈ V₂, degreeOn G V₂ z ≤ V₂.card * (b + 1) := by
        calc ∑ z ∈ V₂, degreeOn G V₂ z ≤ ∑ _z ∈ V₂, (b + 1) :=
              sum_le_sum fun z _ ↦ (degreeOn_le_degree G V₂ z).trans (hdeg_le_all z)
          _ = V₂.card * (b + 1) := by rw [sum_const, smul_eq_mul]
      have hlow_clq := cliquePlusClique_le_extremalNumber_doubleStar (n := n_tot) (p := p)
        (m := b + 3) (q := b + 2) (a := 2) (b := b) (by omega) (by omega) (hq_max ▸ hpq)
      have htwo_b3 := two_mul_choose_two_add (b + 3)
      have hlt_one : (b + 3) * (b + 1) < 2 * (b + 3).choose 2 := by nlinarith only [htwo_b3]
      have hlt_p : p * (b + 3) * (b + 1) < 2 * (p * (b + 3).choose 2) := by
        calc p * (b + 3) * (b + 1) = p * ((b + 3) * (b + 1)) := by ring
          _ < p * (2 * (b + 3).choose 2) := Nat.mul_lt_mul_of_pos_left hlt_one hp_pos
          _ = 2 * (p * (b + 3).choose 2) := by ring
      rw [hV₂_p] at hsumV₂; dsimp only [V₂] at hV₁_bound h2V₂ hsumV₂; omega
    · have hq_le : q ≤ b + 1 := by omega
      set p' := p - 1; have hp_eq : p = p' + 1 := by omega
      have hV₂_eq : V₂.card = p' * (b + 3) + (q + 1) := by omega
      have hfree_V₂ : (doubleStar 2 b).Free (G.induce (V₂ : Set V)) :=
        fun h ↦ hG.1 (h.trans ⟨Copy.induce G (V₂ : Set V)⟩)
      have hle_V₂ : #(G.induce (V₂ : Set V)).edgeFinset ≤
          doubleStarMaxFormula (b + 3) b V₂.card := by
        have h1 := card_edgeFinset_le_extremalNumber hfree_V₂
        rw [card_coe_finset_set] at h1; exact h1.trans (ih V₂.card (by omega))
      obtain ⟨hdiv_V₂, hmod_V₂⟩ := div_mod_of_eq_mul_add hV₂_eq (by omega : q + 1 < b + 3)
      dsimp only [doubleStarMaxFormula] at hle_V₂; rw [hdiv_V₂, hmod_V₂] at hle_V₂
      have htwo_b2 := two_mul_choose_two_add (b + 2)
      have htwo_b3 := two_mul_choose_two_add (b + 3)
      have htwo_q := two_mul_choose_two_add q; have htwo_q1 := two_mul_choose_two_add (q + 1)
      have hclq_gap : (b + 2).choose 2 + (q + 1).choose 2 < (b + 3).choose 2 + q.choose 2 := by
        nlinarith only [htwo_b2, htwo_b3, htwo_q, htwo_q1, hq_le]
      have hlow_clq := cliquePlusClique_le_extremalNumber_doubleStar (n := n_tot) (p := p' + 1)
        (m := b + 3) (q := q) (a := 2) (b := b) (by omega) (by omega) (hp_eq ▸ hpq)
      have hmul_p' : (p' + 1) * (b + 3).choose 2 =
          p' * (b + 3).choose 2 + (b + 3).choose 2 := by ring
      split_ifs at hle_V₂ with hcond_V₂
      · rcases le_max_iff.mp hle_V₂ with hbr1 | hbr2
        · dsimp only [V₂] at hV₁_bound hbr1; omega
        · obtain ⟨_, hmul_p''⟩ :=
            pos_and_mul_pred hV₂_eq (by omega) (by omega) ((b + 3).choose 2)
          have hlow_har := cliquePlusHarary_le_extremalNumber_doubleStar (n := n_tot) (p := p')
            (m := b + 3) (d := b) (r := b + 3 + q) (a := 2) (b := b) (by omega) le_rfl (by omega)
            (by omega)
          have hdiv1 : 2 * (b * (b + 3 + (q + 1)) / 2) ≤ b * (b + 3 + q) + b := by
            have h1 := Nat.mul_div_le (b * (b + 3 + (q + 1))) 2
            have h2 : b * (b + 3 + (q + 1)) = b * (b + 3 + q) + b := by ring
            omega
          have hdiv2 : b * (b + 3 + q) ≤ 2 * (b * (b + 3 + q) / 2) + 1 := by omega
          have hhar_gap : 2 * (b + 2).choose 2 + b + 2 ≤ 2 * (b + 3).choose 2 := by
            nlinarith only [htwo_b2, htwo_b3]
          dsimp only [V₂] at hV₁_bound hbr2; omega
      · dsimp only [V₂] at hV₁_bound hle_V₂; omega
  have hrest := isNearlyRegular_and_card_lt_of_maxDegree_eq (a := 2) (by omega) (by omega) hG hmax
  exact ⟨hmax, hrest.1, by have := hrest.2; omega⟩

private lemma extremalNumber_doubleStar_two_le_maxFormula {b : ℕ} (hb : 2 < b) :
    ∀ n : ℕ, extremalNumber n (doubleStar 2 b) ≤ doubleStarMaxFormula (b + 3) b n := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    refine extremalNumber_le_doubleStarMaxFormula_of_connected (by omega) (by omega) (by omega) ?_
    intro W _ H _ hge hle_n hconn hH
    have hstep := connected_a_eq_two_step hb hge hconn hH fun k hk ↦ ih k (hk.trans_le hle_n)
    exact ⟨hstep.2.2, hstep.2.1.card_edgeFinset⟩

/-- Every connected extremal $S_{a,b}$-free graph on $n \ge a + b + 2$ vertices with
$a \in \{1, 2\}$ and $a < b$ has maximum degree $b$ and is near $b$-regular. -/
theorem rem_connected_a_one_or_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℕ} (ha : a = 1 ∨ a = 2) (hab : a < b)
    (hn : a + b + 2 ≤ Fintype.card V) (hconn : G.Connected)
    (hG : G.IsExtremal (doubleStar a b).Free) :
    G.maxDegree = b ∧ G.IsNearlyRegular b := by
  rcases ha with rfl | rfl
  · have hlow := lem_maxdegree_lower (by omega) hG
    have hup := maxDegree_le_of_connected_of_isExtremal_doubleStar le_rfl hab hn hconn hG
    have hmax : G.maxDegree = b := by omega
    exact ⟨hmax, (isNearlyRegular_and_card_lt_of_maxDegree_eq le_rfl (by omega) hG hmax).1⟩
  · have h := connected_a_eq_two_step hab (by omega) hconn hG fun k _ ↦
      extremalNumber_doubleStar_two_le_maxFormula hab k
    exact ⟨h.1, h.2.1⟩

/-! ### 4. Exact Turán Number for `S_{1,b}` -/

/-- Exact Turán number $\mathrm{ex}(n, S_{1,b})$ for $n \ge b + 3 \ge 5$: writing
$n = p(b + 2) + q$ with $0 \le q \le b + 1$, $\mathrm{ex}(n, S_{1,b}) =
(p - 1)\binom{b + 2}{2} + \lfloor b(b + 2 + q)/2 \rfloor$ if $b \ge 4$ and $2 \le q \le b - 1$,
and $p\binom{b + 2}{2} + \binom{q}{2}$ otherwise. -/
theorem thm_a_eq_one {n b p q : ℕ} (hb : 5 ≤ b + 3) (hn : b + 3 ≤ n)
    (hpq : n = p * (b + 2) + q) (hq : q ≤ b + 1) :
    extremalNumber n (doubleStar 1 b) =
      if 4 ≤ b ∧ 2 ≤ q ∧ q ≤ b - 1 then
        (p - 1) * (b + 2).choose 2 + b * (b + 2 + q) / 2
      else
        p * (b + 2).choose 2 + q.choose 2 := by
  have hb2 : 1 < b := by omega
  have hle : extremalNumber n (doubleStar 1 b) ≤ doubleStarMaxFormula (b + 2) b n := by
    refine extremalNumber_le_doubleStarMaxFormula_of_connected (by omega) le_rfl (by omega) ?_
    intro W _ H _ hge _ hconn hH
    have hlow := lem_maxdegree_lower (by omega) hH
    have hup := maxDegree_le_of_connected_of_isExtremal_doubleStar le_rfl hb2 (by omega) hconn hH
    have hr :=
      isNearlyRegular_and_card_lt_of_maxDegree_eq (a := 1) le_rfl (by omega) hH (by omega)
    exact ⟨by have := hr.2; omega, hr.1.card_edgeFinset⟩
  rw [le_antisymm hle (doubleStarMaxFormula_le_extremalNumber (by omega) n)]
  dsimp only [doubleStarMaxFormula]
  obtain ⟨hdiv, hmod⟩ := div_mod_of_eq_mul_add hpq (by omega : q < b + 2); rw [hdiv, hmod]
  obtain ⟨_, hp_split⟩ := pos_and_mul_pred hpq (by omega) (by omega) ((b + 2).choose 2)
  have htwo_b2 := two_mul_choose_two_add (b + 2); have htwo_q := two_mul_choose_two_add q
  by_cases hq1 : 1 ≤ q
  · rw [ite_eq_left_iff.mpr (by omega)]; split_ifs with hwin
    · obtain ⟨hb4, hq2, hqb1⟩ := hwin; apply max_eq_right
      have h1 : 1 ≤ q - 1 := by omega
      have h2 : 1 ≤ b - q := by omega
      have hsum : 3 ≤ (q - 1) + (b - q) := by omega
      have hprod : 2 ≤ (q - 1) * (b - q) := by nlinarith only [h1, h2, hsum]
      have hq_sub : q - 1 + 1 = q := by omega
      have hb_sub : b - q + q = b := by omega
      have hexp : (q - 1) * (b - q) + 2 * ((b + 2).choose 2 + q.choose 2) =
          b * (b + 2 + q) + 2 := by nlinarith only [htwo_b2, htwo_q, hq_sub, hb_sub]
      omega
    · apply max_eq_left
      have hle_num : b * (b + 2 + q) ≤ 2 * ((b + 2).choose 2 + q.choose 2) + 1 := by
        by_cases hq_eq1 : q = 1; · subst hq_eq1; nlinarith only [htwo_b2, htwo_q]
        by_cases hq_ge_b : b ≤ q
        · rcases (by omega : q = b ∨ q = b + 1) with rfl | rfl <;>
            nlinarith only [htwo_b2, htwo_q]
        · rcases (by omega : b = 3 ∧ q = 2) with ⟨rfl, rfl⟩; decide
      omega
  · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]

/-! ### 5. Exact Turán Number for `S_{2,b}` -/

private lemma card_edgeFinset_le_of_free_doubleStar_two_two :
    ∀ (n : ℕ) {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → (doubleStar 2 2).Free G →
      #G.edgeFinset ≤ n / 5 * 10 + (n % 5).choose 2 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _; classical
    intro G _ hcard hfree
    by_cases hn5 : n ≤ 5
    · have hle : #G.edgeFinset ≤ n.choose 2 := by
        have h := card_le_card (edgeFinset_subset_edgeFinset.mpr (le_top : G ≤ ⊤))
        rwa [card_edgeFinset_top_eq_card_choose_two, hcard] at h
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl <;> exact hle
    push Not at hn5
    have hstep5 : 10 + ((n - 5) / 5 * 10 + ((n - 5) % 5).choose 2) =
        n / 5 * 10 + (n % 5).choose 2 := by
      conv_rhs => rw [show n = 5 + (n - 5) by omega, Nat.add_div_left _ (by omega : 0 < 5),
        Nat.add_mod_left]
      ring
    by_cases hex5 : ∃ u : V, 5 ≤ G.degree u
    · obtain ⟨u, hu5⟩ := hex5
      have hnb_deg : ∀ w ∈ G.neighborFinset u, G.degree w ≤ 2 := fun w hw ↦ by
        by_contra hw3; have hadj : G.Adj w u := ((G.mem_neighborFinset u w).mp hw).symm
        have hsub : insert u (G.neighborFinset u) ⊆ G.neighborFinset w ∪ G.neighborFinset u :=
          fun z hz ↦ by
            rcases mem_insert.mp hz with hzu | hz'
            · subst z; exact mem_union_left _ ((G.mem_neighborFinset w u).mpr hadj)
            · exact mem_union_right _ hz'
        have hc := card_insert_neighborFinset G u
        exact hfree (doubleStar_isContained_iff_exists_adj_degree_card_union.mpr
          ⟨w, u, hadj, by omega, by omega, (by omega : 6 ≤ _).trans (card_le_card hsub)⟩)
      obtain ⟨U, hU_sub, hU_card⟩ := exists_subset_card_eq (s := G.neighborFinset u)
        (by rw [G.card_neighborFinset_eq_degree]; omega : 5 ≤ _)
      have hpart := card_edgeFinset_eq_partition G U
      have hinc := card_induce_add_crossEdges_le_sum_degree G U
      have hsumU : ∑ w ∈ U, G.degree w ≤ 10 := by
        calc ∑ w ∈ U, G.degree w ≤ ∑ _w ∈ U, 2 := sum_le_sum fun w hw ↦ hnb_deg w (hU_sub hw)
          _ = 10 := by rw [sum_const, hU_card, smul_eq_mul]
      let W := Finset.univ \ U
      have hW_card : Fintype.card (W : Set V) = n - 5 := by
        rw [card_coe_finset_set, card_sdiff_of_subset (subset_univ U), card_univ, hcard, hU_card]
      have hihW := ih (n - 5) (by omega) (G.induce (W : Set V)) hW_card
        (fun h ↦ hfree (h.trans ⟨Copy.induce G (W : Set V)⟩))
      dsimp only [W] at hihW; omega
    · push Not at hex5; by_cases hex4 : ∃ v₀ : V, G.degree v₀ = 4
      · obtain ⟨v₀, hv₀⟩ := hex4
        let V₁ : Finset V := insert v₀ (G.neighborFinset v₀)
        let V₂ : Finset V := Finset.univ \ V₁
        have hV₁_card : V₁.card = 5 := by
          rw [show V₁ = _ from rfl, card_insert_neighborFinset, hv₀]
        have hpt : ∀ x ∈ V₁, G.degree x + degreeOn G V₂ x ≤ 4 := fun x hx ↦ by
          rcases mem_insert.mp hx with hxv | hxN
          · subst x; have h0 : degreeOn G V₂ v₀ = 0 := degreeOn_sdiff_insert_neighborFinset G v₀
            omega
          · by_cases hpos : 1 ≤ degreeOn G V₂ x
            · obtain ⟨z, hz⟩ := card_pos.mp
                (by rw [← degreeOn_apply]; omega : 0 < (G.neighborFinset x ∩ V₂).card)
              obtain ⟨hzx, hzV₂⟩ := mem_inter.mp hz
              have hxv₀ : G.Adj x v₀ := ((G.mem_neighborFinset v₀ x).mp hxN).symm
              have hdx2 : G.degree x ≤ 2 := by
                by_contra hdx3
                have hsub : insert z V₁ ⊆ G.neighborFinset x ∪ G.neighborFinset v₀ :=
                  fun y hy ↦ by
                  rcases mem_insert.mp hy with rfl | hyV₁; · exact mem_union_left _ hzx
                  rcases mem_insert.mp hyV₁ with hyv | hyN
                  · subst y; exact mem_union_left _ ((G.mem_neighborFinset x v₀).mpr hxv₀)
                  · exact mem_union_right _ hyN
                have hc : (insert z V₁).card = 6 := by
                  rw [card_insert_of_notMem (mem_sdiff.mp hzV₂).2, hV₁_card]
                exact hfree (doubleStar_isContained_iff_exists_adj_degree_card_union.mpr
                  ⟨x, v₀, hxv₀, by omega, by omega, (by omega : 6 ≤ _).trans (card_le_card hsub)⟩)
              have hle_deg := degreeOn_le_degree G V₂ x; omega
            · have := hex5 x; omega
        have h2V₁ := two_mul_induce_add_crossEdges_eq_sum G V₁
        have hsumV₁ : ∑ x ∈ V₁, (G.degree x + degreeOn G V₂ x) ≤ 20 := by
          calc ∑ x ∈ V₁, (G.degree x + degreeOn G V₂ x) ≤ ∑ _x ∈ V₁, 4 := sum_le_sum hpt
            _ = 20 := by rw [sum_const, hV₁_card, smul_eq_mul]
        have hpart := card_edgeFinset_eq_partition G V₁
        have hV₂_card : Fintype.card (V₂ : Set V) = n - 5 := by
          rw [card_coe_finset_set, card_sdiff_of_subset (subset_univ V₁), card_univ, hcard,
            hV₁_card]
        have hihV₂ := ih (n - 5) (by omega) (G.induce (V₂ : Set V)) hV₂_card
          (fun h ↦ hfree (h.trans ⟨Copy.induce G (V₂ : Set V)⟩))
        dsimp only [V₂] at hsumV₁ hihV₂; omega
      · push Not at hex4
        have hsum : ∑ v : V, G.degree v ≤ 3 * n := by
          calc ∑ v : V, G.degree v ≤ ∑ _v : V, 3 := sum_le_sum fun v _ ↦ by
                have := hex5 v; have := hex4 v; omega
            _ = 3 * n := by simp [hcard, mul_comm]
        have hhand := G.sum_degrees_eq_twice_card_edges
        have hmod_lt : n % 5 < 5 := Nat.mod_lt n (by omega)
        have hdiv_eq : n = n / 5 * 5 + n % 5 := (Nat.div_add_mod' n 5).symm
        have hc0 : (0 : ℕ).choose 2 = 0 := by decide
        have hc1 : (1 : ℕ).choose 2 = 0 := by decide
        have hc2 : (2 : ℕ).choose 2 = 1 := by decide
        have hc3 : (3 : ℕ).choose 2 = 3 := by decide
        have hc4 : (4 : ℕ).choose 2 = 6 := by decide
        rcases (by omega : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4) with
          hmod | hmod | hmod | hmod | hmod <;> rw [hmod] at hdiv_eq ⊢ <;> omega

/-- Exact Turán number $\mathrm{ex}(n, S_{2,b})$ for $n \ge b + 3 \ge 4$: writing
$n = p(b + 3) + q$ with $0 \le q \le b + 2$, $\mathrm{ex}(n, S_{2,b}) =
(p - 1)\binom{b + 3}{2} + \lfloor b(b + 3 + q)/2 \rfloor$ when ($b \ge 12$ and
$3 \le q \le b - 2$) or ($9 \le b \le 11$ and $4 \le q \le b - 3$), and
$p\binom{b + 3}{2} + \binom{q}{2}$ otherwise. -/
theorem thm_a_eq_two {n b p q : ℕ} (hb : 4 ≤ b + 3) (hn : b + 3 ≤ n)
    (hpq : n = p * (b + 3) + q) (hq : q ≤ b + 2) :
    extremalNumber n (doubleStar 2 b) =
      if (12 ≤ b ∧ 3 ≤ q ∧ q ≤ b - 2) ∨ (9 ≤ b ∧ b ≤ 11 ∧ 4 ≤ q ∧ q ≤ b - 3) then
        (p - 1) * (b + 3).choose 2 + b * (b + 3 + q) / 2
      else
        p * (b + 3).choose 2 + q.choose 2 := by
  by_cases hn_eq : n = b + 3
  · obtain ⟨hp1, hq0⟩ := div_mod_of_eq_mul_add (hn_eq ▸ hpq) (by omega : q < b + 3)
    rw [Nat.div_self (by omega)] at hp1; rw [Nat.mod_self] at hq0
    subst hn_eq; subst hp1; subst hq0
    rw [ite_eq_right_iff.mpr (by omega), extremalNumber_eq_choose_two_of_le (by omega)]; simp
  rcases (by omega : b = 1 ∨ b = 2 ∨ 3 ≤ b) with rfl | rfl | hb3
  · rw [ite_eq_right_iff.mpr (by omega), extremalNumber_congr_right (doubleStarCommIso 2 1)]
    have h12 := thm_a_eq_one (n := n) (b := 2) (p := p) (q := q) (by omega) (by omega) hpq hq
    rwa [ite_eq_right_iff.mpr (by omega)] at h12
  · rw [ite_eq_right_iff.mpr (by omega)]
    refine le_antisymm ((Fintype.card_fin n ▸ extremalNumber_le_iff _ _).mpr fun G _ hfree ↦ ?_)
      (cliquePlusClique_le_extremalNumber_doubleStar le_rfl (by omega) hpq)
    have hle := card_edgeFinset_le_of_free_doubleStar_two_two n G (Fintype.card_fin n) hfree
    obtain ⟨hdiv, hmod⟩ := div_mod_of_eq_mul_add hpq (by omega : q < 5)
    rwa [hdiv, hmod] at hle
  · have hb_gt : 2 < b := by omega
    rw [le_antisymm (extremalNumber_doubleStar_two_le_maxFormula hb_gt n)
      (doubleStarMaxFormula_le_extremalNumber (by omega) n)]
    dsimp only [doubleStarMaxFormula]
    obtain ⟨hdiv, hmod⟩ := div_mod_of_eq_mul_add hpq (by omega : q < b + 3); rw [hdiv, hmod]
    obtain ⟨_, hp_split⟩ := pos_and_mul_pred hpq (by omega) (by omega) ((b + 3).choose 2)
    have htwo_b3 := two_mul_choose_two_add (b + 3); have htwo_q := two_mul_choose_two_add q
    by_cases hq1 : 1 ≤ q
    · rw [ite_eq_left_iff.mpr (by omega)]; split_ifs with hwin
      · apply max_eq_right
        rcases hwin with ⟨hb12, hq3, hqb2⟩ | ⟨hb9, _, hq4, hqb3⟩
        · have h1 : q - 3 + 3 = q := by omega
          have h2 : b - 2 - q + q + 2 = b := by omega
          have h3 : b - 12 + 12 = b := by omega
          have hexp : b * (b + 3 + q) = 2 * ((b + 3).choose 2 + q.choose 2) +
              (q - 3) * (b - 2 - q) + (b - 12) := by
            nlinarith only [htwo_b3, htwo_q, h1, h2, h3]
          omega
        · have h1 : q - 4 + 4 = q := by omega
          have h2 : b - 3 - q + q + 3 = b := by omega
          have h3 : 2 * b - 18 + 18 = 2 * b := by omega
          have hexp : b * (b + 3 + q) = 2 * ((b + 3).choose 2 + q.choose 2) +
              (q - 4) * (b - 3 - q) + (2 * b - 18) := by
            nlinarith only [htwo_b3, htwo_q, h1, h2, h3]
          omega
      · apply max_eq_left
        have hlt_num : b * (b + 3 + q) < 2 * ((b + 3).choose 2 + q.choose 2) := by
          by_cases hq_small : q ≤ 2
          · rcases (by omega : q = 1 ∨ q = 2) with rfl | rfl <;> nlinarith only [htwo_b3, htwo_q]
          · by_cases hq_large : b - 1 ≤ q
            · rcases (by omega : q + 1 = b ∨ q = b ∨ q = b + 1 ∨ q = b + 2) with
                hq_eq | rfl | rfl | rfl
              · nlinarith only [htwo_b3, htwo_q, hq_eq]
              all_goals nlinarith only [htwo_b3, htwo_q]
            · have hmid : 3 ≤ q ∧ q ≤ b - 2 ∧ b ≤ 11 := by omega
              by_cases hq_edge : q = 3 ∨ q + 2 = b
              · rcases hq_edge with rfl | hq_eq
                · nlinarith only [htwo_b3, htwo_q, hmid]
                · nlinarith only [htwo_b3, htwo_q, hq_eq, hmid]
              · rcases (by omega : (b = 7 ∨ b = 8) ∧ (q = 4 ∨ q = 5)) with
                  ⟨rfl | rfl, rfl | rfl⟩ <;> decide
        omega
    · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]

end Papers.arxiv_2604_15806
