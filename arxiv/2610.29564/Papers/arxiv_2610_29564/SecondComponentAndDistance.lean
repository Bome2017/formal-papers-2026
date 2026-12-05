module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa Andreis, Luca Avena, Rajat Subhra
   Hazra, Elena Matteini, "Inhomogeneous random graphs: how heavy tails reshape connectivity",
   arXiv:2610.29564, https://arxiv.org/abs/2610.29564v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29564.DetachedComponents
public import Papers.arxiv_2610_29564.GiantAndConnectivity
public import Papers.arxiv_2610_29564.PointProcessXi

import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Second-Largest Component, Diameter, and Typical Distance in the Giant Component

This module formalizes Section 5 of arXiv:2610.29564 for $\mathbb{G}_n(\alpha, \varepsilon)$ in
the infinite-mean regime $\alpha \in (0, 1)$ under $\varepsilon_n^\alpha = \lambda / n$ (and more
generally $n \varepsilon_n^\alpha \to \lambda$ with $\varepsilon_n > 0$ eventually), under standard
Lean axioms:
1. **Theorem 5**: for any $k > (1 - \alpha)^{-1}$, the second-largest
   component size satisfies $\mathbb{P}(|\mathcal{C}_{(2)}| \ge k) \to 0$, and in particular
   w.h.p. no connected component has cardinality $k$.
2. **Proposition 1.5**: with $K := \lfloor (1 - \alpha)^{-1}
   \rfloor$, the giant component satisfies $\mathbb{P}(\mathrm{diam}(\mathcal{C}_{\max}) \le
   2K + 3) \to 1$ (proved in both `ediam` and guarded `Connected ∧ diam` forms), and for two
   vertices $u, v$ chosen uniformly at random from $\mathcal{C}_{\max}$, $\mathbb{P}(d(u, v) \le 3)
   \to 1$ both conditionally in probability and under the joint `compProd` pair law.

## Main declarations

- **Connected-component ordering and Theorem 5**:
  `Papers.arxiv_2610_29564.componentsDesc_nodup`,
  `Papers.arxiv_2610_29564.exists_component_of_componentsDesc_eq_cons_cons`,
  `Papers.arxiv_2610_29564.ncard_supp_le_secondLargestComponentCard_of_ne`,
  `Papers.arxiv_2610_29564.detachedConnectedSetCount_ne_zero_of_le_secondLargestComponentCard`,
  `Papers.arxiv_2610_29564.tendsto_secondLargestComponentCard_ge_zero_of_tendsto`,
  `Papers.arxiv_2610_29564.tendsto_secondLargestComponentCard_ge_zero`,
  `Papers.arxiv_2610_29564.tendsto_graphLaw_secondLargestComponentCard_ge_zero`,
  `Papers.arxiv_2610_29564.tendsto_exists_component_card_eq_zero_of_tendsto`,
  `Papers.arxiv_2610_29564.tendsto_exists_component_card_eq_zero`,
  `Papers.arxiv_2610_29564.tendsto_graphLaw_exists_component_card_eq_zero`.
- **Giant-component diameter (Proposition 1.5, Part 1)**:
  `Papers.arxiv_2610_29564.ediam_le_iff_connected_and_diam_le`,
  `Papers.arxiv_2610_29564.largestComponentSubgraph_ediam_le_of_conditions`,
  `Papers.arxiv_2610_29564.tendsto_largestComponentSubgraph_ediam_le_of_tendsto`,
  `Papers.arxiv_2610_29564.tendsto_largestComponentSubgraph_ediam_le`,
  `Papers.arxiv_2610_29564.tendsto_graphLaw_largestComponentSubgraph_ediam_le`,
  `Papers.arxiv_2610_29564.tendsto_largestComponentSubgraph_diam_le_of_tendsto`,
  `Papers.arxiv_2610_29564.tendsto_largestComponentSubgraph_diam_le`,
  `Papers.arxiv_2610_29564.tendsto_graphLaw_largestComponentSubgraph_diam_le`.
- **Uniform pair sampling and typical distance in $\mathcal{C}_{\max}$ (Proposition 1.5, Part 2)**:
  `Papers.arxiv_2610_29564.uniformLargestPairMeasure`,
  `Papers.arxiv_2610_29564.uniformLargestPairKernel`,
  `Papers.arxiv_2610_29564.uniformLargestPairGraphKernel`,
  `Papers.arxiv_2610_29564.jointLargestPairLaw`,
  `Papers.arxiv_2610_29564.jointLargestPairGraphLaw`,
  `Papers.arxiv_2610_29564.largestPairDistLeThreeFrac`,
  `Papers.arxiv_2610_29564.tendsto_prob_one_sub_largestPairDistLeThreeFrac_ge_zero_of_tendsto`,
  `Papers.arxiv_2610_29564.tendsto_prob_one_sub_largestPairDistLeThreeFrac_ge_zero`,
  `Papers.arxiv_2610_29564.tendsto_graphLaw_one_sub_largestPairDistLeThreeFrac_ge_zero`,
  `Papers.arxiv_2610_29564.tendsto_jointLargestPairLaw_edist_le_three_of_tendsto`,
  `Papers.arxiv_2610_29564.tendsto_jointLargestPairLaw_edist_le_three`,
  `Papers.arxiv_2610_29564.tendsto_jointLargestPairGraphLaw_edist_le_three`,
  `Papers.arxiv_2610_29564.tendsto_jointLargestPairLaw_dist_le_three_of_tendsto`,
  `Papers.arxiv_2610_29564.tendsto_jointLargestPairLaw_dist_le_three`,
  `Papers.arxiv_2610_29564.tendsto_jointLargestPairGraphLaw_dist_le_three`,
  `Papers.arxiv_2610_29564.tendsto_if_jointLargestPairLaw_edist_le_three_of_tendsto`,
  `Papers.arxiv_2610_29564.tendsto_if_jointLargestPairLaw_edist_le_three`.

## Source correspondence

`Arxiv_version_FINAL.tex`:
- Section 1.2.2 & Section 5.1 (`\label{sec:2nd_component}`, Theorem 5 `\label{thm:2nd_component}`,
  lines 734–741 & 1755–1804):
  `tendsto_secondLargestComponentCard_ge_zero_of_tendsto`,
  `tendsto_secondLargestComponentCard_ge_zero`,
  `tendsto_graphLaw_secondLargestComponentCard_ge_zero`,
  `tendsto_exists_component_card_eq_zero_of_tendsto`,
  `tendsto_exists_component_card_eq_zero`,
  `tendsto_graphLaw_exists_component_card_eq_zero`.
- Section 1.2.2 & Section 5.2 (`\label{sec:extremeultrasmallworld}`, Proposition 1.5
  `\label{thm:extremeultrasmallworld}`, lines 749–758 & 1809–1827):
  `largestComponentSubgraph_ediam_le_of_conditions`,
  `tendsto_largestComponentSubgraph_ediam_le_of_tendsto`,
  `tendsto_largestComponentSubgraph_ediam_le`,
  `tendsto_graphLaw_largestComponentSubgraph_ediam_le`,
  `tendsto_largestComponentSubgraph_diam_le_of_tendsto`,
  `tendsto_largestComponentSubgraph_diam_le`,
  `tendsto_graphLaw_largestComponentSubgraph_diam_le`,
  `tendsto_prob_one_sub_largestPairDistLeThreeFrac_ge_zero_of_tendsto`,
  `tendsto_prob_one_sub_largestPairDistLeThreeFrac_ge_zero`,
  `tendsto_graphLaw_one_sub_largestPairDistLeThreeFrac_ge_zero`,
  `tendsto_jointLargestPairLaw_edist_le_three_of_tendsto`,
  `tendsto_jointLargestPairLaw_edist_le_three`,
  `tendsto_jointLargestPairGraphLaw_edist_le_three`,
  `tendsto_jointLargestPairLaw_dist_le_three_of_tendsto`,
  `tendsto_jointLargestPairLaw_dist_le_three`,
  `tendsto_jointLargestPairGraphLaw_dist_le_three`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Measure ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal NNReal Finset ProbabilityTheory Topology

namespace Papers.arxiv_2610_29564

/-! ### 1. Connected-component list structure and second-largest component helpers -/

private lemma tendsto_natCast_mul_canonicalEps_s5 {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (canonicalEps α lam n) ^ α) atTop (𝓝 lam) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [canonicalEps_rpow_alpha hα hlam hn, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]

private lemma eventually_canonicalEps_pos_s5 (α : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᶠ n : ℕ in atTop, 0 < canonicalEps α lam n :=
  Eventually.of_forall fun n ↦ canonicalEps_pos α hlam n

private lemma tendsto_probReal_compl_zero_s5 {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {A : ∀ n, Set (Ω n)}
    (hAm : ∀ᶠ n in atTop, MeasurableSet (A n))
    (hA : Tendsto (fun n ↦ (μ n).real (A n)) atTop (𝓝 1)) :
    Tendsto (fun n ↦ (μ n).real (A n)ᶜ) atTop (𝓝 0) := by
  have h : Tendsto (fun n ↦ 1 - (μ n).real (A n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hA
  refine h.congr' ?_
  filter_upwards [hAm] with n hm
  have hc := measureReal_compl (μ := μ n) hm
  rw [probReal_univ] at hc
  linarith

private lemma tendsto_probReal_inter_one_s5 {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {A B : ∀ n, Set (Ω n)}
    (hBm : ∀ᶠ n in atTop, MeasurableSet (B n))
    (hA : Tendsto (fun n ↦ (μ n).real (A n)) atTop (𝓝 1))
    (hB : Tendsto (fun n ↦ (μ n).real (B n)) atTop (𝓝 1)) :
    Tendsto (fun n ↦ (μ n).real (A n ∩ B n)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n ↦ (μ n).real (A n) + (μ n).real (B n) - 1) atTop (𝓝 1) := by
    simpa using (hA.add hB).sub (tendsto_const_nhds (x := (1 : ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 (tendsto_const_nhds (x := (1 : ℝ))) ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [hBm] with n hmb
  have hu := measureReal_union_add_inter (μ := μ n) hmb (s := A n)
  have hle : (μ n).real (A n ∪ B n) ≤ 1 := measureReal_le_one
  linarith

private lemma measurableSet_closedWeakHubs_subset_largest_s5 (n : ℕ) (α δ : ℝ) :
    MeasurableSet {ω : SampleSpace n | closedWeakHubs n α δ ω ⊆ largestComponentFinset ω.2} := by
  rw [show {ω : SampleSpace n | closedWeakHubs n α δ ω ⊆ largestComponentFinset ω.2} =
      ⋂ i : Fin n, ({ω | i ∈ closedWeakHubs n α δ ω}ᶜ ∪
        Prod.snd ⁻¹' {G : SimpleGraph (Fin n) | i ∈ largestComponentFinset G}) by
    ext ω; simp [Finset.subset_iff, imp_iff_not_or]]
  exact MeasurableSet.iInter fun i ↦ (measurableSet_closedWeakHubs_mem n α δ i).compl.union
    ((Set.toFinite _).measurableSet.preimage measurable_snd)

private lemma connected_induce_supp {n : ℕ} (G : SimpleGraph (Fin n))
    (c : G.ConnectedComponent) : (G.induce c.supp).Connected := by
  obtain ⟨r, hr⟩ := c.nonempty_supp
  have _ : Nonempty c.supp := ⟨⟨r, hr⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  suffices hreach : ∀ z : c.supp, (G.induce c.supp).Reachable ⟨r, hr⟩ z from
    (hreach x).symm.trans (hreach y)
  intro z
  obtain ⟨p⟩ := c.reachable_of_mem_supp hr z.2
  have hlift : ∀ {a b : Fin n} (q : G.Walk a b) (ha : a ∈ c.supp) (hb : b ∈ c.supp),
      (G.induce c.supp).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b q; induction q with
    | nil => intro ha hb; exact SimpleGraph.Reachable.refl _
    | @cons u v _ huv q ih =>
      intro hu hv
      have hv' : v ∈ c.supp := c.mem_supp_of_adj_mem_supp hu huv
      exact (show (G.induce c.supp).Adj ⟨u, hu⟩ ⟨v, hv'⟩ from huv).reachable.trans
        (ih hv' hv)
  exact hlift p hr z.2

/-- The list `componentsDesc G` has no duplicate connected-component finsets. -/
theorem componentsDesc_nodup {n : ℕ} (G : SimpleGraph (Fin n)) :
    (componentsDesc G).Nodup := by
  classical
  let roots : Finset (Fin n) := Finset.univ.filter (fun v ↦
    ∀ w ∈ componentFinset G (G.connectedComponentMk v), v ≤ w)
  let base := (roots.sort (· ≤ ·)).map (fun v ↦ componentFinset G (G.connectedComponentMk v))
  have hperm : (componentsDesc G).Perm base := List.mergeSort_perm base _
  rw [hperm.nodup_iff]
  refine (Finset.sort_nodup roots (· ≤ ·)).map_on fun v₁ hv₁ v₂ hv₂ hEq ↦ ?_
  have hm₁ := (Finset.mem_filter.mp (by simpa only [Finset.mem_sort] using hv₁)).2
  have hm₂ := (Finset.mem_filter.mp (by simpa only [Finset.mem_sort] using hv₂)).2
  have hv1_in : v₁ ∈ componentFinset G (G.connectedComponentMk v₂) := by
    rw [← hEq, mem_componentFinset_iff]
    exact SimpleGraph.ConnectedComponent.connectedComponentMk_mem
  have hv2_in : v₂ ∈ componentFinset G (G.connectedComponentMk v₁) := by
    rw [hEq, mem_componentFinset_iff]
    exact SimpleGraph.ConnectedComponent.connectedComponentMk_mem
  exact le_antisymm (hm₁ v₂ hv2_in) (hm₂ v₁ hv1_in)

/-- When `componentsDesc G = c₁ :: c₂ :: tl`, `c₂` is the vertex finset of a connected component
disjoint from `largestComponentFinset G`, has cardinality `secondLargestComponentCard G`, and
induces a connected subgraph. -/
theorem exists_component_of_componentsDesc_eq_cons_cons {n : ℕ} {G : SimpleGraph (Fin n)}
    {c₁ c₂ : Finset (Fin n)} {tl : List (Finset (Fin n))}
    (h : componentsDesc G = c₁ :: c₂ :: tl) :
    ∃ comp : G.ConnectedComponent,
      (c₂ : Set (Fin n)) = comp.supp ∧
      Disjoint c₂ (largestComponentFinset G) ∧
      c₂.card = secondLargestComponentCard G ∧
      (G.induce (c₂ : Set (Fin n))).Connected := by
  have hc₁_mem : c₁ ∈ componentsDesc G := by rw [h]; simp
  have hc₂_mem : c₂ ∈ componentsDesc G := by rw [h]; simp
  obtain ⟨comp₁, hcomp₁⟩ := mem_componentsDesc_iff.mp hc₁_mem
  obtain ⟨comp₂, hcomp₂⟩ := mem_componentsDesc_iff.mp hc₂_mem
  have hlargest : largestComponentFinset G = c₁ := by
    rw [largestComponentFinset_def, h]; rfl
  have hnodup := componentsDesc_nodup G
  rw [h, List.nodup_cons] at hnodup
  have hne_fin : c₂ ≠ c₁ := fun heq ↦ hnodup.1 (heq ▸ List.mem_cons_self)
  have hne_comp : comp₂ ≠ comp₁ := fun heq ↦
    hne_fin (Finset.coe_injective (hcomp₂.trans (heq ▸ hcomp₁.symm)))
  have hdisj : Disjoint c₂ (largestComponentFinset G) := by
    rw [hlargest, ← Finset.disjoint_coe, hcomp₁, hcomp₂]
    exact Set.disjoint_left.mpr fun x hx₂ hx₁ ↦
      hne_comp (((comp₂.mem_supp_iff x).mp hx₂).symm.trans ((comp₁.mem_supp_iff x).mp hx₁))
  have hcard : c₂.card = secondLargestComponentCard G := by
    change c₂.card = match componentsDesc G with | _ :: c' :: _ => c'.card | _ => 0
    rw [h]
  have hconn : (G.induce (c₂ : Set (Fin n))).Connected := by
    rw [hcomp₂]; exact connected_induce_supp G comp₂
  exact ⟨comp₂, hcomp₂, hdisj, hcard, hconn⟩

/-- Any connected component distinct from `largestComponentFinset G` has cardinality at most
`secondLargestComponentCard G`. -/
theorem ncard_supp_le_secondLargestComponentCard_of_ne {n : ℕ} {G : SimpleGraph (Fin n)}
    {c : G.ConnectedComponent}
    (hne : c.supp ≠ (largestComponentFinset G : Set (Fin n))) :
    c.supp.ncard ≤ secondLargestComponentCard G := by
  obtain ⟨v₀, _⟩ := c.nonempty_supp
  have hn : 1 ≤ n := Fin.pos v₀
  have hmem : componentFinset G c ∈ componentsDesc G :=
    mem_componentsDesc_iff.mpr ⟨c, by ext v; simp⟩
  have hne_fin : componentFinset G c ≠ largestComponentFinset G := fun heq ↦
    hne (by rw [← heq]; ext v; simp)
  cases hdesc : componentsDesc G with
  | nil => exact absurd hdesc (componentsDesc_ne_nil hn G)
  | cons c₁ tl =>
    have hc₁ : largestComponentFinset G = c₁ := by
      rw [largestComponentFinset_def, hdesc]; rfl
    rw [hdesc] at hmem
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact absurd hc₁.symm hne_fin
    · cases tl with
      | nil => simp at htl
      | cons c₂ tl' =>
        have hpair := pairwise_ge_card_componentsDesc G
        rw [hdesc, List.map_cons, List.map_cons, List.pairwise_cons, List.pairwise_cons] at hpair
        have hle : (componentFinset G c).card ≤ c₂.card := by
          rcases List.mem_cons.mp htl with rfl | htl'
          · exact le_rfl
          · exact hpair.2.1 _ (List.mem_map_of_mem htl')
        have hsec : secondLargestComponentCard G = c₂.card := by
          change (match componentsDesc G with | _ :: c' :: _ => c'.card | _ => 0) = c₂.card
          rw [hdesc]
        rw [← card_componentFinset G c, hsec]
        exact hle

/-- If `1 ≤ k ≤ secondLargestComponentCard ω.2` and `closedWeakHubs n α δ ω` is contained in
`largestComponentFinset ω.2`, then `detachedConnectedSetCount n α δ k ω ≠ 0`. -/
theorem detachedConnectedSetCount_ne_zero_of_le_secondLargestComponentCard
    {n : ℕ} {α δ : ℝ} {k : ℕ} {ω : SampleSpace n} (hk1 : 1 ≤ k)
    (hk2 : k ≤ secondLargestComponentCard ω.2)
    (hsub : closedWeakHubs n α δ ω ⊆ largestComponentFinset ω.2) :
    detachedConnectedSetCount n α δ k ω ≠ 0 := by
  have hdesc_cons : ∃ c₁ c₂ tl, componentsDesc ω.2 = c₁ :: c₂ :: tl := by
    cases h : componentsDesc ω.2 with
    | nil =>
      have h0 : secondLargestComponentCard ω.2 = 0 := by
        change (match componentsDesc ω.2 with | _ :: c' :: _ => c'.card | _ => 0) = 0; rw [h]
      omega
    | cons c₁ tl =>
      cases tl with
      | nil =>
        have h0 : secondLargestComponentCard ω.2 = 0 := by
          change (match componentsDesc ω.2 with | _ :: c' :: _ => c'.card | _ => 0) = 0; rw [h]
        omega
      | cons c₂ tl' => exact ⟨c₁, c₂, tl', rfl⟩
  obtain ⟨c₁, c₂, tl, hdesc⟩ := hdesc_cons
  obtain ⟨_, _, hdisj, hcard, hconn⟩ := exists_component_of_componentsDesc_eq_cons_cons hdesc
  obtain ⟨S, hSc₂, hScard, hSconn⟩ := exists_finset_card_eq_connected_of_le ω.2 hconn hk1
    (hk2.trans_eq hcard.symm)
  intro hX0
  exact detachedConnectedSetCount_eq_zero_iff.mp hX0 S hScard hSconn
    (Finset.disjoint_of_subset_right hsub (Finset.disjoint_of_subset_left hSc₂ hdisj))

/-! ### 2. Second-largest component size (Theorem 5) -/

/-- **Theorem 5**: For $\alpha \in (0, 1)$, $\lambda > 0$,
$n \varepsilon_n^\alpha \to \lambda$ with $\varepsilon_n > 0$ eventually, and any
$k > (1 - \alpha)^{-1}$, $\mathbb{P}(|\mathcal{C}_{(2)}| \ge k) \to 0$. -/
theorem tendsto_secondLargestComponentCard_ge_zero_of_tendsto {α lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hlam : 0 < lam) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam))
    {k : ℕ} (hk : (1 - α)⁻¹ < (k : ℝ)) :
    Tendsto (fun n : ℕ ↦
        (modelLaw n α (ε n)).real {ω : SampleSpace n | k ≤ secondLargestComponentCard ω.2})
      atTop (𝓝 0) := by
  have hk1 : 1 ≤ k := by
    have hgt1 : (1 : ℝ) < (1 - α)⁻¹ := one_lt_inv₀ (sub_pos.mpr hα₁) |>.mpr (by linarith)
    exact_mod_cast (hgt1.trans hk).le
  have h1 : Tendsto (fun n : ℕ ↦
      (modelLaw n α (ε n)).real
        {ω : SampleSpace n | closedWeakHubs n α (1 / 4) ω ⊆ largestComponentFinset ω.2}ᶜ)
      atTop (𝓝 0) :=
    tendsto_probReal_compl_zero_s5
      (Eventually.of_forall fun n ↦ measurableSet_closedWeakHubs_subset_largest_s5 n α (1 / 4))
      (tendsto_closedWeakHubs_subset_largestComponentFinset_of_tendsto hα₀ hα₁
        (by norm_num) (by norm_num) hlam hε_pos hε_lim)
  have h2 : Tendsto (fun n : ℕ ↦
      (modelLaw n α (ε n)).real
        {ω : SampleSpace n | detachedConnectedSetCount n α (1 / 4) k ω = 0}ᶜ)
      atTop (𝓝 0) :=
    tendsto_probReal_compl_zero_s5
      (Eventually.of_forall fun n ↦ (measurableSet_singleton 0).preimage
        (measurable_detachedConnectedSetCount n α (1 / 4) k))
      (tendsto_detachedConnectedSetCount_eq_zero_of_tendsto hα₀ hα₁
        (by norm_num) (by norm_num) hlam hε_pos hε_lim hk)
  have hsum : Tendsto (fun n : ℕ ↦
      (modelLaw n α (ε n)).real
          {ω : SampleSpace n | closedWeakHubs n α (1 / 4) ω ⊆ largestComponentFinset ω.2}ᶜ +
        (modelLaw n α (ε n)).real
          {ω : SampleSpace n | detachedConnectedSetCount n α (1 / 4) k ω = 0}ᶜ)
      atTop (𝓝 0) := by
    simpa using h1.add h2
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum
  refine Eventually.of_forall fun n ↦ ?_
  have hcov : {ω : SampleSpace n | k ≤ secondLargestComponentCard ω.2} ⊆
      {ω : SampleSpace n | closedWeakHubs n α (1 / 4) ω ⊆ largestComponentFinset ω.2}ᶜ ∪
        {ω : SampleSpace n | detachedConnectedSetCount n α (1 / 4) k ω = 0}ᶜ := fun ω hk2 ↦ by
    by_cases hsub : closedWeakHubs n α (1 / 4) ω ⊆ largestComponentFinset ω.2
    · exact Or.inr
        (detachedConnectedSetCount_ne_zero_of_le_secondLargestComponentCard hk1 hk2 hsub)
    · exact Or.inl hsub
  exact (measureReal_mono hcov (measure_ne_top _ _)).trans (measureReal_union_le _ _)

/-- **Theorem 5** under canonical scaling
$\varepsilon_n = (\lambda / n)^{1 / \alpha}$. -/
theorem tendsto_secondLargestComponentCard_ge_zero {α lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hlam : 0 < lam) {k : ℕ} (hk : (1 - α)⁻¹ < (k : ℝ)) :
    Tendsto (fun n : ℕ ↦
        (modelLaw n α (canonicalEps α lam n)).real
          {ω : SampleSpace n | k ≤ secondLargestComponentCard ω.2})
      atTop (𝓝 0) :=
  tendsto_secondLargestComponentCard_ge_zero_of_tendsto hα₀ hα₁ hlam
    (eventually_canonicalEps_pos_s5 α hlam) (tendsto_natCast_mul_canonicalEps_s5 hα₀ hlam) hk

/-- **Theorem 5** on the marginal graph law `graphLaw`. -/
theorem tendsto_graphLaw_secondLargestComponentCard_ge_zero {α lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hlam : 0 < lam) {k : ℕ} (hk : (1 - α)⁻¹ < (k : ℝ)) :
    Tendsto (fun n : ℕ ↦
        (graphLaw n α (canonicalEps α lam n)).real
          {G : SimpleGraph (Fin n) | k ≤ secondLargestComponentCard G})
      atTop (𝓝 0) := by
  refine (tendsto_secondLargestComponentCard_ge_zero hα₀ hα₁ hlam hk).congr fun n ↦ ?_
  rw [graphLaw_def, map_measureReal_apply measurable_snd (Set.toFinite _).measurableSet]; rfl

private lemma tendsto_prob_card_weakHubs_ge_one_s5 {α δ : ℝ} (hα : 0 < α) (hδ₀ : 0 < δ)
    (hδ₁ : δ < 1) (ε : ℕ → ℝ) (m : ℕ) :
    Tendsto (fun n : ℕ ↦ (modelLaw n α (ε n)).real {ω | m ≤ (weakHubs n α δ ω).card})
      atTop (𝓝 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact tendsto_const_nhds.congr fun n ↦ by
      rw [show {ω : SampleSpace n | 0 ≤ (weakHubs n α δ ω).card} = Set.univ by ext; simp,
        probReal_univ]
  · have hlim : Tendsto (fun n : ℕ ↦
        1 - (modelLaw n α (ε n)).real {ω | (weakHubs n α δ ω).card ≤ m - 1}) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_card_weakHubs_le_zero hα hδ₀ hδ₁ ε (m - 1))
    refine hlim.congr fun n ↦ ?_
    have hcomp := measureReal_compl (μ := modelLaw n α (ε n))
      (show MeasurableSet {ω : SampleSpace n | (weakHubs n α δ ω).card ≤ m - 1} from
        (measurableSet_Iic (a := m - 1)).preimage (measurable_card_weakHubs n α δ))
    rw [probReal_univ, show ({ω : SampleSpace n | (weakHubs n α δ ω).card ≤ m - 1})ᶜ =
        {ω : SampleSpace n | m ≤ (weakHubs n α δ ω).card} by ext ω; simp; omega] at hcomp
    linarith

/-- **Theorem 5 comment corollary (TeX line 741)**: for $\alpha \in (0, 1)$, $\lambda > 0$,
$n \varepsilon_n^\alpha \to \lambda$ with $\varepsilon_n > 0$ eventually, and any fixed
$k > (1 - \alpha)^{-1}$, w.h.p. no connected component has cardinality $k$. -/
theorem tendsto_exists_component_card_eq_zero_of_tendsto {α lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hlam : 0 < lam) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam))
    {k : ℕ} (hk : (1 - α)⁻¹ < (k : ℝ)) :
    Tendsto (fun n : ℕ ↦
        (modelLaw n α (ε n)).real
          {ω : SampleSpace n | ∃ c : ω.2.ConnectedComponent, c.supp.ncard = k})
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦
      (modelLaw n α (ε n)).real {ω : SampleSpace n | k ≤ secondLargestComponentCard ω.2})
      atTop (𝓝 0) :=
    tendsto_secondLargestComponentCard_ge_zero_of_tendsto hα₀ hα₁ hlam hε_pos hε_lim hk
  have h2 : Tendsto (fun n : ℕ ↦
      (modelLaw n α (ε n)).real
        {ω : SampleSpace n | closedWeakHubs n α (1 / 4) ω ⊆ largestComponentFinset ω.2}ᶜ)
      atTop (𝓝 0) :=
    tendsto_probReal_compl_zero_s5
      (Eventually.of_forall fun n ↦ measurableSet_closedWeakHubs_subset_largest_s5 n α (1 / 4))
      (tendsto_closedWeakHubs_subset_largestComponentFinset_of_tendsto hα₀ hα₁
        (by norm_num) (by norm_num) hlam hε_pos hε_lim)
  have h3 : Tendsto (fun n : ℕ ↦
      (modelLaw n α (ε n)).real {ω : SampleSpace n | k + 1 ≤ (weakHubs n α (1 / 4) ω).card}ᶜ)
      atTop (𝓝 0) :=
    tendsto_probReal_compl_zero_s5
      (Eventually.of_forall fun n ↦
        (measurableSet_Ici (a := k + 1)).preimage (measurable_card_weakHubs n α (1 / 4)))
      (tendsto_prob_card_weakHubs_ge_one_s5 hα₀ (by norm_num) (by norm_num) ε (k + 1))
  have hsum : Tendsto (fun n : ℕ ↦
      ((modelLaw n α (ε n)).real {ω : SampleSpace n | k ≤ secondLargestComponentCard ω.2} +
        (modelLaw n α (ε n)).real
          {ω : SampleSpace n | closedWeakHubs n α (1 / 4) ω ⊆ largestComponentFinset ω.2}ᶜ) +
        (modelLaw n α (ε n)).real
          {ω : SampleSpace n | k + 1 ≤ (weakHubs n α (1 / 4) ω).card}ᶜ)
      atTop (𝓝 0) := by
    simpa using (h1.add h2).add h3
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum
  refine Eventually.of_forall fun n ↦ ?_
  have hcov : {ω : SampleSpace n | ∃ c : ω.2.ConnectedComponent, c.supp.ncard = k} ⊆
      ({ω : SampleSpace n | k ≤ secondLargestComponentCard ω.2} ∪
        {ω : SampleSpace n | closedWeakHubs n α (1 / 4) ω ⊆ largestComponentFinset ω.2}ᶜ) ∪
        {ω : SampleSpace n | k + 1 ≤ (weakHubs n α (1 / 4) ω).card}ᶜ := by
    rintro ω ⟨c, hc⟩
    by_cases hsub : closedWeakHubs n α (1 / 4) ω ⊆ largestComponentFinset ω.2
    · by_cases hw : k + 1 ≤ (weakHubs n α (1 / 4) ω).card
      · have hk_lt : k < largestComponentCard ω.2 := by
          have hcard_le : (weakHubs n α (1 / 4) ω).card ≤ largestComponentCard ω.2 := by
            rw [← card_largestComponentFinset]
            exact Finset.card_le_card ((weakHubs_subset_closedWeakHubs ω).trans hsub)
          omega
        have hne : c.supp ≠ (largestComponentFinset ω.2 : Set (Fin n)) := fun heq ↦ by
          have hcard_eq : c.supp.ncard = largestComponentCard ω.2 := by
            rw [heq, Set.ncard_coe_finset, card_largestComponentFinset]
          omega
        exact Or.inl (Or.inl (hc ▸ ncard_supp_le_secondLargestComponentCard_of_ne hne))
      · exact Or.inr hw
    · exact Or.inl (Or.inr hsub)
  exact (measureReal_mono hcov (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))

/-- **Theorem 5 comment corollary (TeX line 741)** under canonical scaling
$\varepsilon_n = (\lambda / n)^{1 / \alpha}$. -/
theorem tendsto_exists_component_card_eq_zero {α lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hlam : 0 < lam) {k : ℕ} (hk : (1 - α)⁻¹ < (k : ℝ)) :
    Tendsto (fun n : ℕ ↦
        (modelLaw n α (canonicalEps α lam n)).real
          {ω : SampleSpace n | ∃ c : ω.2.ConnectedComponent, c.supp.ncard = k})
      atTop (𝓝 0) :=
  tendsto_exists_component_card_eq_zero_of_tendsto hα₀ hα₁ hlam
    (eventually_canonicalEps_pos_s5 α hlam) (tendsto_natCast_mul_canonicalEps_s5 hα₀ hlam) hk

/-- **Theorem 5 comment corollary (TeX line 741)** on the marginal graph law `graphLaw`. -/
theorem tendsto_graphLaw_exists_component_card_eq_zero {α lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hlam : 0 < lam) {k : ℕ} (hk : (1 - α)⁻¹ < (k : ℝ)) :
    Tendsto (fun n : ℕ ↦
        (graphLaw n α (canonicalEps α lam n)).real
          {G : SimpleGraph (Fin n) | ∃ c : G.ConnectedComponent, c.supp.ncard = k})
      atTop (𝓝 0) := by
  refine (tendsto_exists_component_card_eq_zero hα₀ hα₁ hlam hk).congr fun n ↦ ?_
  rw [graphLaw_def, map_measureReal_apply measurable_snd (Set.toFinite _).measurableSet]; rfl

/-! ### 3. Diameter of the giant component (Proposition 1.5, Part 1) -/

/-- Guarded diameter equivalence for any finite nonempty graph: `G.ediam ≤ m` if and only if
`G.Connected ∧ G.diam ≤ m`. -/
theorem ediam_le_iff_connected_and_diam_le {V : Type*} [Nonempty V] [Finite V]
    (G : SimpleGraph V) (m : ℕ) :
    G.ediam ≤ m ↔ G.Connected ∧ G.diam ≤ m := by
  refine ⟨fun hle ↦ ⟨G.connected_of_ediam_ne_top (ne_top_of_le_ne_top (by simp) hle), ?_⟩,
    fun ⟨hconn, hdiam⟩ ↦ ?_⟩
  · rw [SimpleGraph.diam]
    exact (ENat.toNat_le_toNat hle (by simp)).trans (by simp)
  · have hne_top : G.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hconn
    rw [← SimpleGraph.natCast_diam_eq_ediam_iff.mpr hne_top]
    exact_mod_cast hdiam

/-- Deterministic giant-component diameter bound: if `weakHubs` is a nonempty clique,
`closedWeakHubs ⊆ largestComponentFinset`, and `X_{K+1} = 0`, then every vertex of
`largestComponentSubgraph` lies within distance `K + 1` of `weakHubs`, and hence
`(largestComponentSubgraph ω.2).ediam ≤ 2 * K + 3`. -/
theorem largestComponentSubgraph_ediam_le_of_conditions {n : ℕ} (hn : 1 ≤ n)
    {α δ : ℝ} {K : ℕ} {ω : SampleSpace n}
    (hwh : (weakHubs n α δ ω).Nonempty ∧ ω.2.IsClique (weakHubs n α δ ω : Set (Fin n)))
    (hsub : closedWeakHubs n α δ ω ⊆ largestComponentFinset ω.2)
    (hX : detachedConnectedSetCount n α δ (K + 1) ω = 0) :
    (largestComponentSubgraph ω.2).ediam ≤ 2 * K + 3 := by
  let H := largestComponentSubgraph ω.2
  have hconnH : H.Connected := connected_largestComponentSubgraph hn ω.2
  let Cbar := closedWeakHubs n α δ ω
  have hCbar_ne : Cbar.Nonempty := hwh.1.mono (weakHubs_subset_closedWeakHubs ω)
  have hdist_Cbar : ∀ u : largestComponentFinset ω.2,
      ∃ z ∈ Cbar, ∃ hz : z ∈ largestComponentFinset ω.2, H.dist u ⟨z, hz⟩ ≤ K := by
    intro u
    let CbarSub : Finset (largestComponentFinset ω.2) :=
      Finset.univ.filter fun x : largestComponentFinset ω.2 ↦ x.1 ∈ Cbar
    have hCbarSub_ne : CbarSub.Nonempty := by
      obtain ⟨z₀, hz₀⟩ := hCbar_ne
      exact ⟨⟨z₀, hsub hz₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz₀⟩⟩
    obtain ⟨zStar, hzStar_mem, hzStar_min⟩ :=
      Finset.exists_min_image CbarSub (fun x ↦ H.dist u x) hCbarSub_ne
    have hzStar_Cbar : zStar.1 ∈ Cbar := (Finset.mem_filter.mp hzStar_mem).2
    refine ⟨zStar.1, hzStar_Cbar, zStar.2, ?_⟩
    by_contra hgt
    simp only [Subtype.coe_eta] at hgt
    have hK1 : K + 1 ≤ H.dist u zStar := by omega
    obtain ⟨q, hq_len⟩ := (hconnH u zStar).exists_walk_length_eq_dist
    have hq_path : q.IsPath := q.isPath_of_length_eq_dist hq_len
    have hq_ge : K + 1 ≤ q.length := hq_len ▸ hK1
    let S : Finset (Fin n) := (Finset.range (K + 1)).image fun i ↦ (q.getVert i).1
    have hinj : Set.InjOn (fun i : ℕ ↦ (q.getVert i).1)
        ((Finset.range (K + 1) : Finset ℕ) : Set ℕ) := by
      intro i hi j hj hEq
      have hi_le : i ≤ q.length :=
        (Finset.mem_range.mp (Finset.mem_coe.mp hi)).le.trans hq_ge
      have hj_le : j ≤ q.length :=
        (Finset.mem_range.mp (Finset.mem_coe.mp hj)).le.trans hq_ge
      exact hq_path.getVert_injOn hi_le hj_le (Subtype.ext hEq)
    have hS_card : S.card = K + 1 := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have hS_conn : (ω.2.induce (S : Set (Fin n))).Connected := by
      have hr0 : (q.getVert 0).1 ∈ S :=
        Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos K), rfl⟩
      have _ : Nonempty S := ⟨⟨(q.getVert 0).1, hr0⟩⟩
      refine ⟨fun x y ↦ ?_⟩
      suffices hreach : ∀ i ≤ K,
          ∃ hi : (q.getVert i).1 ∈ S,
            (ω.2.induce (S : Set (Fin n))).Reachable
              ⟨(q.getVert 0).1, hr0⟩ ⟨(q.getVert i).1, hi⟩ by
        obtain ⟨ix, hix, hrx⟩ := Finset.mem_image.mp x.2
        obtain ⟨iy, hiy, hry⟩ := Finset.mem_image.mp y.2
        obtain ⟨hxS, hrx'⟩ := hreach ix (Nat.lt_succ_iff.mp (Finset.mem_range.mp hix))
        obtain ⟨hyS, hry'⟩ := hreach iy (Nat.lt_succ_iff.mp (Finset.mem_range.mp hiy))
        have hx_eq : (⟨(q.getVert ix).1, hxS⟩ : S) = x := Subtype.ext hrx
        have hy_eq : (⟨(q.getVert iy).1, hyS⟩ : S) = y := Subtype.ext hry
        exact (hx_eq ▸ hrx').symm.trans (hy_eq ▸ hry')
      intro i hi
      induction i with
      | zero => exact ⟨hr0, SimpleGraph.Reachable.refl _⟩
      | succ i ih =>
        obtain ⟨hiS, hreach_i⟩ := ih (by omega)
        have hisS : (q.getVert (i + 1)).1 ∈ S :=
          Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr (by omega), rfl⟩
        have hadj : H.Adj (q.getVert i) (q.getVert (i + 1)) :=
          q.adj_getVert_succ (by omega)
        exact ⟨hisS, hreach_i.trans
          (show (ω.2.induce (S : Set (Fin n))).Adj
            ⟨(q.getVert i).1, hiS⟩ ⟨(q.getVert (i + 1)).1, hisS⟩ from hadj).reachable⟩
    have hdist_le : ∀ i ≤ q.length, H.dist u (q.getVert i) ≤ i := by
      intro i hi
      induction i with
      | zero => simp [SimpleGraph.Walk.getVert_zero]
      | succ i ih =>
        have hadj : H.Adj (q.getVert i) (q.getVert (i + 1)) :=
          q.adj_getVert_succ (by omega)
        obtain ⟨p, hp⟩ := (hconnH u (q.getVert i)).exists_walk_length_eq_dist
        have hwalk : H.dist u (q.getVert (i + 1)) ≤ (p.append hadj.toWalk).length := H.dist_le _
        have ih' := ih (by omega)
        rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
          SimpleGraph.Walk.length_nil, hp] at hwalk
        omega
    have hS_disj : Disjoint S Cbar := Finset.disjoint_left.mpr fun x hxS hxCbar ↦ by
      obtain ⟨i, hi_rng, rfl⟩ := Finset.mem_image.mp hxS
      have hi_lt : i < K + 1 := Finset.mem_range.mp hi_rng
      have hmin := hzStar_min (q.getVert i)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxCbar⟩)
      have hd := hdist_le i (hi_lt.le.trans hq_ge)
      omega
    exact detachedConnectedSetCount_eq_zero_iff.mp hX S hS_card hS_conn hS_disj
  have hed_wh : ∀ u : largestComponentFinset ω.2,
      ∃ w ∈ weakHubs n α δ ω,
        ∃ hw : w ∈ largestComponentFinset ω.2, H.edist u ⟨w, hw⟩ ≤ K + 1 := by
    intro u
    obtain ⟨z, hz_cbar, hz_cmax, hz_dist⟩ := hdist_Cbar u
    have h_uz : H.edist u ⟨z, hz_cmax⟩ ≤ K := by
      rw [← (hconnH u ⟨z, hz_cmax⟩).coe_dist_eq_edist]
      exact_mod_cast hz_dist
    rcases mem_closedWeakHubs_iff.mp hz_cbar with hz_wh | ⟨w, hw_wh, hadj⟩
    · refine ⟨z, hz_wh, hz_cmax, h_uz.trans (by simp)⟩
    · have hw_cmax : w ∈ largestComponentFinset ω.2 :=
        hsub (weakHubs_subset_closedWeakHubs ω hw_wh)
      have h_zw : H.edist ⟨z, hz_cmax⟩ ⟨w, hw_cmax⟩ ≤ 1 :=
        SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl hadj)
      refine ⟨w, hw_wh, hw_cmax,
        (H.edist_triangle.trans (add_le_add h_uz h_zw)).trans_eq (by ring)⟩
  refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
  obtain ⟨w₁, hw₁_wh, hw₁_cm, h_uw₁⟩ := hed_wh u
  obtain ⟨w₂, hw₂_wh, hw₂_cm, h_vw₂⟩ := hed_wh v
  have h_w₁w₂ : H.edist ⟨w₁, hw₁_cm⟩ ⟨w₂, hw₂_cm⟩ ≤ 1 := by
    refine SimpleGraph.edist_le_one_iff_adj_or_eq.mpr ?_
    by_cases hEq : w₁ = w₂
    · exact Or.inr (Subtype.ext hEq)
    · exact Or.inl (hwh.2 hw₁_wh hw₂_wh hEq)
  have h_w₂v : H.edist ⟨w₂, hw₂_cm⟩ v ≤ K + 1 := by
    rw [SimpleGraph.edist_comm]; exact h_vw₂
  have htri : H.edist ⟨w₁, hw₁_cm⟩ v ≤
      H.edist ⟨w₁, hw₁_cm⟩ ⟨w₂, hw₂_cm⟩ + H.edist ⟨w₂, hw₂_cm⟩ v := H.edist_triangle
  calc H.edist u v
      ≤ H.edist u ⟨w₁, hw₁_cm⟩ + H.edist ⟨w₁, hw₁_cm⟩ v := H.edist_triangle
    _ ≤ H.edist u ⟨w₁, hw₁_cm⟩ +
          (H.edist ⟨w₁, hw₁_cm⟩ ⟨w₂, hw₂_cm⟩ + H.edist ⟨w₂, hw₂_cm⟩ v) :=
        add_le_add le_rfl htri
    _ ≤ (K + 1 : ℕ∞) + (1 + (K + 1 : ℕ∞)) :=
        add_le_add h_uw₁ (add_le_add h_w₁w₂ h_w₂v)
    _ = 2 * K + 3 := by ring

/-- **Proposition 1.5 (`\label{thm:extremeultrasmallworld}`, diameter in `ediam` form)**: for
$\alpha \in (0, 1)$, $\lambda > 0$, $n \varepsilon_n^\alpha \to \lambda$ with $\varepsilon_n > 0$
eventually, and $K := \lfloor (1 - \alpha)^{-1} \rfloor$,
$\mathbb{P}(\mathrm{ediam}(\mathcal{C}_{\max}) \le 2 K + 3) \to 1$. -/
theorem tendsto_largestComponentSubgraph_ediam_le_of_tendsto {α lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hlam : 0 < lam) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ ↦
        (modelLaw n α (ε n)).real
          {ω : SampleSpace n |
            (largestComponentSubgraph ω.2).ediam ≤ 2 * Nat.floor ((1 - α)⁻¹) + 3})
      atTop (𝓝 1) := by
  let K : ℕ := Nat.floor ((1 - α)⁻¹)
  have hK1 : (1 - α)⁻¹ < ((K + 1 : ℕ) : ℝ) := by
    push_cast [K]; exact Nat.lt_floor_add_one ((1 - α)⁻¹)
  have hinter : Tendsto (fun n : ℕ ↦
      (modelLaw n α (ε n)).real
        (({ω : SampleSpace n |
            (weakHubs n α (1 / 4) ω).Nonempty ∧
              ω.2.IsClique (weakHubs n α (1 / 4) ω : Set (Fin n))} ∩
          {ω : SampleSpace n |
            closedWeakHubs n α (1 / 4) ω ⊆ largestComponentFinset ω.2}) ∩
          {ω : SampleSpace n | detachedConnectedSetCount n α (1 / 4) (K + 1) ω = 0}))
      atTop (𝓝 1) :=
    tendsto_probReal_inter_one_s5
      (Eventually.of_forall fun n ↦ (measurableSet_singleton 0).preimage
        (measurable_detachedConnectedSetCount n α (1 / 4) (K + 1)))
      (tendsto_probReal_inter_one_s5
        (Eventually.of_forall fun n ↦ measurableSet_closedWeakHubs_subset_largest_s5 n α (1 / 4))
        (tendsto_weakHubs_nonempty_isClique_of_tendsto hα₀
          (by norm_num) (by norm_num) hlam hε_pos hε_lim)
        (tendsto_closedWeakHubs_subset_largestComponentFinset_of_tendsto hα₀ hα₁
          (by norm_num) (by norm_num) hlam hε_pos hε_lim))
      (tendsto_detachedConnectedSetCount_eq_zero_of_tendsto hα₀ hα₁
        (by norm_num) (by norm_num) hlam hε_pos hε_lim hK1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinter (tendsto_const_nhds (x := (1 : ℝ)))
    ?_ (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine measureReal_mono (fun ω ⟨⟨hwh, hsub⟩, hX⟩ ↦ ?_) (measure_ne_top _ _)
  exact largestComponentSubgraph_ediam_le_of_conditions hn hwh hsub hX

/-- **Proposition 1.5 (`\label{thm:extremeultrasmallworld}`, diameter in `ediam` form)** under
canonical scaling $\varepsilon_n = (\lambda / n)^{1 / \alpha}$. -/
theorem tendsto_largestComponentSubgraph_ediam_le {α lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hlam : 0 < lam) :
    Tendsto (fun n : ℕ ↦
        (modelLaw n α (canonicalEps α lam n)).real
          {ω : SampleSpace n |
            (largestComponentSubgraph ω.2).ediam ≤ 2 * Nat.floor ((1 - α)⁻¹) + 3})
      atTop (𝓝 1) :=
  tendsto_largestComponentSubgraph_ediam_le_of_tendsto hα₀ hα₁ hlam
    (eventually_canonicalEps_pos_s5 α hlam) (tendsto_natCast_mul_canonicalEps_s5 hα₀ hlam)

/-- **Proposition 1.5 (`\label{thm:extremeultrasmallworld}`, diameter in `ediam` form)** on
`graphLaw`. -/
theorem tendsto_graphLaw_largestComponentSubgraph_ediam_le {α lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hlam : 0 < lam) :
    Tendsto (fun n : ℕ ↦
        (graphLaw n α (canonicalEps α lam n)).real
          {G : SimpleGraph (Fin n) |
            (largestComponentSubgraph G).ediam ≤ 2 * Nat.floor ((1 - α)⁻¹) + 3})
      atTop (𝓝 1) := by
  refine (tendsto_largestComponentSubgraph_ediam_le hα₀ hα₁ hlam).congr fun n ↦ ?_
  rw [graphLaw_def, map_measureReal_apply measurable_snd (Set.toFinite _).measurableSet]; rfl

/-- **Proposition 1.5 (`\label{thm:extremeultrasmallworld}`, guarded `Connected ∧ diam` form)**:
for $\alpha \in (0, 1)$, $\lambda > 0$, $n \varepsilon_n^\alpha \to \lambda$ with
$\varepsilon_n > 0$ eventually,
$\mathbb{P}(\mathcal{C}_{\max}\text{ is connected and }\mathrm{diam}(\mathcal{C}_{\max}) \le
2 \lfloor (1 - \alpha)^{-1} \rfloor + 3) \to 1$. -/
theorem tendsto_largestComponentSubgraph_diam_le_of_tendsto {α lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hlam : 0 < lam) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ ↦
        (modelLaw n α (ε n)).real
          {ω : SampleSpace n |
            (largestComponentSubgraph ω.2).Connected ∧
              (largestComponentSubgraph ω.2).diam ≤ 2 * Nat.floor ((1 - α)⁻¹) + 3})
      atTop (𝓝 1) := by
  refine (tendsto_largestComponentSubgraph_ediam_le_of_tendsto hα₀ hα₁ hlam hε_pos hε_lim).congr'
    ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  congr 1; ext ω
  have _ : Nonempty (largestComponentFinset ω.2) :=
    (largestComponentFinset_nonempty hn ω.2).coe_sort
  exact ediam_le_iff_connected_and_diam_le (largestComponentSubgraph ω.2)
    (2 * Nat.floor ((1 - α)⁻¹) + 3)

/-- **Proposition 1.5 (`\label{thm:extremeultrasmallworld}`, guarded `Connected ∧ diam` form)**
under canonical scaling $\varepsilon_n = (\lambda / n)^{1 / \alpha}$. -/
theorem tendsto_largestComponentSubgraph_diam_le {α lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hlam : 0 < lam) :
    Tendsto (fun n : ℕ ↦
        (modelLaw n α (canonicalEps α lam n)).real
          {ω : SampleSpace n |
            (largestComponentSubgraph ω.2).Connected ∧
              (largestComponentSubgraph ω.2).diam ≤ 2 * Nat.floor ((1 - α)⁻¹) + 3})
      atTop (𝓝 1) :=
  tendsto_largestComponentSubgraph_diam_le_of_tendsto hα₀ hα₁ hlam
    (eventually_canonicalEps_pos_s5 α hlam) (tendsto_natCast_mul_canonicalEps_s5 hα₀ hlam)

/-- **Proposition 1.5 (`\label{thm:extremeultrasmallworld}`, guarded `Connected ∧ diam` form)**
on `graphLaw`. -/
theorem tendsto_graphLaw_largestComponentSubgraph_diam_le {α lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hlam : 0 < lam) :
    Tendsto (fun n : ℕ ↦
        (graphLaw n α (canonicalEps α lam n)).real
          {G : SimpleGraph (Fin n) |
            (largestComponentSubgraph G).Connected ∧
              (largestComponentSubgraph G).diam ≤ 2 * Nat.floor ((1 - α)⁻¹) + 3})
      atTop (𝓝 1) := by
  refine (tendsto_largestComponentSubgraph_diam_le hα₀ hα₁ hlam).congr fun n ↦ ?_
  rw [graphLaw_def, map_measureReal_apply measurable_snd (Set.toFinite _).measurableSet]; rfl

/-! ### 4. Uniform pair sampling on $\mathcal{C}_{\max} \times \mathcal{C}_{\max}$ and
typical distance $\le 3$ (Proposition 1.5, Part 2) -/

/-- Uniform probability measure on `largestComponentFinset G ×ˢ largestComponentFinset G` for
`1 ≤ n`, modeling two vertices chosen uniformly and independently at random from
$\mathcal{C}_{\max}$. -/
@[expose]
def uniformLargestPairMeasure {n : ℕ} (_hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) : Measure (Fin n × Fin n) :=
  ((largestComponentCard G : ℝ≥0∞)⁻¹ ^ 2) •
    ∑ u ∈ largestComponentFinset G, ∑ v ∈ largestComponentFinset G, Measure.dirac (u, v)

/-- Definitional unfolding of `uniformLargestPairMeasure`. -/
theorem uniformLargestPairMeasure_def {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) :
    uniformLargestPairMeasure hn G =
      ((largestComponentCard G : ℝ≥0∞)⁻¹ ^ 2) •
        ∑ u ∈ largestComponentFinset G, ∑ v ∈ largestComponentFinset G, Measure.dirac (u, v) :=
  rfl

/-- Evaluation of `uniformLargestPairMeasure` in `.real` on any set `A : Set (Fin n × Fin n)`. -/
theorem uniformLargestPairMeasure_real_apply {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) (A : Set (Fin n × Fin n)) :
    (uniformLargestPairMeasure hn G).real A =
      let _ := Classical.decPred (· ∈ A)
      (((largestComponentFinset G ×ˢ largestComponentFinset G).filter (· ∈ A)).card : ℝ) /
        ((largestComponentCard G : ℝ) ^ 2) := by
  classical
  rw [uniformLargestPairMeasure_def, measureReal_def]
  have hmeas : MeasurableSet A := (Set.toFinite A).measurableSet
  rw [smul_apply, smul_eq_mul]
  simp only [sum_apply, Measure.dirac_apply' _ hmeas]
  have hsum : (∑ u ∈ largestComponentFinset G, ∑ v ∈ largestComponentFinset G,
      A.indicator (1 : Fin n × Fin n → ℝ≥0∞) (u, v)) =
      (((largestComponentFinset G ×ˢ largestComponentFinset G).filter (· ∈ A)).card : ℝ≥0∞) := by
    rw [← Finset.sum_product']
    have hpt : ∀ uv ∈ largestComponentFinset G ×ˢ largestComponentFinset G,
        A.indicator (1 : Fin n × Fin n → ℝ≥0∞) uv = if uv ∈ A then 1 else 0 := fun uv _ ↦ by
      by_cases h : uv ∈ A <;> simp [h]
    rw [Finset.sum_congr rfl hpt, Finset.sum_boole]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, inv_pow, inv_mul_eq_div]

/-- `uniformLargestPairMeasure hn G` is a probability measure whenever `1 ≤ n`. -/
instance instIsProbabilityMeasureUniformLargestPairMeasure {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) : IsProbabilityMeasure (uniformLargestPairMeasure hn G) := by
  refine ⟨?_⟩
  have hne : (largestComponentFinset G).Nonempty := largestComponentFinset_nonempty hn G
  have hpos : 0 < largestComponentCard G := by
    rw [← card_largestComponentFinset]; exact Finset.card_pos.mpr hne
  have hle : largestComponentCard G ≤ n := largestComponentCard_le G
  rw [uniformLargestPairMeasure_def, smul_apply, smul_eq_mul]
  simp only [sum_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one, card_largestComponentFinset]
  rw [← sq, ← mul_pow, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hpos.ne')
    (ENNReal.natCast_ne_top _), one_pow]

/-- Measurability of `G ↦ uniformLargestPairMeasure hn G`. -/
@[fun_prop]
theorem measurable_uniformLargestPairMeasure {n : ℕ} (hn : 1 ≤ n) :
    Measurable (uniformLargestPairMeasure hn) :=
  Measurable.of_discrete

/-- Markov kernel sampling two vertices uniformly at random from `largestComponentFinset ω.2` on
`SampleSpace n` (`1 ≤ n`). -/
@[expose]
def uniformLargestPairKernel {n : ℕ} (hn : 1 ≤ n) :
    Kernel (SampleSpace n) (Fin n × Fin n) where
  toFun ω := uniformLargestPairMeasure hn ω.2
  measurable' := (measurable_uniformLargestPairMeasure hn).comp measurable_snd

/-- Evaluation of `uniformLargestPairKernel hn` at `ω : SampleSpace n`. -/
@[simp, grind =]
theorem uniformLargestPairKernel_apply {n : ℕ} (hn : 1 ≤ n) (ω : SampleSpace n) :
    uniformLargestPairKernel hn ω = uniformLargestPairMeasure hn ω.2 := rfl

/-- `uniformLargestPairKernel hn` is a Markov kernel. -/
instance instIsMarkovKernelUniformLargestPairKernel {n : ℕ} (hn : 1 ≤ n) :
    IsMarkovKernel (uniformLargestPairKernel hn) :=
  ⟨fun ω ↦ by rw [uniformLargestPairKernel_apply]; infer_instance⟩

/-- Markov kernel sampling two vertices uniformly at random from `largestComponentFinset G` on
`SimpleGraph (Fin n)` (`1 ≤ n`). -/
@[expose]
def uniformLargestPairGraphKernel {n : ℕ} (hn : 1 ≤ n) :
    Kernel (SimpleGraph (Fin n)) (Fin n × Fin n) where
  toFun G := uniformLargestPairMeasure hn G
  measurable' := measurable_uniformLargestPairMeasure hn

/-- Evaluation of `uniformLargestPairGraphKernel hn` at `G : SimpleGraph (Fin n)`. -/
@[simp, grind =]
theorem uniformLargestPairGraphKernel_apply {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) :
    uniformLargestPairGraphKernel hn G = uniformLargestPairMeasure hn G := rfl

/-- `uniformLargestPairGraphKernel hn` is a Markov kernel. -/
instance instIsMarkovKernelUniformLargestPairGraphKernel {n : ℕ} (hn : 1 ≤ n) :
    IsMarkovKernel (uniformLargestPairGraphKernel hn) :=
  ⟨fun G ↦ by rw [uniformLargestPairGraphKernel_apply]; infer_instance⟩

/-- Joint law on `SampleSpace n × (Fin n × Fin n)` obtained by sampling `(w, G) ~ modelLaw n α ε`
and conditionally two uniform random vertices `(u, v)` from $\mathcal{C}_{\max}(G)$. -/
@[expose]
def jointLargestPairLaw {n : ℕ} (hn : 1 ≤ n) (α ε : ℝ) :
    Measure (SampleSpace n × (Fin n × Fin n)) :=
  (modelLaw n α ε).compProd (uniformLargestPairKernel hn)

/-- Definitional unfolding of `jointLargestPairLaw`. -/
theorem jointLargestPairLaw_def {n : ℕ} (hn : 1 ≤ n) (α ε : ℝ) :
    jointLargestPairLaw hn α ε = (modelLaw n α ε).compProd (uniformLargestPairKernel hn) := rfl

/-- `jointLargestPairLaw hn α ε` is a probability measure. -/
instance instIsProbabilityMeasureJointLargestPairLaw {n : ℕ} (hn : 1 ≤ n) (α ε : ℝ) :
    IsProbabilityMeasure (jointLargestPairLaw hn α ε) := by
  rw [jointLargestPairLaw_def]; infer_instance

/-- Joint law on `SimpleGraph (Fin n) × (Fin n × Fin n)` obtained by sampling `G ~ graphLaw n α ε`
and conditionally two uniform random vertices `(u, v)` from $\mathcal{C}_{\max}(G)$. -/
@[expose]
def jointLargestPairGraphLaw {n : ℕ} (hn : 1 ≤ n) (α ε : ℝ) :
    Measure (SimpleGraph (Fin n) × (Fin n × Fin n)) :=
  (graphLaw n α ε).compProd (uniformLargestPairGraphKernel hn)

/-- Definitional unfolding of `jointLargestPairGraphLaw`. -/
theorem jointLargestPairGraphLaw_def {n : ℕ} (hn : 1 ≤ n) (α ε : ℝ) :
    jointLargestPairGraphLaw hn α ε =
      (graphLaw n α ε).compProd (uniformLargestPairGraphKernel hn) := rfl

/-- `jointLargestPairGraphLaw hn α ε` is a probability measure. -/
instance instIsProbabilityMeasureJointLargestPairGraphLaw {n : ℕ} (hn : 1 ≤ n) (α ε : ℝ) :
    IsProbabilityMeasure (jointLargestPairGraphLaw hn α ε) := by
  rw [jointLargestPairGraphLaw_def]; infer_instance

/-- Proportion of vertex pairs `(u, v) ∈ Cmax ×ˢ Cmax` having graph distance at most `3`. -/
@[expose]
def largestPairDistLeThreeFrac {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  let _ := Classical.decPred (fun uv : Fin n × Fin n ↦ G.edist uv.1 uv.2 ≤ 3)
  (((largestComponentFinset G ×ˢ largestComponentFinset G).filter
      (fun uv : Fin n × Fin n ↦ G.edist uv.1 uv.2 ≤ 3)).card : ℝ) /
    ((largestComponentCard G : ℝ) ^ 2)

/-- Definitional unfolding of `largestPairDistLeThreeFrac`. -/
theorem largestPairDistLeThreeFrac_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    largestPairDistLeThreeFrac G =
      let _ := Classical.decPred (fun uv : Fin n × Fin n ↦ G.edist uv.1 uv.2 ≤ 3)
      (((largestComponentFinset G ×ˢ largestComponentFinset G).filter
          (fun uv : Fin n × Fin n ↦ G.edist uv.1 uv.2 ≤ 3)).card : ℝ) /
        ((largestComponentCard G : ℝ) ^ 2) := rfl

/-- Nonnegativity of `largestPairDistLeThreeFrac`. -/
theorem largestPairDistLeThreeFrac_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) :
    0 ≤ largestPairDistLeThreeFrac G := by
  rw [largestPairDistLeThreeFrac_def]; positivity

/-- Upper bound `largestPairDistLeThreeFrac G ≤ 1`. -/
theorem largestPairDistLeThreeFrac_le_one {n : ℕ} (G : SimpleGraph (Fin n)) :
    largestPairDistLeThreeFrac G ≤ 1 := by
  classical
  rw [largestPairDistLeThreeFrac_def]
  by_cases h0 : largestComponentCard G = 0
  · simp [h0]
  · have hcard_pos : (0 : ℝ) < (largestComponentCard G : ℝ) ^ 2 := by positivity
    refine (div_le_one hcard_pos).mpr ?_
    have hle : ((largestComponentFinset G ×ˢ largestComponentFinset G).filter
        (fun uv : Fin n × Fin n ↦ G.edist uv.1 uv.2 ≤ 3)).card ≤
        (largestComponentFinset G ×ˢ largestComponentFinset G).card :=
      Finset.card_filter_le _ _
    rw [Finset.card_product, card_largestComponentFinset, ← sq] at hle
    exact_mod_cast hle

/-- Conditional probability of `G.edist u v ≤ 3` under `uniformLargestPairMeasure hn G` equals
`largestPairDistLeThreeFrac G`. -/
theorem uniformLargestPairMeasure_real_edist_le_three {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) :
    (uniformLargestPairMeasure hn G).real {uv : Fin n × Fin n | G.edist uv.1 uv.2 ≤ 3} =
      largestPairDistLeThreeFrac G := by
  classical
  rw [uniformLargestPairMeasure_real_apply, largestPairDistLeThreeFrac_def]
  dsimp only
  refine congrArg (fun k : ℕ ↦ (k : ℝ) / (largestComponentCard G : ℝ) ^ 2) (congrArg Finset.card ?_)
  ext uv; simp only [Finset.mem_filter, Set.mem_ofPred_eq]

private lemma edist_le_three_iff_reachable_dist_le_three {V : Type*} {G : SimpleGraph V}
    {u v : V} : G.edist u v ≤ 3 ↔ G.Reachable u v ∧ G.dist u v ≤ 3 := by
  refine ⟨fun h ↦ ?_, fun ⟨hr, h⟩ ↦ ?_⟩
  · have hr : G.Reachable u v :=
      SimpleGraph.edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (by simp) h)
    rw [← hr.coe_dist_eq_edist] at h
    exact ⟨hr, by exact_mod_cast h⟩
  · rw [← hr.coe_dist_eq_edist]; exact_mod_cast h

/-- Guarded conditional probability of `G.Reachable u v ∧ G.dist u v ≤ 3` under
`uniformLargestPairMeasure hn G` equals `largestPairDistLeThreeFrac G`. -/
theorem uniformLargestPairMeasure_real_dist_le_three {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) :
    (uniformLargestPairMeasure hn G).real
        {uv : Fin n × Fin n | G.Reachable uv.1 uv.2 ∧ G.dist uv.1 uv.2 ≤ 3} =
      largestPairDistLeThreeFrac G := by
  rw [show {uv : Fin n × Fin n | G.Reachable uv.1 uv.2 ∧ G.dist uv.1 uv.2 ≤ 3} =
      {uv : Fin n × Fin n | G.edist uv.1 uv.2 ≤ 3} by
    ext uv; exact edist_le_three_iff_reachable_dist_le_three.symm]
  exact uniformLargestPairMeasure_real_edist_le_three hn G

/-- Conditional probability that two uniform vertices of $\mathcal{C}_{\max}$ have distance at most
`3` inside `largestComponentSubgraph G` equals `largestPairDistLeThreeFrac G`. -/
theorem uniformLargestPairMeasure_real_largestComponentSubgraph_dist_le_three {n : ℕ}
    (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) :
    (uniformLargestPairMeasure hn G).real
        {uv : Fin n × Fin n |
          ∃ (hu : uv.1 ∈ largestComponentFinset G) (hv : uv.2 ∈ largestComponentFinset G),
            (largestComponentSubgraph G).dist ⟨uv.1, hu⟩ ⟨uv.2, hv⟩ ≤ 3} =
      largestPairDistLeThreeFrac G := by
  classical
  rw [uniformLargestPairMeasure_real_apply, largestPairDistLeThreeFrac_def]
  dsimp only
  refine congrArg (fun k : ℕ ↦ (k : ℝ) / (largestComponentCard G : ℝ) ^ 2) (congrArg Finset.card ?_)
  ext uv
  simp only [Finset.mem_filter, Finset.mem_product, Set.mem_ofPred_eq]
  refine and_congr_right fun ⟨hu, hv⟩ ↦ ?_
  have hr := (connected_largestComponentSubgraph hn G) ⟨uv.1, hu⟩ ⟨uv.2, hv⟩
  have hiff :
      (largestComponentSubgraph G).dist ⟨uv.1, hu⟩ ⟨uv.2, hv⟩ ≤ 3 ↔ G.edist uv.1 uv.2 ≤ 3 := by
    rw [← edist_largestComponentSubgraph G hu hv, ← hr.coe_dist_eq_edist]
    norm_cast
  exact ⟨fun ⟨_, _, h⟩ ↦ hiff.mp h, fun h ↦ ⟨hu, hv, hiff.mpr h⟩⟩

private lemma closedWeakHubs_sq_div_le_largestPairDistLeThreeFrac {n : ℕ} {α δ : ℝ}
    {ω : SampleSpace n}
    (hwh : (weakHubs n α δ ω).Nonempty ∧ ω.2.IsClique (weakHubs n α δ ω : Set (Fin n)))
    (hsub : closedWeakHubs n α δ ω ⊆ largestComponentFinset ω.2) :
    (((closedWeakHubs n α δ ω).card : ℝ) / (largestComponentCard ω.2 : ℝ)) ^ 2 ≤
      largestPairDistLeThreeFrac ω.2 := by
  classical
  have hdist3 : ∀ u ∈ closedWeakHubs n α δ ω, ∀ v ∈ closedWeakHubs n α δ ω,
      ω.2.edist u v ≤ 3 := by
    intro u hu v hv
    have hed1 : ∀ x ∈ closedWeakHubs n α δ ω,
        ∃ x' ∈ weakHubs n α δ ω, ω.2.edist x x' ≤ 1 := by
      intro x hx
      rcases mem_closedWeakHubs_iff.mp hx with hx_wh | ⟨x', hx'_wh, hadj⟩
      · exact ⟨x, hx_wh, by simp⟩
      · exact ⟨x', hx'_wh, SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl hadj)⟩
    obtain ⟨u', hu'_wh, h_uu'⟩ := hed1 u hu
    obtain ⟨v', hv'_wh, h_vv'⟩ := hed1 v hv
    have h_u'v' : ω.2.edist u' v' ≤ 1 := by
      refine SimpleGraph.edist_le_one_iff_adj_or_eq.mpr ?_
      by_cases hEq : u' = v'
      · exact Or.inr hEq
      · exact Or.inl (hwh.2 hu'_wh hv'_wh hEq)
    have h_v'v : ω.2.edist v' v ≤ 1 := by rw [SimpleGraph.edist_comm]; exact h_vv'
    calc ω.2.edist u v
        ≤ ω.2.edist u u' + ω.2.edist u' v := ω.2.edist_triangle
      _ ≤ ω.2.edist u u' + (ω.2.edist u' v' + ω.2.edist v' v) :=
          add_le_add le_rfl ω.2.edist_triangle
      _ ≤ (1 : ℕ∞) + (1 + 1) := add_le_add h_uu' (add_le_add h_u'v' h_v'v)
      _ = 3 := by norm_num
  have hprod_sub : closedWeakHubs n α δ ω ×ˢ closedWeakHubs n α δ ω ⊆
      (largestComponentFinset ω.2 ×ˢ largestComponentFinset ω.2).filter
        (fun uv : Fin n × Fin n ↦ ω.2.edist uv.1 uv.2 ≤ 3) := by
    intro uv huv
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hsub hu, hsub hv⟩, hdist3 uv.1 hu uv.2 hv⟩
  have hcard_le : ((closedWeakHubs n α δ ω).card : ℝ) ^ 2 ≤
      (((largestComponentFinset ω.2 ×ˢ largestComponentFinset ω.2).filter
        (fun uv : Fin n × Fin n ↦ ω.2.edist uv.1 uv.2 ≤ 3)).card : ℝ) := by
    have hnat := Finset.card_le_card hprod_sub
    rw [Finset.card_product, ← sq] at hnat
    exact_mod_cast hnat
  rw [largestPairDistLeThreeFrac_def, div_pow]
  exact div_le_div_of_nonneg_right (by convert hcard_le) (sq_nonneg _)

private lemma tendsto_prob_largestComponentCard_div_le_lt {α lam r c : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hlam : 0 < lam) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam))
    (hr : 0 < r)
    (hc_small : (pppLaw α lam : Measure PPPSpace).real
      {μ : PPPSpace | 1 - xiRV α μ ≤ c} < r) :
    ∀ᶠ n : ℕ in atTop,
      (modelLaw n α (ε n)).real {ω : SampleSpace n | (largestComponentCard ω.2 : ℝ) / (n : ℝ) ≤ c}
        < r := by
  let P : Measure PPPSpace := (pppLaw α lam : Measure PPPSpace)
  let Z : PPPSpace → ℝ := fun μ ↦ 1 - xiRV α μ
  have hm_xi : Measurable (xiRV α) := by
    have heq : xiRV α = giantCompFunctional α := funext (xiRV_def α)
    rw [heq]; exact measurable_giantCompFunctional α
  have hm_Z : Measurable Z := measurable_const.sub hm_xi
  let Y : ∀ n : ℕ, SampleSpace n → ℝ := fun n ω ↦ (largestComponentCard ω.2 : ℝ) / (n : ℝ)
  have hm_Y (n : ℕ) : Measurable (Y n) :=
    ((Measurable.of_discrete (f := fun G : SimpleGraph (Fin n) ↦
      (largestComponentCard G : ℝ))).comp measurable_snd).div_const _
  have hdist := tendstoInDistribution_largestComponentCard_div_of_tendsto
    hα₀ hα₁ hlam hε_pos hε_lim
  let μs : ℕ → ProbabilityMeasure ℝ := fun n ↦
    ⟨(modelLaw n α (ε n)).map (Y n),
      (Measure.isProbabilityMeasure_map_iff (hm_Y n).aemeasurable).mpr inferInstance⟩
  let μ : ProbabilityMeasure ℝ :=
    ⟨P.map Z, (Measure.isProbabilityMeasure_map_iff hm_Z.aemeasurable).mpr inferInstance⟩
  have hμ_tendsto : Tendsto μs atTop (𝓝 μ) := hdist.tendsto
  let b : ℝ≥0 := Real.toNNReal r
  have hb_real : (b : ℝ) = r := Real.coe_toNNReal r hr.le
  have hμ_lt_b : (μ : Measure ℝ) (Iic c) < (b : ENNReal) := by
    have hpre : (μ : Measure ℝ) (Iic c) = ENNReal.ofReal (P.real {ν : PPPSpace | Z ν ≤ c}) := by
      change P.map Z (Iic c) = ENNReal.ofReal (P.real (Z ⁻¹' Iic c))
      rw [Measure.map_apply hm_Z measurableSet_Iic,
        Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hpre, ENNReal.ofReal_lt_coe_iff (by positivity)]
    exact hc_small.trans_eq hb_real.symm
  have hnn :=
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ_tendsto (isClosed_Iic (a := c))
  filter_upwards [eventually_lt_of_limsup_lt (hnn.trans_lt hμ_lt_b)] with n hlt
  have hpre : (modelLaw n α (ε n)).real {ω | Y n ω ≤ c} = ((μs n) (Iic c) : ℝ) := by
    change (modelLaw n α (ε n)).real (Y n ⁻¹' Iic c) =
      ((modelLaw n α (ε n)).map (Y n)).real (Iic c)
    rw [map_measureReal_apply (hm_Y n) measurableSet_Iic]
  rw [hpre]
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_lt_coe] at hlt
  exact (NNReal.coe_lt_coe.mpr hlt).trans_eq hb_real

private lemma exists_threshold_pppLaw_lt {α lam r : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hlam : 0 < lam) (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧
      (pppLaw α lam : Measure PPPSpace).real {μ : PPPSpace | 1 - xiRV α μ ≤ c} < r := by
  let P : Measure PPPSpace := (pppLaw α lam : Measure PPPSpace)
  let Z : PPPSpace → ℝ := fun μ ↦ 1 - xiRV α μ
  have hm_xi : Measurable (xiRV α) := by
    have heq : xiRV α = giantCompFunctional α := funext (xiRV_def α)
    rw [heq]; exact measurable_giantCompFunctional α
  have hm_Z : Measurable Z := measurable_const.sub hm_xi
  let A : ℕ → Set PPPSpace := fun m ↦ {μ | Z μ ≤ 1 / (m + 1 : ℝ)}
  have hA_meas : ∀ m : ℕ, NullMeasurableSet (A m) P := fun m ↦
    (measurableSet_le hm_Z measurable_const).nullMeasurableSet
  have hA_anti : Antitone A := fun m₁ m₂ hm μ hμ ↦ by
    have hle : (1 : ℝ) / (m₂ + 1 : ℝ) ≤ 1 / (m₁ + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    exact hμ.trans hle
  have hInter_zero : P (⋂ m : ℕ, A m) = 0 := by
    have hsub : (⋂ m : ℕ, A m) ⊆ {μ : PPPSpace | 1 ≤ giantCompFunctional α μ} := by
      intro μ hμ
      have hle0 : Z μ ≤ 0 := by
        by_contra hgt
        push Not at hgt
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hgt
        have hmem := Set.mem_iInter.mp hμ m
        dsimp only [A, Set.mem_ofPred_eq] at hmem
        linarith
      change 1 - xiRV α μ ≤ 0 at hle0
      rw [xiRV_def] at hle0
      dsimp only [Set.mem_ofPred_eq]
      linarith
    have hnull : P {μ : PPPSpace | 1 ≤ giantCompFunctional α μ} = 0 := by
      rw [show {μ : PPPSpace | 1 ≤ giantCompFunctional α μ} =
          {μ : PPPSpace | ¬ giantCompFunctional α μ < 1} by
        ext μ; simp only [Set.mem_ofPred_eq, not_lt], ← ae_iff]
      exact ae_giantCompFunctional_lt_one hα₀ hα₁ hlam
    exact measure_mono_null hsub hnull
  have htend_enn : Tendsto (fun m : ℕ ↦ P (A m)) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop hA_meas hA_anti ⟨0, measure_ne_top P _⟩
    rwa [hInter_zero] at ht
  have htend_real : Tendsto (fun m : ℕ ↦ P.real (A m)) atTop (𝓝 0) := by
    have h := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_enn).congr
      (f₂ := fun m : ℕ ↦ P.real (A m)) fun _ ↦ rfl
    simpa only [ENNReal.toReal_zero] using h
  obtain ⟨m, hm⟩ := (htend_real.eventually (gt_mem_nhds hr)).exists
  exact ⟨1 / (m + 1 : ℝ), by positivity, hm⟩

/-- **Proposition 1.5 (`\label{thm:extremeultrasmallworld}`, conditional typical distance in
probability)**: for $\alpha \in (0, 1)$, $\lambda > 0$, $n \varepsilon_n^\alpha \to \lambda$ with
$\varepsilon_n > 0$ eventually, and any $\eta > 0$, the conditional probability that two uniform
random vertices in $\mathcal{C}_{\max}$ have distance $> 3$ converges to $0$ in probability. -/
theorem tendsto_prob_one_sub_largestPairDistLeThreeFrac_ge_zero_of_tendsto {α lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hlam : 0 < lam) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦
        (modelLaw n α (ε n)).real {ω : SampleSpace n | η ≤ 1 - largestPairDistLeThreeFrac ω.2})
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro r hr
  obtain ⟨c, hc_pos, hc_small⟩ :=
    exists_threshold_pppLaw_lt hα₀ hα₁ hlam (show 0 < r / 4 by linarith)
  have h1 : ∀ᶠ n : ℕ in atTop,
      (modelLaw n α (ε n)).real
        {ω : SampleSpace n |
          (weakHubs n α (1 / 4) ω).Nonempty ∧
            ω.2.IsClique (weakHubs n α (1 / 4) ω : Set (Fin n))}ᶜ < r / 4 :=
    (tendsto_probReal_compl_zero_s5
      (Eventually.of_forall fun n ↦ measurableSet_weakHubs_nonempty_isClique n α (1 / 4))
      (tendsto_weakHubs_nonempty_isClique_of_tendsto hα₀
        (by norm_num) (by norm_num) hlam hε_pos hε_lim)).eventually
      (gt_mem_nhds (by linarith))
  have h2 : ∀ᶠ n : ℕ in atTop,
      (modelLaw n α (ε n)).real
        {ω : SampleSpace n | closedWeakHubs n α (1 / 4) ω ⊆ largestComponentFinset ω.2}ᶜ
        < r / 4 :=
    (tendsto_probReal_compl_zero_s5
      (Eventually.of_forall fun n ↦ measurableSet_closedWeakHubs_subset_largest_s5 n α (1 / 4))
      (tendsto_closedWeakHubs_subset_largestComponentFinset_of_tendsto hα₀ hα₁
        (by norm_num) (by norm_num) hlam hε_pos hε_lim)).eventually
      (gt_mem_nhds (by linarith))
  have h3 : ∀ᶠ n : ℕ in atTop,
      (modelLaw n α (ε n)).real
        {ω : SampleSpace n | (η / 2) * c ≤
          |((largestComponentCard ω.2 : ℝ) -
            ((closedWeakHubs n α (1 / 4) ω).card : ℝ)) / (n : ℝ)|} < r / 4 :=
    (tendsto_prob_abs_largestComponent_sub_closedWeakHubs_ge_of_tendsto (δ := 1 / 4)
      hα₀ hα₁ (by norm_num) (by norm_num) hlam hε_pos hε_lim (by positivity)).eventually
      (gt_mem_nhds (by linarith))
  have h4 := tendsto_prob_largestComponentCard_div_le_lt hα₀ hα₁ hlam hε_pos hε_lim
    (show 0 < r / 4 by linarith) hc_small
  filter_upwards [eventually_ge_atTop 1, h1, h2, h3, h4] with n hn hb1 hb2 hb3 hb4
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hcov : {ω : SampleSpace n | η ≤ 1 - largestPairDistLeThreeFrac ω.2} ⊆
      ({ω : SampleSpace n |
          (weakHubs n α (1 / 4) ω).Nonempty ∧
            ω.2.IsClique (weakHubs n α (1 / 4) ω : Set (Fin n))}ᶜ ∪
        {ω : SampleSpace n | closedWeakHubs n α (1 / 4) ω ⊆ largestComponentFinset ω.2}ᶜ) ∪
      ({ω : SampleSpace n | (η / 2) * c ≤
          |((largestComponentCard ω.2 : ℝ) -
            ((closedWeakHubs n α (1 / 4) ω).card : ℝ)) / (n : ℝ)|} ∪
        {ω : SampleSpace n | (largestComponentCard ω.2 : ℝ) / (n : ℝ) ≤ c}) := by
    intro ω hω
    by_cases hwh : (weakHubs n α (1 / 4) ω).Nonempty ∧
        ω.2.IsClique (weakHubs n α (1 / 4) ω : Set (Fin n))
    · by_cases hsub : closedWeakHubs n α (1 / 4) ω ⊆ largestComponentFinset ω.2
      · by_cases hdiff : (η / 2) * c ≤
            |((largestComponentCard ω.2 : ℝ) -
              ((closedWeakHubs n α (1 / 4) ω).card : ℝ)) / (n : ℝ)|
        · exact Or.inr (Or.inl hdiff)
        · by_cases hlc : (largestComponentCard ω.2 : ℝ) / (n : ℝ) ≤ c
          · exact Or.inr (Or.inr hlc)
          · exfalso
            have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
            have hlc_gt : c < (largestComponentCard ω.2 : ℝ) / (n : ℝ) := not_le.mp hlc
            have hlc_pos : 0 < (largestComponentCard ω.2 : ℝ) := by
              have : 0 < (largestComponentCard ω.2 : ℝ) / (n : ℝ) := hc_pos.trans hlc_gt
              exact (div_pos_iff_of_pos_right hn_pos).mp this
            have hcard_le : (closedWeakHubs n α (1 / 4) ω).card ≤ largestComponentCard ω.2 := by
              rw [← card_largestComponentFinset]; exact Finset.card_le_card hsub
            let q : ℝ := ((closedWeakHubs n α (1 / 4) ω).card : ℝ) / (largestComponentCard ω.2 : ℝ)
            have hq0 : 0 ≤ q := by positivity
            have hq1 : q ≤ 1 := (div_le_one hlc_pos).mpr (by exact_mod_cast hcard_le)
            have hsq := closedWeakHubs_sq_div_le_largestPairDistLeThreeFrac hwh hsub
            have h1mq2 : 1 - q ^ 2 ≤ 2 * (1 - q) := by nlinarith
            have h1mq_eq : 1 - q =
                (((largestComponentCard ω.2 : ℝ) -
                  ((closedWeakHubs n α (1 / 4) ω).card : ℝ)) / (n : ℝ)) /
                  ((largestComponentCard ω.2 : ℝ) / (n : ℝ)) := by
              dsimp only [q]; field_simp [hlc_pos.ne', hn_pos.ne']
            have hdiff_lt :
                ((largestComponentCard ω.2 : ℝ) -
                  ((closedWeakHubs n α (1 / 4) ω).card : ℝ)) / (n : ℝ) < (η / 2) * c :=
              (le_abs_self _).trans_lt (not_le.mp hdiff)
            have hdiv_lt : 1 - q < η / 2 := by
              rw [h1mq_eq, div_lt_iff₀ (hc_pos.trans hlc_gt)]
              nlinarith [hc_pos, hlc_gt, hdiff_lt]
            dsimp only [Set.mem_ofPred_eq] at hω
            linarith
      · exact Or.inl (Or.inr hsub)
    · exact Or.inl (Or.inl hwh)
  have hprob_le : (modelLaw n α (ε n)).real
      {ω : SampleSpace n | η ≤ 1 - largestPairDistLeThreeFrac ω.2} ≤
      ((modelLaw n α (ε n)).real
          {ω | (weakHubs n α (1 / 4) ω).Nonempty ∧
            ω.2.IsClique (weakHubs n α (1 / 4) ω : Set (Fin n))}ᶜ +
        (modelLaw n α (ε n)).real
          {ω | closedWeakHubs n α (1 / 4) ω ⊆ largestComponentFinset ω.2}ᶜ) +
      ((modelLaw n α (ε n)).real
          {ω | (η / 2) * c ≤
            |((largestComponentCard ω.2 : ℝ) -
              ((closedWeakHubs n α (1 / 4) ω).card : ℝ)) / (n : ℝ)|} +
        (modelLaw n α (ε n)).real {ω | (largestComponentCard ω.2 : ℝ) / (n : ℝ) ≤ c}) :=
    (measureReal_mono hcov (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _)
        (measureReal_union_le _ _)))
  linarith

/-- **Proposition 1.5 (`\label{thm:extremeultrasmallworld}`, conditional typical distance in
probability)** under canonical scaling $\varepsilon_n = (\lambda / n)^{1 / \alpha}$. -/
theorem tendsto_prob_one_sub_largestPairDistLeThreeFrac_ge_zero {α lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hlam : 0 < lam) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦
        (modelLaw n α (canonicalEps α lam n)).real
          {ω : SampleSpace n | η ≤ 1 - largestPairDistLeThreeFrac ω.2})
      atTop (𝓝 0) :=
  tendsto_prob_one_sub_largestPairDistLeThreeFrac_ge_zero_of_tendsto hα₀ hα₁ hlam
    (eventually_canonicalEps_pos_s5 α hlam) (tendsto_natCast_mul_canonicalEps_s5 hα₀ hlam) hη

/-- **Proposition 1.5 (`\label{thm:extremeultrasmallworld}`, conditional typical distance in
probability)** on `graphLaw`. -/
theorem tendsto_graphLaw_one_sub_largestPairDistLeThreeFrac_ge_zero {α lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hlam : 0 < lam) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦
        (graphLaw n α (canonicalEps α lam n)).real
          {G : SimpleGraph (Fin n) | η ≤ 1 - largestPairDistLeThreeFrac G})
      atTop (𝓝 0) := by
  refine (tendsto_prob_one_sub_largestPairDistLeThreeFrac_ge_zero hα₀ hα₁ hlam hη).congr fun n ↦
    ?_
  rw [graphLaw_def, map_measureReal_apply measurable_snd (Set.toFinite _).measurableSet]; rfl

private lemma tendsto_expectation_zero_of_bound_one_s5 {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {D : ∀ n, Ω n → ℝ}
    (hDm : ∀ n, Measurable (D n)) (hD1 : ∀ n ω, |D n ω| ≤ 1)
    (hDp : ∀ {η : ℝ}, 0 < η → Tendsto (fun n ↦ (μ n).real {ω | η ≤ |D n ω|}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, D n ω ∂μ n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro r hr
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hDp (half_pos hr)) (r / 2) (half_pos hr)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hD_int : Integrable (D n) (μ n) :=
    Integrable.mono' (integrable_const (1 : ℝ)) (hDm n).aestronglyMeasurable
      (ae_of_all _ (hD1 n))
  let B : Set (Ω n) := {ω | r / 2 ≤ |D n ω|}
  have hBm : MeasurableSet B := measurableSet_le measurable_const (hDm n).norm
  have hB_le : (∫ ω in B, |D n ω| ∂μ n) ≤ (μ n).real B :=
    (setIntegral_mono_on hD_int.norm.integrableOn (integrable_const (1 : ℝ)).integrableOn hBm
      fun ω _ ↦ hD1 n ω).trans_eq (by rw [setIntegral_const, smul_eq_mul, mul_one])
  have hBc_le : (∫ ω in Bᶜ, |D n ω| ∂μ n) ≤ r / 2 :=
    (setIntegral_mono_on hD_int.norm.integrableOn (integrable_const (r / 2)).integrableOn
      hBm.compl fun _ hω ↦ le_of_not_ge hω).trans
      (by rw [setIntegral_const, smul_eq_mul]; exact
        (mul_le_mul_of_nonneg_right measureReal_le_one (half_pos hr).le).trans_eq (one_mul _))
  have hB_lt : (μ n).real B < r / 2 := by
    have h := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h
  rw [Real.dist_eq, sub_zero]
  calc |∫ ω, D n ω ∂μ n| ≤ ∫ ω, |D n ω| ∂μ n := abs_integral_le_integral_abs
    _ = (∫ ω in B, |D n ω| ∂μ n) + (∫ ω in Bᶜ, |D n ω| ∂μ n) :=
        (integral_add_compl hBm hD_int.norm).symm
    _ < r := by linarith

private lemma measurableSet_joint_edist_le_three (n : ℕ) :
    MeasurableSet {p : SampleSpace n × (Fin n × Fin n) | p.1.2.edist p.2.1 p.2.2 ≤ 3} := by
  have heq : {p : SampleSpace n × (Fin n × Fin n) | p.1.2.edist p.2.1 p.2.2 ≤ 3} =
      (fun p : SampleSpace n × (Fin n × Fin n) ↦ (p.1.2, p.2)) ⁻¹'
        {q : SimpleGraph (Fin n) × (Fin n × Fin n) | q.1.edist q.2.1 q.2.2 ≤ 3} := rfl
  rw [heq]
  exact (Set.toFinite _).measurableSet.preimage
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

private lemma jointLargestPairLaw_real_edist_le_three_eq {n : ℕ} (hn : 1 ≤ n) (α ε : ℝ) :
    (jointLargestPairLaw hn α ε).real
        {p : SampleSpace n × (Fin n × Fin n) | p.1.2.edist p.2.1 p.2.2 ≤ 3} =
      ∫ ω : SampleSpace n, largestPairDistLeThreeFrac ω.2 ∂modelLaw n α ε := by
  rw [jointLargestPairLaw_def, measureReal_def,
    Measure.compProd_apply (measurableSet_joint_edist_le_three n),
    ← integral_toReal
      (Kernel.measurable_kernel_prodMk_left (measurableSet_joint_edist_le_three n)).aemeasurable
      (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  exact uniformLargestPairMeasure_real_edist_le_three hn ω.2

private lemma jointLargestPairGraphLaw_real_edist_le_three_eq {n : ℕ} (hn : 1 ≤ n) (α ε : ℝ) :
    (jointLargestPairGraphLaw hn α ε).real
        {p : SimpleGraph (Fin n) × (Fin n × Fin n) | p.1.edist p.2.1 p.2.2 ≤ 3} =
      (jointLargestPairLaw hn α ε).real
        {p : SampleSpace n × (Fin n × Fin n) | p.1.2.edist p.2.1 p.2.2 ≤ 3} := by
  have hlhs :
      ∫ a : SimpleGraph (Fin n),
        ((uniformLargestPairGraphKernel hn a)
          (Prod.mk a ⁻¹'
            {p : SimpleGraph (Fin n) × (Fin n × Fin n) | p.1.edist p.2.1 p.2.2 ≤ 3})).toReal
        ∂graphLaw n α ε =
      ∫ a : SimpleGraph (Fin n), largestPairDistLeThreeFrac a ∂graphLaw n α ε :=
    integral_congr_ae (ae_of_all _ fun G ↦ by
      dsimp only
      rw [uniformLargestPairGraphKernel_apply, ← measureReal_def]
      exact uniformLargestPairMeasure_real_edist_le_three hn G)
  rw [jointLargestPairGraphLaw_def, measureReal_def,
    Measure.compProd_apply (Set.toFinite _).measurableSet,
    ← integral_toReal
      (Kernel.measurable_kernel_prodMk_left (Set.toFinite _).measurableSet).aemeasurable
      (ae_of_all _ fun _ ↦ measure_lt_top _ _),
    hlhs, graphLaw_def,
    integral_map measurable_snd.aemeasurable
      (Measurable.of_discrete (f := fun G : SimpleGraph (Fin n) ↦
        largestPairDistLeThreeFrac G)).aestronglyMeasurable,
    jointLargestPairLaw_real_edist_le_three_eq hn α ε]

private lemma tendsto_integral_largestPairDistLeThreeFrac_one_of_tendsto {α lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hlam : 0 < lam) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ ↦ ∫ ω : SampleSpace n, largestPairDistLeThreeFrac ω.2 ∂modelLaw n α (ε n))
      atTop (𝓝 1) := by
  let D : ∀ n : ℕ, SampleSpace n → ℝ := fun n ω ↦ 1 - largestPairDistLeThreeFrac ω.2
  have hDm (n : ℕ) : Measurable (D n) :=
    measurable_const.sub ((Measurable.of_discrete (f := fun G : SimpleGraph (Fin n) ↦
      largestPairDistLeThreeFrac G)).comp measurable_snd)
  have hD1 (n : ℕ) (ω : SampleSpace n) : |D n ω| ≤ 1 := by
    have h0 := largestPairDistLeThreeFrac_nonneg ω.2
    have h1 := largestPairDistLeThreeFrac_le_one ω.2
    rw [abs_le]; constructor <;> linarith
  have hDp : ∀ {η : ℝ}, 0 < η →
      Tendsto (fun n ↦ (modelLaw n α (ε n)).real {ω | η ≤ |D n ω|}) atTop (𝓝 0) := by
    intro η hη
    refine (tendsto_prob_one_sub_largestPairDistLeThreeFrac_ge_zero_of_tendsto
      hα₀ hα₁ hlam hε_pos hε_lim hη).congr fun n ↦ ?_
    congr 1; ext ω; dsimp only [D]
    simp only [Set.mem_ofPred_eq]
    rw [abs_of_nonneg (sub_nonneg.mpr (largestPairDistLeThreeFrac_le_one ω.2))]
  have hzero := tendsto_expectation_zero_of_bound_one_s5 hDm hD1 hDp
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hzero
  rw [sub_zero] at h1
  refine h1.congr fun n ↦ ?_
  have hint : Integrable (fun ω : SampleSpace n ↦ largestPairDistLeThreeFrac ω.2)
      (modelLaw n α (ε n)) :=
    Integrable.mono' (integrable_const (1 : ℝ))
      ((Measurable.of_discrete (f := fun G : SimpleGraph (Fin n) ↦
        largestPairDistLeThreeFrac G)).comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (largestPairDistLeThreeFrac_nonneg ω.2)]
        exact largestPairDistLeThreeFrac_le_one ω.2)
  rw [integral_sub (integrable_const 1) hint, integral_const, probReal_univ, one_smul]
  ring

/-- **Proposition 1.5 (`\label{thm:extremeultrasmallworld}`, joint typical distance in `edist`)**:
for $\alpha \in (0, 1)$, $\lambda > 0$, and $n \varepsilon_n^\alpha \to \lambda$ with
$\varepsilon_n > 0$ eventually, $\mathbb{P}(d(u, v) \le 3) \to 1$ under `jointLargestPairLaw`. -/
theorem tendsto_jointLargestPairLaw_edist_le_three_of_tendsto {α lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hlam : 0 < lam) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam)) :
    Tendsto (fun k : ℕ ↦
        (jointLargestPairLaw (Nat.succ_pos k) α (ε (k + 1))).real
          {p : SampleSpace (k + 1) × (Fin (k + 1) × Fin (k + 1)) | p.1.2.edist p.2.1 p.2.2 ≤ 3})
      atTop (𝓝 1) := by
  have h := (tendsto_integral_largestPairDistLeThreeFrac_one_of_tendsto
    hα₀ hα₁ hlam hε_pos hε_lim).comp (tendsto_add_atTop_nat 1)
  refine h.congr fun k ↦ ?_
  exact (jointLargestPairLaw_real_edist_le_three_eq (Nat.succ_pos k) α (ε (k + 1))).symm

/-- **Proposition 1.5 (`\label{thm:extremeultrasmallworld}`, joint typical distance in `edist`)**
under canonical scaling $\varepsilon_n = (\lambda / n)^{1 / \alpha}$. -/
theorem tendsto_jointLargestPairLaw_edist_le_three {α lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hlam : 0 < lam) :
    Tendsto (fun k : ℕ ↦
        (jointLargestPairLaw (Nat.succ_pos k) α (canonicalEps α lam (k + 1))).real
          {p : SampleSpace (k + 1) × (Fin (k + 1) × Fin (k + 1)) | p.1.2.edist p.2.1 p.2.2 ≤ 3})
      atTop (𝓝 1) :=
  tendsto_jointLargestPairLaw_edist_le_three_of_tendsto hα₀ hα₁ hlam
    (eventually_canonicalEps_pos_s5 α hlam) (tendsto_natCast_mul_canonicalEps_s5 hα₀ hlam)

/-- **Proposition 1.5 (`\label{thm:extremeultrasmallworld}`, joint typical distance in `edist`)**
on `jointLargestPairGraphLaw`. -/
theorem tendsto_jointLargestPairGraphLaw_edist_le_three {α lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hlam : 0 < lam) :
    Tendsto (fun k : ℕ ↦
        (jointLargestPairGraphLaw (Nat.succ_pos k) α (canonicalEps α lam (k + 1))).real
          {p : SimpleGraph (Fin (k + 1)) × (Fin (k + 1) × Fin (k + 1)) |
            p.1.edist p.2.1 p.2.2 ≤ 3})
      atTop (𝓝 1) := by
  refine (tendsto_jointLargestPairLaw_edist_le_three hα₀ hα₁ hlam).congr fun k ↦ ?_
  exact (jointLargestPairGraphLaw_real_edist_le_three_eq
    (Nat.succ_pos k) α (canonicalEps α lam (k + 1))).symm

/-- **Proposition 1.5 (`\label{thm:extremeultrasmallworld}`, guarded `dist ≤ 3` form)**:
joint convergence $\mathbb{P}(\mathrm{Reachable}(u, v) \land d(u, v) \le 3) \to 1$ under
`jointLargestPairLaw`. -/
theorem tendsto_jointLargestPairLaw_dist_le_three_of_tendsto {α lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hlam : 0 < lam) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam)) :
    Tendsto (fun k : ℕ ↦
        (jointLargestPairLaw (Nat.succ_pos k) α (ε (k + 1))).real
          {p : SampleSpace (k + 1) × (Fin (k + 1) × Fin (k + 1)) |
            p.1.2.Reachable p.2.1 p.2.2 ∧ p.1.2.dist p.2.1 p.2.2 ≤ 3})
      atTop (𝓝 1) := by
  refine (tendsto_jointLargestPairLaw_edist_le_three_of_tendsto
    hα₀ hα₁ hlam hε_pos hε_lim).congr fun k ↦ ?_
  congr 1; ext p; exact edist_le_three_iff_reachable_dist_le_three

/-- **Proposition 1.5 (`\label{thm:extremeultrasmallworld}`, guarded `dist ≤ 3` form)** under
canonical scaling $\varepsilon_n = (\lambda / n)^{1 / \alpha}$. -/
theorem tendsto_jointLargestPairLaw_dist_le_three {α lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hlam : 0 < lam) :
    Tendsto (fun k : ℕ ↦
        (jointLargestPairLaw (Nat.succ_pos k) α (canonicalEps α lam (k + 1))).real
          {p : SampleSpace (k + 1) × (Fin (k + 1) × Fin (k + 1)) |
            p.1.2.Reachable p.2.1 p.2.2 ∧ p.1.2.dist p.2.1 p.2.2 ≤ 3})
      atTop (𝓝 1) :=
  tendsto_jointLargestPairLaw_dist_le_three_of_tendsto hα₀ hα₁ hlam
    (eventually_canonicalEps_pos_s5 α hlam) (tendsto_natCast_mul_canonicalEps_s5 hα₀ hlam)

/-- **Proposition 1.5 (`\label{thm:extremeultrasmallworld}`, guarded `dist ≤ 3` form)** on
`jointLargestPairGraphLaw`. -/
theorem tendsto_jointLargestPairGraphLaw_dist_le_three {α lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hlam : 0 < lam) :
    Tendsto (fun k : ℕ ↦
        (jointLargestPairGraphLaw (Nat.succ_pos k) α (canonicalEps α lam (k + 1))).real
          {p : SimpleGraph (Fin (k + 1)) × (Fin (k + 1) × Fin (k + 1)) |
            p.1.Reachable p.2.1 p.2.2 ∧ p.1.dist p.2.1 p.2.2 ≤ 3})
      atTop (𝓝 1) := by
  refine (tendsto_jointLargestPairGraphLaw_edist_le_three hα₀ hα₁ hlam).congr fun k ↦ ?_
  congr 1; ext p; exact edist_le_three_iff_reachable_dist_le_three

/-- **Proposition 1.5 (`\label{thm:extremeultrasmallworld}`, `n : ℕ`-indexed `edist ≤ 3` form)**:
uniform `atTop` formulation over `n : ℕ` (guarded to `0` at `n = 0`). -/
theorem tendsto_if_jointLargestPairLaw_edist_le_three_of_tendsto {α lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hlam : 0 < lam) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ ↦
        if hn : 1 ≤ n then
          (jointLargestPairLaw hn α (ε n)).real
            {p : SampleSpace n × (Fin n × Fin n) | p.1.2.edist p.2.1 p.2.2 ≤ 3}
        else 0)
      atTop (𝓝 1) := by
  refine (tendsto_integral_largestPairDistLeThreeFrac_one_of_tendsto
    hα₀ hα₁ hlam hε_pos hε_lim).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [dite_eq_left hn, jointLargestPairLaw_real_edist_le_three_eq hn α (ε n)]

/-- **Proposition 1.5 (`\label{thm:extremeultrasmallworld}`, `n : ℕ`-indexed `edist ≤ 3` form)**
under canonical scaling $\varepsilon_n = (\lambda / n)^{1 / \alpha}$. -/
theorem tendsto_if_jointLargestPairLaw_edist_le_three {α lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hlam : 0 < lam) :
    Tendsto (fun n : ℕ ↦
        if hn : 1 ≤ n then
          (jointLargestPairLaw hn α (canonicalEps α lam n)).real
            {p : SampleSpace n × (Fin n × Fin n) | p.1.2.edist p.2.1 p.2.2 ≤ 3}
        else 0)
      atTop (𝓝 1) :=
  tendsto_if_jointLargestPairLaw_edist_le_three_of_tendsto hα₀ hα₁ hlam
    (eventually_canonicalEps_pos_s5 α hlam) (tendsto_natCast_mul_canonicalEps_s5 hα₀ hlam)

end Papers.arxiv_2610_29564
