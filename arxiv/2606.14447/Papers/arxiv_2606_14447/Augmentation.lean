module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar, Yusuf Tahir, "Dealing with
   locality in QAOA", arXiv:2606.14447, https://arxiv.org/abs/2606.14447. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14447.Lightcone

import Mathlib.Tactic.Ring

/-!
# Diameter-Reducing Graph Augmentation and Root-Centered Construction

This module formalizes Section 5.2 and Appendices B–D of Mithilesh Kumar and Yusuf Tahir,
*"Dealing with locality in QAOA"* (`arXiv:2606.14447`, `main.tex:863-926, 1283-1392`):
the generic diameter-reducing augmentation problem `𝒜_D(G)` and `α_D(G)`, its exact optimality
characterization for depth-`p` locality reduction, tradeoff monotonicity in the target diameter
`D`, the root-eccentricity diameter criterion, and the polynomial-time root-centered augmentation
upper bound `α_{2p}(G) ≤ |V| - max_{r ∈ V} |N_p^G(r)|`.

All diameters and graph distances are stated in `ℕ∞` via `SimpleGraph.ediam` and
`SimpleGraph.edist` so disconnected graphs have infinite diameter `⊤` (no totalized-zero
artifacts).

## Main definitions

* `feasibleAugmentations`: `𝒜_D(G) = {F : Disjoint G F ∧ (G ⊔ F).ediam ≤ D}` (`main.tex:866-870`).
* `diamReductionNum`: `α_D(G) = min_{F ∈ 𝒜_D(G)} |E(F)|` (`main.tex:873-876`).
* `IsOptimalAugmentation`: optimal diameter-`D` augmentation `F_D^\star` (`main.tex:877`).
* `rootCenteredAugmentation`: root-centered shortcut graph `F_r^{(p)}` (`main.tex:1364-1370`).

## Main results

* `feasibleAugmentations_nonempty`, `exists_isOptimalAugmentation`: existence of optimal
  diameter-`D` augmentations for every `D ≥ 1` (`main.tex:879`).
* `optimal_augmentation_depth_p_locality`: Theorem (Optimal augmentation for depth-`p` locality
  reduction, `main.tex:917-926, 1348-1354`).
* `feasibleAugmentations_mono`, `diamReductionNum_anti`, `diamReductionNum_eq_zero_of_ediam_le`:
  Proposition (Tradeoff monotonicity of optimal augmentation size, `main.tex:1283-1311`).
* `ediam_le_two_mul_of_root_eccent`: Root criterion (`main.tex:1392`).
* `rootCenteredAugmentation_mem_feasible`, `card_graphEdgeFinset_rootCenteredAugmentation`,
  `diamReductionNum_le_rootCentered`, `root_centered_augmentation_bound`:
  Proposition (Polynomial-time root-centered augmentation, `main.tex:1321-1342, 1361-1378`).
-/

public section

noncomputable section

open Finset Matrix SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2606_14447

section FeasibleAugmentations

variable {V : Type*}

/-- Feasible diameter-`D` augmentation family (Definition, `main.tex:863-870`):
`𝒜_D(G) = {F disjoint from G : ediam(G ⊔ F) ≤ D}`. -/
def feasibleAugmentations (G : SimpleGraph V) (D : ℕ) : Set (SimpleGraph V) :=
  { F : SimpleGraph V | Disjoint G F ∧ (G ⊔ F).ediam ≤ (D : ℕ∞) }

/-- Membership characterization of `feasibleAugmentations`. -/
theorem mem_feasibleAugmentations {G F : SimpleGraph V} {D : ℕ} :
    F ∈ feasibleAugmentations G D ↔ Disjoint G F ∧ (G ⊔ F).ediam ≤ (D : ℕ∞) := by rfl

/-- The complete graph `⊤ : SimpleGraph V` has extended diameter at most `1`. -/
theorem ediam_top_le_one : (⊤ : SimpleGraph V).ediam ≤ 1 := by
  classical
  rw [SimpleGraph.ediam_le_iff]
  intro u v
  by_cases huv : u = v
  · subst huv; simp
  · have hadj : (⊤ : SimpleGraph V).Adj u v := huv
    rw [SimpleGraph.edist_eq_one_iff_adj.2 hadj]

/-- The complement graph `Gᶜ` belongs to `𝒜_D(G)` for every target diameter `D ≥ 1`
(`main.tex:879`). -/
theorem compl_mem_feasibleAugmentations (G : SimpleGraph V) {D : ℕ} (hD : 1 ≤ D) :
    Gᶜ ∈ feasibleAugmentations G D := by
  refine ⟨disjoint_compl_right, ?_⟩
  rw [sup_compl_eq_top]
  exact ediam_top_le_one.trans (by exact_mod_cast hD)

/-- For every target diameter `D ≥ 1`, the feasible set `𝒜_D(G)` is nonempty (`main.tex:879`). -/
theorem feasibleAugmentations_nonempty (G : SimpleGraph V) {D : ℕ} (hD : 1 ≤ D) :
    (feasibleAugmentations G D).Nonempty :=
  ⟨Gᶜ, compl_mem_feasibleAugmentations G hD⟩

/-- Feasible augmentation sets are nested in the target diameter (`main.tex:1290`). -/
theorem feasibleAugmentations_mono (G : SimpleGraph V) {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂) :
    feasibleAugmentations G D₁ ⊆ feasibleAugmentations G D₂ := by
  intro F hF
  exact ⟨hF.1, hF.2.trans (by exact_mod_cast hD)⟩

/-- **Root criterion** (`main.tex:1392`): if every vertex of `H` lies at distance at most `p` from
a root vertex `r`, then `ediam(H) ≤ 2p`. -/
theorem ediam_le_two_mul_of_root_eccent (H : SimpleGraph V) (r : V) (p : ℕ)
    (hr : ∀ v : V, H.edist v r ≤ (p : ℕ∞)) :
    H.ediam ≤ ((2 * p : ℕ) : ℕ∞) := by
  rw [SimpleGraph.ediam_le_iff]
  intro u v
  calc
    H.edist u v ≤ H.edist u r + H.edist r v := SimpleGraph.edist_triangle
    _ = H.edist u r + H.edist v r := by rw [SimpleGraph.edist_comm (u := r) (v := v)]
    _ ≤ (p : ℕ∞) + (p : ℕ∞) := add_le_add (hr u) (hr v)
    _ = ((2 * p : ℕ) : ℕ∞) := by norm_cast; ring

/-- The root-centered augmentation graph `F_r^{(p)}` (`main.tex:1364-1370`):
connects the root `r` to every vertex `v` at distance strictly greater than `p` from `r` in `G`. -/
def rootCenteredAugmentation (G : SimpleGraph V) (p : ℕ) (r : V) : SimpleGraph V where
  Adj u v := (u = r ∧ (p : ℕ∞) < G.edist r v) ∨ (v = r ∧ (p : ℕ∞) < G.edist r u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩
    · simp at hlt
    · simp at hlt⟩

/-- For `p ≥ 1`, `F_r^{(p)}` is edge-disjoint from `G`. -/
theorem disjoint_rootCenteredAugmentation (G : SimpleGraph V) {p : ℕ} (hp : 1 ≤ p) (r : V) :
    Disjoint G (rootCenteredAugmentation G p r) := by
  rw [disjoint_iff]
  ext u v
  simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
  intro hG hF
  rcases hF with ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩
  · have h1 : G.edist u v = 1 := SimpleGraph.edist_eq_one_iff_adj.2 hG
    rw [h1] at hlt
    exact not_le_of_gt hlt (by exact_mod_cast hp)
  · have h1 : G.edist v u = 1 := SimpleGraph.edist_eq_one_iff_adj.2 hG.symm
    rw [h1] at hlt
    exact not_le_of_gt hlt (by exact_mod_cast hp)

/-- For `p ≥ 1`, the augmented graph `G ⊔ F_r^{(p)}` has extended diameter at most `2p`
(`main.tex:1324-1337, 1375`). -/
theorem ediam_sup_rootCenteredAugmentation_le (G : SimpleGraph V) {p : ℕ} (hp : 1 ≤ p) (r : V) :
    (G ⊔ rootCenteredAugmentation G p r).ediam ≤ ((2 * p : ℕ) : ℕ∞) := by
  refine ediam_le_two_mul_of_root_eccent (G ⊔ rootCenteredAugmentation G p r) r p fun v ↦ ?_
  rw [SimpleGraph.edist_comm]
  by_cases hle : G.edist r v ≤ (p : ℕ∞)
  · exact (SimpleGraph.edist_anti (le_sup_left : G ≤ G ⊔ rootCenteredAugmentation G p r)).trans hle
  · have hlt : (p : ℕ∞) < G.edist r v := lt_of_not_ge hle
    have hadj : (G ⊔ rootCenteredAugmentation G p r).Adj r v := Or.inr (Or.inl ⟨rfl, hlt⟩)
    rw [SimpleGraph.edist_eq_one_iff_adj.2 hadj]
    exact_mod_cast hp

/-- For `p ≥ 1`, `F_r^{(p)} ∈ 𝒜_{2p}(G)`. -/
theorem rootCenteredAugmentation_mem_feasible (G : SimpleGraph V) {p : ℕ} (hp : 1 ≤ p) (r : V) :
    rootCenteredAugmentation G p r ∈ feasibleAugmentations G (2 * p) :=
  ⟨disjoint_rootCenteredAugmentation G hp r, ediam_sup_rootCenteredAugmentation_le G hp r⟩

end FeasibleAugmentations

section DiameterReductionNumber

variable {V : Type*} [Fintype V]

/-- The diameter-reduction number `α_D(G) := min_{F ∈ 𝒜_D(G)} |E(F)|`
(Definition, `main.tex:871-876`). -/
def diamReductionNum (G : SimpleGraph V) (D : ℕ) : ℕ :=
  sInf ((fun F : SimpleGraph V ↦ (graphEdgeFinset F).card) '' feasibleAugmentations G D)

/-- Predicate that `F` is an optimal diameter-`D` augmentation of `G`
(Definition, `main.tex:877`). -/
def IsOptimalAugmentation (G : SimpleGraph V) (D : ℕ) (F : SimpleGraph V) : Prop :=
  F ∈ feasibleAugmentations G D ∧ (graphEdgeFinset F).card = diamReductionNum G D

/-- Characterization of `IsOptimalAugmentation`. -/
theorem isOptimalAugmentation_iff {G F : SimpleGraph V} {D : ℕ} :
    IsOptimalAugmentation G D F ↔
      F ∈ feasibleAugmentations G D ∧ (graphEdgeFinset F).card = diamReductionNum G D := by
  rfl

/-- Every feasible augmentation has edge count at least `α_D(G)`. -/
theorem diamReductionNum_le_of_mem {G F : SimpleGraph V} {D : ℕ}
    (hF : F ∈ feasibleAugmentations G D) :
    diamReductionNum G D ≤ (graphEdgeFinset F).card :=
  Nat.sInf_le ⟨F, hF, rfl⟩

/-- No graph with strictly fewer than `α_D(G)` edges can belong to `𝒜_D(G)`. -/
theorem not_mem_feasibleAugmentations_of_card_lt {G F : SimpleGraph V} {D : ℕ}
    (hcard : (graphEdgeFinset F).card < diamReductionNum G D) :
    F ∉ feasibleAugmentations G D :=
  fun hmem ↦ not_le_of_gt hcard (diamReductionNum_le_of_mem hmem)

/-- Existence of an optimal diameter-`D` augmentation for every `D ≥ 1` (`main.tex:879`). -/
theorem exists_isOptimalAugmentation (G : SimpleGraph V) {D : ℕ} (hD : 1 ≤ D) :
    ∃ F : SimpleGraph V, IsOptimalAugmentation G D F := by
  have hne : ((fun F : SimpleGraph V ↦ (graphEdgeFinset F).card) ''
      feasibleAugmentations G D).Nonempty :=
    (feasibleAugmentations_nonempty G hD).image _
  obtain ⟨F, hF, hcard⟩ := Nat.sInf_mem hne
  exact ⟨F, hF, hcard⟩

/-- **Proposition (Tradeoff monotonicity of optimal augmentation size)** (`main.tex:1283-1311`):
for `1 ≤ D₁ ≤ D₂`, `α_{D₂}(G) ≤ α_{D₁}(G)`. -/
theorem diamReductionNum_anti (G : SimpleGraph V) {D₁ D₂ : ℕ} (h1 : 1 ≤ D₁) (h12 : D₁ ≤ D₂) :
    diamReductionNum G D₂ ≤ diamReductionNum G D₁ := by
  obtain ⟨F₁, hF₁, hcard₁⟩ := exists_isOptimalAugmentation G h1
  rw [← hcard₁]
  exact diamReductionNum_le_of_mem (feasibleAugmentations_mono G h12 hF₁)

/-- If `ediam(G) ≤ D`, then the empty augmentation `⊥` is feasible and `α_D(G) = 0`
(`main.tex:1294-1299`). -/
theorem diamReductionNum_eq_zero_of_ediam_le (G : SimpleGraph V) {D : ℕ}
    (hdiam : G.ediam ≤ (D : ℕ∞)) :
    diamReductionNum G D = 0 := by
  have hbot_mem : (⊥ : SimpleGraph V) ∈ feasibleAugmentations G D := by
    refine ⟨disjoint_bot_right, ?_⟩
    simpa using hdiam
  have hcard0 : (graphEdgeFinset (⊥ : SimpleGraph V)).card = 0 := by
    have hempty : graphEdgeFinset (⊥ : SimpleGraph V) = ∅ := by
      ext e; simp [mem_graphEdgeFinset]
    simp [hempty]
  exact Nat.eq_zero_of_le_zero (hcard0 ▸ diamReductionNum_le_of_mem hbot_mem)

/-- Exact edge count of `F_r^{(p)}` (`main.tex:1339, 1376`):
`|E(F_r^{(p)})| = |V| - |N_p^G(r)|`. -/
theorem card_graphEdgeFinset_rootCenteredAugmentation (G : SimpleGraph V) (p : ℕ) (r : V) :
    (graphEdgeFinset (rootCenteredAugmentation G p r)).card =
      Fintype.card V - (graphBall G r p).card := by
  classical
  let S : Finset V := Finset.univ \ graphBall G r p
  have himg : S.image (fun v ↦ (s(r, v) : Sym2 V)) =
      graphEdgeFinset (rootCenteredAugmentation G p r) := by
    ext e
    simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_graphBall,
      not_le, mem_graphEdgeFinset, S]
    constructor
    · rintro ⟨v, hlt, rfl⟩
      rw [SimpleGraph.edist_comm] at hlt
      exact Or.inl ⟨rfl, hlt⟩
    · intro he
      induction e using Sym2.ind with
      | _ a b =>
        rcases he with ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩
        · rw [SimpleGraph.edist_comm] at hlt
          exact ⟨b, hlt, rfl⟩
        · rw [SimpleGraph.edist_comm] at hlt
          exact ⟨a, hlt, Sym2.eq_swap⟩
  have hinj : Set.InjOn (fun v : V ↦ (s(r, v) : Sym2 V)) S := by
    intro v₁ hv₁ v₂ hv₂ heq
    have hv₁_ne : v₁ ≠ r := by
      intro h
      subst h
      simp [S, mem_graphBall] at hv₁
    have heq' : (s(r, v₁) : Sym2 V) = s(r, v₂) := heq
    have hmem : v₁ ∈ (s(r, v₂) : Sym2 V) := heq' ▸ (by simp)
    simp only [Sym2.mem_iff] at hmem
    exact hmem.resolve_left hv₁_ne
  rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ]

/-- For every root `r ∈ V` and `p ≥ 1`, `α_{2p}(G) ≤ |V| - |N_p^G(r)|`. -/
theorem diamReductionNum_le_rootCentered (G : SimpleGraph V) {p : ℕ} (hp : 1 ≤ p) (r : V) :
    diamReductionNum G (2 * p) ≤ Fintype.card V - (graphBall G r p).card := by
  rw [← card_graphEdgeFinset_rootCenteredAugmentation G p r]
  exact diamReductionNum_le_of_mem (rootCenteredAugmentation_mem_feasible G hp r)

/-- **Proposition (Polynomial-time root-centered augmentation)** (`main.tex:1321-1342, 1361-1378`):
for any nonempty finite graph `G` and depth `p ≥ 1`, there exists a root `r^\star ∈ V` maximizing
`|N_p^G(r)|` such that `F_{r^\star}^{(p)} ∈ 𝒜_{2p}(G)`,
`|E(F_{r^\star}^{(p)})| = |V| - |N_p^G(r^\star)|`, and
`α_{2p}(G) ≤ |V| - |N_p^G(r^\star)|`. -/
theorem root_centered_augmentation_bound (G : SimpleGraph V) [Nonempty V] {p : ℕ} (hp : 1 ≤ p) :
    ∃ r_star : V,
      (∀ r : V, (graphBall G r p).card ≤ (graphBall G r_star p).card) ∧
      rootCenteredAugmentation G p r_star ∈ feasibleAugmentations G (2 * p) ∧
      (graphEdgeFinset (rootCenteredAugmentation G p r_star)).card =
        Fintype.card V - (graphBall G r_star p).card ∧
      diamReductionNum G (2 * p) ≤ Fintype.card V - (graphBall G r_star p).card := by
  obtain ⟨r_star, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset V) (fun r ↦ (graphBall G r p).card)
      Finset.univ_nonempty
  exact ⟨r_star, fun r ↦ hmax r (Finset.mem_univ r),
    rootCenteredAugmentation_mem_feasible G hp r_star,
    card_graphEdgeFinset_rootCenteredAugmentation G p r_star,
    diamReductionNum_le_rootCentered G hp r_star⟩

end DiameterReductionNumber

section OptimalAugmentationLocality

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Theorem (Optimal augmentation for depth-`p` locality reduction)**
(`main.tex:917-926`, proof `main.tex:1348-1354`):
for any optimal diameter-`2p` augmentation `F_p^\star` of `G`:
1. `ediam(G ⊔ F_p^\star) ≤ 2p`, so every nonempty `S ⊆ V` has full admissible lightcone
   `N_{2p}^{int}(S) = V`.
2. Every disjoint `F` with `|E(F)| < α_{2p}(G)` satisfies `ediam(G ⊔ F) > 2p`, and hence there
   exist vertices `u, v ∈ V` such that every depth-`p` transport-augmented QAOA circuit on
   `(G, F)` obeys `[U_p† O_u U_p, O_v] = 0` for all single-site operators `O_u, O_v`. -/
theorem optimal_augmentation_depth_p_locality (G : SimpleGraph V) (p : ℕ)
    {F_star : SimpleGraph V} (hopt : IsOptimalAugmentation G (2 * p) F_star) :
    ((G ⊔ F_star).ediam ≤ ((2 * p : ℕ) : ℕ∞) ∧
      ∀ {S : Finset V}, S.Nonempty → graphNeighborhood (G ⊔ F_star) (2 * p) S = Finset.univ) ∧
    (∀ F : SimpleGraph V, Disjoint G F → (graphEdgeFinset F).card < diamReductionNum G (2 * p) →
      ((2 * p : ℕ) : ℕ∞) < (G ⊔ F).ediam ∧
      ∃ u v : V, ∀ (γ : Fin p → ℝ) (β : Fin p → XXMixerParams V) (O_u O_v : QubitOp V),
        SupportedOn {u} O_u → SupportedOn {v} O_v →
        commutator ((xxQAOAUnitary G F p γ β)ᴴ * O_u * xxQAOAUnitary G F p γ β) O_v = 0) := by
  refine ⟨⟨hopt.1.2, fun hS ↦ full_lightcone_criterion hopt.1.2 hS⟩, ?_⟩
  intro F hdisj hcard
  have hnot : F ∉ feasibleAugmentations G (2 * p) :=
    not_mem_feasibleAugmentations_of_card_lt hcard
  have hdiam : ((2 * p : ℕ) : ℕ∞) < (G ⊔ F).ediam := by
    by_contra hle
    exact hnot ⟨hdisj, not_lt.1 hle⟩
  exact ⟨hdiam, necessary_depth_for_nontrivial_influence G F p hdiam⟩

end OptimalAugmentationLocality

end Papers.arxiv_2606_14447
