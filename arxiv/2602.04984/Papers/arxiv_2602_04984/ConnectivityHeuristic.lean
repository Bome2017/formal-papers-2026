module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciccarelli, Fabio Furini, Christopher
   Hojny, Marco Lübbecke, "Branch-and-price strikes back for the k-vertex cut problem",
   arXiv:2602.04984, https://arxiv.org/abs/2602.04984v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Combinatorics.Network.MixedCapacity
public import Papers.arxiv_2602_04984.MasterProblem

import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic.Linarith

/-!
# Connectivity Cuts and Iterative Disconnection Heuristic for the $k$-VCP

Formalizes Section 3.3 (`\label{sec:furtherEnhancements}`, `\eqref{eq:connectivity_cut}`) and
Appendix C (`\label{sec:heur}`, Algorithm 1 `\label{alg:heur}`) of Ciccarelli, Furini, Hojny,
and Lübbecke (`arXiv:2602.04984v2`):

## Main declarations

- **Component disconnection and vertex-capacitated flow (`\eqref{eq:connectivity_cut}`):**
  `IsComponentDisconnectingSet`, `xi`, `UndirQuiver`, `vertexSepWeight_eq_maxFlow`,
  `xi_eq_min_vertexSep`, `connectivity_cut_valid_of_lt`, `zigBaseStarEqVertex_connectivity_cut`,
  and `zigBaseStarBinary_connectivity_cut`.
- **Iterative Disconnection Heuristic:** `reachStep`, `compReachableSet`,
  `compReachable`, `compComponents`, `compIsClique`, `compIsComponentDisconnectingSet`,
  `compSubgraphDisconnectingSets`, `compMinDisconnectingSet`, `compComponentXi`,
  `compComponentXi_eq_xi`, `idhAux`, `idh`, `idhAux_sound`, `idh_sound`, `idhAux_none_spec`,
  `idh_none_spec`, and `no_isKVertexCut_of_all_cliques`.

## Source correspondence

- Section 3.3, Equation `\eqref{eq:connectivity_cut}`.
- Appendix C, Algorithm 1.

## Formalization Notes

The connectivity cut `∑ v, c_v x_v ≥ Ξ(G, c)` requires `c(G) < k` (`remainingComponents G ∅ < k`),
enforced in the authors' computational preprocessing (Appendix E, line 3348); when `c(G) ≥ k`,
`V₀ = ∅` is an optimal `k`-vertex cut of cost `0` while `Ξ(G, c) > 0` on non-clique components.
See `Counterexamples.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2602_04984

open scoped BigOperators

section ConnectivityCut

/-- `D` disconnects some connected component of `G` if two vertices reachable in `G` remain
outside `D` yet become unreachable in `G[V \ D]`. -/
def IsComponentDisconnectingSet {V : Type*} (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∃ (u : V) (hu : u ∉ D) (v : V) (hv : v ∉ D),
    G.Reachable u v ∧ ¬ (remainingGraph G D).Reachable ⟨u, hu⟩ ⟨v, hv⟩

lemma isComponentDisconnectingSet_def {V : Type*} (G : SimpleGraph V) (D : Finset V) :
    IsComponentDisconnectingSet G D =
      (∃ (u : V) (hu : u ∉ D) (v : V) (hv : v ∉ D),
        G.Reachable u v ∧ ¬ (remainingGraph G D).Reachable ⟨u, hu⟩ ⟨v, hv⟩) := (rfl)

@[simp, grind =]
lemma isComponentDisconnectingSet_iff {V : Type*} {G : SimpleGraph V} {D : Finset V} :
    IsComponentDisconnectingSet G D ↔
      ∃ (u : V) (hu : u ∉ D) (v : V) (hv : v ∉ D),
        G.Reachable u v ∧ ¬ (remainingGraph G D).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := Iff.rfl

/-- Minimum cost `Ξ(G, c)` of a component-disconnecting vertex set of `G`. -/
noncomputable def xi {V : Type*} (G : SimpleGraph V) (c : V → ℝ) : ℝ :=
  sInf (cutCost c '' {D : Finset V | IsComponentDisconnectingSet G D})

lemma xi_def {V : Type*} (G : SimpleGraph V) (c : V → ℝ) :
    xi G c = sInf (cutCost c '' {D : Finset V | IsComponentDisconnectingSet G D}) := (rfl)

lemma xi_le_cutCost_of_nonneg {V : Type*} {G : SimpleGraph V} {c : V → ℝ}
    (hc : ∀ v : V, 0 ≤ c v) {D : Finset V} (hD : IsComponentDisconnectingSet G D) :
    xi G c ≤ cutCost c D := by
  rw [xi_def]; refine csInf_le ⟨0, fun _ ⟨D', _, hEq⟩ ↦ ?_⟩ ⟨D, hD, rfl⟩
  exact hEq ▸ Finset.sum_nonneg fun v _ ↦ hc v

/-- Quiver whose arrows from `u` to `v` witness `G.Adj u v`. -/
@[expose] def UndirQuiver {V : Type*} (G : SimpleGraph V) (u v : V) : Type := PLift (G.Adj u v)

lemma undirQuiver_def {V : Type*} (G : SimpleGraph V) (u v : V) :
    UndirQuiver G u v = PLift (G.Adj u v) := (rfl)

@[simp, grind =]
lemma undirQuiver_iff {V : Type*} {G : SimpleGraph V} {u v : V} :
    Nonempty (UndirQuiver G u v) ↔ G.Adj u v := ⟨fun ⟨h⟩ ↦ h.down, fun h ↦ ⟨⟨h⟩⟩⟩

/-- `Fintype` instance on `UndirQuiver G u v`. -/
instance instFintypeUndirQuiver {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) : Fintype (UndirQuiver G u v) :=
  if h : G.Adj u v then { elems := {⟨h⟩}, complete := fun ⟨_⟩ ↦ Finset.mem_singleton.mpr rfl }
  else { elems := ∅, complete := fun ⟨a⟩ ↦ (h a).elim }

private lemma reachableAvoiding_of_remainingWalk {V : Type*} {G : SimpleGraph V} {D : Finset V}
    {a b : ↑((D : Set V)ᶜ)} (w : (remainingGraph G D).Walk a b) :
    TauCeti.ReachableAvoiding (UndirQuiver G) (D : Set V) a.1 b.1 := by
  induction w with
  | @nil u => exact .refl u.2
  | @cons x y _ hadj _ ih => exact ((TauCeti.ReachableAvoiding.refl x.2).tail ⟨hadj⟩ y.2).trans ih

lemma reachableAvoiding_undirQuiver_iff {V : Type*} {G : SimpleGraph V} {D : Finset V}
    {u v : V} : TauCeti.ReachableAvoiding (UndirQuiver G) (D : Set V) u v ↔
      ∃ (hu : u ∉ D) (hv : v ∉ D), (remainingGraph G D).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _, ⟨w⟩⟩ ↦ reachableAvoiding_of_remainingWalk w⟩
  rw [TauCeti.reachableAvoiding_def] at h; obtain ⟨p, hp⟩ := h
  induction p with
  | nil => exact ⟨hp u (by simp [TauCeti.ArrowWalk.vertices]),
      hp u (by simp [TauCeti.ArrowWalk.vertices]), .refl _⟩
  | @cons y z _ e ih =>
    obtain ⟨hu, _, hreach⟩ := ih fun w hw ↦ hp w (by simp [hw])
    exact ⟨hu, hp z (by simp), hreach.trans (SimpleGraph.Adj.reachable e.down)⟩

lemma isComponentDisconnectingSet_iff_reachableAvoiding {V : Type*} {G : SimpleGraph V}
    {D : Finset V} : IsComponentDisconnectingSet G D ↔
      ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ G.Reachable u v ∧ u ∉ D ∧ v ∉ D ∧
        ¬ TauCeti.ReachableAvoiding (UndirQuiver G) (D : Set V) u v := by
  rw [isComponentDisconnectingSet_iff]
  refine ⟨fun ⟨u, hu, v, hv, hr, hnr⟩ ↦ ⟨u, v, fun h ↦ hnr (by subst h; exact .refl _),
      fun h ↦ hnr
        (SimpleGraph.Adj.reachable (show (remainingGraph G D).Adj ⟨u, hu⟩ ⟨v, hv⟩ from h)),
      hr, hu, hv, fun h ↦ let ⟨_, _, hr'⟩ := reachableAvoiding_undirQuiver_iff.mp h; hnr hr'⟩,
    fun ⟨u, v, _, _, hr, hu, hv, hnr⟩ ↦
      ⟨u, hu, v, hv, hr, fun h ↦ hnr (reachableAvoiding_undirQuiver_iff.mpr ⟨hu, hv, h⟩)⟩⟩

/-- **Vertex-capacitated flow characterization:** for distinct
non-adjacent `u, v : V` and `c ≥ 0`, setting arrow capacity `bigM := 1 + ∑ x, c x` yields a maximum
vertex-capacitated `u`–`v` flow whose value equals the minimum `cutCost c` of a `u`–`v` vertex
separator. -/
theorem vertexSepWeight_eq_maxFlow {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℝ) (hc : ∀ v : V, 0 ≤ c v)
    {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    let cap : TauCeti.Assignment (UndirQuiver G) ℝ := fun _ _ _ ↦ 1 + ∑ x : V, c x
    ∃ (f : TauCeti.Flow cap u v) (X : Finset V),
      f.RespectsVertexCapacity c ∧ u ∉ X ∧ v ∉ X ∧
      ¬ TauCeti.ReachableAvoiding (UndirQuiver G) (X : Set V) u v ∧ f.val = cutCost c X ∧
      (∀ g : TauCeti.Flow cap u v, g.RespectsVertexCapacity c → g.val ≤ f.val) ∧
      (∀ D : Finset V, u ∉ D → v ∉ D →
        ¬ TauCeti.ReachableAvoiding (UndirQuiver G) (D : Set V) u v →
        cutCost c X ≤ cutCost c D) := by
  classical
  intro cap
  have hsum_nn : 0 ≤ ∑ x : V, c x := Finset.sum_nonneg fun x _ ↦ hc x
  have hcap_nn : 0 ≤ cap := fun _ _ _ ↦ by dsimp [cap]; linarith
  obtain ⟨f, hf, X, F, hsep, hval⟩ := TauCeti.Flow.exists_respectsVertexCapacity_val_eq
    (Q := UndirQuiver G) (cap := cap) (c := c) huv hcap_nn fun w _ _ ↦ hc w
  have hF_empty : F = ∅ := by
    by_contra hFne; obtain ⟨a, haF⟩ := Finset.nonempty_iff_ne_empty.mpr hFne
    have hF_ge : 1 + ∑ x : V, c x ≤ ∑ b ∈ F, cap b.2.2 := by
      simpa [cap] using Finset.single_le_sum (f := fun b : Σ x y, UndirQuiver G x y ↦ cap b.2.2)
        (fun b _ ↦ hcap_nn _ _ b.2.2) haF
    have hX_nn : 0 ≤ ∑ x ∈ X, c x := Finset.sum_nonneg fun x _ ↦ hc x
    let X₀ : Finset V := (Finset.univ.erase u).erase v
    have hnr : ¬ TauCeti.ReachableAvoiding (UndirQuiver G) (X₀ : Set V) u v := fun h ↦ by
      obtain ⟨p, hp⟩ := TauCeti.reachableAvoiding_def.mp h
      obtain ⟨w, hwp, hwu, hwv⟩ :=
        TauCeti.ArrowWalk.exists_mem_vertices_ne_ne huv ⟨fun e ↦ hnadj e.down⟩ p
      exact hp w hwp (Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩⟩)
    have hf_le := hf.val_le (TauCeti.isMixedSeparator_empty_iff.mpr
      ⟨fun hu ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1 rfl,
       fun hv ↦ (Finset.mem_erase.mp hv).1 rfl, hnr⟩)
    simp only [Finset.sum_empty, add_zero] at hf_le
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X₀) fun x _ _ ↦ hc x
    linarith
  subst hF_empty; rw [TauCeti.isMixedSeparator_empty_iff] at hsep
  simp only [Finset.sum_empty, add_zero] at hval
  refine ⟨f, X, hf, hsep.1, hsep.2.1, hsep.2.2, hval.trans (cutCost_def c X).symm,
    fun g hg ↦ by simpa [hval] using hg.val_le (TauCeti.isMixedSeparator_empty_iff.mpr hsep),
    fun D huD hvD hnrD ↦ ?_⟩
  have hle := hf.val_le (TauCeti.isMixedSeparator_empty_iff.mpr ⟨huD, hvD, hnrD⟩)
  simp only [Finset.sum_empty, add_zero] at hle; rw [cutCost_def, cutCost_def]; linarith

/-- Whenever `c ≥ 0` and `G` admits a component-disconnecting set, `xi G c` is attained and equals
the minimum of optimal vertex-capacitated `u`–`v` flow values over reachable non-adjacent pairs. -/
theorem xi_eq_min_vertexSep {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℝ) (hc : ∀ v : V, 0 ≤ c v)
    (hnon : ∃ D : Finset V, IsComponentDisconnectingSet G D) :
    let cap : TauCeti.Assignment (UndirQuiver G) ℝ := fun _ _ _ ↦ 1 + ∑ x : V, c x
    (∃ D : Finset V, IsComponentDisconnectingSet G D ∧ cutCost c D = xi G c) ∧
    ∃ (u v : V) (f : TauCeti.Flow cap u v),
      u ≠ v ∧ ¬ G.Adj u v ∧ G.Reachable u v ∧ f.RespectsVertexCapacity c ∧
      (∀ g : TauCeti.Flow cap u v, g.RespectsVertexCapacity c → g.val ≤ f.val) ∧
      f.val = xi G c ∧
      ∀ (u' v' : V) (f' : TauCeti.Flow cap u' v'),
        u' ≠ v' → ¬ G.Adj u' v' → G.Reachable u' v' → f'.RespectsVertexCapacity c →
        (∀ g : TauCeti.Flow cap u' v', g.RespectsVertexCapacity c → g.val ≤ f'.val) →
        xi G c ≤ f'.val := by
  classical
  intro cap
  obtain ⟨D₀, hD₀mem, hD₀min⟩ := (Finset.univ.filter fun D : Finset V ↦
    IsComponentDisconnectingSet G D).exists_min_image (cutCost c)
    (let ⟨D, hD⟩ := hnon; ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD⟩⟩)
  have hD₀ : IsComponentDisconnectingSet G D₀ := (Finset.mem_filter.mp hD₀mem).2
  have hD₀_eq : cutCost c D₀ = xi G c := le_antisymm
    (by rw [xi_def]; exact le_csInf ⟨cutCost c D₀, ⟨D₀, hD₀, rfl⟩⟩ fun _ ⟨D, hD, hEq⟩ ↦
      hEq ▸ hD₀min D (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD⟩))
    (xi_le_cutCost_of_nonneg hc hD₀)
  obtain ⟨u, v, huv, hnadj, hreach, huD₀, hvD₀, hnrD₀⟩ :=
    isComponentDisconnectingSet_iff_reachableAvoiding.mp hD₀
  obtain ⟨f, X, hf, huX, hvX, hnrX, hvalX, hfmax, hXmin⟩ :=
    vertexSepWeight_eq_maxFlow G c hc huv hnadj
  have hval_eq : f.val = xi G c := le_antisymm
    (hvalX ▸ (hXmin D₀ huD₀ hvD₀ hnrD₀).trans_eq hD₀_eq)
    (hvalX ▸ xi_le_cutCost_of_nonneg hc (isComponentDisconnectingSet_iff_reachableAvoiding.mpr
      ⟨u, v, huv, hnadj, hreach, huX, hvX, hnrX⟩))
  refine ⟨⟨D₀, hD₀, hD₀_eq⟩, u, v, f, huv, hnadj, hreach, hf, hfmax, hval_eq,
    fun u' v' f' hu'v' hnadj' hreach' hf' hf'max ↦ ?_⟩
  obtain ⟨fOpt, X', hfOpt, hu'X', hv'X', hnrX', hvalX', hfOptmax, _⟩ :=
    vertexSepWeight_eq_maxFlow G c hc hu'v' hnadj'
  rw [le_antisymm (hfOptmax f' hf') (hf'max fOpt hfOpt), hvalX']
  exact xi_le_cutCost_of_nonneg hc (isComponentDisconnectingSet_iff_reachableAvoiding.mpr
    ⟨u', v', hu'v', hnadj', hreach', hu'X', hv'X', hnrX'⟩)

private lemma remainingComponents_le_empty_of_not_disconnecting {V : Type*} [Finite V]
    {G : SimpleGraph V} {V₀ : Finset V} (hnd : ¬ IsComponentDisconnectingSet G V₀) :
    remainingComponents G V₀ ≤ remainingComponents G ∅ := by
  classical
  let φ := SimpleGraph.ConnectedComponent.map
    (⟨fun x ↦ ⟨x.1, by simp⟩, fun hadj ↦ hadj⟩ : remainingGraph G V₀ →g remainingGraph G ∅)
  have hinj : Function.Injective φ := fun C₁ C₂ hEq ↦ by
    obtain ⟨a, rfl⟩ := C₁.exists_rep; obtain ⟨b, rfl⟩ := C₂.exists_rep
    have hrG : G.Reachable a.1 b.1 :=
      (SimpleGraph.ConnectedComponent.exact hEq).map ⟨Subtype.val, fun hadj ↦ hadj⟩
    by_contra hne
    exact hnd ⟨a.1, a.2, b.1, b.2, hrG, fun h ↦ hne (SimpleGraph.ConnectedComponent.sound h)⟩
  let _ := Fintype.ofFinite (remainingGraph G V₀).ConnectedComponent
  let _ := Fintype.ofFinite (remainingGraph G ∅).ConnectedComponent
  rw [remainingComponents_def, remainingComponents_def, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective φ hinj

/-- **Repaired Connectivity Cut (`\eqref{eq:connectivity_cut}`):** when `G` has fewer than `k`
connected components (`remainingComponents G ∅ < k`) and `∀ v, 0 ≤ c v`, every `k`-vertex cut `V₀`
is component-disconnecting and satisfies `xi G c ≤ cutCost c V₀`. -/
theorem connectivity_cut_valid_of_lt {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hlt : remainingComponents G ∅ < k) (c : V → ℝ) (hc : ∀ v : V, 0 ≤ c v) {V₀ : Finset V}
    (hcut : IsKVertexCut G k V₀) :
    IsComponentDisconnectingSet G V₀ ∧ xi G c ≤ cutCost c V₀ := by
  have hdisc : IsComponentDisconnectingSet G V₀ := by
    by_contra hnd; have := remainingComponents_le_empty_of_not_disconnecting hnd
    have := isKVertexCut_iff.mp hcut; omega
  exact ⟨hdisc, xi_le_cutCost_of_nonneg hc hdisc⟩

/-- Connectivity cut validity for `IsZigBaseStarEqVertexSol` (`1 ≤ k`, edge-covering `C'`). -/
theorem zigBaseStarEqVertex_connectivity_cut {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C' : Finset (Finset V)} (hC' : IsEdgeCoveringCliques G C')
    {k : ℕ} (hk : 1 ≤ k) (hlt : remainingComponents G ∅ < k) (c : V → ℝ) (hc : ∀ v : V, 0 ≤ c v)
    {x : V → ℝ} {lam : Finset V → ℝ} (hsol : IsZigBaseStarEqVertexSol C' k x lam) :
    xi G c ≤ ∑ v : V, c v * x v := by
  obtain ⟨hx01, hcut⟩ := (zigBaseStarEqVertex_iff_isKVertexCut hC' hk).mp ⟨lam, hsol⟩
  have hcost : cutCost c (Finset.univ.filter fun v ↦ x v = 1) = ∑ v : V, c v * x v := by
    rw [cutCost_def, Finset.sum_filter]
    exact Finset.sum_congr rfl fun v _ ↦ by rcases hx01 v with h | h <;> simp [h]
  exact (connectivity_cut_valid_of_lt hlt c hc hcut).2.trans_eq hcost

/-- Connectivity cut validity for `IsZigBaseStarBinarySol` (`vertex-and-edge-covering C'`). -/
theorem zigBaseStarBinary_connectivity_cut {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C' : Finset (Finset V)} (hC' : IsVertexAndEdgeCoveringCliques G C')
    {k : ℕ} (hlt : remainingComponents G ∅ < k) (c : V → ℝ) (hc : ∀ v : V, 0 ≤ c v)
    {x : V → ℝ} {lam : Finset V → ℝ} (hsol : IsZigBaseStarBinarySol C' k x lam) :
    xi G c ≤ ∑ v : V, c v * x v :=
  let ⟨hcut, hcost⟩ := zigBaseStarBinary_lamCut_isKVertexCut hC' c hsol
  (connectivity_cut_valid_of_lt hlt c hc hcut).2.trans (hcost hc)

end ConnectivityCut

section IterativeDisconnectionHeuristic

private def induceHom {V : Type*} {G : SimpleGraph V} {S T : Set V} (h : S ⊆ T) :
    G.induce S →g G.induce T := ⟨fun x ↦ ⟨x.1, h x.2⟩, fun hadj ↦ hadj⟩

/-- One BFS expansion step inside vertex subset `R`. -/
def reachStep {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R S : Finset V) : Finset V := S ∪ R.filter fun v ↦ ∃ u ∈ S, G.Adj u v

lemma reachStep_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R S : Finset V) : reachStep G R S = S ∪ R.filter fun v ↦ ∃ u ∈ S, G.Adj u v := (rfl)

@[simp, grind =]
lemma mem_reachStep_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {R S : Finset V} {v : V} : v ∈ reachStep G R S ↔ v ∈ S ∨ (v ∈ R ∧ ∃ u ∈ S, G.Adj u v) := by
  simp [reachStep_def]

private lemma reachStep_iter_subset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {R : Finset V} {u : V} (hu : u ∈ R) :
    ∀ n : ℕ, (reachStep G R)^[n] {u} ⊆ R
  | 0 => Finset.singleton_subset_iff.mpr hu
  | n + 1 => fun _ hv ↦ by
    rw [Function.iterate_succ_apply', mem_reachStep_iff] at hv
    exact hv.elim (fun h ↦ reachStep_iter_subset hu n h) (·.1)

private lemma reachStep_iter_mono {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {R S : Finset V} {m n : ℕ} (hmn : m ≤ n) :
    (reachStep G R)^[m] S ⊆ (reachStep G R)^[n] S := by
  induction hmn with
  | refl => exact Finset.Subset.rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']; exact ih.trans fun _ hv ↦ mem_reachStep_iff.mpr (.inl hv)

private lemma iterate_eq_of_fix {α : Type*} {f : α → α} {a : α} (h : f a = a) :
    ∀ n : ℕ, f^[n] a = a
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply, h, iterate_eq_of_fix h n]

/-- Computable connected component of `u` inside the induced subgraph `G[R]`. -/
def compReachableSet {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (u : V) : Finset V := if u ∈ R then (reachStep G R)^[R.card] {u} else ∅

lemma compReachableSet_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (u : V) :
    compReachableSet G R u = if u ∈ R then (reachStep G R)^[R.card] {u} else ∅ := (rfl)

private lemma reachStep_compReachableSet {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Finset V) (u : V) :
    reachStep G R (compReachableSet G R u) = compReachableSet G R u := by
  by_cases hu : u ∈ R
  · simp only [compReachableSet_def, hu, ↓reduceIte]; by_contra hne
    have hstrict : ∀ n ≤ R.card,
        (reachStep G R)^[n] {u} ≠ (reachStep G R)^[n + 1] {u} := fun n hn heq ↦ by
      have hfix : reachStep G R ((reachStep G R)^[n] {u}) = (reachStep G R)^[n] {u} :=
        (Function.iterate_succ_apply' (reachStep G R) n {u}).symm.trans heq.symm
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
      exact hne ((by rw [hm, Nat.add_comm, Function.iterate_add_apply, iterate_eq_of_fix hfix m] :
        (reachStep G R)^[R.card] {u} = (reachStep G R)^[n] {u}) ▸ hfix)
    have hcard : ∀ n ≤ R.card, n + 1 ≤ ((reachStep G R)^[n] {u}).card := fun n ↦ by
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨(Function.iterate_succ_apply' (reachStep G R) n {u}).symm ▸
            fun _ hv ↦ mem_reachStep_iff.mpr (.inl hv), hstrict n (Nat.le_of_succ_le hn)⟩)
        have := ih (Nat.le_of_succ_le hn); omega
    have := hcard R.card le_rfl
    have := Finset.card_le_card (reachStep_iter_subset (G := G) hu R.card); omega
  · simp only [compReachableSet_def, hu, ↓reduceIte]; ext v; simp

private lemma walk_stay_in_fix {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {R s : Finset V} (hfix : reachStep G R s = s)
    {a b : ↑(R : Set V)} (w : (G.induce (R : Set V)).Walk a b) (ha : a.1 ∈ s) : b.1 ∈ s := by
  induction w with
  | nil => exact ha
  | @cons x y _ hadj _ ih =>
    exact ih (by rw [← hfix, mem_reachStep_iff]; exact .inr ⟨y.2, x.1, ha, hadj⟩)

@[simp, grind =]
lemma mem_compReachableSet_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {R : Finset V} {u v : V} :
    v ∈ compReachableSet G R u ↔
      ∃ (hu : u ∈ R) (hv : v ∈ R), (G.induce (R : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  refine ⟨fun hv ↦ ?_, fun ⟨hu, _, ⟨w⟩⟩ ↦ walk_stay_in_fix (reachStep_compReachableSet G R u) w
    (by simp only [compReachableSet_def, hu, ↓reduceIte]
        exact reachStep_iter_mono (Nat.zero_le R.card) (Finset.mem_singleton_self u))⟩
  by_cases hu : u ∈ R
  · simp only [compReachableSet_def, hu, ↓reduceIte] at hv
    have hind : ∀ n : ℕ, ∀ w ∈ (reachStep G R)^[n] {u},
        ∃ hw : w ∈ R, (G.induce (R : Set V)).Reachable ⟨u, hu⟩ ⟨w, hw⟩ := fun n ↦ by
      induction n with
      | zero => intro w hw; obtain rfl : w = u := (by simpa using hw); exact ⟨hu, .refl _⟩
      | succ n ih =>
        intro w hw; rw [Function.iterate_succ_apply', mem_reachStep_iff] at hw
        rcases hw with hw' | ⟨hwR, y, hy, hadj⟩
        · exact ih w hw'
        · obtain ⟨_, hr⟩ := ih y hy; exact ⟨hwR, hr.trans (SimpleGraph.Adj.reachable hadj)⟩
    exact ⟨hu, hind R.card v hv⟩
  · simp [compReachableSet_def, hu] at hv

/-- Computable decidable reachability inside the induced subgraph `G[R]`. -/
def compReachable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (u v : V) : Bool := decide (v ∈ compReachableSet G R u)

lemma compReachable_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (u v : V) : compReachable G R u v = decide (v ∈ compReachableSet G R u) := (rfl)

@[simp, grind =]
lemma compReachable_eq_true_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {R : Finset V} {u v : V} : compReachable G R u v = true ↔
      ∃ (hu : u ∈ R) (hv : v ∈ R), (G.induce (R : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  simp [compReachable_def]

/-- Computable family of vertex sets of connected components of `G[R]`. -/
def compComponents {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) : Finset (Finset V) := R.image (compReachableSet G R)

lemma compComponents_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) : compComponents G R = R.image (compReachableSet G R) := (rfl)

@[simp, grind =]
lemma mem_compComponents_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {R H : Finset V} :
    H ∈ compComponents G R ↔ ∃ u ∈ R, H = compReachableSet G R u := by
  simp [compComponents_def, eq_comm]

private lemma compComponents_subset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {R H : Finset V} (hH : H ∈ compComponents G R) : H ⊆ R :=
  let ⟨_, _, h⟩ := mem_compComponents_iff.mp hH
  fun _ hv ↦ (mem_compReachableSet_iff.mp (h ▸ hv)).2.1

private lemma compReachable_within_component {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {R H : Finset V} (hH : H ∈ compComponents G R) {u v : V}
    (huH : u ∈ H) (hvH : v ∈ H) : compReachable G H u v = true := by
  obtain ⟨w, hwR, rfl⟩ := mem_compComponents_iff.mp hH
  obtain ⟨_, _, hwu⟩ := mem_compReachableSet_iff.mp huH
  obtain ⟨_, _, hwv⟩ := mem_compReachableSet_iff.mp hvH
  obtain ⟨p⟩ := hwu.symm.trans hwv
  have hlift : ∀ {a b : ↑(R : Set V)}, (G.induce (R : Set V)).Walk a b →
      (G.induce (R : Set V)).Reachable ⟨w, hwR⟩ a →
      ∀ (haH : a.1 ∈ compReachableSet G R w) (hbH : b.1 ∈ compReachableSet G R w),
        (G.induce (compReachableSet G R w : Set V)).Reachable ⟨a.1, haH⟩ ⟨b.1, hbH⟩ := by
    intro a b p'; induction p' with
    | nil => intro _ _ _; exact .refl _
    | @cons x y _ hadj _ ih =>
      intro hwx hxH hzH
      have hwy := hwx.trans (SimpleGraph.Adj.reachable hadj)
      have hyH : y.1 ∈ compReachableSet G R w := mem_compReachableSet_iff.mpr ⟨hwR, y.2, hwy⟩
      exact (SimpleGraph.Adj.reachable
        (show (G.induce _).Adj ⟨x.1, hxH⟩ ⟨y.1, hyH⟩ from hadj)).trans (ih hwy hyH hzH)
  exact compReachable_eq_true_iff.mpr ⟨huH, hvH, hlift p hwu huH hvH⟩

lemma compComponents_card_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Finset V) :
    (compComponents G R).card = Nat.card (G.induce (R : Set V)).ConnectedComponent := by
  let _ : Finite (G.induce (R : Set V)).ConnectedComponent :=
    Finite.of_surjective _ fun C ↦ C.exists_rep
  let _ : Fintype (G.induce (R : Set V)).ConnectedComponent := Fintype.ofFinite _
  let φ : (G.induce (R : Set V)).ConnectedComponent → compComponents G R :=
    SimpleGraph.ConnectedComponent.lift
      (fun x ↦ ⟨compReachableSet G R x.1, mem_compComponents_iff.mpr ⟨x.1, x.2, rfl⟩⟩)
      (fun x y p _ ↦ Subtype.ext <| by
        ext w; simp only [mem_compReachableSet_iff]
        exact ⟨fun ⟨_, hw, hwu⟩ ↦ ⟨y.2, hw, (SimpleGraph.Reachable.symm ⟨p⟩).trans hwu⟩,
          fun ⟨_, hw, hwv⟩ ↦ ⟨x.2, hw, SimpleGraph.Reachable.trans ⟨p⟩ hwv⟩⟩)
  have hbij : Function.Bijective φ := ⟨fun C₁ C₂ hEq ↦ by
      obtain ⟨x, rfl⟩ := C₁.exists_rep; obtain ⟨y, rfl⟩ := C₂.exists_rep
      have hset : compReachableSet G R x.1 = compReachableSet G R y.1 := congrArg Subtype.val hEq
      have hy : y.1 ∈ compReachableSet G R x.1 := by
        rw [hset, mem_compReachableSet_iff]; exact ⟨y.2, y.2, .refl _⟩
      exact SimpleGraph.ConnectedComponent.sound (mem_compReachableSet_iff.mp hy).2.2,
    fun ⟨_, hH⟩ ↦ let ⟨u, huR, h⟩ := mem_compComponents_iff.mp hH
      ⟨(G.induce (R : Set V)).connectedComponentMk ⟨u, huR⟩, Subtype.ext h.symm⟩⟩
  rw [Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_eq_fintype_card, Fintype.card_coe]

lemma compComponents_card_eq_remainingComponents {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (V₀ : Finset V) :
    (compComponents G (V₀ᶜ)).card = remainingComponents G V₀ := by
  rw [compComponents_card_eq, remainingComponents_def, Finset.coe_compl]

/-- Computable check whether `H` induces a clique in `G`. -/
def compIsClique {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) : Bool := decide (∀ u ∈ H, ∀ v ∈ H, u ≠ v → G.Adj u v)

lemma compIsClique_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) : compIsClique G H = decide (∀ u ∈ H, ∀ v ∈ H, u ≠ v → G.Adj u v) := (rfl)

@[simp, grind =]
lemma compIsClique_eq_true_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {H : Finset V} : compIsClique G H = true ↔ G.IsClique (H : Set V) := by
  simp [compIsClique_def, SimpleGraph.isClique_iff, Set.Pairwise]

/-- Computable check whether removing `D` disconnects some component of `G[R]`. -/
def compIsComponentDisconnectingSet {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R D : Finset V) : Bool :=
  decide (∃ u ∈ R \ D, ∃ v ∈ R \ D,
    compReachable G R u v = true ∧ compReachable G (R \ D) u v = false)

lemma compIsComponentDisconnectingSet_def {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R D : Finset V) :
    compIsComponentDisconnectingSet G R D = decide (∃ u ∈ R \ D, ∃ v ∈ R \ D,
      compReachable G R u v = true ∧ compReachable G (R \ D) u v = false) := (rfl)

@[simp, grind =]
lemma compIsComponentDisconnectingSet_eq_true_iff {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R D : Finset V} :
    compIsComponentDisconnectingSet G R D = true ↔
      ∃ (u : V) (hu : u ∈ R) (huD : u ∉ D) (v : V) (hv : v ∈ R) (hvD : v ∉ D),
        (G.induce (R : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ ∧
          ¬ (G.induce ((R : Set V) \ (D : Set V))).Reachable ⟨u, hu, huD⟩ ⟨v, hv, hvD⟩ := by
  rw [compIsComponentDisconnectingSet_def, decide_eq_true_eq]
  refine ⟨fun ⟨u, hu, v, hv, hr, hnr⟩ ↦ ?_, fun ⟨u, huR, huD, v, hvR, hvD, hr, hnr⟩ ↦ ?_⟩
  · obtain ⟨huR, huD⟩ := Finset.mem_sdiff.mp hu; obtain ⟨hvR, hvD⟩ := Finset.mem_sdiff.mp hv
    exact ⟨u, huR, huD, v, hvR, hvD, (compReachable_eq_true_iff.mp hr).2.2, fun hr' ↦ by
      have htrue : compReachable G (R \ D) u v = true := compReachable_eq_true_iff.mpr
        ⟨hu, hv, hr'.map (induceHom fun _ hx ↦ Finset.mem_sdiff.mpr hx)⟩
      rw [htrue] at hnr; cases hnr⟩
  · refine ⟨u, Finset.mem_sdiff.mpr ⟨huR, huD⟩, v, Finset.mem_sdiff.mpr ⟨hvR, hvD⟩,
      compReachable_eq_true_iff.mpr ⟨huR, hvR, hr⟩, Bool.eq_false_iff.mpr fun htrue ↦ ?_⟩
    exact hnr ((compReachable_eq_true_iff.mp htrue).2.2.map
      (induceHom fun _ hx ↦ Finset.mem_sdiff.mp hx))

lemma compIsComponentDisconnectingSet_univ_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Finset V} :
    compIsComponentDisconnectingSet G Finset.univ D = true ↔ IsComponentDisconnectingSet G D := by
  rw [compIsComponentDisconnectingSet_eq_true_iff, isComponentDisconnectingSet_iff]
  let f₁ : G.induce ((Finset.univ : Finset V) : Set V) →g G := ⟨Subtype.val, fun h ↦ h⟩
  let f₂ : G →g G.induce ((Finset.univ : Finset V) : Set V) :=
    ⟨fun x ↦ ⟨x, Finset.mem_univ x⟩, fun h ↦ h⟩
  let g₁ : remainingGraph G D →g G.induce (((Finset.univ : Finset V) : Set V) \ (D : Set V)) :=
    induceHom fun _ hx ↦ ⟨Finset.mem_univ _, hx⟩
  let g₂ : G.induce (((Finset.univ : Finset V) : Set V) \ (D : Set V)) →g remainingGraph G D :=
    induceHom fun _ hx ↦ hx.2
  exact ⟨fun ⟨u, _, huD, v, _, hvD, hr, hnr⟩ ↦ ⟨u, huD, v, hvD, hr.map f₁,
      fun hr' ↦ hnr (hr'.map g₁)⟩,
    fun ⟨u, huD, v, hvD, hr, hnr⟩ ↦ ⟨u, Finset.mem_univ u, huD, v, Finset.mem_univ v, hvD,
      hr.map f₂, fun hr' ↦ hnr (hr'.map g₂)⟩⟩

/-- Computable family of nonempty vertex subsets `D ⊆ H` that disconnect `G[H]`. -/
def compSubgraphDisconnectingSets {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (H : Finset V) : Finset (Finset V) :=
  H.powerset.filter fun D ↦ D.Nonempty ∧ compIsComponentDisconnectingSet G H D = true

lemma compSubgraphDisconnectingSets_def {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (H : Finset V) : compSubgraphDisconnectingSets G H =
    H.powerset.filter fun D ↦ D.Nonempty ∧ compIsComponentDisconnectingSet G H D = true := (rfl)

lemma mem_compSubgraphDisconnectingSets_iff_comp {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {H D : Finset V} : D ∈ compSubgraphDisconnectingSets G H ↔
      D ⊆ H ∧ D.Nonempty ∧ compIsComponentDisconnectingSet G H D = true := by
  simp [compSubgraphDisconnectingSets_def]

@[simp, grind =]
lemma mem_compSubgraphDisconnectingSets_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {H D : Finset V} :
    D ∈ compSubgraphDisconnectingSets G H ↔ D ⊆ H ∧ D.Nonempty ∧
      ∃ (u : V) (hu : u ∈ H) (huD : u ∉ D) (v : V) (hv : v ∈ H) (hvD : v ∉ D),
        (G.induce (H : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ ∧
          ¬ (G.induce ((H : Set V) \ (D : Set V))).Reachable ⟨u, hu, huD⟩ ⟨v, hv, hvD⟩ := by
  simp [mem_compSubgraphDisconnectingSets_iff_comp]

private lemma compSubgraphDisconnectingSets_nonempty_of_nonclique {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R H : Finset V}
    (hH : H ∈ compComponents G R) (hnc : compIsClique G H = false) :
    (compSubgraphDisconnectingSets G H).Nonempty := by
  have hnotclique : ¬ G.IsClique (H : Set V) := by rw [← compIsClique_eq_true_iff, hnc]; decide
  rw [SimpleGraph.isClique_iff, Set.Pairwise] at hnotclique; push Not at hnotclique
  obtain ⟨u, huH, v, hvH, huv, hnadj⟩ := hnotclique
  let D := (H.erase u).erase v
  have huD : u ∉ D := fun hu ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1 rfl
  have hvD : v ∉ D := fun hv ↦ (Finset.mem_erase.mp hv).1 rfl
  have hrH := compReachable_within_component hH huH hvH
  have hnrD : compReachable G (H \ D) u v = false := by
    rw [Bool.eq_false_iff]; intro hrD
    obtain ⟨_, _, ⟨w⟩⟩ := compReachable_eq_true_iff.mp hrD
    cases w with
    | nil => exact huv rfl
    | @cons _ y _ hadj _ =>
      have hy := Finset.mem_sdiff.mp y.2
      by_cases hyu : y.1 = u
      · exact G.ne_of_adj hadj hyu.symm
      · by_cases hyv : y.1 = v
        · exact hnadj (hyv ▸ hadj)
        · exact hy.2 (Finset.mem_erase.mpr ⟨hyv, Finset.mem_erase.mpr ⟨hyu, hy.1⟩⟩)
  have hdisc : compIsComponentDisconnectingSet G H D = true := by
    rw [compIsComponentDisconnectingSet_def, decide_eq_true_eq]
    exact ⟨u, Finset.mem_sdiff.mpr ⟨huH, huD⟩, v, Finset.mem_sdiff.mpr ⟨hvH, hvD⟩, hrH, hnrD⟩
  have hDne : D.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hDe ↦ by
    rw [hDe, Finset.sdiff_empty, hrH] at hnrD; cases hnrD
  exact ⟨D, mem_compSubgraphDisconnectingSets_iff_comp.mpr
    ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _), hDne, hdisc⟩⟩

/-- Minimum-cost nonempty disconnecting subset of a connected component `H` of `G`. -/
noncomputable def compMinDisconnectingSet {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → ℝ) (H : Finset V) : Option (Finset V) :=
  if h : (compSubgraphDisconnectingSets G H).Nonempty then
    some (Classical.choose ((compSubgraphDisconnectingSets G H).exists_min_image (cutCost c) h))
  else none

lemma compMinDisconnectingSet_def {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → ℝ) (H : Finset V) :
    compMinDisconnectingSet G c H =
      if h : (compSubgraphDisconnectingSets G H).Nonempty then
        some (Classical.choose ((compSubgraphDisconnectingSets G H).exists_min_image (cutCost c) h))
      else none := (rfl)

@[simp, grind =]
lemma compMinDisconnectingSet_eq_none_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : V → ℝ} {H : Finset V} :
    compMinDisconnectingSet G c H = none ↔ compSubgraphDisconnectingSets G H = ∅ := by
  rw [compMinDisconnectingSet_def]; split_ifs with h
  · simp [h.ne_empty]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

private lemma compMinDisconnectingSet_spec {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : V → ℝ} {H D : Finset V}
    (h : compMinDisconnectingSet G c H = some D) :
    D ∈ compSubgraphDisconnectingSets G H ∧
      ∀ D' ∈ compSubgraphDisconnectingSets G H, cutCost c D ≤ cutCost c D' := by
  rw [compMinDisconnectingSet_def] at h; split_ifs at h with hne; obtain rfl := Option.some.inj h
  exact Classical.choose_spec
    ((compSubgraphDisconnectingSets G H).exists_min_image (cutCost c) hne)

/-- Disconnection cost `Ξ(G[H], c|_H)` evaluated by IDH on a component `H`. -/
noncomputable def compComponentXi {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → ℝ) (H : Finset V) : ℝ :=
  (compMinDisconnectingSet G c H).elim 0 (cutCost c)

lemma compComponentXi_def {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → ℝ) (H : Finset V) :
    compComponentXi G c H = (compMinDisconnectingSet G c H).elim 0 (cutCost c) := (rfl)

@[simp, grind =]
lemma compComponentXi_apply {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → ℝ) (H : Finset V) :
    compComponentXi G c H = (compMinDisconnectingSet G c H).elim 0 (cutCost c) := (rfl)

lemma compComponentXi_eq_xi {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (c : V → ℝ) {R H : Finset V} (hH : H ∈ compComponents G R)
    (hnc : compIsClique G H = false) :
    compComponentXi G c H = xi (G.induce (H : Set V)) (fun x ↦ c x.1) := by
  classical
  have hne := compSubgraphDisconnectingSets_nonempty_of_nonclique hH hnc
  have hnot : compMinDisconnectingSet G c H ≠ none := by
    rw [ne_eq, compMinDisconnectingSet_eq_none_iff]; exact hne.ne_empty
  obtain ⟨D, hD⟩ := Option.ne_none_iff_exists'.mp hnot
  obtain ⟨hDmem, hDmin⟩ := compMinDisconnectingSet_spec hD
  rw [show compComponentXi G c H = cutCost c D by simp [hD], xi_def]
  let D_sub : Finset ↑(H : Set V) := Finset.univ.filter fun x ↦ x.1 ∈ D
  have hD_sub_disc : IsComponentDisconnectingSet (G.induce (H : Set V)) D_sub := by
    obtain ⟨_, _, u, hu, huD, v, hv, hvD, hr, hnr⟩ := mem_compSubgraphDisconnectingSets_iff.mp hDmem
    let f : remainingGraph (G.induce (H : Set V)) D_sub →g G.induce ((H : Set V) \ (D : Set V)) :=
      ⟨fun x ↦ ⟨x.1.1, x.1.2, by simpa [D_sub] using x.2⟩, fun hadj ↦ hadj⟩
    exact ⟨⟨u, hu⟩, by simp [D_sub, huD], ⟨v, hv⟩, by simp [D_sub, hvD], hr,
      fun hr' ↦ hnr (hr'.map f)⟩
  have hD_sub_cost : cutCost (fun x : ↑(H : Set V) ↦ c x.1) D_sub = cutCost c D :=
    Finset.sum_bij (fun x _ ↦ x.1) (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ⟨⟨y,
        (mem_compSubgraphDisconnectingSets_iff.mp hDmem).1 hy⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩) (fun _ _ ↦ rfl)
  have hcost_img : ∀ D' : Finset ↑(H : Set V),
      cutCost c (D'.image Subtype.val) = cutCost (fun x : ↑(H : Set V) ↦ c x.1) D' := fun D' ↦ by
    rw [cutCost_def, cutCost_def, Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h]
  refine le_antisymm (le_csInf ⟨cutCost c D, D_sub, hD_sub_disc, hD_sub_cost⟩ ?_)
    (csInf_le ?_ ⟨D_sub, hD_sub_disc, hD_sub_cost⟩)
  · rintro _ ⟨D', hD', rfl⟩
    let D'_img : Finset V := D'.image Subtype.val
    have hmem : ∀ x : ↑(H : Set V), x.1 ∈ D'_img ↔ x ∈ D' := fun x ↦
      ⟨fun h ↦ let ⟨y, hy, he⟩ := Finset.mem_image.mp h; Subtype.ext he ▸ hy,
       fun h ↦ Finset.mem_image.mpr ⟨x, h, rfl⟩⟩
    obtain ⟨⟨u, hu⟩, hu', ⟨v, hv⟩, hv', hr, hnr⟩ := isComponentDisconnectingSet_iff.mp hD'
    let g : G.induce ((H : Set V) \ (D'_img : Set V)) →g
        remainingGraph (G.induce (H : Set V)) D' :=
      ⟨fun x ↦ ⟨⟨x.1, x.2.1⟩, fun h ↦ x.2.2 ((hmem ⟨x.1, x.2.1⟩).mpr h)⟩, fun hadj ↦ hadj⟩
    have hD'_mem : D'_img ∈ compSubgraphDisconnectingSets G H :=
      mem_compSubgraphDisconnectingSets_iff.mpr ⟨fun _ hx ↦
          let ⟨y, _, hy⟩ := Finset.mem_image.mp hx; hy ▸ y.2,
        Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
          have hD'e : D' = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
            have := (hmem x).mpr hx; simp [hemp] at this
          let g₀ : G.induce (H : Set V) →g remainingGraph (G.induce (H : Set V)) ∅ :=
            ⟨fun x ↦ ⟨x, Finset.notMem_empty x⟩, fun hadj ↦ hadj⟩
          subst hD'e; exact hnr (hr.map g₀),
        u, hu, by simpa [hmem ⟨u, hu⟩] using hu', v, hv, by simpa [hmem ⟨v, hv⟩] using hv',
        hr, fun hr' ↦ hnr (hr'.map g)⟩
    exact hcost_img D' ▸ hDmin D'_img hD'_mem
  · obtain ⟨m, hm⟩ := (H.powerset.image (cutCost c)).exists_min_image id
      ⟨cutCost c ∅, Finset.mem_image.mpr ⟨∅, Finset.empty_mem_powerset H, rfl⟩⟩
    exact ⟨m, fun _ ⟨D', _, hEq⟩ ↦ hEq ▸ hcost_img D' ▸ hm.2 _ (Finset.mem_image.mpr
      ⟨D'.image Subtype.val, Finset.mem_powerset.mpr
        fun _ hx ↦ let ⟨y, _, hy⟩ := Finset.mem_image.mp hx; hy ▸ y.2, rfl⟩)⟩

private lemma idh_terminates {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : V → ℝ} {V₀ : Finset V} {nonCliques : Finset (Finset V)}
    (hnc : nonCliques.Nonempty) (hsub_comps : nonCliques ⊆ compComponents G (V₀ᶜ)) {D : Finset V}
    (hD : compMinDisconnectingSet G c
      (Classical.choose (nonCliques.exists_min_image (compComponentXi G c) hnc)) = some D) :
    ((V₀ ∪ D)ᶜ).card < (V₀ᶜ).card := by
  have hHstar := (Classical.choose_spec (nonCliques.exists_min_image (compComponentXi G c) hnc)).1
  obtain ⟨hDH, ⟨d, hdD⟩, _⟩ :=
    mem_compSubgraphDisconnectingSets_iff_comp.mp (compMinDisconnectingSet_spec hD).1
  have hd_compl := compComponents_subset (hsub_comps hHstar) (hDH hdD)
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩)
  · simp only [Finset.mem_compl, Finset.mem_union] at hx ⊢; exact fun hx₀ ↦ hx (.inl hx₀)
  · have hmem : d ∈ (V₀ ∪ D)ᶜ := heq ▸ hd_compl
    simp only [Finset.mem_compl, Finset.mem_union] at hmem; exact hmem (.inr hdD)

/-- Recursive loop of the Iterative Disconnection Heuristic. -/
noncomputable def idhAux {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → ℝ) (k : ℕ) (V₀ : Finset V) : Option (Finset V) :=
  if k ≤ (compComponents G (V₀ᶜ)).card then some V₀
  else
    let nonCliques := (compComponents G (V₀ᶜ)).filter fun H ↦ compIsClique G H = false
    if hnc : nonCliques.Nonempty then
      let opt := compMinDisconnectingSet G c
        (Classical.choose (nonCliques.exists_min_image (compComponentXi G c) hnc))
      if hD : opt.isSome then idhAux G c k (V₀ ∪ opt.get hD) else none
    else none
termination_by (V₀ᶜ).card
decreasing_by
  exact idh_terminates hnc (Finset.filter_subset _ _) (Option.some_get hD).symm

lemma idhAux_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → ℝ) (k : ℕ) (V₀ : Finset V) :
    idhAux G c k V₀ =
      if k ≤ (compComponents G (V₀ᶜ)).card then some V₀
      else
        let nonCliques := (compComponents G (V₀ᶜ)).filter fun H ↦ compIsClique G H = false
        if hnc : nonCliques.Nonempty then
          match compMinDisconnectingSet G c
              (Classical.choose (nonCliques.exists_min_image (compComponentXi G c) hnc)) with
          | some D => idhAux G c k (V₀ ∪ D)
          | none => none
        else none := by
  rw [idhAux]
  by_cases hk : k ≤ (compComponents G (V₀ᶜ)).card
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    by_cases hnc : ((compComponents G (V₀ᶜ)).filter fun H ↦ compIsClique G H = false).Nonempty
    · simp only [hnc, ↓reduceDIte]
      cases hD : compMinDisconnectingSet G c (Classical.choose
          (((compComponents G (V₀ᶜ)).filter fun H ↦
            compIsClique G H = false).exists_min_image (compComponentXi G c) hnc)) with
      | none => simp
      | some D => simp
    · simp [hnc]

/-- Iterative Disconnection Heuristic starting at `∅`. -/
noncomputable def idh {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → ℝ) (k : ℕ) : Option (Finset V) := idhAux G c k ∅

lemma idh_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → ℝ) (k : ℕ) : idh G c k = idhAux G c k ∅ := (rfl)

@[simp, grind =]
lemma idh_apply {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → ℝ) (k : ℕ) : idh G c k = idhAux G c k ∅ := (rfl)

/-- Soundness of the recursive IDH loop `idhAux`. -/
theorem idhAux_sound {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : V → ℝ} {k : ℕ} {V₀ W : Finset V}
    (h : idhAux G c k V₀ = some W) : IsKVertexCut G k W := by
  suffices hgen : ∀ n : ℕ, ∀ V₀ : Finset V, (V₀ᶜ).card = n →
      idhAux G c k V₀ = some W → IsKVertexCut G k W from hgen (V₀ᶜ).card V₀ rfl h
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V₀ hn hEq; rw [idhAux_def] at hEq
    by_cases hk : k ≤ (compComponents G (V₀ᶜ)).card
    · simp only [hk, ↓reduceIte, Option.some.injEq] at hEq
      subst hEq; rwa [isKVertexCut_iff, ← compComponents_card_eq_remainingComponents]
    · simp only [hk, ↓reduceIte] at hEq
      by_cases hnc : ((compComponents G (V₀ᶜ)).filter fun H ↦ compIsClique G H = false).Nonempty
      · simp only [hnc, ↓reduceDIte] at hEq
        cases hD : compMinDisconnectingSet G c (Classical.choose
            (((compComponents G (V₀ᶜ)).filter fun H ↦
              compIsClique G H = false).exists_min_image (compComponentXi G c) hnc)) with
        | none => rw [hD] at hEq; cases hEq
        | some D =>
          rw [hD] at hEq
          exact ih _ (hn ▸ idh_terminates hnc (Finset.filter_subset _ _) hD) (V₀ ∪ D) rfl hEq
      · simp [hnc] at hEq

/-- **Soundness of IDH:** whenever `idh G c k = some V₀`, `V₀` is a
`k`-vertex cut of `G`. -/
theorem idh_sound {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : V → ℝ} {k : ℕ} {V₀ : Finset V}
    (h : idh G c k = some V₀) : IsKVertexCut G k V₀ := idhAux_sound (idh_def G c k ▸ h)

/-- Failure specification of the recursive IDH loop `idhAux`. -/
theorem idhAux_none_spec {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : V → ℝ} {k : ℕ} {V₀ : Finset V}
    (h : idhAux G c k V₀ = none) :
    ∃ W : Finset V, V₀ ⊆ W ∧ remainingComponents G W < k ∧
      ∀ C : (remainingGraph G W).ConnectedComponent,
        G.IsClique {v : V | ∃ hv : v ∉ W,
          (remainingGraph G W).connectedComponentMk ⟨v, hv⟩ = C} := by
  suffices hgen : ∀ n : ℕ, ∀ V₀ : Finset V, (V₀ᶜ).card = n → idhAux G c k V₀ = none →
      ∃ W : Finset V, V₀ ⊆ W ∧ remainingComponents G W < k ∧
        ∀ C : (remainingGraph G W).ConnectedComponent,
          G.IsClique {v : V | ∃ hv : v ∉ W,
            (remainingGraph G W).connectedComponentMk ⟨v, hv⟩ = C} from
    hgen (V₀ᶜ).card V₀ rfl h
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V₀ hn hEq; rw [idhAux_def] at hEq
    by_cases hk : k ≤ (compComponents G (V₀ᶜ)).card
    · simp [hk] at hEq
    · simp only [hk, ↓reduceIte] at hEq
      by_cases hnc : ((compComponents G (V₀ᶜ)).filter fun H ↦ compIsClique G H = false).Nonempty
      · simp only [hnc, ↓reduceDIte] at hEq
        have hHstar := (Classical.choose_spec (((compComponents G (V₀ᶜ)).filter
          fun H ↦ compIsClique G H = false).exists_min_image (compComponentXi G c) hnc)).1
        have hcands := compSubgraphDisconnectingSets_nonempty_of_nonclique
          (Finset.mem_filter.mp hHstar).1 (Finset.mem_filter.mp hHstar).2
        cases hD : compMinDisconnectingSet G c (Classical.choose
            (((compComponents G (V₀ᶜ)).filter fun H ↦
              compIsClique G H = false).exists_min_image (compComponentXi G c) hnc)) with
        | none => rw [compMinDisconnectingSet_eq_none_iff] at hD; exact absurd hD hcands.ne_empty
        | some D =>
          rw [hD] at hEq
          obtain ⟨W, hsub, hlt_k, hclq⟩ := ih _
            (hn ▸ idh_terminates hnc (Finset.filter_subset _ _) hD) (V₀ ∪ D) rfl hEq
          exact ⟨W, Finset.subset_union_left.trans hsub, hlt_k, hclq⟩
      · refine ⟨V₀, Finset.Subset.rfl, by
            rw [← compComponents_card_eq_remainingComponents]; exact Nat.lt_of_not_ge hk,
          fun C ↦ ?_⟩
        obtain ⟨⟨u, hu⟩, rfl⟩ := C.exists_rep
        have hH_clq : compIsClique G (compReachableSet G (V₀ᶜ) u) = true := by
          by_contra hf
          exact hnc ⟨_, Finset.mem_filter.mpr
            ⟨mem_compComponents_iff.mpr ⟨u, Finset.mem_compl.mpr hu, rfl⟩,
             Bool.eq_false_iff.mpr hf⟩⟩
        have hSet : {v : V | ∃ hv : v ∉ V₀, (remainingGraph G V₀).connectedComponentMk ⟨v, hv⟩ =
              (remainingGraph G V₀).connectedComponentMk ⟨u, hu⟩} =
            (compReachableSet G (V₀ᶜ) u : Set V) := by
          ext v; simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_compReachableSet_iff,
            Finset.mem_compl, SimpleGraph.ConnectedComponent.eq]
          let f₁ : remainingGraph G V₀ →g G.induce ((V₀ᶜ : Finset V) : Set V) :=
            ⟨fun x ↦ ⟨x.1, Finset.mem_compl.mpr x.2⟩, fun hadj ↦ hadj⟩
          let f₂ : G.induce ((V₀ᶜ : Finset V) : Set V) →g remainingGraph G V₀ :=
            ⟨fun x ↦ ⟨x.1, Finset.mem_compl.mp x.2⟩, fun hadj ↦ hadj⟩
          exact ⟨fun ⟨hv, hrv⟩ ↦ ⟨hu, hv, hrv.symm.map f₁⟩,
            fun ⟨_, hv, huv⟩ ↦ ⟨hv, huv.symm.map f₂⟩⟩
        change G.IsClique {v : V | ∃ hv : v ∉ V₀,
          (remainingGraph G V₀).connectedComponentMk ⟨v, hv⟩ =
            (remainingGraph G V₀).connectedComponentMk ⟨u, hu⟩}
        rw [hSet]; exact compIsClique_eq_true_iff.mp hH_clq

/-- **Failure characterization of IDH:** if `idh G c k = none`, there is
`V₀` with `remainingComponents G V₀ < k` such that every connected component of
`remainingGraph G V₀` is a clique in `G`. -/
theorem idh_none_spec {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : V → ℝ} {k : ℕ} (h : idh G c k = none) :
    ∃ V₀ : Finset V, remainingComponents G V₀ < k ∧
      ∀ C : (remainingGraph G V₀).ConnectedComponent,
        G.IsClique {v : V | ∃ hv : v ∉ V₀,
          (remainingGraph G V₀).connectedComponentMk ⟨v, hv⟩ = C} :=
  let ⟨V₀, _, hlt, hclq⟩ := idhAux_none_spec (idh_def G c k ▸ h); ⟨V₀, hlt, hclq⟩

/-- If `remainingComponents G ∅ < k` and every connected component of `remainingGraph G ∅` is a
clique in `G`, then `G` admits no `k`-vertex cut. -/
theorem no_isKVertexCut_of_all_cliques {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hlt : remainingComponents G ∅ < k)
    (hcliques : ∀ C : (remainingGraph G ∅).ConnectedComponent,
      G.IsClique {v : V | ∃ hv : v ∉ (∅ : Finset V),
        (remainingGraph G ∅).connectedComponentMk ⟨v, hv⟩ = C}) :
    ¬ ∃ W : Finset V, IsKVertexCut G k W := by
  rintro ⟨W, hcut⟩
  have hdisc : IsComponentDisconnectingSet G W := by
    by_contra hnd; have := remainingComponents_le_empty_of_not_disconnecting hnd
    have := isKVertexCut_iff.mp hcut; omega
  obtain ⟨u, huW, v, hvW, hreach, hnreach⟩ := isComponentDisconnectingSet_iff.mp hdisc
  have huv : u ≠ v := fun h ↦ hnreach (by subst h; exact .refl _)
  have hu0 : u ∉ (∅ : Finset V) := Finset.notMem_empty u
  have hv0 : v ∉ (∅ : Finset V) := Finset.notMem_empty v
  let f : G →g remainingGraph G ∅ := ⟨fun x ↦ ⟨x, Finset.notMem_empty x⟩, fun h ↦ h⟩
  have hadj : G.Adj u v := hcliques ((remainingGraph G ∅).connectedComponentMk ⟨u, hu0⟩)
    ⟨hu0, rfl⟩ ⟨hv0, SimpleGraph.ConnectedComponent.sound (hreach.map f).symm⟩ huv
  exact hnreach (SimpleGraph.Adj.reachable
    (show (remainingGraph G W).Adj ⟨u, huW⟩ ⟨v, hvW⟩ from hadj))

end IterativeDisconnectionHeuristic

end Papers.arxiv_2602_04984
