module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Léo Baty, Axel Parmentier, "Managing delay
   in tail assignment: from minimum turn time to stochastic routing at Air France",
   arXiv:2602.10866v1, https://arxiv.org/abs/2602.10866v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Papers.arxiv_2602_10866.SAAObjective
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compact MILP Formulation, Delay Linearizations, and Dantzig-Wolfe Decomposition
Formalizes Appendix A (`main.tex:906–1032`) of Baty and Parmentier (`arXiv:2602.10866v1`) under
standard Lean axioms: block route flows, deterministic MILP, delay propagation, McCormick and
piecewise-linear cost linearizations, and Dantzig-Wolfe decomposition.
## Main declarations
- `Papers.arxiv_2602_10866.routeIndicatorFlow`, `Papers.arxiv_2602_10866.IsBlockRouteFlow`,
  `Papers.arxiv_2602_10866.existsUnique_route_of_isBlockRouteFlow`,
  `Papers.arxiv_2602_10866.detMIP_equiv_feasibleDecision`
- `Papers.arxiv_2602_10866.nonlinearDelayProp_iff_eq_decisionArrDelay`,
  `Papers.arxiv_2602_10866.epigraphDelayProp_lower_bound_and_tight`,
  `Papers.arxiv_2602_10866.mcCormickDelayProp_iff_epigraphDelayProp`,
  `Papers.arxiv_2602_10866.pwlLinearization_valid`,
  `Papers.arxiv_2602_10866.exists_pwlLinearization_eq`
- `Papers.arxiv_2602_10866.dantzigWolfe_setPartitioning_equiv`,
  `Papers.arxiv_2602_10866.stochCompactMIP_min_equiv`,
  `Papers.arxiv_2602_10866.exists_compactMIP_all_activities_sum_discrepancy`
## Source correspondence
- `main.tex`, Appendix A.1–A.3.1, eqs. (28)–(40) and Remark 7.

## Formalization Notes
- Eqs. (33) (`main.tex:968`) and (35a) (`main.tex:987`) sum delay cost over `v ∈ V` instead of legs
  `ℓ ∈ L` (`exists_compactMIP_all_activities_sum_discrepancy`); leg-summed `stochCompactMIPObj`
  restores equivalence (`stochCompactMIP_min_equiv`).
-/
public section
open Finset
namespace Papers.arxiv_2602_10866

/-- McCormick envelope inequalities for a bilinear product `w = z * u` with `u ∈ [uLo, uHi]`. -/
def IsBilinearMcCormick (z u w uLo uHi : ℝ) : Prop :=
  uLo * z ≤ w ∧ w ≤ uHi * z ∧ u - uHi * (1 - z) ≤ w ∧ w ≤ u - uLo * (1 - z)

/-- Exactness of `IsBilinearMcCormick` when `z` is binary and `u ∈ [uLo, uHi]`. -/
theorem IsBilinearMcCormick.eq_mul_of_isBinary {z u w uLo uHi : ℝ}
    (hz : Optimization.IsBinary z) (huLo : uLo ≤ u) (huHi : u ≤ uHi) :
    IsBilinearMcCormick z u w uLo uHi ↔ w = z * u := by
  rcases hz with rfl | rfl
  · simp only [IsBilinearMcCormick, mul_zero, sub_zero, mul_one, zero_mul]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ by linarith,
      fun hw ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
  · simp only [IsBilinearMcCormick, mul_one, sub_self, mul_zero, sub_zero, one_mul]
    exact ⟨fun ⟨_, _, h3, h4⟩ ↦ by linarith,
      fun hw ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

variable {I V K Scen : Type*}

/-! ### 1. Block Route Flows and Deterministic MILP -/
/-- Arc-indicator flow of a `source`-to-`sink` route `r`. -/
noncomputable def routeIndicatorFlow {G : Digraph (ConnVertex V)}
    (r : TauCeti.ArrowWalk G.AdjHom .source .sink) (u w : ConnVertex V) : ℝ :=
  by classical exact if ∃ h : G.Adj u w, ⟨u, w, ⟨h⟩⟩ ∈ r.arrows then 1 else 0
private abbrev RWalk (G : Digraph (ConnVertex V)) := TauCeti.ArrowWalk G.AdjHom .source .sink
private lemma rif_one {G : Digraph (ConnVertex V)} (r : RWalk G) (u w : ConnVertex V) :
    routeIndicatorFlow r u w = 1 ↔ ∃ h : G.Adj u w, ⟨u, w, ⟨h⟩⟩ ∈ r.arrows := by
  classical rw [routeIndicatorFlow]; simp
private lemma rif_zero {G : Digraph (ConnVertex V)} (r : RWalk G) (u w : ConnVertex V) :
    routeIndicatorFlow r u w = 0 ↔ ¬ ∃ h : G.Adj u w, ⟨u, w, ⟨h⟩⟩ ∈ r.arrows := by
  classical rw [routeIndicatorFlow]; simp
private lemma not_mem_arrows_cons_self {W : Type*} {G : Digraph W} (hG : G.IsAcyclic) {x u z : W}
    (q : TauCeti.ArrowWalk G.AdjHom x u) (e : G.AdjHom u z) :
    (⟨u, z, e⟩ : Σ a b, G.AdjHom a b) ∉ q.arrows := fun hm ↦ by
  have hv := (TauCeti.ArrowWalk.isPath_def (q.cons e)).mp (hG.isPath_arrowWalk (q.cons e))
  rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.nodup_cons,
    TauCeti.ArrowWalk.arrows_cons, List.map_append, List.map_singleton] at hv
  exact (List.nodup_append.mp hv.2).2.2 z (List.mem_map.mpr ⟨_, hm, rfl⟩) z
    (List.mem_singleton.mpr rfl) rfl
private lemma arrowWalk_eq_of_arrows_iff {W : Type*} {G : Digraph W} (hG : G.IsAcyclic) {x z : W}
    (p₁ p₂ : TauCeti.ArrowWalk G.AdjHom x z)
    (hiff : ∀ a : Σ u w, G.AdjHom u w, a ∈ p₁.arrows ↔ a ∈ p₂.arrows) : p₁ = p₂ := by
  have hl {y w : W} (q : TauCeti.ArrowWalk G.AdjHom x y) (e : G.AdjHom y w) :
      (⟨y, w, e⟩ : Σ a b, G.AdjHom a b) ∈ (q.cons e).arrows := by
    simp [TauCeti.ArrowWalk.arrows_cons]
  induction p₁ with
  | nil => cases p₂ with
    | nil => rfl
    | @cons u _ q₂ e₂ =>
      have hm := (hiff _).mpr (hl q₂ e₂); simp [TauCeti.ArrowWalk.arrows_nil] at hm
  | @cons u z q₁ e₁ ih =>
    let q₁₀ : TauCeti.ArrowWalk G.AdjHom x u := q₁; cases p₂ with
    | nil => have hm := (hiff _).mp (hl q₁₀ e₁); simp [TauCeti.ArrowWalk.arrows_nil] at hm
    | @cons u' _ q₂ e₂ =>
      let q₂₀ : TauCeti.ArrowWalk G.AdjHom x u' := q₂
      cases congrArg Sigma.fst (arrow_eq_of_mem_arrows_target_eq hG (q₂₀.cons e₂)
        ((hiff _).mp (hl q₁₀ e₁)) (hl q₂₀ e₂) rfl)
      cases e₁; cases e₂; refine congrArg (TauCeti.ArrowWalk.cons · _) (ih q₂₀ fun a ↦ ?_)
      have h' := hiff a
      simp only [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at h'
      exact ⟨fun ha ↦ (h'.mp (.inl ha)).resolve_right
          fun h ↦ not_mem_arrows_cons_self hG q₁₀ _ (h ▸ ha),
        fun ha ↦ (h'.mpr (.inl ha)).resolve_right
          fun h ↦ not_mem_arrows_cons_self hG q₂₀ _ (h ▸ ha)⟩
private lemma rif_injective {G : Digraph (ConnVertex V)} (hG : G.IsAcyclic) :
    Function.Injective (routeIndicatorFlow (V := V) (G := G)) := fun r₁ r₂ heq ↦
  arrowWalk_eq_of_arrows_iff hG r₁ r₂ fun ⟨u, w, ⟨h⟩⟩ ↦ by
    have hex (r : RWalk G) : (∃ h' : G.Adj u w, ⟨u, w, ⟨h'⟩⟩ ∈ r.arrows) ↔ ⟨u, w, ⟨h⟩⟩ ∈ r.arrows :=
      ⟨fun ⟨_, hm⟩ ↦ hm, (⟨h, ·⟩)⟩; rw [← hex r₁, ← rif_one, congrFun₂ heq u w, rif_one, hex r₂]
section BlockFlow
variable [Fintype V]
/-- Block routing polytope constraints `ℬ_i` on `G`. -/
def IsBlockRouteFlow (G : Digraph (ConnVertex V)) (flow : ConnVertex V → ConnVertex V → ℝ) : Prop :=
  (∀ u w, G.Adj u w → Optimization.IsBinary (flow u w)) ∧ (∀ u w, ¬ G.Adj u w → flow u w = 0) ∧
  (∀ v : V, ∑ u : ConnVertex V, flow u (.act v) = ∑ w : ConnVertex V, flow (.act v) w) ∧
  (∑ w : ConnVertex V, flow .source w = 1) ∧ ∑ u : ConnVertex V, flow u .sink = 1
private lemma IsBlockRouteFlow.isBinary {G : Digraph (ConnVertex V)}
    {flow : ConnVertex V → ConnVertex V → ℝ} (h : IsBlockRouteFlow G flow) (u w : ConnVertex V) :
    Optimization.IsBinary (flow u w) := by
  by_cases hadj : G.Adj u w; exacts [h.1 u w hadj, h.2.1 u w hadj ▸ Optimization.isBinary_zero]
private lemma IsBlockRouteFlow.nonneg {G : Digraph (ConnVertex V)}
    {flow : ConnVertex V → ConnVertex V → ℝ} (h : IsBlockRouteFlow G flow) (u w : ConnVertex V) :
    0 ≤ flow u w := by rcases h.isBinary u w with h0 | h1 <;> linarith
private lemma sum_in_rif_aux {G : Digraph (ConnVertex V)} (hG : G.IsAcyclic) (r : RWalk G)
    (y : ConnVertex V) : ∑ u, routeIndicatorFlow r u y =
      by classical exact if y ∈ r.arrows.map (·.2.1) then 1 else 0 := by classical
  by_cases hy : y ∈ r.arrows.map (fun a ↦ a.2.1) <;> simp only [hy, ↓reduceIte]
  · rcases List.mem_map.mp hy with ⟨⟨u₀, _, e₀⟩, hm, rfl⟩
    refine (sum_eq_single u₀ (fun u _ hne ↦ (rif_zero r u _).mpr fun ⟨h, hm'⟩ ↦
      hne (congrArg Sigma.fst (arrow_eq_of_mem_arrows_target_eq hG r hm' hm rfl)))
      fun ha ↦ (ha (mem_univ u₀)).elim).trans ((rif_one r u₀ _).mpr ⟨e₀.down, hm⟩)
  · exact sum_eq_zero fun u _ ↦ (rif_zero r u y).mpr fun ⟨h, hm⟩ ↦
      hy (List.mem_map.mpr ⟨⟨u, y, ⟨h⟩⟩, hm, rfl⟩)
private lemma sum_out_rif_aux {G : Digraph (ConnVertex V)} (hG : G.IsAcyclic) (r : RWalk G)
    (x : ConnVertex V) : ∑ w, routeIndicatorFlow r x w =
      by classical exact if x ∈ r.arrows.map (·.1) then 1 else 0 := by classical
  by_cases hx : x ∈ r.arrows.map (fun a ↦ a.1) <;> simp only [hx, ↓reduceIte]
  · rcases List.mem_map.mp hx with ⟨⟨_, w₀, e₀⟩, hm, rfl⟩
    refine (sum_eq_single w₀ (fun w _ hne ↦ (rif_zero r _ w).mpr fun ⟨h, hm'⟩ ↦
      hne (congrArg (·.2.1) (arrow_eq_of_mem_arrows_source_eq hG r hm' hm rfl)))
      fun ha ↦ (ha (mem_univ w₀)).elim).trans ((rif_one r _ w₀).mpr ⟨e₀.down, hm⟩)
  · exact sum_eq_zero fun w _ ↦ (rif_zero r x w).mpr fun ⟨h, hm⟩ ↦
      hx (List.mem_map.mpr ⟨⟨x, w, ⟨h⟩⟩, hm, rfl⟩)
private lemma sum_in_rif {G : Digraph (ConnVertex V)} (hG : G.IsAcyclic) (r : RWalk G) (v : V) :
    ∑ u, routeIndicatorFlow r u (.act v) =
      by classical exact if routeVisits r v then 1 else 0 := by classical
  have hiff : ConnVertex.act v ∈ r.arrows.map (·.2.1) ↔ routeVisits r v := by
    rw [routeVisits_iff, TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.mem_cons]
    exact ⟨Or.inr, fun h ↦ h.resolve_left (ConnVertex.act_ne_source v)⟩
  rw [sum_in_rif_aux hG r (.act v)]; simp [hiff]
private lemma sum_out_rif {G : Digraph (ConnVertex V)} (hG : G.IsAcyclic) (r : RWalk G) (v : V) :
    ∑ w, routeIndicatorFlow r (.act v) w =
      by classical exact if routeVisits r v then 1 else 0 := by classical
  have hiff : ConnVertex.act v ∈ r.arrows.map (·.1) ↔ routeVisits r v := by
    rw [routeVisits_iff, arrowWalk_vertices_eq_map_source_append, List.mem_append]
    simp [ConnVertex.act_ne_sink v]
  rw [sum_out_rif_aux hG r (.act v)]; simp [hiff]
/-- Every `source`-to-`sink` route `r` on a finite acyclic digraph induces a block route flow. -/
theorem isBlockRouteFlow_routeIndicatorFlow {G : Digraph (ConnVertex V)} (hG : G.IsAcyclic)
    (r : TauCeti.ArrowWalk G.AdjHom .source .sink) : IsBlockRouteFlow G (routeIndicatorFlow r) := by
  refine ⟨fun u w _ ↦ by classical rw [routeIndicatorFlow]; exact Optimization.isBinary_ite _,
    fun u w hn ↦ (rif_zero r u w).mpr fun ⟨h, _⟩ ↦ hn h,
    fun v ↦ by rw [sum_in_rif hG, sum_out_rif hG], ?_, ?_⟩
  · have hv : ConnVertex.source ∈ r.vertices := by
      rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]; exact List.mem_cons_self
    rw [arrowWalk_vertices_eq_map_source_append, List.mem_append, List.mem_singleton] at hv
    rw [sum_out_rif_aux hG r .source]; simp [hv.resolve_right ConnVertex.source_ne_sink]
  · have hv : ConnVertex.sink ∈ r.vertices := by
      rw [arrowWalk_vertices_eq_map_source_append]; exact List.mem_append_right _ List.mem_cons_self
    rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.mem_cons] at hv
    rw [sum_in_rif_aux hG r .sink]; simp [hv.resolve_left ConnVertex.sink_ne_source]
private lemma exists_walk_to_sink_of_pos_outflow {G : Digraph (ConnVertex V)}
    (hsrc : G.IsSource .source) (topo : ConnVertex V ≃ Fin (Fintype.card (ConnVertex V)))
    (htopo : ∀ ⦃u w : ConnVertex V⦄, G.Adj u w → topo u < topo w)
    {flow : ConnVertex V → ConnVertex V → ℝ} (hflow : IsBlockRouteFlow G flow) :
    ∀ (rem : ℕ) (x : ConnVertex V), Fintype.card (ConnVertex V) - (topo x).1 ≤ rem →
      (x = .sink ∨ 0 < ∑ w, flow x w) →
      ∃ p : TauCeti.ArrowWalk G.AdjHom x .sink, ∀ a ∈ p.arrows, flow a.1 a.2.1 = 1
  | 0, x, _, _ => by have := (topo x).2; omega
  | rem + 1, x, _, hx => by
    rcases eq_or_ne x .sink with rfl | hne
    · exact ⟨TauCeti.ArrowWalk.nil ConnVertex.sink, fun a ha ↦ by
        rw [TauCeti.ArrowWalk.arrows_nil] at ha; cases ha⟩
    · obtain ⟨w, _, hne0⟩ := exists_ne_zero_of_sum_ne_zero (hx.resolve_left hne).ne'
      have hadj : G.Adj x w := by_contra fun hn ↦ hne0 (hflow.2.1 x w hn)
      have hone : flow x w = 1 := (hflow.isBinary x w).resolve_left hne0
      have hlt : (topo x).1 < (topo w).1 := htopo hadj
      have hw : w = .sink ∨ 0 < ∑ z, flow w z := match w with
        | .source => (hsrc.not_adj x hadj).elim | .sink => .inl rfl
        | .act v => .inr (by
            rw [← hflow.2.2.1 v]; linarith [single_le_sum (f := fun u ↦ flow u (.act v))
              (fun u _ ↦ hflow.nonneg u (.act v)) (mem_univ x)])
      obtain ⟨q, hq⟩ := exists_walk_to_sink_of_pos_outflow hsrc topo htopo hflow rem w (by omega) hw
      refine ⟨((TauCeti.ArrowWalk.nil x).cons ⟨hadj⟩).comp q, fun a ha ↦ ?_⟩
      rw [TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_cons,
        TauCeti.ArrowWalk.arrows_nil, List.nil_append, List.singleton_append, List.mem_cons] at ha
      exact ha.elim (· ▸ hone) (hq a)
/-- On a finite acyclic digraph `G` with source `source` and sink `sink`, every block route flow
equals `routeIndicatorFlow r` for a unique `source`-to-`sink` route `r`. -/
theorem existsUnique_route_of_isBlockRouteFlow {G : Digraph (ConnVertex V)} (hG : G.IsAcyclic)
    (hsrc : G.IsSource .source) (hsink : G.IsSink .sink) {flow : ConnVertex V → ConnVertex V → ℝ}
    (hflow : IsBlockRouteFlow G flow) :
    ∃! r : TauCeti.ArrowWalk G.AdjHom .source .sink, flow = routeIndicatorFlow r := by
  obtain ⟨topo, htopo⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hG
  obtain ⟨r, hr1⟩ := exists_walk_to_sink_of_pos_outflow hsrc topo htopo hflow
    (Fintype.card (ConnVertex V)) .source (Nat.sub_le _ _) (.inr (by linarith [hflow.2.2.2.1]))
  have hrf := isBlockRouteFlow_routeIndicatorFlow hG r
  let diff := fun u w ↦ flow u w - routeIndicatorFlow r u w
  have hnn (u w) : 0 ≤ diff u w := by
    by_cases hm : ∃ h : G.Adj u w, ⟨u, w, ⟨h⟩⟩ ∈ r.arrows
    · rcases hm with ⟨h, hmem⟩; simp [diff, (rif_one r u w).mpr ⟨h, hmem⟩, hr1 ⟨u, w, ⟨h⟩⟩ hmem]
    · simp only [diff, (rif_zero r u w).mpr hm, sub_zero]; exact hflow.nonneg u w
  have hnadj (u w) (hn : ¬ G.Adj u w) : diff u w = 0 := by
    simp [diff, hflow.2.1 u w hn, hrf.2.1 u w hn]
  have hzero (k : ℕ) : ∀ x : ConnVertex V, (topo x).1 = k → ∀ w, diff x w = 0 :=
    Nat.strongRecOn k fun _ ih x hx w ↦ match x with
      | .source => (sum_eq_zero_iff_of_nonneg fun z _ ↦ hnn .source z).mp
          (by simp only [diff, sum_sub_distrib, hflow.2.2.2.1, hrf.2.2.2.1, sub_self]) w
          (mem_univ w)
      | .sink => hnadj .sink w (hsink.not_adj w)
      | .act v => by
        have hin (u) : diff u (.act v) = 0 := by
          by_cases hadj : G.Adj u (.act v)
          exacts [ih (topo u).1 (hx ▸ htopo hadj) u rfl (.act v), hnadj u (.act v) hadj]
        have hs : ∑ z, diff (.act v) z = 0 := by
          simp only [diff, sum_sub_distrib, ← hflow.2.2.1 v, ← hrf.2.2.1 v]
          rw [← sum_sub_distrib]; exact sum_eq_zero fun u _ ↦ hin u
        exact (sum_eq_zero_iff_of_nonneg fun z _ ↦ hnn (.act v) z).mp hs w (mem_univ w)
  have heq : flow = routeIndicatorFlow r := funext₂ fun u w ↦ sub_eq_zero.mp (hzero _ u rfl w)
  exact ⟨r, heq, fun r' hr' ↦ rif_injective hG (hr'.symm.trans heq)⟩
private lemma sum_mul_rif {G : Digraph (ConnVertex V)} (hG : G.IsAcyclic) (r : RWalk G)
    (f : ConnVertex V → ConnVertex V → ℝ) :
    ∑ u, ∑ w, f u w * routeIndicatorFlow r u w =
      (r.arrows.map fun e ↦ f e.1 e.2.1).sum := by classical
  have hv := (TauCeti.ArrowWalk.isPath_def r).mp (hG.isPath_arrowWalk r)
  rw [arrowWalk_vertices_eq_map_source_append] at hv; let pairs := r.arrows.map fun e ↦ (e.1, e.2.1)
  have hnodup : pairs.Nodup := List.Nodup.of_map Prod.fst
    ((by rw [List.map_map]; rfl : pairs.map Prod.fst = r.arrows.map (·.1)) ▸
      (List.nodup_append.mp hv).1)
  have hmem (u w) : (u, w) ∈ pairs.toFinset ↔ ∃ h : G.Adj u w, ⟨u, w, ⟨h⟩⟩ ∈ r.arrows := by
    simp only [pairs, List.mem_toFinset, List.mem_map, Prod.mk.injEq]
    exact ⟨fun ⟨⟨_, _, ⟨h⟩⟩, hm, hu, hw⟩ ↦ hu ▸ hw ▸ ⟨h, hm⟩, fun ⟨h, hm⟩ ↦ ⟨_, hm, rfl, rfl⟩⟩
  rw [show (r.arrows.map fun e ↦ f e.1 e.2.1).sum = (pairs.map fun p ↦ f p.1 p.2).sum by
      rw [List.map_map]; rfl, ← List.sum_toFinset _ hnodup,
    ← show univ.filter (· ∈ pairs.toFinset) = pairs.toFinset by ext p; simp, sum_filter,
    Fintype.sum_prod_type]; refine sum_congr rfl fun u _ ↦ sum_congr rfl fun w _ ↦ ?_
  by_cases hp : (u, w) ∈ pairs.toFinset
  · simp [hp, (rif_one r u w).mpr ((hmem u w).mp hp)]
  · simp [hp, (rif_zero r u w).mpr (mt (hmem u w).mpr hp)]
end BlockFlow
private lemma sum_ite_one_zero_eq_one_iff {α : Type*} [Fintype α] {P : α → Prop}
    [DecidablePred P] : (∑ a : α, if P a then (1 : ℝ) else 0) = 1 ↔ ∃! a : α, P a := by
  rw [sum_boole, Nat.cast_eq_one, card_eq_one]
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨a, ha, hu⟩ ↦ ⟨a, Finset.ext fun x ↦ ?_⟩⟩
  · have hm (x) : P x ↔ x = a := by simpa [Finset.ext_iff] using congrArg (x ∈ ·) ha
    exact ⟨a, (hm a).mpr rfl, fun x hx ↦ (hm x).mp hx⟩
  · simp only [mem_filter, mem_univ, true_and, mem_singleton]; exact ⟨hu _, (· ▸ ha)⟩
section DetMIP
variable [Fintype I] [Fintype V] (S : ActivitySchedule I V K)
/-- Feasibility predicate of the deterministic compact MILP. -/
def IsDetMIPFeasible (D : Digraph (ConnVertex V))
    (y : I → ConnVertex V → ConnVertex V → ℝ) : Prop :=
  (∀ i : I, IsBlockRouteFlow (S.aircraftSubdigraph D i) (y i)) ∧
  ∀ ℓ ∈ S.legs, ∑ i : I, ∑ u : ConnVertex V, y i u (.act ℓ) = 1
/-- Operational cost objective of the deterministic compact MILP. -/
noncomputable def detMIPObj (legCost : I → V → ℝ) (connCost : I → ConnVertex V → ConnVertex V → ℝ)
    (y : I → ConnVertex V → ConnVertex V → ℝ) : ℝ :=
  (∑ ℓ ∈ S.legsFinset, ∑ i : I, ∑ w : ConnVertex V, legCost i ℓ * y i (.act ℓ) w) +
    ∑ i : I, ∑ u : ConnVertex V, ∑ w : ConnVertex V, connCost i u w * y i u w
private lemma detMIPObj_rif (legCost : I → V → ℝ) (connCost : I → ConnVertex V → ConnVertex V → ℝ)
    {D : I → Digraph (ConnVertex V)} (hacyc : ∀ i, (D i).IsAcyclic)
    (routes : ∀ i : I, AircraftRoute D i) :
    detMIPObj S legCost connCost (fun i ↦ routeIndicatorFlow (routes i)) =
      ∑ i : I, routeOperationalCost S legCost connCost i (routes i) := by classical
  rw [detMIPObj, sum_comm, ← sum_add_distrib]; refine sum_congr rfl fun i _ ↦ ?_
  rw [routeOperationalCost_def, sum_mul_rif (hacyc i) (routes i) (connCost i)]; congr 1
  have hleg : ∀ ℓ ∈ S.legsFinset, ∑ w, legCost i ℓ * routeIndicatorFlow (routes i) (.act ℓ) w =
      if routeVisits (routes i) ℓ then legCost i ℓ else 0 := fun ℓ _ ↦ by
    rw [← mul_sum, sum_out_rif (hacyc i) (routes i) ℓ]; split_ifs <;> ring
  rw [sum_congr rfl hleg, ← sum_filter]; exact sum_congr (by ext ℓ; simp) fun _ _ ↦ rfl
private lemma isDetMIPFeasible_rif {D : Digraph (ConnVertex V)} (hD : D ≤ S.connectionDigraph)
    {routes : ∀ i : I, AircraftRoute (S.aircraftSubdigraph D) i}
    (hfeas : IsFeasibleDecision (S.aircraftSubdigraph D) routes) :
    IsDetMIPFeasible S D (fun i ↦ routeIndicatorFlow (routes i)) := by classical
  have hacyc := S.isAcyclic_aircraftSubdigraph hD
  refine ⟨fun i ↦ isBlockRouteFlow_routeIndicatorFlow (hacyc i) (routes i), fun ℓ _ ↦ ?_⟩
  simp_rw [sum_in_rif (hacyc _) (routes _) ℓ]
  exact sum_ite_one_zero_eq_one_iff.mpr (isFeasibleDecision_iff.mp hfeas ℓ)
/-- Exact equivalence between deterministic compact MILP solutions and `IsFeasibleDecision`. -/
theorem detMIP_equiv_feasibleDecision (legCost : I → V → ℝ)
    (connCost : I → ConnVertex V → ConnVertex V → ℝ) {D : Digraph (ConnVertex V)}
    (hD : D ≤ S.connectionDigraph) (y : I → ConnVertex V → ConnVertex V → ℝ) :
    (IsDetMIPFeasible S D y ↔ ∃! routes : ∀ i : I, AircraftRoute (S.aircraftSubdigraph D) i,
      IsFeasibleDecision (S.aircraftSubdigraph D) routes ∧
        y = fun i ↦ routeIndicatorFlow (routes i)) ∧
    ∀ routes : ∀ i : I, AircraftRoute (S.aircraftSubdigraph D) i,
      y = (fun i ↦ routeIndicatorFlow (routes i)) → detMIPObj S legCost connCost y =
        ∑ i : I, routeOperationalCost S legCost connCost i (routes i) := by classical
  let D' := S.aircraftSubdigraph D; have hacyc := S.isAcyclic_aircraftSubdigraph hD
  refine ⟨⟨?_, fun ⟨r, ⟨hf, hy⟩, _⟩ ↦ hy ▸ isDetMIPFeasible_rif S hD hf⟩,
    fun routes hy ↦ hy ▸ detMIPObj_rif S legCost connCost hacyc _⟩
  rintro ⟨hblock, hlegs⟩
  have hex (i) : ∃! r : AircraftRoute D' i, y i = routeIndicatorFlow r :=
    existsUnique_route_of_isBlockRouteFlow (hacyc i) (S.isSource_aircraftSubdigraph_source hD i)
      (S.isSink_aircraftSubdigraph_sink hD i) (hblock i)
  let routes : ∀ i : I, AircraftRoute D' i := fun i ↦ (hex i).choose
  have hy_eq : y = fun i ↦ routeIndicatorFlow (routes i) := funext fun i ↦ (hex i).choose_spec.1
  have hfeas := (isFeasibleDecision_aircraftSubdigraph_iff S (fun _ ↦ hD) routes).mpr fun ℓ hℓ ↦ by
    have h1 := hlegs ℓ hℓ; simp_rw [congrFun hy_eq, sum_in_rif (hacyc _) (routes _) ℓ] at h1
    exact sum_ite_one_zero_eq_one_iff.mp h1
  exact ⟨routes, ⟨hfeas, hy_eq⟩,
    fun r' ⟨_, hy'⟩ ↦ funext fun i ↦ (hex i).choose_spec.2 (r' i) (congrFun hy' i)⟩
/-- Every maintenance `m ∈ S.maintenances i` automatically receives incoming flow `1` on aircraft
`i` and `0` on all `j ≠ i` under `IsDetMIPFeasible S D y` when `D ≤ S.connectionDigraph`. -/
theorem detMIP_maintenances_automatically_operated {D : Digraph (ConnVertex V)}
    (hD : D ≤ S.connectionDigraph) {y : I → ConnVertex V → ConnVertex V → ℝ}
    (hy : IsDetMIPFeasible S D y) {i : I} {m : V} (hm : m ∈ S.maintenances i) :
    (∑ u, y i u (.act m) = 1) ∧ (∀ j, j ≠ i → ∑ u, y j u (.act m) = 0) ∧
      ∑ k, ∑ u, y k u (.act m) = 1 := by classical
  have hacyc := S.isAcyclic_aircraftSubdigraph hD
  obtain ⟨routes, ⟨-, rfl⟩, -⟩ :=
    (detMIP_equiv_feasibleDecision S (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) hD y).1.mp hy
  have hi : ∑ u, routeIndicatorFlow (routes i) u (.act m) = 1 := by
    rw [sum_in_rif (hacyc i) (routes i) m]
    simp [S.aircraftSubdigraph_walk_visits_maintenance hD hm (routes i)]
  have hj (j) (hji : j ≠ i) : ∑ u, routeIndicatorFlow (routes j) u (.act m) = 0 := by
    rw [sum_in_rif (hacyc j) (routes j) m]
    simp [S.aircraftSubdigraph_walk_not_visits_other_maintenance hji.symm hm (routes j)]
  exact ⟨hi, hj, (sum_eq_single i (fun j _ ↦ hj j) fun h ↦ (h (mem_univ i)).elim).trans hi⟩
end DetMIP

/-! ### 2. Delay Propagation and McCormick Linearization -/
private lemma schedDep_wf [Finite V] (S : ActivitySchedule I V K) :
    WellFounded (fun u w : V ↦ S.schedDep u < S.schedDep w) := by
  have : IsTrans V (fun u w ↦ S.schedDep u < S.schedDep w) := ⟨fun _ _ _ ↦ lt_trans⟩
  have : Std.Irrefl (fun u w : V ↦ S.schedDep u < S.schedDep w) := ⟨fun _ ↦ lt_irrefl _⟩
  exact Finite.wellFounded_of_trans_of_irrefl _
section DelayProp
variable [Fintype I] [Fintype V] (S : ActivitySchedule I V K) (ε : V → Scen → ℝ)
/-- Nonlinear arrival-delay propagation equations across activities and scenarios. -/
def SatisfiesNonlinearDelayProp (y : I → ConnVertex V → ConnVertex V → ℝ)
    (ξ : V → Scen → ℝ) : Prop :=
  ∀ v s, ξ v s = ε v s + ∑ i : I, ∑ u : V, y i (.act u) (.act v) * max (ξ u s - S.slack u v) 0
/-- Quadratic epigraph delay-propagation inequalities eliminating `max`. -/
def SatisfiesEpigraphDelayProp (y : I → ConnVertex V → ConnVertex V → ℝ)
    (ξ : V → Scen → ℝ) : Prop :=
  (∀ v s, ε v s + ∑ i : I, ∑ u : V, y i (.act u) (.act v) * (ξ u s - S.slack u v) ≤ ξ v s) ∧
  ∀ v s, ε v s ≤ ξ v s
private lemma incoming_arrow_dichotomy {D : I → Digraph (ConnVertex V)}
    (hD : ∀ i, D i ≤ S.connectionDigraph) {routes : ∀ i : I, AircraftRoute D i}
    (hfeas : IsFeasibleDecision D routes) (v : V) :
    ((∀ f : V → ℝ, ∑ i, ∑ u, routeIndicatorFlow (routes i) (.act u) (.act v) * f u = 0) ∧
      ∀ s, decisionArrDelay S ε s hfeas v = ε v s) ∨ ∃ u₀, S.schedDep u₀ < S.schedDep v ∧
      (∀ f : V → ℝ, ∑ i, ∑ u, routeIndicatorFlow (routes i) (.act u) (.act v) * f u = f u₀) ∧
      ∀ s, decisionArrDelay S ε s hfeas v =
        ε v s + max (decisionArrDelay S ε s hfeas u₀ - S.slack u₀ v) 0 := by
  have hacyc (i) : (D i).IsAcyclic := S.isAcyclic_connectionDigraph.anti (hD i)
  obtain ⟨i₀, hi₀, huniq⟩ := isFeasibleDecision_iff.mp hfeas v
  have hother (j) (hj : j ≠ i₀) (u) : routeIndicatorFlow (routes j) (.act u) (.act v) = 0 :=
    (rif_zero _ _ _).mpr fun ⟨_, hm⟩ ↦ hj <| huniq j <| by
      dsimp only; rw [routeVisits_iff, TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, hm, rfl⟩)
  have hsi₀ (f : V → ℝ) : ∑ i, ∑ u, routeIndicatorFlow (routes i) (.act u) (.act v) * f u =
      ∑ u, routeIndicatorFlow (routes i₀) (.act u) (.act v) * f u :=
    sum_eq_single i₀ (fun j _ hj ↦ sum_eq_zero fun u _ ↦ by rw [hother j hj u, zero_mul])
      fun hm ↦ (hm (mem_univ i₀)).elim
  obtain ⟨x, hx_adj, hmem, -⟩ := exists_incoming_arrow_of_mem_vertices_of_ne (routes i₀)
    (routeVisits_iff.mp hi₀) (ConnVertex.act_ne_source v)
  have hzero (u) (hne : ConnVertex.act u ≠ x) :
      routeIndicatorFlow (routes i₀) (.act u) (.act v) = 0 := (rif_zero _ _ _).mpr fun ⟨_, hm⟩ ↦
    hne <| congrArg Sigma.fst (arrow_eq_of_mem_arrows_target_eq (hacyc i₀) (routes i₀) hm hmem rfl)
  cases x with
  | sink => exact (S.not_connectionDigraph_adj_sink _ (hD i₀ hx_adj)).elim
  | source => exact .inl ⟨fun f ↦ (hsi₀ f).trans (sum_eq_zero fun u _ ↦ by
      rw [hzero u (ConnVertex.act_ne_source u), zero_mul]),
      fun s ↦ decisionArrDelay_eq_of_source_arrow S ε s hacyc hfeas hmem⟩
  | act u₀ =>
    refine .inr ⟨u₀, S.schedDep_lt_of_connectionDigraph_adj (hD i₀ hx_adj), fun f ↦ ?_,
      fun s ↦ decisionArrDelay_eq_of_act_arrow S ε s hacyc hfeas hmem⟩
    rw [hsi₀, sum_eq_single u₀ (fun u _ hu ↦ by
        rw [hzero u (mt ConnVertex.act_inj.mp hu), zero_mul]) fun hm ↦ (hm (mem_univ u₀)).elim,
      (rif_one (routes i₀) (.act u₀) (.act v)).mpr ⟨hx_adj, hmem⟩, one_mul]
/-- Nonlinear delay propagation under route-indicator flows uniquely yields `decisionArrDelay`. -/
theorem nonlinearDelayProp_iff_eq_decisionArrDelay {D : I → Digraph (ConnVertex V)}
    (hD : ∀ i, D i ≤ S.connectionDigraph) {routes : ∀ i : I, AircraftRoute D i}
    (hfeas : IsFeasibleDecision D routes) (ξ : V → Scen → ℝ) :
    SatisfiesNonlinearDelayProp S ε (fun i ↦ routeIndicatorFlow (routes i)) ξ ↔
      ∀ v s, ξ v s = decisionArrDelay S ε s hfeas v := by
  refine ⟨fun hp v s ↦ (schedDep_wf S).induction
    (C := fun v ↦ ξ v s = decisionArrDelay S ε s hfeas v) v fun w ih ↦ ?_, fun heq v s ↦ ?_⟩
  · rcases incoming_arrow_dichotomy S ε hD hfeas w with ⟨hs, hd⟩ | ⟨u₀, hlt, hs, hd⟩
    exacts [by rw [hp w s, hs, hd s, add_zero], by rw [hp w s, hs, ih u₀ hlt, hd s]]
  · rcases incoming_arrow_dichotomy S ε hD hfeas v with ⟨hs, hd⟩ | ⟨u₀, _, hs, hd⟩
    exacts [by rw [heq v s, hd s, hs, add_zero], by rw [heq v s, hd s, hs, heq u₀ s]]
/-- Under route-indicator flows of `routes`, `decisionArrDelay` is the least epigraph solution. -/
theorem epigraphDelayProp_lower_bound_and_tight {D : I → Digraph (ConnVertex V)}
    (hD : ∀ i, D i ≤ S.connectionDigraph) {routes : ∀ i : I, AircraftRoute D i}
    (hfeas : IsFeasibleDecision D routes) :
    SatisfiesEpigraphDelayProp S ε (fun i ↦ routeIndicatorFlow (routes i))
        (fun v s ↦ decisionArrDelay S ε s hfeas v) ∧
      ∀ ξ, SatisfiesEpigraphDelayProp S ε (fun i ↦ routeIndicatorFlow (routes i)) ξ →
        ∀ v s, decisionArrDelay S ε s hfeas v ≤ ξ v s := by
  refine ⟨⟨fun v s ↦ ?_, fun v s ↦ ?_⟩, fun ξ hξ v s ↦ (schedDep_wf S).induction
    (C := fun v ↦ decisionArrDelay S ε s hfeas v ≤ ξ v s) v fun w ih ↦ ?_⟩
  · dsimp only; rcases incoming_arrow_dichotomy S ε hD hfeas v with ⟨hs, hd⟩ | ⟨u₀, _, hs, hd⟩
    · rw [hs, hd s, add_zero]
    · rw [hs, hd s]; linarith [le_max_left (decisionArrDelay S ε s hfeas u₀ - S.slack u₀ v) 0]
  · dsimp only; rcases incoming_arrow_dichotomy S ε hD hfeas v with ⟨_, hd⟩ | ⟨u₀, _, _, hd⟩
    · rw [hd s]
    · rw [hd s]; linarith [le_max_right (decisionArrDelay S ε s hfeas u₀ - S.slack u₀ v) 0]
  · rcases incoming_arrow_dichotomy S ε hD hfeas w with ⟨_, hd⟩ | ⟨u₀, hlt, hs, hd⟩
    · rw [hd s]; exact hξ.2 w s
    · rw [hd s]; have h1 := hξ.1 w s; rw [hs] at h1; have h2 := hξ.2 w s; have hu₀ := ih u₀ hlt
      rcases le_total (decisionArrDelay S ε s hfeas u₀ - S.slack u₀ w) 0 with hle | hge
      exacts [by rw [max_eq_right hle]; linarith, by rw [max_eq_left hge]; linarith]
/-- McCormick-linearized delay-propagation constraints. -/
def SatisfiesMcCormickDelayProp (uLo uHi : V → V → Scen → ℝ)
    (y : I → ConnVertex V → ConnVertex V → ℝ) (w : I → V → V → Scen → ℝ)
    (ξ : V → Scen → ℝ) : Prop :=
  (∀ i u v s, IsBilinearMcCormick (y i (.act u) (.act v)) (ξ u s - S.slack u v)
    (w i u v s) (uLo u v s) (uHi u v s)) ∧
  (∀ v s, ε v s + ∑ i : I, ∑ u : V, w i u v s ≤ ξ v s) ∧ ∀ v s, ε v s ≤ ξ v s
/-- Exactness of McCormick delay propagation for binary routing variables `y` and valid bounds. -/
theorem mcCormickDelayProp_iff_epigraphDelayProp (uLo uHi : V → V → Scen → ℝ)
    (y : I → ConnVertex V → ConnVertex V → ℝ) (ξ : V → Scen → ℝ)
    (hy : ∀ i u v, Optimization.IsBinary (y i (.act u) (.act v)))
    (hbds : ∀ u v s, uLo u v s ≤ ξ u s - S.slack u v ∧ ξ u s - S.slack u v ≤ uHi u v s) :
    (∃ w, SatisfiesMcCormickDelayProp S ε uLo uHi y w ξ) ↔ SatisfiesEpigraphDelayProp S ε y ξ := by
  refine ⟨fun ⟨w, hmc, he1, he2⟩ ↦ ⟨fun v s ↦ ?_, he2⟩, fun ⟨he1, he2⟩ ↦
    ⟨fun i u v s ↦ y i (.act u) (.act v) * (ξ u s - S.slack u v), fun i u v s ↦
      (IsBilinearMcCormick.eq_mul_of_isBinary (hy i u v) (hbds u v s).1
        (hbds u v s).2).mpr rfl, he1, he2⟩⟩
  have hw (i u) : w i u v s = y i (.act u) (.act v) * (ξ u s - S.slack u v) :=
    (IsBilinearMcCormick.eq_mul_of_isBinary (hy i u v) (hbds u v s).1
      (hbds u v s).2).mp (hmc i u v s); simp_rw [← hw]; exact he1 v s
end DelayProp

/-! ### 3. Piecewise-Linear Delay Cost Linearization -/
private lemma min_max_sub_eq_sub_max {ξ a b : ℝ} (hab : a ≤ b) :
    min (max (ξ - a) 0) (b - a) = max (ξ - a) 0 - max (ξ - b) 0 := by
  rcases le_total ξ a with hξa | haξ
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), min_eq_left (by linarith), sub_zero]
  · rcases le_total ξ b with hξb | hbξ
    · rw [max_eq_left (by linarith), max_eq_right (by linarith), min_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_left (by linarith), min_eq_right (by linarith)]; ring
section PWL
variable (c : DelayCostFunction)
/-- Slope-interval slice constraints for single-activity PWL delay cost linearization. -/
def IsPWLLinearizationFeasible (ξ : ℝ) (δ : Fin (c.numPieces + 1) → ℝ) : Prop :=
  δ 0 ≤ 0 ∧ (∀ j : Fin c.numPieces, 0 ≤ δ j.succ) ∧
  (∀ (j : Fin c.numPieces) (hj : j.1 + 1 < c.numPieces),
    δ j.succ ≤ c.breakpoints ⟨j.1 + 1, hj⟩ - c.breakpoints j) ∧ ξ = ∑ k : Fin (c.numPieces + 1), δ k
/-- Single-activity linearized delay cost `∑_{j=1}^J β_j δ_j`. -/
def linearizedDelayCost (δ : Fin (c.numPieces + 1) → ℝ) : ℝ := ∑ j, c.slopes j * δ j.succ
@[simp, grind =] theorem linearizedDelayCost_apply (δ : Fin (c.numPieces + 1) → ℝ) :
    linearizedDelayCost c δ = ∑ j : Fin c.numPieces, c.slopes j * δ j.succ := by rfl
private abbrev fset (P : ℕ → Prop) [DecidablePred P] : Finset (Fin c.numPieces) :=
  univ.filter fun j ↦ P j.1
private lemma slopes_eq_sum_increments : ∀ (m : ℕ) (hm : m < c.numPieces),
    (∑ i ∈ fset c (· ≤ m), (c.slopes i - c.prevSlope i)) = c.slopes ⟨m, hm⟩
  | 0, hm => by rw [show fset c (· ≤ 0) = {⟨0, hm⟩} by ext i; simp [fset, Fin.ext_iff],
      sum_singleton, DelayCostFunction.prevSlope_def]; simp
  | m + 1, hm => by
    rw [show fset c (· ≤ m + 1) = insert ⟨m + 1, hm⟩ (fset c (· ≤ m)) by
      ext i; simp only [fset, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega,
      sum_insert (by simp [fset]), slopes_eq_sum_increments m (Nat.lt_of_succ_lt hm),
      DelayCostFunction.prevSlope_def]; simp
private lemma linearizedDelayCost_eq_abel_sum (δ : Fin (c.numPieces + 1) → ℝ) :
    linearizedDelayCost c δ = ∑ i : Fin c.numPieces,
      (c.slopes i - c.prevSlope i) * ∑ j ∈ univ.filter (i ≤ ·), δ j.succ := by
  rw [linearizedDelayCost_apply]; have h1 (j : Fin c.numPieces) : c.slopes j * δ j.succ =
      ∑ i : Fin c.numPieces, if i ≤ j then (c.slopes i - c.prevSlope i) * δ j.succ else 0 := by
    rw [← sum_filter, ← sum_mul, ← slopes_eq_sum_increments c j.1 j.2]; rfl
  simp_rw [h1]; rw [sum_comm]; refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_filter, mul_sum]; exact sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
private lemma sum_lt_slice_le_breakpoint {δ : Fin (c.numPieces + 1) → ℝ}
    (hub : ∀ (j : Fin c.numPieces) (hj : j.1 + 1 < c.numPieces),
      δ j.succ ≤ c.breakpoints ⟨j.1 + 1, hj⟩ - c.breakpoints j) : ∀ (n : ℕ) (hn : n < c.numPieces),
      (∑ j ∈ fset c (· < n), δ j.succ) ≤
        c.breakpoints ⟨n, hn⟩ - c.breakpoints ⟨0, Nat.zero_lt_of_lt hn⟩
  | 0, _ => by rw [show fset c (· < 0) = ∅ by ext j; simp [fset], sum_empty, sub_self]
  | n + 1, hn => by
    have hn' := Nat.lt_of_succ_lt hn
    rw [show fset c (· < n + 1) = insert ⟨n, hn'⟩ (fset c (· < n)) by
      ext j; simp only [fset, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega,
      sum_insert (by simp [fset])]; linarith [hub ⟨n, hn'⟩ hn, sum_lt_slice_le_breakpoint hub n hn']
/-- Every feasible PWL slice vector `δ` at `ξ` satisfies `c ξ ≤ linearizedDelayCost c δ`. -/
theorem pwlLinearization_valid (ξ : ℝ) (δ : Fin (c.numPieces + 1) → ℝ)
    (hδ : IsPWLLinearizationFeasible c ξ δ) : c ξ ≤ linearizedDelayCost c δ := by
  rcases hδ with ⟨hδ0, hδ_nn, hδ_ub, hξ_eq⟩; rw [c.eval_def, linearizedDelayCost_eq_abel_sum]
  refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (max_le ?_ (sum_nonneg fun j _ ↦ hδ_nn j)) (c.sub_prevSlope_pos i).le
  rw [Fin.sum_univ_succ] at hξ_eq
  have hsplit := (sum_filter_add_sum_filter_not univ (· < i) fun j ↦ δ j.succ).symm
  rw [show univ.filter (fun j : Fin c.numPieces ↦ ¬ j < i) = univ.filter (i ≤ ·) by
    ext j; simp [not_lt]] at hsplit; have hbp := sum_lt_slice_le_breakpoint c hδ_ub i.1 i.2
  rw [c.first_breakpoint_zero i.pos, sub_zero] at hbp
  change (∑ j ∈ univ.filter (· < i), δ j.succ) ≤ _ at hbp; linarith
/-- Canonical slope-interval decomposition of `ξ : ℝ` attaining `linearizedDelayCost c δ = c ξ`. -/
def canonicalPWLSlice (ξ : ℝ) : Fin (c.numPieces + 1) → ℝ :=
  Fin.cases (min ξ 0) fun j ↦ if hj : j.1 + 1 < c.numPieces
    then min (max (ξ - c.breakpoints j) 0) (c.breakpoints ⟨j.1 + 1, hj⟩ - c.breakpoints j)
    else max (ξ - c.breakpoints j) 0
@[simp] theorem canonicalPWLSlice_zero (ξ : ℝ) : canonicalPWLSlice c ξ 0 = min ξ 0 := Fin.cases_zero
@[simp] theorem canonicalPWLSlice_succ (ξ : ℝ) (j : Fin c.numPieces) :
    canonicalPWLSlice c ξ j.succ = if hj : j.1 + 1 < c.numPieces
      then min (max (ξ - c.breakpoints j) 0) (c.breakpoints ⟨j.1 + 1, hj⟩ - c.breakpoints j)
      else max (ξ - c.breakpoints j) 0 := Fin.cases_succ j
private lemma tail_sum_canonicalPWLSlice (ξ : ℝ) :
    ∀ (d m : ℕ) (hm : m < c.numPieces), m + d = c.numPieces - 1 →
      (∑ j ∈ fset c (m ≤ ·), canonicalPWLSlice c ξ j.succ) = max (ξ - c.breakpoints ⟨m, hm⟩) 0
  | 0, m, hm, _ => by
    have hlast : ¬ m + 1 < c.numPieces := by omega
    rw [show fset c (m ≤ ·) = {⟨m, hm⟩} by
      ext j; simp only [fset, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega,
      sum_singleton, canonicalPWLSlice_succ]; simp only [hlast, ↓reduceDIte]
  | d + 1, m, hm, _ => by
    have hm1 : m + 1 < c.numPieces := by omega
    have hbp_le := c.strictMono_breakpoints.monotone
      (Fin.le_def.mpr (Nat.le_succ m) : (⟨m, hm⟩ : Fin c.numPieces) ≤ ⟨m + 1, hm1⟩)
    rw [show fset c (m ≤ ·) = insert ⟨m, hm⟩ (fset c (m + 1 ≤ ·)) by
      ext j; simp only [fset, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega,
      sum_insert (by simp [fset]), tail_sum_canonicalPWLSlice ξ d (m + 1) hm1 (by omega),
      canonicalPWLSlice_succ]; simp only [hm1, ↓reduceDIte, min_max_sub_eq_sub_max hbp_le]; ring
/-- When `0 < c.numPieces`, `canonicalPWLSlice c ξ` satisfies `IsPWLLinearizationFeasible`. -/
theorem isPWLLinearizationFeasible_canonicalPWLSlice (hJ : 0 < c.numPieces) (ξ : ℝ) :
    IsPWLLinearizationFeasible c ξ (canonicalPWLSlice c ξ) := by
  refine ⟨by rw [canonicalPWLSlice_zero]; exact min_le_right ξ 0, fun j ↦ ?_, fun j hj ↦ ?_, ?_⟩
  · rw [canonicalPWLSlice_succ]; split_ifs with hj
    exacts [le_min (le_max_right _ _) (sub_nonneg.mpr
      (c.strictMono_breakpoints.monotone (Fin.le_def.mpr (Nat.le_succ j.1)))), le_max_right _ _]
  · rw [canonicalPWLSlice_succ]; simp only [hj, ↓reduceDIte]; exact min_le_right _ _
  · rw [Fin.sum_univ_succ, canonicalPWLSlice_zero,
      show (univ : Finset (Fin c.numPieces)) = fset c (0 ≤ ·) by ext j; simp [fset],
      tail_sum_canonicalPWLSlice c ξ (c.numPieces - 1) 0 hJ (by omega),
      c.first_breakpoint_zero hJ, sub_zero]; rcases le_total ξ 0 with hle | hge
    exacts [by rw [min_eq_left hle, max_eq_right hle, add_zero],
      by rw [min_eq_right hge, max_eq_left hge, zero_add]]
/-- `linearizedDelayCost` evaluated at `canonicalPWLSlice c ξ` equals `c ξ`. -/
theorem linearizedDelayCost_canonicalPWLSlice (ξ : ℝ) :
    linearizedDelayCost c (canonicalPWLSlice c ξ) = c ξ := by
  rw [linearizedDelayCost_eq_abel_sum, c.eval_def]; refine sum_congr rfl fun i _ ↦ ?_
  change _ * (∑ j ∈ fset c (i.1 ≤ ·), _) = _
  rw [tail_sum_canonicalPWLSlice c ξ (c.numPieces - 1 - i.1) i.1 i.2 (by omega)]
/-- Exactness of single-activity PWL linearization when `0 < c.numPieces`. -/
theorem exists_pwlLinearization_eq (hJ : 0 < c.numPieces) (ξ : ℝ) :
    ∃ δ, IsPWLLinearizationFeasible c ξ δ ∧ linearizedDelayCost c δ = c ξ :=
  ⟨canonicalPWLSlice c ξ, isPWLLinearizationFeasible_canonicalPWLSlice c hJ ξ,
    linearizedDelayCost_canonicalPWLSlice c ξ⟩
end PWL

/-! ### 4. Complete Stochastic MILP, Dantzig-Wolfe Decomposition, and Sum Discrepancy -/
/-- Feasibility predicate of the complete extended compact stochastic MILP. -/
def IsStochCompactMIPFeasible [Fintype I] [Fintype V] (S : ActivitySchedule I V K)
    (cDelay : DelayCostFunction) (ε : V → Scen → ℝ) (D : Digraph (ConnVertex V))
    (y : I → ConnVertex V → ConnVertex V → ℝ) (ξ : V → Scen → ℝ)
    (δ : V → Scen → Fin (cDelay.numPieces + 1) → ℝ) : Prop :=
  IsDetMIPFeasible S D y ∧ SatisfiesEpigraphDelayProp S ε y ξ ∧
  ∀ v s, IsPWLLinearizationFeasible cDelay (ξ v s) (δ v s)
/-- Dantzig-Wolfe arc-flow substitution `y^i_a = ∑_{r ∋ a} α^i_r`. -/
noncomputable def dantzigWolfeArcFlow {D : I → Digraph (ConnVertex V)}
    (Rset : ∀ i : I, Finset (AircraftRoute D i)) (α : ∀ i : I, AircraftRoute D i → ℝ) (i : I)
    (u w : ConnVertex V) : ℝ := ∑ r ∈ Rset i, routeIndicatorFlow r u w * α i r
private lemma isLeast_iff_of_subset_of_forall_le {A B : Set ℝ} (hAB : A ⊆ B)
    (hle : ∀ b ∈ B, ∃ a ∈ A, a ≤ b) (v : ℝ) : IsLeast B v ↔ IsLeast A v :=
  ⟨fun ⟨hvB, hmin⟩ ↦ let ⟨_, haA, hav⟩ := hle v hvB
    ⟨le_antisymm (hmin (hAB haA)) hav ▸ haA, fun _ hx ↦ hmin (hAB hx)⟩,
   fun ⟨hvA, hmin⟩ ↦ ⟨hAB hvA, fun b hb ↦ let ⟨_, haA, hab⟩ := hle b hb; (hmin haA).trans hab⟩⟩
section StochMIP
variable [Fintype I] [Fintype V] [Fintype Scen] (S : ActivitySchedule I V K) (legCost : I → V → ℝ)
  (connCost : I → ConnVertex V → ConnVertex V → ℝ) (cDelay : DelayCostFunction)
/-- Leg-summed stochastic compact MILP objective matching the SAA formulation. -/
noncomputable def stochCompactMIPObj (y : I → ConnVertex V → ConnVertex V → ℝ)
    (δ : V → Scen → Fin (cDelay.numPieces + 1) → ℝ) : ℝ := detMIPObj S legCost connCost y +
  (∑ s : Scen, ∑ ℓ ∈ S.legsFinset, linearizedDelayCost cDelay (δ ℓ s)) / (Fintype.card Scen : ℝ)
/-- Literal all-activities stochastic compact MILP objective summing over all `v : V`. -/
noncomputable def literalAllActStochCompactMIPObj (y : I → ConnVertex V → ConnVertex V → ℝ)
    (δ : V → Scen → Fin (cDelay.numPieces + 1) → ℝ) : ℝ := detMIPObj S legCost connCost y +
  (∑ s : Scen, ∑ v : V, linearizedDelayCost cDelay (δ v s)) / (Fintype.card Scen : ℝ)
/-- Dantzig-Wolfe equivalence between feasible route decisions and set-partitioning MIP solutions
over `allRoutesFinset` via `dantzigWolfeArcFlow`. -/
theorem dantzigWolfe_setPartitioning_equiv (ε : V → Scen → ℝ) {D : Digraph (ConnVertex V)}
    (hD : D ≤ S.connectionDigraph) :
    let Rfull := fun i ↦ allRoutesFinset (S.isAcyclic_aircraftSubdigraph hD i)
    (∀ routes, IsFeasibleDecision (S.aircraftSubdigraph D) routes →
      ∃ α, IsSetPartitioningMIPFeasible S Rfull α ∧
        dantzigWolfeArcFlow Rfull α = (fun i ↦ routeIndicatorFlow (routes i)) ∧
        setPartitioningMIPObj S legCost connCost cDelay ε Rfull α =
          decisionTotalSAACost S legCost connCost cDelay ε routes) ∧
    ∀ α, IsSetPartitioningMIPFeasible S Rfull α →
      ∃ routes, IsFeasibleDecision (S.aircraftSubdigraph D) routes ∧
        dantzigWolfeArcFlow Rfull α = (fun i ↦ routeIndicatorFlow (routes i)) ∧
        setPartitioningMIPObj S legCost connCost cDelay ε Rfull α =
          decisionTotalSAACost S legCost connCost cDelay ε routes := by classical
  intro Rfull; let D' := S.aircraftSubdigraph D
  have hpack (routes : ∀ i, AircraftRoute D' i) (α : ∀ i, AircraftRoute D' i → ℝ)
      (hα : ∀ i r, α i r = if r = routes i then 1 else 0) :
      dantzigWolfeArcFlow Rfull α = (fun i ↦ routeIndicatorFlow (routes i)) ∧
        setPartitioningMIPObj S legCost connCost cDelay ε Rfull α =
          decisionTotalSAACost S legCost connCost cDelay ε routes :=
    ⟨by ext i u w; simp [dantzigWolfeArcFlow, Rfull, hα, mul_ite],
      by simp [setPartitioningMIPObj_def, decisionTotalSAACost_def, Rfull, hα, mul_ite]⟩
  refine ⟨fun routes hfeas ↦ ?_, fun α hα ↦ ?_⟩
  · let α : ∀ i, AircraftRoute D' i → ℝ := fun i r ↦ if r = routes i then 1 else 0
    refine ⟨α, ?_, hpack routes α fun _ _ ↦ rfl⟩; rw [isSetPartitioningMIPFeasible_def]
    refine ⟨fun _ _ _ ↦ Optimization.isBinary_ite _, fun ℓ _ ↦ ?_, fun i ↦ by simp [α, Rfull]⟩
    simp_rw [α, sum_ite_eq', mem_filter, Rfull, mem_allRoutesFinset, true_and]
    exact sum_ite_one_zero_eq_one_iff.mpr (isFeasibleDecision_iff.mp hfeas ℓ)
  · rw [isSetPartitioningMIPFeasible_def] at hα; rcases hα with ⟨hbin, hlegs, hsum⟩
    have hex (i) : ∃! r : AircraftRoute D' i, α i r = 1 := by
      let _ : Fintype (AircraftRoute D' i) := ⟨Rfull i, mem_allRoutesFinset _⟩
      have hite : ∀ r ∈ Rfull i, α i r = if α i r = 1 then 1 else 0 := fun r hr ↦ by
        rcases (Optimization.isBinary_iff _).mp (hbin i r hr) with h0 | h1 <;> simp [*]
      exact sum_ite_one_zero_eq_one_iff.mp
        (show ∑ r ∈ Rfull i, _ = 1 by rw [← sum_congr rfl hite, hsum i])
    let routes : ∀ i, AircraftRoute D' i := fun i ↦ (hex i).choose
    have hα_eq (i r) : α i r = if r = routes i then 1 else 0 := by
      by_cases hr : r = routes i <;> simp only [hr, ↓reduceIte]
      exacts [(hex i).choose_spec.1,
        (hbin i r (mem_allRoutesFinset _ r)).resolve_right fun h1 ↦ hr ((hex i).choose_spec.2 r h1)]
    refine ⟨routes, (isFeasibleDecision_aircraftSubdigraph_iff S (fun _ ↦ hD) routes).mpr
      fun ℓ hℓ ↦ ?_, hpack routes α hα_eq⟩; have h1 := hlegs ℓ hℓ
    simp_rw [hα_eq, sum_ite_eq', mem_filter, Rfull, mem_allRoutesFinset, true_and] at h1
    exact sum_ite_one_zero_eq_one_iff.mp h1
/-- When `D ≤ S.connectionDigraph` and `0 < cDelay.numPieces`, the minimum values (`IsLeast`) of
`stochCompactMIPObj`, `decisionTotalSAACost`, and `setPartitioningMIPObj` coincide. -/
theorem stochCompactMIP_min_equiv (hJ : 0 < cDelay.numPieces) (ε : V → Scen → ℝ)
    {D : Digraph (ConnVertex V)} (hD : D ≤ S.connectionDigraph) (val : ℝ) :
    let Rfull := fun i ↦ allRoutesFinset (S.isAcyclic_aircraftSubdigraph hD i)
    (IsLeast {v | ∃ y ξ δ, IsStochCompactMIPFeasible S cDelay ε D y ξ δ ∧
        stochCompactMIPObj S legCost connCost cDelay y δ = v} val ↔
      IsLeast {v | ∃ routes, IsFeasibleDecision (S.aircraftSubdigraph D) routes ∧
        decisionTotalSAACost S legCost connCost cDelay ε routes = v} val) ∧
    (IsLeast {v | ∃ y ξ δ, IsStochCompactMIPFeasible S cDelay ε D y ξ δ ∧
        stochCompactMIPObj S legCost connCost cDelay y δ = v} val ↔
      IsLeast {v | ∃ α, IsSetPartitioningMIPFeasible S Rfull α ∧
        setPartitioningMIPObj S legCost connCost cDelay ε Rfull α = v} val) := by
  intro Rfull; have hacyc := S.isAcyclic_aircraftSubdigraph hD
  have hd (i) := (S.aircraftSubdigraph_le D i).trans hD
  have hDW := dantzigWolfe_setPartitioning_equiv S legCost connCost cDelay ε hD
  let A := {v | ∃ routes, IsFeasibleDecision (S.aircraftSubdigraph D) routes ∧
    decisionTotalSAACost S legCost connCost cDelay ε routes = v}
  let B := {v | ∃ y ξ δ, IsStochCompactMIPFeasible S cDelay ε D y ξ δ ∧
    stochCompactMIPObj S legCost connCost cDelay y δ = v}
  have hleast : IsLeast B val ↔ IsLeast A val := isLeast_iff_of_subset_of_forall_le (A := A)
    (B := B) (fun _ ⟨r, hr, hv⟩ ↦ let ξ₀ v s := decisionArrDelay S ε s hr v
      ⟨fun i ↦ routeIndicatorFlow (r i), ξ₀, fun v s ↦ canonicalPWLSlice cDelay (ξ₀ v s),
        ⟨isDetMIPFeasible_rif S hD hr, (epigraphDelayProp_lower_bound_and_tight S ε hd hr).1,
          fun _ _ ↦ isPWLLinearizationFeasible_canonicalPWLSlice cDelay hJ _⟩, by
        rw [stochCompactMIPObj, detMIPObj_rif S legCost connCost hacyc r, ← hv,
          decisionTotalSAACost_eq_legs_sum S ε legCost connCost cDelay hacyc hr]
        simp_rw [linearizedDelayCost_canonicalPWLSlice]; rfl⟩)
    (fun _ ⟨y, ξ, δ, ⟨hdet, hepi, hpwl⟩, hv⟩ ↦ by
      obtain ⟨r, ⟨hf, rfl⟩, -⟩ := (detMIP_equiv_feasibleDecision S legCost connCost hD y).1.mp hdet
      exact ⟨_, ⟨r, hf, rfl⟩, by
        rw [← hv, decisionTotalSAACost_eq_legs_sum S ε legCost connCost cDelay hacyc hf,
          stochCompactMIPObj, detMIPObj_rif S legCost connCost hacyc r]
        exact add_le_add le_rfl (div_le_div_of_nonneg_right
          (sum_le_sum fun s _ ↦ sum_le_sum fun ℓ _ ↦ (cDelay.monotone_eval
            ((epigraphDelayProp_lower_bound_and_tight S ε hd hf).2 ξ hepi ℓ s)).trans
              (pwlLinearization_valid cDelay (ξ ℓ s) (δ ℓ s) (hpwl ℓ s))) (Nat.cast_nonneg _))⟩) val
  have hSP : {v | ∃ α, IsSetPartitioningMIPFeasible S Rfull α ∧
      setPartitioningMIPObj S legCost connCost cDelay ε Rfull α = v} = A := Set.ext fun v ↦
    ⟨fun ⟨α, hα, hv⟩ ↦ by obtain ⟨r, hr, -, ho⟩ := hDW.2 α hα; exact ⟨r, hr, ho ▸ hv⟩,
      fun ⟨r, hr, hv⟩ ↦ by obtain ⟨α, hα, -, ho⟩ := hDW.1 r hr; exact ⟨α, hα, ho.trans hv⟩⟩
  exact ⟨hleast, hSP ▸ hleast⟩
end StochMIP
/-- For every `cDelay` (`0 < cDelay.numPieces`) and finite nonempty `Scen`, there exists a schedule
(`0 ∈ S.legs`, `1 ∈ S.maintenances 0`, `0 < ε 1 s`) where `literalAllActStochCompactMIPObj` has
minimum `cDelay 1 > 0`, strictly exceeding `0` for `decisionTotalSAACost` and
`setPartitioningMIPObj`. -/
theorem exists_compactMIP_all_activities_sum_discrepancy (Scen : Type*) [Fintype Scen]
    [Nonempty Scen] (cDelay : DelayCostFunction) (hJ : 0 < cDelay.numPieces) :
    ∃ (S : ActivitySchedule (Fin 1) (Fin 2) (Fin 1)) (legCost : Fin 1 → Fin 2 → ℝ)
      (connCost : Fin 1 → ConnVertex (Fin 2) → ConnVertex (Fin 2) → ℝ) (ε : Fin 2 → Scen → ℝ),
      (0 : Fin 2) ∈ S.legs ∧ (1 : Fin 2) ∈ S.maintenances 0 ∧ (∀ s : Scen, 0 < ε 1 s) ∧
      0 < cDelay 1 ∧
      IsLeast {v | ∃ routes, IsFeasibleDecision (S.aircraftSubdigraph S.connectionDigraph) routes ∧
        decisionTotalSAACost S legCost connCost cDelay ε routes = v} 0 ∧
      IsLeast {v | ∃ α, IsSetPartitioningMIPFeasible S
          (fun i ↦ allRoutesFinset (S.isAcyclic_aircraftSubdigraph le_rfl i)) α ∧
        setPartitioningMIPObj S legCost connCost cDelay ε
          (fun i ↦ allRoutesFinset (S.isAcyclic_aircraftSubdigraph le_rfl i)) α = v} 0 ∧
      IsLeast {v | ∃ y ξ δ, IsStochCompactMIPFeasible S cDelay ε S.connectionDigraph y ξ δ ∧
        literalAllActStochCompactMIPObj S legCost connCost cDelay y δ = v} (cDelay 1) := by
  let S : ActivitySchedule (Fin 1) (Fin 2) (Fin 1) :=
    { legs := {0}, maintenances := fun _ ↦ {1}, depAirport := 0, arrAirport := 0,
      disjoint_legs_maintenances := fun _ ↦ by simp, maintenance_airport_eq := fun _ _ _ ↦ rfl,
      pairwise_disjoint_maintenances := fun i j hne ↦ (hne (Subsingleton.elim i j)).elim,
      mem_legs_or_maintenances := fun v ↦ by fin_cases v; exacts [.inl rfl, .inr ⟨0, rfl⟩],
      schedDep := fun v ↦ if v = 0 then 0 else 2, schedArr := fun v ↦ if v = 0 then 1 else 3,
      schedDep_lt_schedArr := fun v ↦ by fin_cases v <;> norm_num, schedTurnTime := 0,
      minTurnTime := 0, minTurnTime_nonneg := fun _ ↦ le_rfl, firstActivity := 0,
      mandatoryConns := ∅ }
  let D₀ := S.aircraftSubdigraph S.connectionDigraph
  let ε : Fin 2 → Scen → ℝ := fun v _ ↦ if v = 0 then 0 else 1
  have hc1 : 0 < cDelay 1 := by
    rw [cDelay.eval_def]; have hle := single_le_sum (f := fun j ↦
      (cDelay.slopes j - cDelay.prevSlope j) * max (1 - cDelay.breakpoints j) 0)
      (fun j _ ↦ mul_nonneg (cDelay.sub_prevSlope_pos j).le (le_max_right _ _)) (mem_univ ⟨0, hJ⟩)
    rw [cDelay.first_breakpoint_zero hJ, sub_zero, max_eq_left zero_le_one, mul_one] at hle
    exact (cDelay.sub_prevSlope_pos ⟨0, hJ⟩).trans_le hle
  have hadj0 : (D₀ 0).Adj .source (.act 0) := by simp [D₀, S.connectionDigraph_adj_source_act, S]
  have hadj01 : (D₀ 0).Adj (.act 0) (.act 1) := by
    simp only [D₀, S.aircraftSubdigraph_adj, S.connectionDigraph_adj_act_act, S]; norm_num
  have hadj1 : (D₀ 0).Adj (.act 1) .sink := by simp [D₀, S.connectionDigraph_adj_act_sink, S]
  let nil0 := TauCeti.ArrowWalk.nil (Q := (D₀ 0).AdjHom) ConnVertex.source
  let r₀ : AircraftRoute D₀ 0 := ((nil0.cons ⟨hadj0⟩).cons ⟨hadj01⟩).cons ⟨hadj1⟩
  let routes₀ : ∀ i : Fin 1, AircraftRoute D₀ i := fun | ⟨0, _⟩ => r₀
  have hfeas₀ : IsFeasibleDecision D₀ routes₀ :=
    (isFeasibleDecision_aircraftSubdigraph_iff S (fun _ ↦ le_rfl) routes₀).mpr fun ℓ hℓ ↦ by
      rcases Set.mem_singleton_iff.mp hℓ with rfl
      exact ⟨0, routeVisits_iff.mpr (S.aircraftSubdigraph_walk_visits_firstActivity r₀),
        fun j _ ↦ Subsingleton.elim j 0⟩
  have hacyc := S.isAcyclic_aircraftSubdigraph (le_rfl : S.connectionDigraph ≤ S.connectionDigraph)
  have hm0 : ⟨.source, .act 0, ⟨hadj0⟩⟩ ∈ r₀.arrows ∧ ⟨.act 0, .act 1, ⟨hadj01⟩⟩ ∈ r₀.arrows := by
    simp [r₀, nil0, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil]
  have hdel0 (s) : decisionArrDelay S ε s hfeas₀ 0 = 0 := by
    rw [decisionArrDelay_eq_of_source_arrow S ε s hacyc hfeas₀ hm0.1]; simp [ε]
  have hdel1 (s) : decisionArrDelay S ε s hfeas₀ 1 = 1 := by
    rw [decisionArrDelay_eq_of_act_arrow S ε s hacyc hfeas₀ hm0.2, hdel0 s]
    norm_num [ε, S, ActivitySchedule.slack_apply]
  have hop0 (i) (r : AircraftRoute D₀ i) : routeOperationalCost S 0 0 i r = 0 := by
    simp [routeOperationalCost_def]
  have hdet0 (y) : detMIPObj S 0 0 y = 0 := by simp [detMIPObj]
  have hsaa : IsLeast {v | ∃ r, IsFeasibleDecision D₀ r ∧
      decisionTotalSAACost S 0 0 cDelay ε r = v} 0 := ⟨⟨routes₀, hfeas₀, by
      rw [decisionTotalSAACost_eq_legs_sum S ε 0 0 cDelay hacyc hfeas₀,
        show S.legsFinset = {0} by ext v; fin_cases v <;> simp [S]]; simp [hop0, hdel0]⟩,
    fun _ ⟨r, _, heq⟩ ↦ by
      rw [← heq, decisionTotalSAACost_def]; refine sum_nonneg fun i _ ↦ ?_
      rw [routeTotalCost_def, hop0, zero_add]; exact routeSAADelayCost_nonneg S cDelay ε (r i)⟩
  have heq0 := stochCompactMIP_min_equiv S 0 0 cDelay hJ ε le_rfl 0
  refine ⟨S, 0, 0, ε, rfl, rfl, fun _ ↦ by simp [ε], hc1, hsaa, heq0.2.mp (heq0.1.mpr hsaa),
    ⟨⟨fun i ↦ routeIndicatorFlow (routes₀ i), fun v s ↦ decisionArrDelay S ε s hfeas₀ v,
      fun v s ↦ canonicalPWLSlice cDelay (decisionArrDelay S ε s hfeas₀ v),
      ⟨isDetMIPFeasible_rif S le_rfl hfeas₀, (epigraphDelayProp_lower_bound_and_tight S ε
        (fun i ↦ S.aircraftSubdigraph_le S.connectionDigraph i) hfeas₀).1,
        fun _ _ ↦ isPWLLinearizationFeasible_canonicalPWLSlice cDelay hJ _⟩, ?_⟩, ?_⟩⟩
  · have hne : (Fintype.card Scen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [literalAllActStochCompactMIPObj, hdet0, zero_add]
    simp_rw [linearizedDelayCost_canonicalPWLSlice, Fin.sum_univ_two, hdel0, hdel1,
      DelayCostFunction.eval_zero, zero_add, sum_const, card_univ, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hne]
  · rintro _ ⟨y, ξ, δ, ⟨_, ⟨_, hepi2⟩, hpwl⟩, rfl⟩
    rw [literalAllActStochCompactMIPObj, hdet0, zero_add,
      le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos),
      ← show ∑ _s : Scen, cDelay 1 = cDelay 1 * Fintype.card Scen by
        rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]]
    refine sum_le_sum fun s _ ↦ ?_; rw [Fin.sum_univ_two]
    have h1_ge : 1 ≤ ξ 1 s := by simpa [ε] using hepi2 1 s
    linarith [(cDelay.eval_nonneg (ξ 0 s)).trans (pwlLinearization_valid cDelay _ _ (hpwl 0 s)),
      (cDelay.monotone_eval h1_ge).trans (pwlLinearization_valid cDelay _ _ (hpwl 1 s))]
end Papers.arxiv_2602_10866
