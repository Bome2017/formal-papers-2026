module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Léa Ninite, Adrien Banse, Guillaume O.
   Berger, Raphaël M. Jungers, "Robust Optimal Control of Arbitrarily Switched Systems: A
   Path-Complete Framework", arXiv:2607.15055, https://arxiv.org/abs/2607.15055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_15055.PathCompleteGraphs
public import Papers.arxiv_2607_15055.ProblemAndBellman

/-!
# Deriving Path-Complete Control Policies and Certified Upper Bounds

Formalization of Section 4 (`\label{section:ub_general_results}`, Theorem 1, Corollaries 1 and 2)
and the overview construction in Figure 1 (`\label{fig:overview}`) of Ninite–Banse–Berger–Jungers
(2026), built on `PaperLib.Optimization.Control.SwitchedBellman` under standard Lean axioms.

## Main declarations

- **Graph-based Bellman inequalities and path-complete value/policy**: `GraphBellmanIneq`
  (with `_def`, `_iff`), `pathCompleteValue` (with `_def`, `nonneg_pathCompleteValue`,
  `ofReal_pathCompleteValue_eq`), `pathCompletePolicyMinimizer` (with `_spec`), and
  `pathCompletePolicy` (with `_def`, `_apply`).
- **Theorem 1 (`upperBound_general`)**: over any reachability graph `(nodes, H)` of a
  path-complete labeled digraph `G` and function template `T ⊆ nonnegStateFun n`, any solution
  `({V_α}, {π_A})` to `GraphBellmanIneq` induces a policy `φ(x) = π_{A⋆(x)}(x)` and value
  function `V(x) = min_{A ∈ nodes} max_{α ∈ A} V_α(x)` satisfying `RobustBellmanIneq` and
  `J⋆(x) ≤ J^φ(x) ≤ V(x)` everywhere.
- **Figure 1 (`fig1Overview_robustBellmanIneq`)**: exact 2-node complete-graph specialization
  from Figure 1 (`\label{fig:overview}`).
- **Corollary 1 (`corollary_complete_case`)**: specialization to complete graphs via the singleton
  reachability graph `Digraph.singletonNodes S`, yielding `V(x) = min_{α ∈ S} V_α(x)` and
  `φ(x) = π_{κ(x)}(x)`.
- **Corollary 2 (`corollary_cocomplete_case`)**: specialization to co-complete graphs via the
  universal singleton-node reachability graph `Digraph.univNodes S`, yielding
  `V(x) = max_{α ∈ S} V_α(x)`.
- **Non-vacuity witness (`fig3_fig4H1_upperBound_witness`)**: instantiation of Theorem 1 on the
  4-node path-complete graph of Figure 3 (`fig3Graph`) and its 2-node reachability graph
  $\mathcal{H}_1$ of Figure 4 (`fig4H1Graph`), which is neither complete nor co-complete.

## Source correspondence

Formalizes `main.tex` (`arXiv:2607.15055v1`, lines 158–283 and
587–757):
- Figure 1 overview diagram (`\label{fig:overview}`): Section 2.
- Graph-based Bellman inequalities (`\label{eq:inequalities_general_case}`), feedback policy
  (`\label{eq:def_policy}`), value function (`\label{eq:def_value_function_general}`), and
  Theorem 1 (`\label{theorem:upper-bound-general}`): Sections 1 and 2.
- Complete-graph specialization (`\label{corollary:complete_case}`): Section 3.
- Co-complete-graph specialization (`\label{corollary:cocomplete_case}`): Section 4.
- Concrete non-complete, non-cocomplete reachability-graph witness: Section 5.
-/

public section

open scoped ENNReal NNReal

namespace Papers.arxiv_2607_15055

/-! ### Section 1: Graph-Based Bellman Inequalities, Path-Complete Value, and Policy -/

section GraphBellmanDefinitions

variable {M n m : ℕ} {S : Type*}
  (f : Fin M → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
  (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
  (G : Fin M → Digraph S) (nodes : Finset (Finset S))
  (V : S → (Fin n → ℝ) → ℝ) (π : ↥nodes → (Fin n → ℝ) → (Fin m → ℝ))

/-- Graph-based Bellman inequalities (`\label{eq:inequalities_general_case}`): for every state `x`,
every reachability-graph node `A ∈ nodes`, and every labeled edge `(α, β, i)` of `G` with
`α ∈ A`, `V α x ≥ c x (π A x) + V β (f i x (π A x))`. -/
def GraphBellmanIneq : Prop :=
  ∀ (x : Fin n → ℝ) (A : ↥nodes) (α β : S) (i : Fin M),
    α ∈ A.1 → (G i).Adj α β → c x (π A x) + V β (f i x (π A x)) ≤ V α x

theorem graphBellmanIneq_def :
    GraphBellmanIneq f c G nodes V π =
      (∀ (x : Fin n → ℝ) (A : ↥nodes) (α β : S) (i : Fin M),
        α ∈ A.1 → (G i).Adj α β → c x (π A x) + V β (f i x (π A x)) ≤ V α x) := by rfl

@[grind =]
theorem graphBellmanIneq_iff :
    GraphBellmanIneq f c G nodes V π ↔
      ∀ (x : Fin n → ℝ) (A : ↥nodes) (α β : S) (i : Fin M),
        α ∈ A.1 → (G i).Adj α β → c x (π A x) + V β (f i x (π A x)) ≤ V α x := by rfl

end GraphBellmanDefinitions

section PathCompleteAggregation

variable {n : ℕ} {S : Type*} (nodes : Finset (Finset S)) (hne : nodes.Nonempty)
  (hnodes : ∀ A ∈ nodes, A.Nonempty) (V : S → (Fin n → ℝ) → ℝ)

/-- Pointwise min-max path-complete value function (`\label{eq:def_value_function_general}`):
`V(x) = min_{A ∈ nodes} max_{α ∈ A} V α x`. -/
def pathCompleteValue (x : Fin n → ℝ) : ℝ :=
  nodes.attach.inf' hne.attach fun A ↦ A.1.sup' (hnodes A.1 A.2) fun α ↦ V α x

theorem pathCompleteValue_def (x : Fin n → ℝ) :
    pathCompleteValue nodes hne hnodes V x =
      nodes.attach.inf' hne.attach fun A ↦ A.1.sup' (hnodes A.1 A.2) fun α ↦ V α x := by rfl

/-- When every `V α` lies in `nonnegStateFun n`, `pathCompleteValue` also lies in
`nonnegStateFun n`. -/
theorem nonneg_pathCompleteValue (hV : ∀ α : S, V α ∈ nonnegStateFun n) :
    pathCompleteValue nodes hne hnodes V ∈ nonnegStateFun n := by
  rw [mem_nonnegStateFun_iff]; intro x; rw [pathCompleteValue_def]
  refine Finset.le_inf' _ _ fun A _ ↦ ?_
  obtain ⟨α, hα⟩ := hnodes A.1 A.2
  exact le_trans ((mem_nonnegStateFun_iff (V α)).mp (hV α) x)
    (Finset.le_sup' (fun β ↦ V β x) hα)

private lemma ofReal_sup'_eq {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (g : ι → ℝ) :
    ENNReal.ofReal (s.sup' hs g) = s.sup' hs (fun a ↦ ENNReal.ofReal (g a)) := by
  refine le_antisymm ?_ (Finset.sup'_le hs _ fun a ha ↦
    ENNReal.ofReal_le_ofReal (Finset.le_sup' g ha))
  obtain ⟨a, ha, ha_eq⟩ := Finset.exists_mem_eq_sup' hs g
  rw [ha_eq]; exact Finset.le_sup' (fun b ↦ ENNReal.ofReal (g b)) ha

private lemma ofReal_inf'_eq {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (g : ι → ℝ) :
    ENNReal.ofReal (s.inf' hs g) = s.inf' hs (fun a ↦ ENNReal.ofReal (g a)) := by
  refine le_antisymm (Finset.le_inf' hs _ fun a ha ↦
    ENNReal.ofReal_le_ofReal (Finset.inf'_le g ha)) ?_
  obtain ⟨a, ha, ha_eq⟩ := Finset.exists_mem_eq_inf' hs g
  rw [ha_eq]; exact Finset.inf'_le (fun b ↦ ENNReal.ofReal (g b)) ha

/-- Bridge identifying `ENNReal.ofReal (pathCompleteValue nodes hne hnodes V x)` with
`Dynamics.graphBellmanValue` on the lifted extended-real functions. -/
theorem ofReal_pathCompleteValue_eq (x : Fin n → ℝ) :
    ENNReal.ofReal (pathCompleteValue nodes hne hnodes V x) =
      Dynamics.graphBellmanValue nodes hne hnodes
        (fun α y ↦ ENNReal.ofReal (V α y)) x := by
  rw [pathCompleteValue_def, Dynamics.graphBellmanValue_def, ofReal_inf'_eq]
  congr 1; funext A; exact ofReal_sup'_eq A.1 (hnodes A.1 A.2) (fun α ↦ V α x)

/-- Canonical selector `A⋆(x) ∈ argmin_{A ∈ nodes} max_{α ∈ A} V α x` (`\label{eq:def_policy}`). -/
noncomputable def pathCompletePolicyMinimizer (x : Fin n → ℝ) : ↥nodes :=
  (nodes.attach.exists_min_image
    (fun A : ↥nodes ↦ A.1.sup' (hnodes A.1 A.2) fun α ↦ V α x) hne.attach).choose

/-- Attainment specification for `pathCompletePolicyMinimizer`:
`max_{α ∈ A⋆(x)} V α x = pathCompleteValue nodes hne hnodes V x`. -/
theorem pathCompletePolicyMinimizer_spec (x : Fin n → ℝ) :
    ((pathCompletePolicyMinimizer nodes hne hnodes V x).1.sup'
      (hnodes _ (pathCompletePolicyMinimizer nodes hne hnodes V x).2) fun α ↦ V α x) =
      pathCompleteValue nodes hne hnodes V x := by
  have hspec := (nodes.attach.exists_min_image
    (fun A : ↥nodes ↦ A.1.sup' (hnodes A.1 A.2) fun α ↦ V α x) hne.attach).choose_spec
  refine le_antisymm ?_
    (Finset.inf'_le (fun B : ↥nodes ↦ B.1.sup' (hnodes B.1 B.2) fun α ↦ V α x)
      (Finset.mem_attach nodes _))
  rw [pathCompleteValue_def]
  exact Finset.le_inf' _ _ fun B _ ↦ hspec.2 B (Finset.mem_attach nodes B)

end PathCompleteAggregation

section PathCompletePolicyDef

variable {n m : ℕ} {S : Type*} {nodes : Finset (Finset S)}
  (π : ↥nodes → (Fin n → ℝ) → (Fin m → ℝ)) (Astar : (Fin n → ℝ) → ↥nodes)

/-- Feedback control policy `φ(x) = π_{A⋆(x)}(x)` (`\label{eq:def_policy}`). -/
def pathCompletePolicy (x : Fin n → ℝ) : Fin m → ℝ := π (Astar x) x

theorem pathCompletePolicy_def : pathCompletePolicy π Astar = fun x ↦ π (Astar x) x := by rfl

@[simp, grind =]
lemma pathCompletePolicy_apply (x : Fin n → ℝ) :
    pathCompletePolicy π Astar x = π (Astar x) x := by rfl

end PathCompletePolicyDef

/-! ### Section 2: Theorem 1 — Path-Complete Control Policies and Upper Bounds -/

section TheoremOne

/-- Intermediate step in the proof of Theorem 1 (`main.tex`, lines 630–655): along any
reachability graph `(nodes, H)` of `G`, any solution `(V, π)` to `GraphBellmanIneq` and any
minimizing selector `Astar` yield `RobustBellmanIneq` for `pathCompletePolicy π Astar` and
`pathCompleteValue nodes hH.1 hH.2.1 V`. -/
theorem robustBellmanIneq_of_graphBellmanIneq {M n m : ℕ} [NeZero M]
    (f : Fin M → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) {S : Type*} {G : Fin M → Digraph S}
    {nodes : Finset (Finset S)} {H : Fin M → Digraph ↥nodes}
    (hH : Digraph.IsReachabilityGraph G nodes H) (V : S → (Fin n → ℝ) → ℝ)
    (π : ↥nodes → (Fin n → ℝ) → (Fin m → ℝ)) (hineq : GraphBellmanIneq f c G nodes V π)
    (Astar : (Fin n → ℝ) → ↥nodes)
    (hAstar : ∀ x : Fin n → ℝ,
      ((Astar x).1.sup' (hH.2.1 _ (Astar x).2) fun α ↦ V α x) =
        pathCompleteValue nodes hH.1 hH.2.1 V x) :
    RobustBellmanIneq f c (pathCompletePolicy π Astar)
      (pathCompleteValue nodes hH.1 hH.2.1 V) := by
  obtain ⟨_, _, hH_comp, hH_back⟩ := (Digraph.isReachabilityGraph_iff G nodes H).mp hH
  rw [robustBellmanIneq_iff_forall]; intro x i
  rw [pathCompletePolicy_apply]
  obtain ⟨B, hAB⟩ := hH_comp (Astar x) i
  have hB_le : pathCompleteValue nodes hH.1 hH.2.1 V (f i x (π (Astar x) x)) ≤
      B.1.sup' (hH.2.1 B.1 B.2) fun β ↦ V β (f i x (π (Astar x) x)) :=
    Finset.inf'_le (fun C : ↥nodes ↦ C.1.sup' (hH.2.1 C.1 C.2) fun β ↦ V β (f i x (π (Astar x) x)))
      (Finset.mem_attach nodes B)
  have hm : Monotone (fun r : ℝ ↦ c x (π (Astar x) x) + r) :=
    fun _ _ h ↦ add_le_add le_rfl h
  have hsup_le : c x (π (Astar x) x) +
      (B.1.sup' (hH.2.1 B.1 B.2) fun β ↦ V β (f i x (π (Astar x) x))) ≤
      (Astar x).1.sup' (hH.2.1 _ (Astar x).2) fun α ↦ V α x := by
    have hshift : c x (π (Astar x) x) +
        (B.1.sup' (hH.2.1 B.1 B.2) fun β ↦ V β (f i x (π (Astar x) x))) =
        B.1.sup' (hH.2.1 B.1 B.2) fun β ↦ c x (π (Astar x) x) + V β (f i x (π (Astar x) x)) := by
      simpa only [Function.comp_def] using
        Finset.apply_sup'_eq_sup'_comp (hH.2.1 B.1 B.2)
          (fun r : ℝ ↦ c x (π (Astar x) x) + r) hm.map_sup
          (f := fun β ↦ V β (f i x (π (Astar x) x)))
    rw [hshift]
    refine Finset.sup'_le (hH.2.1 B.1 B.2) _ fun β hβ ↦ ?_
    obtain ⟨α, hα, hαβ⟩ := hH_back (Astar x) B i hAB β hβ
    exact le_trans (hineq x (Astar x) α β i hα hαβ) (Finset.le_sup' (fun α' ↦ V α' x) hα)
  linarith [hAstar x]

/-- **Theorem 1 (`\label{theorem:upper-bound-general}`)**: given a reachability graph `(nodes, H)`
of a path-complete labeled digraph `G` (note `hH.isPathComplete : Digraph.IsPathComplete G`), a
function template `T ⊆ nonnegStateFun n`, and `(V, π)` with `∀ α, V α ∈ T` satisfying
`GraphBellmanIneq`, the synthesized policy `φ(x) = π_{A⋆(x)}(x)` and value function
`V(x) = min_{A ∈ nodes} max_{α ∈ A} V α x` satisfy `J⋆(x) ≤ J^φ(x) ≤ V(x)` for all
`x : Fin n → ℝ` (both in `ℝ≥0∞` and as `.toReal` real bounds). -/
theorem upperBound_general {M n m : ℕ} [NeZero M]
    (f : Fin M → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (hc : ∀ y u, 0 ≤ c y u)
    {S : Type*} {G : Fin M → Digraph S} {nodes : Finset (Finset S)}
    {H : Fin M → Digraph ↥nodes} (hH : Digraph.IsReachabilityGraph G nodes H)
    (T : Set ((Fin n → ℝ) → ℝ)) (hT : T ⊆ nonnegStateFun n)
    (V : S → (Fin n → ℝ) → ℝ) (hVT : ∀ α : S, V α ∈ T)
    (π : ↥nodes → (Fin n → ℝ) → (Fin m → ℝ)) (hineq : GraphBellmanIneq f c G nodes V π)
    (Astar : (Fin n → ℝ) → ↥nodes)
    (hAstar : ∀ x : Fin n → ℝ,
      ((Astar x).1.sup' (hH.2.1 _ (Astar x).2) fun α ↦ V α x) =
        pathCompleteValue nodes hH.1 hH.2.1 V x) (x : Fin n → ℝ) :
    Dynamics.optimalValue f (realCostENN c) x ≤
        Dynamics.closedLoopValue f (realCostENN c) (pathCompletePolicy π Astar) x ∧
      Dynamics.closedLoopValue f (realCostENN c) (pathCompletePolicy π Astar) x ≤
        ENNReal.ofReal (pathCompleteValue nodes hH.1 hH.2.1 V x) ∧
      (Dynamics.optimalValue f (realCostENN c) x).toReal ≤
        (Dynamics.closedLoopValue f (realCostENN c) (pathCompletePolicy π Astar) x).toReal ∧
      (Dynamics.closedLoopValue f (realCostENN c) (pathCompletePolicy π Astar) x).toReal ≤
        pathCompleteValue nodes hH.1 hH.2.1 V x := by
  have hV_nn : ∀ y : Fin n → ℝ, 0 ≤ pathCompleteValue nodes hH.1 hH.2.1 V y :=
    (mem_nonnegStateFun_iff _).mp
      (nonneg_pathCompleteValue nodes hH.1 hH.2.1 V fun α ↦ hT (hVT α))
  have hrb : RobustBellmanIneq f c (pathCompletePolicy π Astar)
      (pathCompleteValue nodes hH.1 hH.2.1 V) :=
    robustBellmanIneq_of_graphBellmanIneq f c hH V π hineq Astar hAstar
  have hub := optimalValue_le_closedLoopValue_and_upper f c (pathCompletePolicy π Astar)
    (pathCompleteValue nodes hH.1 hH.2.1 V) x
    (robustBellmanInequality f c (pathCompletePolicy π Astar)
      (pathCompleteValue nodes hH.1 hH.2.1 V) hc hV_nn hrb x)
  have htr := toReal_optimalValue_le_closedLoopValue_and_upper f c (pathCompletePolicy π Astar)
    (pathCompleteValue nodes hH.1 hH.2.1 V) x (hV_nn x) hub.2
  exact ⟨hub.1, hub.2, htr.1, htr.2⟩

/-- Canonical specialization of `upperBound_general` using `pathCompletePolicyMinimizer`. -/
theorem upperBound_general_minimizer {M n m : ℕ} [NeZero M]
    (f : Fin M → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (hc : ∀ y u, 0 ≤ c y u)
    {S : Type*} {G : Fin M → Digraph S} {nodes : Finset (Finset S)}
    {H : Fin M → Digraph ↥nodes} (hH : Digraph.IsReachabilityGraph G nodes H)
    (T : Set ((Fin n → ℝ) → ℝ)) (hT : T ⊆ nonnegStateFun n)
    (V : S → (Fin n → ℝ) → ℝ) (hVT : ∀ α : S, V α ∈ T)
    (π : ↥nodes → (Fin n → ℝ) → (Fin m → ℝ)) (hineq : GraphBellmanIneq f c G nodes V π)
    (x : Fin n → ℝ) :
    let Astar := pathCompletePolicyMinimizer nodes hH.1 hH.2.1 V
    Dynamics.optimalValue f (realCostENN c) x ≤
        Dynamics.closedLoopValue f (realCostENN c) (pathCompletePolicy π Astar) x ∧
      Dynamics.closedLoopValue f (realCostENN c) (pathCompletePolicy π Astar) x ≤
        ENNReal.ofReal (pathCompleteValue nodes hH.1 hH.2.1 V x) ∧
      (Dynamics.optimalValue f (realCostENN c) x).toReal ≤
        (Dynamics.closedLoopValue f (realCostENN c) (pathCompletePolicy π Astar) x).toReal ∧
      (Dynamics.closedLoopValue f (realCostENN c) (pathCompletePolicy π Astar) x).toReal ≤
        pathCompleteValue nodes hH.1 hH.2.1 V x :=
  upperBound_general f c hc hH T hT V hVT π hineq
    (pathCompletePolicyMinimizer nodes hH.1 hH.2.1 V)
    (pathCompletePolicyMinimizer_spec nodes hH.1 hH.2.1 V) x

end TheoremOne

/-! ### Section 3: Corollary 1 — Complete Graphs -/

section CorollaryComplete

/-- Edgewise Bellman inequalities for a complete graph (`\label{eq:corollary_complete}`). -/
def CompleteGraphBellmanIneq {M n m : ℕ} {S : Type*}
    (f : Fin M → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (G : Fin M → Digraph S)
    (V : S → (Fin n → ℝ) → ℝ) (π : S → (Fin n → ℝ) → (Fin m → ℝ)) : Prop :=
  ∀ (x : Fin n → ℝ) (α β : S) (i : Fin M),
    (G i).Adj α β → c x (π α x) + V β (f i x (π α x)) ≤ V α x

theorem completeGraphBellmanIneq_def {M n m : ℕ} {S : Type*}
    (f : Fin M → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (G : Fin M → Digraph S)
    (V : S → (Fin n → ℝ) → ℝ) (π : S → (Fin n → ℝ) → (Fin m → ℝ)) :
    CompleteGraphBellmanIneq f c G V π =
      (∀ (x : Fin n → ℝ) (α β : S) (i : Fin M),
        (G i).Adj α β → c x (π α x) + V β (f i x (π α x)) ≤ V α x) := by rfl

/-- Pointwise minimum value function for a complete graph (`\label{eq:ub_complete}`):
`V(x) = min_{α ∈ S} V α x`. -/
def completeValue {n : ℕ} {S : Type*} [Fintype S] [Nonempty S]
    (V : S → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun α ↦ V α x

theorem completeValue_def {n : ℕ} {S : Type*} [Fintype S] [Nonempty S]
    (V : S → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    completeValue V x = Finset.univ.inf' Finset.univ_nonempty fun α ↦ V α x := by rfl

/-- Pointwise-minimum feedback policy for a complete graph (`\label{eq:policy_complete}`):
`φ(x) = π_{κ(x)}(x)`. -/
def completeMinPolicy {n m : ℕ} {S : Type*}
    (π : S → (Fin n → ℝ) → (Fin m → ℝ)) (κ : (Fin n → ℝ) → S) (x : Fin n → ℝ) : Fin m → ℝ :=
  π (κ x) x

theorem completeMinPolicy_def {n m : ℕ} {S : Type*}
    (π : S → (Fin n → ℝ) → (Fin m → ℝ)) (κ : (Fin n → ℝ) → S) :
    completeMinPolicy π κ = fun x ↦ π (κ x) x := by rfl

@[simp, grind =]
lemma completeMinPolicy_apply {n m : ℕ} {S : Type*}
    (π : S → (Fin n → ℝ) → (Fin m → ℝ)) (κ : (Fin n → ℝ) → S) (x : Fin n → ℝ) :
    completeMinPolicy π κ x = π (κ x) x := by rfl

/-- Canonical node minimizer `κ(x) ∈ argmin_{α ∈ S} V α x` (`\label{eq:policy_complete}`). -/
noncomputable def completePolicySelector {n : ℕ} {S : Type*} [Fintype S] [Nonempty S]
    (V : S → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : S :=
  (Finset.univ.exists_min_image (fun α ↦ V α x) Finset.univ_nonempty).choose

/-- Attainment specification for `completePolicySelector`. -/
theorem completePolicySelector_spec {n : ℕ} {S : Type*} [Fintype S] [Nonempty S]
    (V : S → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    V (completePolicySelector V x) x = completeValue V x := by
  have hspec := (Finset.univ.exists_min_image (fun α ↦ V α x) Finset.univ_nonempty).choose_spec
  refine le_antisymm ?_ (Finset.inf'_le (fun α ↦ V α x) (Finset.mem_univ _))
  rw [completeValue_def]
  exact Finset.le_inf' _ _ fun α _ ↦ hspec.2 α (Finset.mem_univ α)

/-- **Corollary 1 (`\label{corollary:complete_case}`)**: proved via the singleton reachability
graph `Digraph.singletonNodes S` / `Digraph.singletonReachabilityGraph G` and Theorem 1
(`upperBound_general`), matching lines 693–714 of `main.tex`. -/
theorem corollary_complete_case {M n m : ℕ} [NeZero M]
    (f : Fin M → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (hc : ∀ y u, 0 ≤ c y u)
    {S : Type*} [Fintype S] [Nonempty S] {G : Fin M → Digraph S}
    (hG : Digraph.IsComplete G) (T : Set ((Fin n → ℝ) → ℝ)) (hT : T ⊆ nonnegStateFun n)
    (V : S → (Fin n → ℝ) → ℝ) (hVT : ∀ α : S, V α ∈ T)
    (π : S → (Fin n → ℝ) → (Fin m → ℝ)) (hineq : CompleteGraphBellmanIneq f c G V π)
    (κ : (Fin n → ℝ) → S) (hκ : ∀ x : Fin n → ℝ, V (κ x) x = completeValue V x)
    (x : Fin n → ℝ) :
    Dynamics.optimalValue f (realCostENN c) x ≤
        Dynamics.closedLoopValue f (realCostENN c) (completeMinPolicy π κ) x ∧
      Dynamics.closedLoopValue f (realCostENN c) (completeMinPolicy π κ) x ≤
        ENNReal.ofReal (completeValue V x) ∧
      (Dynamics.optimalValue f (realCostENN c) x).toReal ≤
        (Dynamics.closedLoopValue f (realCostENN c) (completeMinPolicy π κ) x).toReal ∧
      (Dynamics.closedLoopValue f (realCostENN c) (completeMinPolicy π κ) x).toReal ≤
        completeValue V x := by
  classical
  let hH : Digraph.IsReachabilityGraph G (Digraph.singletonNodes S)
      (Digraph.singletonReachabilityGraph G) := hG.isReachabilityGraph_singleton
  let πtilde : ↥(Digraph.singletonNodes S) → (Fin n → ℝ) → (Fin m → ℝ) :=
    fun A y ↦ π (Digraph.mem_singletonNodes_iff.mp A.2).choose y
  let Astar : (Fin n → ℝ) → ↥(Digraph.singletonNodes S) :=
    fun y ↦ ⟨{κ y}, Digraph.mem_singletonNodes_iff.mpr ⟨κ y, rfl⟩⟩
  have hval_eq : ∀ y : Fin n → ℝ,
      pathCompleteValue (Digraph.singletonNodes S) hH.1 hH.2.1 V y = completeValue V y := by
    intro y; refine le_antisymm ?_ ?_
    · rw [completeValue_def]; refine Finset.le_inf' _ _ fun α _ ↦ ?_
      let A : ↥(Digraph.singletonNodes S) := ⟨{α}, Digraph.mem_singletonNodes_iff.mpr ⟨α, rfl⟩⟩
      exact le_trans (Finset.inf'_le (fun B : ↥(Digraph.singletonNodes S) ↦
        B.1.sup' (hH.2.1 B.1 B.2) fun β ↦ V β y) (Finset.mem_attach _ A))
        (le_of_eq (Finset.sup'_singleton (fun β ↦ V β y)))
    · rw [pathCompleteValue_def]; refine Finset.le_inf' _ _ fun A _ ↦ ?_
      obtain ⟨α, hα⟩ := Digraph.mem_singletonNodes_iff.mp A.2
      have hsup : A.1.sup' (hH.2.1 A.1 A.2) (fun β ↦ V β y) = V α y := by
        simp only [← hα, Finset.sup'_singleton]
      rw [hsup, completeValue_def]; exact Finset.inf'_le (fun β ↦ V β y) (Finset.mem_univ α)
  have hpol_eq : pathCompletePolicy πtilde Astar = completeMinPolicy π κ := by
    funext y; rw [pathCompletePolicy_apply, completeMinPolicy_apply]; dsimp [πtilde]
    exact congrArg (fun α ↦ π α y)
      (Finset.singleton_injective (Digraph.mem_singletonNodes_iff.mp (Astar y).2).choose_spec)
  have hAstar_spec : ∀ y : Fin n → ℝ,
      ((Astar y).1.sup' (hH.2.1 _ (Astar y).2) fun α ↦ V α y) =
        pathCompleteValue (Digraph.singletonNodes S) hH.1 hH.2.1 V y := fun y ↦ by
    rw [hval_eq y, ← hκ y]; exact Finset.sup'_singleton (fun α ↦ V α y)
  have hineq_sing : GraphBellmanIneq f c G (Digraph.singletonNodes S) V πtilde := by
    intro y A α β i hα hαβ
    have hch : (Digraph.mem_singletonNodes_iff.mp A.2).choose = α := by
      have heq := (Digraph.mem_singletonNodes_iff.mp A.2).choose_spec
      rw [← heq, Finset.mem_singleton] at hα; exact hα.symm
    dsimp [πtilde]; rw [hch]; exact hineq y α β i hαβ
  have hthm := upperBound_general f c hc hH T hT V hVT πtilde hineq_sing Astar hAstar_spec x
  rw [hpol_eq, hval_eq] at hthm; exact hthm

end CorollaryComplete

/-! ### Figure 1 (`\label{fig:overview}`): Two-Node Complete Overview Specialization -/

section FigureOneOverview

/-- Edge set of the 2-node complete graph in Figure 1 (`\label{fig:overview}`), with
`α = 0`, `β = 1`, mode `1 = 0`, and mode `2 = 1`. -/
def fig1OverviewEdgeFinset : Finset (Fin 2 × Fin 2 × Fin 2) :=
  {(0, 0, 0), (1, 1, 1), (0, 1, 1), (1, 0, 0)}

lemma fig1OverviewEdgeFinset_def :
    fig1OverviewEdgeFinset =
      ({(0, 0, 0), (1, 1, 1), (0, 1, 1), (1, 0, 0)} :
        Finset (Fin 2 × Fin 2 × Fin 2)) := by rfl

/-- Labeled digraph of Figure 1 (`\label{fig:overview}`). -/
def fig1OverviewGraph : Fin 2 → Digraph (Fin 2) :=
  digraphOfEdgeFinset fig1OverviewEdgeFinset

lemma fig1OverviewGraph_def :
    fig1OverviewGraph = digraphOfEdgeFinset fig1OverviewEdgeFinset := by rfl

@[simp, grind =]
theorem fig1OverviewGraph_adj (i α β : Fin 2) :
    (fig1OverviewGraph i).Adj α β ↔ (α, β, i) ∈ fig1OverviewEdgeFinset := by
  rw [fig1OverviewGraph_def, digraphOfEdgeFinset_adj]

/-- Decidable adjacency instance for `fig1OverviewGraph`. -/
instance instDecidableRelFig1OverviewGraph (i : Fin 2) :
    DecidableRel (fig1OverviewGraph i).Adj :=
  fun α β ↦ decidable_of_iff ((α, β, i) ∈ fig1OverviewEdgeFinset)
    (fig1OverviewGraph_adj i α β).symm

/-- The 2-node graph in Figure 1 (`\label{fig:overview}`) is complete. -/
theorem fig1OverviewGraph_isComplete : Digraph.IsComplete fig1OverviewGraph := by
  rw [fig1OverviewGraph_def, isComplete_digraphOfEdgeFinset_iff]; decide

/-- Exact Figure 1 (`\label{fig:overview}`) implication: the four colored edgewise Bellman
inequalities on `(V_α, V_β)` and `(π_α, π_β)` yield `RobustBellmanIneq` and certified upper
bounds for `V(x) = min(V_α(x), V_β(x))` and `φ(x) = π_{κ(x)}(x)`. -/
theorem fig1Overview_robustBellmanIneq {n m : ℕ}
    (f : Fin 2 → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (hc : ∀ y u, 0 ≤ c y u)
    (Vα Vβ : (Fin n → ℝ) → ℝ) (hVα : Vα ∈ nonnegStateFun n) (hVβ : Vβ ∈ nonnegStateFun n)
    (πα πβ : (Fin n → ℝ) → (Fin m → ℝ))
    (h_blue : ∀ x, c x (πα x) + Vα (f 0 x (πα x)) ≤ Vα x)
    (h_teal : ∀ x, c x (πα x) + Vβ (f 1 x (πα x)) ≤ Vα x)
    (h_red : ∀ x, c x (πβ x) + Vβ (f 1 x (πβ x)) ≤ Vβ x)
    (h_orange : ∀ x, c x (πβ x) + Vα (f 0 x (πβ x)) ≤ Vβ x) :
    let V : (Fin n → ℝ) → ℝ := fun x ↦ min (Vα x) (Vβ x)
    let φ : (Fin n → ℝ) → (Fin m → ℝ) := fun x ↦ if Vα x ≤ Vβ x then πα x else πβ x
    RobustBellmanIneq f c φ V ∧
      ∀ x : Fin n → ℝ,
        Dynamics.optimalValue f (realCostENN c) x ≤
          Dynamics.closedLoopValue f (realCostENN c) φ x ∧
        Dynamics.closedLoopValue f (realCostENN c) φ x ≤ ENNReal.ofReal (V x) := by
  intro V φ
  have hV_nn : ∀ y, 0 ≤ V y := fun y ↦ le_min ((mem_nonnegStateFun_iff Vα).mp hVα y)
    ((mem_nonnegStateFun_iff Vβ).mp hVβ y)
  have hrb : RobustBellmanIneq f c φ V := by
    rw [robustBellmanIneq_iff_forall]; intro x i
    fin_cases i
    · by_cases hle : Vα x ≤ Vβ x
      · simp only [φ, V, hle, ↓reduceIte, min_eq_left hle]
        exact le_trans (add_le_add le_rfl (min_le_left _ _)) (h_blue x)
      · have hgt : Vβ x ≤ Vα x := le_of_not_ge hle
        simp only [φ, V, hle, ↓reduceIte, min_eq_right hgt]
        exact le_trans (add_le_add le_rfl (min_le_left _ _)) (h_orange x)
    · by_cases hle : Vα x ≤ Vβ x
      · simp only [φ, V, hle, ↓reduceIte, min_eq_left hle]
        exact le_trans (add_le_add le_rfl (min_le_right _ _)) (h_teal x)
      · have hgt : Vβ x ≤ Vα x := le_of_not_ge hle
        simp only [φ, V, hle, ↓reduceIte, min_eq_right hgt]
        exact le_trans (add_le_add le_rfl (min_le_right _ _)) (h_red x)
  refine ⟨hrb, fun x ↦ optimalValue_le_closedLoopValue_and_upper f c φ V x
    (robustBellmanInequality f c φ V hc hV_nn hrb x)⟩

end FigureOneOverview

/-! ### Section 4: Corollary 2 — Co-Complete Graphs -/

section CorollaryCocomplete

/-- Edgewise Bellman inequalities for a co-complete graph
(`\label{eq:ineq_corollary_cocomplete}`). -/
def CocompleteGraphBellmanIneq {M n m : ℕ} {S : Type*}
    (f : Fin M → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (G : Fin M → Digraph S)
    (V : S → (Fin n → ℝ) → ℝ) (φ : (Fin n → ℝ) → (Fin m → ℝ)) : Prop :=
  ∀ (x : Fin n → ℝ) (α β : S) (i : Fin M),
    (G i).Adj α β → c x (φ x) + V β (f i x (φ x)) ≤ V α x

theorem cocompleteGraphBellmanIneq_def {M n m : ℕ} {S : Type*}
    (f : Fin M → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (G : Fin M → Digraph S)
    (V : S → (Fin n → ℝ) → ℝ) (φ : (Fin n → ℝ) → (Fin m → ℝ)) :
    CocompleteGraphBellmanIneq f c G V φ =
      (∀ (x : Fin n → ℝ) (α β : S) (i : Fin M),
        (G i).Adj α β → c x (φ x) + V β (f i x (φ x)) ≤ V α x) := by rfl

/-- Pointwise maximum value function for a co-complete graph (`\label{eq:ub_cocomplete}`):
`V(x) = max_{α ∈ S} V α x`. -/
def cocompleteValue {n : ℕ} {S : Type*} [Fintype S] [Nonempty S]
    (V : S → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun α ↦ V α x

theorem cocompleteValue_def {n : ℕ} {S : Type*} [Fintype S] [Nonempty S]
    (V : S → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    cocompleteValue V x = Finset.univ.sup' Finset.univ_nonempty fun α ↦ V α x := by rfl

/-- **Corollary 2 (`\label{corollary:cocomplete_case}`)**: proved via the universal singleton-node
reachability graph `Digraph.univNodes S` / `Digraph.univReachabilityGraph G` and Theorem 1
(`upperBound_general`), matching lines 741–756 of `main.tex`. -/
theorem corollary_cocomplete_case {M n m : ℕ} [NeZero M]
    (f : Fin M → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (hc : ∀ y u, 0 ≤ c y u)
    {S : Type*} [Fintype S] [Nonempty S] {G : Fin M → Digraph S}
    (hG : Digraph.IsCocomplete G) (T : Set ((Fin n → ℝ) → ℝ)) (hT : T ⊆ nonnegStateFun n)
    (V : S → (Fin n → ℝ) → ℝ) (hVT : ∀ α : S, V α ∈ T)
    (φ : (Fin n → ℝ) → (Fin m → ℝ)) (hineq : CocompleteGraphBellmanIneq f c G V φ)
    (x : Fin n → ℝ) :
    Dynamics.optimalValue f (realCostENN c) x ≤
        Dynamics.closedLoopValue f (realCostENN c) φ x ∧
      Dynamics.closedLoopValue f (realCostENN c) φ x ≤
        ENNReal.ofReal (cocompleteValue V x) ∧
      (Dynamics.optimalValue f (realCostENN c) x).toReal ≤
        (Dynamics.closedLoopValue f (realCostENN c) φ x).toReal ∧
      (Dynamics.closedLoopValue f (realCostENN c) φ x).toReal ≤
        cocompleteValue V x := by
  let hH : Digraph.IsReachabilityGraph G (Digraph.univNodes S)
      (Digraph.univReachabilityGraph G) := hG.isReachabilityGraph_univ
  let πuniv : ↥(Digraph.univNodes S) → (Fin n → ℝ) → (Fin m → ℝ) := fun _ y ↦ φ y
  let Astar : (Fin n → ℝ) → ↥(Digraph.univNodes S) :=
    fun _ ↦ ⟨Finset.univ, Digraph.mem_univNodes_iff.mpr rfl⟩
  have hval_eq : ∀ y : Fin n → ℝ,
      pathCompleteValue (Digraph.univNodes S) hH.1 hH.2.1 V y = cocompleteValue V y := by
    intro y; refine le_antisymm ?_ ?_
    · exact Finset.inf'_le (fun B : ↥(Digraph.univNodes S) ↦
        B.1.sup' (hH.2.1 B.1 B.2) fun α ↦ V α y)
        (Finset.mem_attach _ ⟨Finset.univ, Digraph.mem_univNodes_iff.mpr rfl⟩)
    · rw [pathCompleteValue_def]; refine Finset.le_inf' _ _ fun A _ ↦ ?_
      have hAu : A.1 = Finset.univ := Digraph.mem_univNodes_iff.mp A.2
      rw [cocompleteValue_def]
      exact Finset.sup'_le Finset.univ_nonempty _ fun α _ ↦
        Finset.le_sup' (fun β ↦ V β y) (by rw [hAu]; exact Finset.mem_univ α)
  have hAstar_spec : ∀ y : Fin n → ℝ,
      ((Astar y).1.sup' (hH.2.1 _ (Astar y).2) fun α ↦ V α y) =
        pathCompleteValue (Digraph.univNodes S) hH.1 hH.2.1 V y := fun y ↦ by
    rw [hval_eq y, cocompleteValue_def]
  have hineq_univ : GraphBellmanIneq f c G (Digraph.univNodes S) V πuniv :=
    fun y _ α β i _ hαβ ↦ hineq y α β i hαβ
  have hthm := upperBound_general f c hc hH T hT V hVT πuniv hineq_univ Astar hAstar_spec x
  rw [show pathCompletePolicy πuniv Astar = φ from rfl, hval_eq] at hthm; exact hthm

end CorollaryCocomplete

/-! ### Section 5: Non-Vacuity Witness on Figure 3 and Figure 4's $\mathcal{H}_1$ -/

section NonCompleteWitness

/-- Concrete non-vacuity witness on the 4-node path-complete graph of Figure 3 (`fig3Graph`) and
its 2-node reachability graph $\mathcal{H}_1$ (`fig4H1Graph`, `fig4H1Nodes`) — which is neither
complete nor co-complete — with scalar switched system `f 0 x u = (1/4) x + u`,
`f 1 x u = (-1/4) x + u`, stage cost `c x u = x^2 + u^2`, quadratic certificates `V α x = 2 x^2`,
and distinct node policies `π {0, 2, 3} x = (-1/8) x` and `π {1, 3} x = (1/8) x`. -/
theorem fig3_fig4H1_upperBound_witness (x : Fin 1 → ℝ) :
    let f : Fin 2 → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun i y u _ ↦
      if i = 0 then (1 / 4 : ℝ) * y 0 + u 0 else (-1 / 4 : ℝ) * y 0 + u 0
    let c : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun y u ↦ (y 0) ^ 2 + (u 0) ^ 2
    let V : Fin 4 → (Fin 1 → ℝ) → ℝ := fun _ y ↦ 2 * (y 0) ^ 2
    let π : ↥fig4H1Nodes → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun A y _ ↦
      if A.1 = {0, 2, 3} then (-1 / 8 : ℝ) * y 0 else (1 / 8 : ℝ) * y 0
    GraphBellmanIneq f c fig3Graph fig4H1Nodes V π ∧
      pathCompleteValue fig4H1Nodes fig4H1_isReachabilityGraph.1
        fig4H1_isReachabilityGraph.2.1 V x = 2 * (x 0) ^ 2 ∧
      (Dynamics.closedLoopValue f (realCostENN c)
        (pathCompletePolicy π (pathCompletePolicyMinimizer fig4H1Nodes
          fig4H1_isReachabilityGraph.1 fig4H1_isReachabilityGraph.2.1 V)) x).toReal ≤
        2 * (x 0) ^ 2 := by
  intro f c V π
  have hc : ∀ y u, 0 ≤ c y u := fun y u ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hVT : ∀ α : Fin 4, V α ∈ nonnegStateFun 1 := fun _ ↦
    (mem_nonnegStateFun_iff _).mpr fun y ↦ mul_nonneg (by norm_num) (sq_nonneg _)
  have hineq : GraphBellmanIneq f c fig3Graph fig4H1Nodes V π := by
    intro y A α β i _ hαβ
    have hfin2 : i = 0 ∨ i = 1 := by
      rcases i with ⟨_ | _ | _, _⟩
      exacts [.inl rfl, .inr rfl, by omega]
    rcases A with ⟨Aset, hA2⟩
    rw [fig4H1Nodes_def] at hA2
    have hA : Aset = {0, 2, 3} ∨ Aset = {1, 3} := by simpa using hA2
    rcases hfin2 with rfl | rfl <;> rcases hA with hAeq | hAeq <;>
      simp only [f, c, V, π, hAeq, ↓reduceIte] <;> (try split_ifs) <;> norm_num <;>
      nlinarith [sq_nonneg (y 0)]
  have hval : pathCompleteValue fig4H1Nodes fig4H1_isReachabilityGraph.1
      fig4H1_isReachabilityGraph.2.1 V x = 2 * (x 0) ^ 2 := by
    rw [pathCompleteValue_def]
    have hsup : ∀ A : ↥fig4H1Nodes,
        (A.1.sup' (fig4H1_isReachabilityGraph.2.1 A.1 A.2) fun α ↦ V α x) = 2 * (x 0) ^ 2 :=
      fun A ↦ le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
        (Finset.le_sup' (fun α ↦ V α x) (fig4H1_isReachabilityGraph.2.1 A.1 A.2).choose_spec)
    simp_rw [hsup]
    exact le_antisymm (Finset.inf'_le (fun _ : ↥fig4H1Nodes ↦ (2 : ℝ) * (x 0) ^ 2)
      fig4H1_isReachabilityGraph.1.attach.choose_spec) (Finset.le_inf' _ _ fun _ _ ↦ le_rfl)
  have hthm := upperBound_general_minimizer f c hc fig4H1_isReachabilityGraph
    (nonnegStateFun 1) Set.Subset.rfl V hVT π hineq x
  refine ⟨hineq, hval, ?_⟩
  have h4 := hthm.2.2.2; rw [hval] at h4; exact h4

end NonCompleteWitness

end Papers.arxiv_2607_15055
