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

public import Papers.arxiv_2602_10866.PricingResources

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Bidirectional Pricing Enumeration Algorithm and Exact Optimality (§4.3, Algorithm 2)

Formalizes Section 4.3, Algorithm 2 (`\label{algo:constrained-shortest-path}`, `main.tex:390–448`)
of Baty and Parmentier (`arXiv:2602.10866v1`) under standard Lean axioms:

1. **Algorithm 2 state, transitions, and finite termination**: `PricingState`, `initPricingState`,
   `selectMinWalk`, `pricingProcessNeighbor`, `pricingStep`, `runPricingAlgoFrom`, and
   `runPricingAlgo` via a lexicographic termination measure on undominated walks and `L.card`.
2. **Exact global optimality**: `runPricingAlgo_optimal` under any valid backward lower bound,
   specialized to `backwardBoundMin` (`runPricingAlgo_optimal_backwardBoundMin`) and
   `backwardBoundConvex` (`runPricingAlgo_optimal_backwardBoundConvex`) via Proposition 2.
3. **Suboptimality under literal eq. (22)**: `exists_algo2_literal_eq22_prunes_optimal`, proving
   that Algorithm 2 with `literalEq22BackwardBoundMin` prunes the globally optimal route and
   returns a strictly suboptimal route (`README.md#formalization-notes`).
-/

public section
open Finset
namespace Papers.arxiv_2602_10866

/-! ### 1. Algorithm 2 State, Single-Step Transition, and Finite Termination (`main.tex:401–425`) -/

/-- State `(L, M, c^\star, r^\star)` of Algorithm 2 on `G` (`main.tex:403–424`). -/
structure PricingState (V Scen : Type*) (G : Digraph (ConnVertex V)) where
  /-- Candidate set `L` of active partial forward walks from `source`. -/
  L : Finset (Σ v : ConnVertex V, TauCeti.ArrowWalk G.AdjHom .source v)
  /-- Non-dominated forward resource set `M_v` recorded at each vertex `v`. -/
  M : ConnVertex V → Finset (ForwardResource Scen)
  /-- Incumbent best route reduced cost `c^\star ∈ ℝ ∪ {+∞}` (before subtracting `μ_i`). -/
  cStar : WithTop ℝ
  /-- Incumbent best `source`-to-`sink` route `r^\star`. -/
  rStar : Option (TauCeti.ArrowWalk G.AdjHom .source .sink)

/-- Initialization of Algorithm 2 (`main.tex:403–406`): `r^\star = none`, `c^\star = ⊤`,
`L = {⟨source, nil⟩}`, `M_source = {sourceForwardResource}`, and `M_v = ∅` for `v ≠ source`. -/
noncomputable def initPricingState {V Scen : Type*}
    (G : Digraph (ConnVertex V)) : PricingState V Scen G := by
  classical exact
    { L := {⟨ConnVertex.source, TauCeti.ArrowWalk.nil ConnVertex.source⟩}
      M := fun v ↦ if v = .source then {sourceForwardResource} else ∅
      cStar := ⊤, rStar := none }

@[simp] theorem initPricingState_cStar {V Scen : Type*}
    (G : Digraph (ConnVertex V)) : (initPricingState (Scen := Scen) G).cStar = ⊤ := by
  simp [initPricingState]
@[simp] theorem initPricingState_rStar {V Scen : Type*}
    (G : Digraph (ConnVertex V)) : (initPricingState (Scen := Scen) G).rStar = none := by
  simp [initPricingState]

private lemma arrowWalk_nil_comp {W : Type*} {Q : W → W → Type*} {x y : W}
    (q : TauCeti.ArrowWalk Q x y) : (TauCeti.ArrowWalk.nil x).comp q = q := by
  induction q with
  | nil => rfl
  | @cons u w _ e ih => exact congrArg (fun p : TauCeti.ArrowWalk Q x u ↦ p.cons e) ih

private lemma arrowWalk_cons_comp {W : Type*} {Q : W → W → Type*} {x u w z : W}
    (p : TauCeti.ArrowWalk Q x u) (e : Q u w) (q : TauCeti.ArrowWalk Q w z) :
    (p.cons e).comp q = p.comp (((TauCeti.ArrowWalk.nil u).cons e).comp q) := by
  induction q with
  | nil => rfl
  | @cons y t _ e' ih => exact congrArg (fun r : TauCeti.ArrowWalk Q x y ↦ r.cons e') ih

section Algo2
variable {I V K Scen : Type*} [Fintype Scen]
  (S : ActivitySchedule I V K) (legCost : I → V → ℝ)
  (connCost : I → ConnVertex V → ConnVertex V → ℝ) (cDelay : DelayCostFunction)
  (ε : V → Scen → ℝ) (lam : V → ℝ) (i : I) {G : Digraph (ConnVertex V)}

/-- Bidirectional evaluation `C^fb(q_p, b_v)` of a candidate partial walk `x = ⟨v, p⟩`. -/
noncomputable def candidateBidirectionalCost (b : ConnVertex V → Option (BackwardResource Scen))
    (x : Σ v : ConnVertex V, TauCeti.ArrowWalk G.AdjHom .source v) : WithTop ℝ :=
  bidirectionalCost x.1 (walkForwardResource S legCost connCost cDelay ε lam i x.2) x.1 (b x.1)

/-- Line 408 of Algorithm 2: select a partial path in `state.L` minimizing `bidirectionalCost`. -/
noncomputable def selectMinWalk (b : ConnVertex V → Option (BackwardResource Scen))
    (state : PricingState V Scen G) (hL : state.L.Nonempty) :
    Σ v : ConnVertex V, TauCeti.ArrowWalk G.AdjHom .source v :=
  Classical.choose (state.L.exists_min_image
    (candidateBidirectionalCost S legCost connCost cDelay ε lam i b) hL)

theorem selectMinWalk_mem (b : ConnVertex V → Option (BackwardResource Scen))
    (state : PricingState V Scen G) (hL : state.L.Nonempty) :
    selectMinWalk S legCost connCost cDelay ε lam i b state hL ∈ state.L :=
  (Classical.choose_spec (state.L.exists_min_image
    (candidateBidirectionalCost S legCost connCost cDelay ε lam i b) hL)).1

theorem selectMinWalk_min (b : ConnVertex V → Option (BackwardResource Scen))
    (state : PricingState V Scen G) (hL : state.L.Nonempty)
    {y : Σ v : ConnVertex V, TauCeti.ArrowWalk G.AdjHom .source v} (hy : y ∈ state.L) :
    candidateBidirectionalCost S legCost connCost cDelay ε lam i b
        (selectMinWalk S legCost connCost cDelay ε lam i b state hL) ≤
      candidateBidirectionalCost S legCost connCost cDelay ε lam i b y :=
  (Classical.choose_spec (state.L.exists_min_image
    (candidateBidirectionalCost S legCost connCost cDelay ε lam i b) hL)).2 y hy

/-- Lines 410–421 of Algorithm 2: process candidate out-neighbor `w` when extending `⟨v, p⟩`. -/
noncomputable def pricingProcessNeighbor (b : ConnVertex V → Option (BackwardResource Scen))
    (st : PricingState V Scen G) (v : ConnVertex V) (p : TauCeti.ArrowWalk G.AdjHom .source v)
    (w : ConnVertex V) : PricingState V Scen G := by
  classical exact
    if h : G.Adj v w then
      let p' : TauCeti.ArrowWalk G.AdjHom .source w := p.cons ⟨h⟩
      let q' := forwardExtend S legCost connCost cDelay ε lam i v w
        (walkForwardResource S legCost connCost cDelay ε lam i p)
      if hw : w = .sink then
        if (↑q'.reducedCost : WithTop ℝ) < st.cStar then
          { st with cStar := ↑q'.reducedCost, rStar := some (hw ▸ p') }
        else st
      else
        if (¬ ∃ q ∈ st.M w, q ≤ q') ∧ bidirectionalCost w q' w (b w) < st.cStar then
          { st with
            L := insert ⟨w, p'⟩ st.L
            M := Function.update st.M w (insert q' ((st.M w).filter (fun q ↦ ¬ q' ≤ q))) }
        else st
    else st

variable [Fintype V]

/-- One `while L ≠ ∅` iteration of Algorithm 2 (`main.tex:408–422`). -/
noncomputable def pricingStep (b : ConnVertex V → Option (BackwardResource Scen))
    (state : PricingState V Scen G) (hL : state.L.Nonempty) : PricingState V Scen G := by
  classical
  let x := selectMinWalk S legCost connCost cDelay ε lam i b state hL
  exact (univ : Finset (ConnVertex V)).toList.foldl
    (fun st w ↦ pricingProcessNeighbor S legCost connCost cDelay ε lam i b st x.1 x.2 w)
    { state with L := state.L.erase x }

private lemma pricingStep_singleton (b : ConnVertex V → Option (BackwardResource Scen))
    (state : PricingState V Scen G) (hL : state.L.Nonempty)
    {x : Σ v : ConnVertex V, TauCeti.ArrowWalk G.AdjHom .source v} (hx : state.L = {x}) :
    pricingStep S legCost connCost cDelay ε lam i b state hL =
      (univ : Finset (ConnVertex V)).toList.foldl
        (fun st w ↦ pricingProcessNeighbor S legCost connCost cDelay ε lam i b st x.1 x.2 w)
        { state with L := ∅ } := by
  classical
  have hsel : selectMinWalk S legCost connCost cDelay ε lam i b state hL = x :=
    mem_singleton.mp (hx ▸ selectMinWalk_mem S legCost connCost cDelay ε lam i b state hL)
  dsimp only [pricingStep]
  rw [hsel, hx, Finset.erase_singleton]

private noncomputable def domWalks (hG : G.IsAcyclic) (w : ConnVertex V)
    (Mw : Finset (ForwardResource Scen)) : Finset (TauCeti.ArrowWalk G.AdjHom .source w) := by
  classical
  exact (TauCeti.arrowWalkFinset (G.isAcyclic_iff_quiverIsAcyclic.mp hG) .source w).filter
    fun r ↦ ∃ q ∈ Mw, q ≤ walkForwardResource S legCost connCost cDelay ε lam i r

private noncomputable def totalUndom (hG : G.IsAcyclic)
    (M : ConnVertex V → Finset (ForwardResource Scen)) : ℕ :=
  ∑ w : ConnVertex V,
    ((TauCeti.arrowWalkFinset (G.isAcyclic_iff_quiverIsAcyclic.mp hG) .source w).card -
      (domWalks S legCost connCost cDelay ε lam i hG w (M w)).card)

private noncomputable def pricingMeasure (hG : G.IsAcyclic) (st : PricingState V Scen G) : ℕ × ℕ :=
  (totalUndom S legCost connCost cDelay ε lam i hG st.M, st.L.card)

private lemma processNeighbor_undom_step (hG : G.IsAcyclic)
    (b : ConnVertex V → Option (BackwardResource Scen)) (st : PricingState V Scen G)
    (v : ConnVertex V) (p : TauCeti.ArrowWalk G.AdjHom .source v) (w : ConnVertex V) :
    let st' := pricingProcessNeighbor S legCost connCost cDelay ε lam i b st v p w
    totalUndom S legCost connCost cDelay ε lam i hG st'.M <
        totalUndom S legCost connCost cDelay ε lam i hG st.M ∨
      (st'.M = st.M ∧ st'.L = st.L) := by
  classical
  dsimp only [pricingProcessNeighbor]
  split_ifs with hadj hw hlt hpush
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · left
    let p' : TauCeti.ArrowWalk G.AdjHom .source w := p.cons ⟨hadj⟩
    let q' := forwardExtend S legCost connCost cDelay ε lam i v w
      (walkForwardResource S legCost connCost cDelay ε lam i p)
    have hq'_eq : q' = walkForwardResource S legCost connCost cDelay ε lam i p' :=
      (walkForwardResource_cons S legCost connCost cDelay ε lam i p ⟨hadj⟩).symm
    let Mw' := insert q' ((st.M w).filter (fun q ↦ ¬ q' ≤ q))
    have hsub : domWalks S legCost connCost cDelay ε lam i hG w (st.M w) ⊆
        domWalks S legCost connCost cDelay ε lam i hG w Mw' := by
      intro r hr; simp only [domWalks, mem_filter] at hr ⊢
      obtain ⟨hmem, q, hqM, hq_le⟩ := hr; refine ⟨hmem, ?_⟩
      by_cases hqq : q' ≤ q
      · exact ⟨q', mem_insert_self _ _, hqq.trans hq_le⟩
      · exact ⟨q, mem_insert_of_mem (mem_filter.mpr ⟨hqM, hqq⟩), hq_le⟩
    have hp'_not : p' ∉ domWalks S legCost connCost cDelay ε lam i hG w (st.M w) := by
      simp only [domWalks, mem_filter, TauCeti.mem_arrowWalkFinset, true_and, ← hq'_eq]
      exact hpush.1
    have hp'_mem : p' ∈ domWalks S legCost connCost cDelay ε lam i hG w Mw' := by
      simp only [domWalks, mem_filter, TauCeti.mem_arrowWalkFinset, true_and, ← hq'_eq]
      exact ⟨q', mem_insert_self _ _, le_rfl⟩
    have hcard_lt := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hp'_not (heq ▸ hp'_mem)⟩)
    have hcard_le : (domWalks S legCost connCost cDelay ε lam i hG w Mw').card ≤
        (TauCeti.arrowWalkFinset (G.isAcyclic_iff_quiverIsAcyclic.mp hG) .source w).card :=
      Finset.card_le_card (filter_subset _ _)
    dsimp only [Mw', q'] at hcard_lt hcard_le
    refine Finset.sum_lt_sum (fun u _ ↦ ?_) ⟨w, mem_univ w, ?_⟩
    · by_cases hu : u = w
      · subst hu; simp only [Function.update_self]; omega
      · simp only [Function.update_of_ne hu]; exact le_rfl
    · simp only [Function.update_self]; omega
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

private lemma foldl_processNeighbor_undom (hG : G.IsAcyclic)
    (b : ConnVertex V → Option (BackwardResource Scen))
    (v : ConnVertex V) (p : TauCeti.ArrowWalk G.AdjHom .source v) :
    ∀ (ws : List (ConnVertex V)) (st₀ : PricingState V Scen G),
      let st₁ := ws.foldl
        (fun st w ↦ pricingProcessNeighbor S legCost connCost cDelay ε lam i b st v p w) st₀
      totalUndom S legCost connCost cDelay ε lam i hG st₁.M <
          totalUndom S legCost connCost cDelay ε lam i hG st₀.M ∨
        (st₁.M = st₀.M ∧ st₁.L = st₀.L)
  | [], _ => Or.inr ⟨rfl, rfl⟩
  | w :: ws, st₀ => by
    simp only [List.foldl_cons]
    rcases processNeighbor_undom_step S legCost connCost cDelay ε lam i hG b st₀ v p w with
      hlt | ⟨hM, hL⟩ <;>
    rcases foldl_processNeighbor_undom hG b v p ws _ with hlt₂ | ⟨hM₂, hL₂⟩
    · exact Or.inl (hlt₂.trans hlt)
    · rw [hM₂]; exact Or.inl hlt
    · rw [← hM]; exact Or.inl hlt₂
    · exact Or.inr ⟨hM₂.trans hM, hL₂.trans hL⟩

private lemma pricingMeasure_pricingStep_lt (hG : G.IsAcyclic)
    (b : ConnVertex V → Option (BackwardResource Scen)) (state : PricingState V Scen G)
    (hL : state.L.Nonempty) :
    Prod.Lex (· < ·) (· < ·)
      (pricingMeasure S legCost connCost cDelay ε lam i hG
        (pricingStep S legCost connCost cDelay ε lam i b state hL))
      (pricingMeasure S legCost connCost cDelay ε lam i hG state) := by
  classical
  let x := selectMinWalk S legCost connCost cDelay ε lam i b state hL
  have hx : x ∈ state.L := selectMinWalk_mem S legCost connCost cDelay ε lam i b state hL
  let st₁ := (univ : Finset (ConnVertex V)).toList.foldl
    (fun st w ↦ pricingProcessNeighbor S legCost connCost cDelay ε lam i b st x.1 x.2 w)
    { state with L := state.L.erase x }
  change Prod.Lex (· < ·) (· < ·)
    (totalUndom S legCost connCost cDelay ε lam i hG st₁.M, st₁.L.card)
    (totalUndom S legCost connCost cDelay ε lam i hG state.M, state.L.card)
  rcases foldl_processNeighbor_undom S legCost connCost cDelay ε lam i hG b x.1 x.2
      (univ : Finset (ConnVertex V)).toList { state with L := state.L.erase x } with
    hlt | ⟨hM, hLeq⟩
  · exact Prod.Lex.left _ _ hlt
  · rw [show st₁.M = state.M from hM, show st₁.L = state.L.erase x from hLeq]
    exact Prod.Lex.right _ (Finset.card_erase_lt_of_mem hx)

private lemma wf_pricingMeasure (hG : G.IsAcyclic) :
    WellFounded (InvImage (Prod.Lex (· < ·) (· < ·))
      (pricingMeasure S legCost connCost cDelay ε lam i hG)) :=
  InvImage.wf _ (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)

/-- Execution loop of Algorithm 2 from an arbitrary `PricingState` (`main.tex:407–423`). -/
noncomputable def runPricingAlgoFrom (hG : G.IsAcyclic)
    (b : ConnVertex V → Option (BackwardResource Scen)) :
    PricingState V Scen G → PricingState V Scen G :=
  (wf_pricingMeasure S legCost connCost cDelay ε lam i hG).fix fun st rec ↦
    if hL : st.L.Nonempty then
      rec (pricingStep S legCost connCost cDelay ε lam i b st hL)
        (pricingMeasure_pricingStep_lt S legCost connCost cDelay ε lam i hG b st hL)
    else st

theorem runPricingAlgoFrom_of_empty (hG : G.IsAcyclic)
    (b : ConnVertex V → Option (BackwardResource Scen)) (st : PricingState V Scen G)
    (hL : st.L = ∅) : runPricingAlgoFrom S legCost connCost cDelay ε lam i hG b st = st := by
  rw [runPricingAlgoFrom, WellFounded.fix_eq]; simp [hL]

theorem runPricingAlgoFrom_of_nonempty (hG : G.IsAcyclic)
    (b : ConnVertex V → Option (BackwardResource Scen)) (st : PricingState V Scen G)
    (hL : st.L.Nonempty) :
    runPricingAlgoFrom S legCost connCost cDelay ε lam i hG b st =
      runPricingAlgoFrom S legCost connCost cDelay ε lam i hG b
        (pricingStep S legCost connCost cDelay ε lam i b st hL) := by
  rw [runPricingAlgoFrom, WellFounded.fix_eq]; simp [hL]

/-- Full Algorithm 2 execution from `initPricingState G` (`main.tex:401–425`). -/
noncomputable def runPricingAlgo (hG : G.IsAcyclic)
    (b : ConnVertex V → Option (BackwardResource Scen)) : PricingState V Scen G :=
  runPricingAlgoFrom S legCost connCost cDelay ε lam i hG b (initPricingState G)

/-! ### 2. Exact Global Optimality of Algorithm 2 (`main.tex:424–438`) -/

omit [Fintype V] in
private def PricingInv (b : ConnVertex V → Option (BackwardResource Scen))
    (st : PricingState V Scen G)
    (Popped : Set (Σ v : ConnVertex V, TauCeti.ArrowWalk G.AdjHom .source v)) : Prop :=
  ((st.rStar = none ∧ st.cStar = ⊤) ∨
      ∃ r₀, st.rStar = some r₀ ∧
        st.cStar = ↑((walkForwardResource S legCost connCost cDelay ε lam i r₀).reducedCost)) ∧
    ⟨ConnVertex.source, TauCeti.ArrowWalk.nil ConnVertex.source⟩ ∈ ((st.L : Set _) ∪ Popped) ∧
    (∀ x ∈ ((st.L : Set _) ∪ Popped), x.1 ≠ .sink) ∧
    (∀ (u : ConnVertex V) (q : ForwardResource Scen), q ∈ st.M u →
      ∃ p₀, ⟨u, p₀⟩ ∈ ((st.L : Set _) ∪ Popped) ∧
        q = walkForwardResource S legCost connCost cDelay ε lam i p₀) ∧
    ∀ ⦃u : ConnVertex V⦄ ⦃p : TauCeti.ArrowWalk G.AdjHom .source u⦄, ⟨u, p⟩ ∈ Popped →
      ∀ ⦃w : ConnVertex V⦄ (hadj : G.Adj u w),
        (∀ hw : w = .sink, st.cStar ≤ ↑((walkForwardResource S legCost connCost cDelay ε lam i
            (hw ▸ p.cons ⟨hadj⟩)).reducedCost)) ∧
        (w ≠ .sink → st.cStar ≤ bidirectionalCost w
            (walkForwardResource S legCost connCost cDelay ε lam i (p.cons ⟨hadj⟩)) w (b w) ∨
          ∃ p₀, ⟨w, p₀⟩ ∈ ((st.L : Set _) ∪ Popped) ∧
            walkForwardResource S legCost connCost cDelay ε lam i p₀ ≤
              walkForwardResource S legCost connCost cDelay ε lam i (p.cons ⟨hadj⟩))

omit [Fintype V] in
private lemma pricingInv_init (b : ConnVertex V → Option (BackwardResource Scen)) :
    PricingInv S legCost connCost cDelay ε lam i b (initPricingState G) ∅ := by
  classical
  refine ⟨Or.inl ⟨by simp, by simp⟩, by simp [initPricingState], ?_, ?_, fun _ _ h ↦ h.elim⟩
  · intro x hx; simp only [initPricingState, Set.union_empty, mem_coe, mem_singleton] at hx
    rw [hx]; exact ConnVertex.source_ne_sink
  · intro u q hq; simp only [initPricingState] at hq
    by_cases hu : u = .source
    · subst hu; simp only [↓reduceIte, mem_singleton] at hq
      exact ⟨TauCeti.ArrowWalk.nil ConnVertex.source, by simp [initPricingState],
        by simpa using hq⟩
    · simp [hu] at hq

omit [Fintype V] in
private lemma processNeighbor_preserves_and_covers
    (b : ConnVertex V → Option (BackwardResource Scen)) (st : PricingState V Scen G)
    (Popped : Set (Σ v : ConnVertex V, TauCeti.ArrowWalk G.AdjHom .source v))
    (v : ConnVertex V) (p : TauCeti.ArrowWalk G.AdjHom .source v) (w : ConnVertex V)
    (hinc : (st.rStar = none ∧ st.cStar = ⊤) ∨ ∃ r₀, st.rStar = some r₀ ∧
      st.cStar = ↑((walkForwardResource S legCost connCost cDelay ε lam i r₀).reducedCost))
    (hsrc : ⟨ConnVertex.source, TauCeti.ArrowWalk.nil ConnVertex.source⟩ ∈
      ((st.L : Set _) ∪ Popped))
    (hsink : ∀ x ∈ ((st.L : Set _) ∪ Popped), x.1 ≠ .sink)
    (hM : ∀ u q, q ∈ st.M u → ∃ p₀, ⟨u, p₀⟩ ∈ ((st.L : Set _) ∪ Popped) ∧
      q = walkForwardResource S legCost connCost cDelay ε lam i p₀) :
    let st' := pricingProcessNeighbor S legCost connCost cDelay ε lam i b st v p w
    st'.cStar ≤ st.cStar ∧ ((st.L : Set _) ∪ Popped) ⊆ ((st'.L : Set _) ∪ Popped) ∧
      ((st'.rStar = none ∧ st'.cStar = ⊤) ∨ ∃ r₀, st'.rStar = some r₀ ∧
        st'.cStar = ↑((walkForwardResource S legCost connCost cDelay ε lam i r₀).reducedCost)) ∧
      ⟨ConnVertex.source, TauCeti.ArrowWalk.nil ConnVertex.source⟩ ∈ ((st'.L : Set _) ∪ Popped) ∧
      (∀ x ∈ ((st'.L : Set _) ∪ Popped), x.1 ≠ .sink) ∧
      (∀ u q, q ∈ st'.M u → ∃ p₀, ⟨u, p₀⟩ ∈ ((st'.L : Set _) ∪ Popped) ∧
        q = walkForwardResource S legCost connCost cDelay ε lam i p₀) ∧
      (∀ hadj : G.Adj v w,
        (∀ hw : w = .sink, st'.cStar ≤ ↑((walkForwardResource S legCost connCost cDelay ε lam i
            (hw ▸ p.cons ⟨hadj⟩)).reducedCost)) ∧
        (w ≠ .sink → st'.cStar ≤ bidirectionalCost w
            (walkForwardResource S legCost connCost cDelay ε lam i (p.cons ⟨hadj⟩)) w (b w) ∨
          ∃ p₀, ⟨w, p₀⟩ ∈ ((st'.L : Set _) ∪ Popped) ∧
            walkForwardResource S legCost connCost cDelay ε lam i p₀ ≤
              walkForwardResource S legCost connCost cDelay ε lam i (p.cons ⟨hadj⟩))) := by
  classical
  dsimp only
  by_cases hadj : G.Adj v w
  · have hq_eq : forwardExtend S legCost connCost cDelay ε lam i v w
        (walkForwardResource S legCost connCost cDelay ε lam i p) =
        walkForwardResource S legCost connCost cDelay ε lam i (p.cons ⟨hadj⟩) :=
      (walkForwardResource_cons S legCost connCost cDelay ε lam i p ⟨hadj⟩).symm
    by_cases hw : w = .sink
    · subst hw
      by_cases hlt : (↑(forwardExtend S legCost connCost cDelay ε lam i v .sink
          (walkForwardResource S legCost connCost cDelay ε lam i p)).reducedCost : WithTop ℝ) <
          st.cStar
      · have hst' : pricingProcessNeighbor S legCost connCost cDelay ε lam i b st v p .sink =
            { st with
              cStar := ↑(forwardExtend S legCost connCost cDelay ε lam i v .sink
                (walkForwardResource S legCost connCost cDelay ε lam i p)).reducedCost
              rStar := some (p.cons ⟨hadj⟩) } := by
          simp only [pricingProcessNeighbor, hadj, ↓reduceDIte, hlt, ↓reduceIte]
        rw [hst']
        exact ⟨hlt.le, Set.Subset.rfl, Or.inr ⟨p.cons ⟨hadj⟩, rfl, by rw [hq_eq]⟩,
          hsrc, hsink, hM, fun _ ↦ ⟨fun _ ↦ by rw [hq_eq], fun hne ↦ (hne rfl).elim⟩⟩
      · have hst' : pricingProcessNeighbor S legCost connCost cDelay ε lam i b st v p .sink = st :=
          by simp only [pricingProcessNeighbor, hadj, ↓reduceDIte, hlt, ↓reduceIte]
        rw [hst']
        refine ⟨le_rfl, Set.Subset.rfl, hinc, hsrc, hsink, hM,
          fun _ ↦ ⟨fun _ ↦ ?_, fun hne ↦ (hne rfl).elim⟩⟩
        rw [← hq_eq]; exact not_lt.mp hlt
    · let q' := forwardExtend S legCost connCost cDelay ε lam i v w
        (walkForwardResource S legCost connCost cDelay ε lam i p)
      by_cases hpush : (¬ ∃ q ∈ st.M w, q ≤ q') ∧ bidirectionalCost w q' w (b w) < st.cStar
      · have hst' : pricingProcessNeighbor S legCost connCost cDelay ε lam i b st v p w =
            { st with
              L := insert ⟨w, p.cons ⟨hadj⟩⟩ st.L
              M := Function.update st.M w (insert q' ((st.M w).filter (fun q ↦ ¬ q' ≤ q))) } := by
          dsimp only [q'] at hpush ⊢
          simp only [pricingProcessNeighbor, hadj, hw, ↓reduceDIte, hpush, not_false_eq_true,
            and_self, ↓reduceIte]
        rw [hst']
        have hsub : ((st.L : Set _) ∪ Popped) ⊆
            (((insert ⟨w, p.cons ⟨hadj⟩⟩ st.L : Finset _) : Set _) ∪ Popped) := by
          intro y hy; rcases hy with hy | hy
          · exact Or.inl (mem_coe.mpr (mem_insert_of_mem hy))
          · exact Or.inr hy
        refine ⟨le_rfl, hsub, hinc, hsub hsrc, ?_, ?_,
          fun _ ↦ ⟨fun hw' ↦ (hw hw').elim, fun _ ↦ Or.inr ⟨p.cons ⟨hadj⟩,
            Or.inl (mem_coe.mpr (mem_insert_self _ _)), le_rfl⟩⟩⟩
        · intro y hy; rcases hy with hy | hy
          · rcases mem_insert.mp (mem_coe.mp hy) with rfl | hy'
            · exact hw
            · exact hsink y (Or.inl hy')
          · exact hsink y (Or.inr hy)
        · intro u q hq
          by_cases hu : u = w
          · subst hu; simp only [Function.update_self, mem_insert, mem_filter] at hq
            rcases hq with rfl | ⟨hqM, _⟩
            · exact ⟨p.cons ⟨hadj⟩, Or.inl (mem_coe.mpr (mem_insert_self _ _)), hq_eq⟩
            · obtain ⟨p₀, hp₀, hq₀⟩ := hM u q hqM; exact ⟨p₀, hsub hp₀, hq₀⟩
          · simp only [Function.update_of_ne hu] at hq
            obtain ⟨p₀, hp₀, hq₀⟩ := hM u q hq; exact ⟨p₀, hsub hp₀, hq₀⟩
      · have hst' : pricingProcessNeighbor S legCost connCost cDelay ε lam i b st v p w = st := by
          dsimp only [q'] at hpush
          simp only [pricingProcessNeighbor, hadj, hw, ↓reduceDIte, hpush, ↓reduceIte]
        rw [hst']
        refine ⟨le_rfl, Set.Subset.rfl, hinc, hsrc, hsink, hM,
          fun _ ↦ ⟨fun hw' ↦ (hw hw').elim, fun _ ↦ ?_⟩⟩
        by_cases hdom : ∃ q ∈ st.M w, q ≤ q'
        · obtain ⟨q, hqM, hq_le⟩ := hdom; obtain ⟨p₀, hp₀, rfl⟩ := hM w q hqM
          exact Or.inr ⟨p₀, hp₀, hq_eq ▸ hq_le⟩
        · exact Or.inl (hq_eq ▸ not_lt.mp fun hc ↦ hpush ⟨hdom, hc⟩)
  · have hst' : pricingProcessNeighbor S legCost connCost cDelay ε lam i b st v p w = st := by
      simp only [pricingProcessNeighbor, hadj, ↓reduceDIte]
    rw [hst']; exact ⟨le_rfl, Set.Subset.rfl, hinc, hsrc, hsink, hM, fun h ↦ (hadj h).elim⟩

private lemma pricingInv_step (b : ConnVertex V → Option (BackwardResource Scen))
    {st : PricingState V Scen G}
    {Popped : Set (Σ v : ConnVertex V, TauCeti.ArrowWalk G.AdjHom .source v)}
    (hinv : PricingInv S legCost connCost cDelay ε lam i b st Popped) (hL : st.L.Nonempty) :
    PricingInv S legCost connCost cDelay ε lam i b
      (pricingStep S legCost connCost cDelay ε lam i b st hL)
      (insert (selectMinWalk S legCost connCost cDelay ε lam i b st hL) Popped) := by
  classical
  let x := selectMinWalk S legCost connCost cDelay ε lam i b st hL
  have hx : x ∈ st.L := selectMinWalk_mem S legCost connCost cDelay ε lam i b st hL
  let Popped' := insert x Popped
  let st₀ : PricingState V Scen G := { st with L := st.L.erase x }
  have hcand_eq : ((st₀.L : Set _) ∪ Popped') = ((st.L : Set _) ∪ Popped) := by
    ext y; simp only [st₀, Popped', Set.mem_union, mem_coe, mem_erase, Set.mem_insert_iff]
    by_cases hy : y = x
    · subst hy; exact ⟨fun _ ↦ Or.inl hx, fun _ ↦ Or.inr (Or.inl rfl)⟩
    · simp [hy]
  obtain ⟨hinc₀, hsrc₀, hsink₀, hM₀, hI2₀⟩ := hinv
  rw [← hcand_eq] at hsrc₀ hsink₀ hM₀
  have hfold : ∀ (ws : List (ConnVertex V)) (s₀ : PricingState V Scen G),
      ((s₀.rStar = none ∧ s₀.cStar = ⊤) ∨ ∃ r₀, s₀.rStar = some r₀ ∧
        s₀.cStar = ↑((walkForwardResource S legCost connCost cDelay ε lam i r₀).reducedCost)) →
      ⟨ConnVertex.source, TauCeti.ArrowWalk.nil ConnVertex.source⟩ ∈
        ((s₀.L : Set _) ∪ Popped') →
      (∀ y ∈ ((s₀.L : Set _) ∪ Popped'), y.1 ≠ .sink) →
      (∀ u q, q ∈ s₀.M u → ∃ p₀, ⟨u, p₀⟩ ∈ ((s₀.L : Set _) ∪ Popped') ∧
        q = walkForwardResource S legCost connCost cDelay ε lam i p₀) →
      let s₁ := ws.foldl
        (fun cur w ↦ pricingProcessNeighbor S legCost connCost cDelay ε lam i b cur x.1 x.2 w) s₀
      s₁.cStar ≤ s₀.cStar ∧ ((s₀.L : Set _) ∪ Popped') ⊆ ((s₁.L : Set _) ∪ Popped') ∧
        ((s₁.rStar = none ∧ s₁.cStar = ⊤) ∨ ∃ r₀, s₁.rStar = some r₀ ∧
          s₁.cStar = ↑((walkForwardResource S legCost connCost cDelay ε lam i r₀).reducedCost)) ∧
        ⟨ConnVertex.source, TauCeti.ArrowWalk.nil ConnVertex.source⟩ ∈
          ((s₁.L : Set _) ∪ Popped') ∧
        (∀ y ∈ ((s₁.L : Set _) ∪ Popped'), y.1 ≠ .sink) ∧
        (∀ u q, q ∈ s₁.M u → ∃ p₀, ⟨u, p₀⟩ ∈ ((s₁.L : Set _) ∪ Popped') ∧
          q = walkForwardResource S legCost connCost cDelay ε lam i p₀) ∧
        ∀ w ∈ ws, ∀ hadj : G.Adj x.1 w,
          (∀ hw : w = .sink, s₁.cStar ≤ ↑((walkForwardResource S legCost connCost cDelay ε lam i
            (hw ▸ x.2.cons ⟨hadj⟩)).reducedCost)) ∧
          (w ≠ .sink → s₁.cStar ≤ bidirectionalCost w
              (walkForwardResource S legCost connCost cDelay ε lam i (x.2.cons ⟨hadj⟩)) w (b w) ∨
            ∃ p₀, ⟨w, p₀⟩ ∈ ((s₁.L : Set _) ∪ Popped') ∧
              walkForwardResource S legCost connCost cDelay ε lam i p₀ ≤
                walkForwardResource S legCost connCost cDelay ε lam i (x.2.cons ⟨hadj⟩)) := by
    intro ws; induction ws with
    | nil =>
      intro s₀ hinc hs hsk hm
      exact ⟨le_rfl, Set.Subset.rfl, hinc, hs, hsk, hm, fun _ hmem ↦ (List.not_mem_nil hmem).elim⟩
    | cons w₀ ws ih =>
      intro s₀ hinc hs hsk hm; simp only [List.foldl_cons]
      obtain ⟨hc₁, hsub₁, hinc₁, hs₁, hsk₁, hm₁, hcov₁⟩ :=
        processNeighbor_preserves_and_covers S legCost connCost cDelay ε lam i b s₀ Popped'
          x.1 x.2 w₀ hinc hs hsk hm
      obtain ⟨hc₂, hsub₂, hinc₂, hs₂, hsk₂, hm₂, hcov₂⟩ := ih _ hinc₁ hs₁ hsk₁ hm₁
      refine ⟨hc₂.trans hc₁, hsub₁.trans hsub₂, hinc₂, hs₂, hsk₂, hm₂, fun w hw hadj ↦ ?_⟩
      rcases List.mem_cons.mp hw with rfl | hmem
      · obtain ⟨hA, hB⟩ := hcov₁ hadj
        refine ⟨fun hws ↦ hc₂.trans (hA hws), fun hne ↦ ?_⟩
        rcases hB hne with hle | ⟨p₀, hp₀, hp_le⟩
        · exact Or.inl (hc₂.trans hle)
        · exact Or.inr ⟨p₀, hsub₂ hp₀, hp_le⟩
      · exact hcov₂ w hmem hadj
  obtain ⟨hc, hsub, hincF, hsrcF, hsinkF, hMF, hcovF⟩ :=
    hfold (univ : Finset (ConnVertex V)).toList st₀ hinc₀ hsrc₀ hsink₀ hM₀
  refine ⟨hincF, hsrcF, hsinkF, hMF, fun u p hup w hadj ↦ ?_⟩
  rcases Set.mem_insert_iff.mp hup with hux | hup_old
  · have hu_eq : u = x.1 := congrArg Sigma.fst hux; subst hu_eq
    have hp_eq : p = x.2 := eq_of_heq (Sigma.mk.inj_iff.mp hux).2; subst hp_eq
    exact hcovF w (mem_toList.mpr (mem_univ w)) hadj
  · obtain ⟨hA, hB⟩ := hI2₀ hup_old hadj
    refine ⟨fun hw ↦ hc.trans (hA hw), fun hne ↦ ?_⟩
    rcases hB hne with hle | ⟨p₀, hp₀, hp_le⟩
    · exact Or.inl (hc.trans hle)
    · rw [← hcand_eq] at hp₀; exact Or.inr ⟨p₀, hsub hp₀, hp_le⟩

private lemma exists_final_pricingInv (hG : G.IsAcyclic)
    (b : ConnVertex V → Option (BackwardResource Scen)) :
    ∀ (st : PricingState V Scen G)
      (Popped : Set (Σ v : ConnVertex V, TauCeti.ArrowWalk G.AdjHom .source v)),
      PricingInv S legCost connCost cDelay ε lam i b st Popped →
      let res := runPricingAlgoFrom S legCost connCost cDelay ε lam i hG b st
      res.L = ∅ ∧ ∃ PoppedF, PricingInv S legCost connCost cDelay ε lam i b res PoppedF := by
  intro st
  refine @WellFounded.induction _ _ (wf_pricingMeasure S legCost connCost cDelay ε lam i hG)
    (fun s ↦ ∀ Popped, PricingInv S legCost connCost cDelay ε lam i b s Popped →
      let res := runPricingAlgoFrom S legCost connCost cDelay ε lam i hG b s
      res.L = ∅ ∧ ∃ PoppedF, PricingInv S legCost connCost cDelay ε lam i b res PoppedF) st
    fun s ih Popped hinv ↦ ?_
  by_cases hL : s.L.Nonempty
  · rw [runPricingAlgoFrom_of_nonempty S legCost connCost cDelay ε lam i hG b s hL]
    exact ih _ (pricingMeasure_pricingStep_lt S legCost connCost cDelay ε lam i hG b s hL)
      _ (pricingInv_step S legCost connCost cDelay ε lam i b hinv hL)
  · have hemp : s.L = ∅ := Finset.not_nonempty_iff_eq_empty.mp hL
    rw [runPricingAlgoFrom_of_empty S legCost connCost cDelay ε lam i hG b s hemp]
    exact ⟨hemp, Popped, hinv⟩

/-- **Exact global optimality of Algorithm 2** (`main.tex:424–438`) under any valid backward
resource lower bound `b`. -/
theorem runPricingAlgo_optimal (hG : G.IsAcyclic)
    (b : ConnVertex V → Option (BackwardResource Scen))
    (hb : ∀ (v : ConnVertex V) (sfx : TauCeti.ArrowWalk G.AdjHom v .sink),
      ∃ bv, b v = some bv ∧ bv ≤ walkBackwardResource S legCost connCost cDelay ε lam i sfx)
    (mu : I → ℝ) :
    let res := runPricingAlgo S legCost connCost cDelay ε lam i hG b
    res.L = ∅ ∧
      (∀ r : TauCeti.ArrowWalk G.AdjHom .source .sink,
        res.cStar ≤ ↑((walkForwardResource S legCost connCost cDelay ε lam i r).reducedCost)) ∧
      ((res.rStar = none ∧ res.cStar = ⊤ ∧ IsEmpty (TauCeti.ArrowWalk G.AdjHom .source .sink)) ∨
        ∃ rOpt : TauCeti.ArrowWalk G.AdjHom .source .sink,
          res.rStar = some rOpt ∧
          res.cStar = ↑((walkForwardResource S legCost connCost cDelay ε lam i rOpt).reducedCost) ∧
          ∀ r : TauCeti.ArrowWalk G.AdjHom .source .sink,
            (walkForwardResource S legCost connCost cDelay ε lam i rOpt).reducedCost - mu i ≤
              (walkForwardResource S legCost connCost cDelay ε lam i r).reducedCost - mu i) := by
  obtain ⟨hemp, Popped, hinc, hsrc, hsink, _, hI2⟩ :=
    exists_final_pricingInv S legCost connCost cDelay ε lam i hG b (initPricingState G) ∅
      (pricingInv_init S legCost connCost cDelay ε lam i b)
  simp only [hemp, coe_empty, Set.empty_union] at hsrc hsink hI2
  have hsfx : ∀ (n : ℕ) {v : ConnVertex V} (p : TauCeti.ArrowWalk G.AdjHom .source v),
      ⟨v, p⟩ ∈ Popped → ∀ (sfx : TauCeti.ArrowWalk G.AdjHom v .sink), sfx.length = n →
      (runPricingAlgo S legCost connCost cDelay ε lam i hG b).cStar ≤
        ↑((walkForwardResource S legCost connCost cDelay ε lam i (p.comp sfx)).reducedCost) := by
    intro n; induction n with
    | zero =>
      intro v p hp sfx hlen
      rcases arrowWalk_head_decomp sfx with ⟨rfl, _⟩ | ⟨_, _, _, _, _⟩
      · exact (hsink ⟨.sink, p⟩ hp rfl).elim
      · omega
    | succ n ih =>
      intro v p hp sfx hlen
      rcases arrowWalk_head_decomp sfx with ⟨rfl, _⟩ | ⟨w, e, sfx', rfl, hs⟩
      · exact (hsink ⟨.sink, p⟩ hp rfl).elim
      · rw [← arrowWalk_cons_comp p e sfx']
        obtain ⟨hA, hB⟩ := hI2 hp e.down
        by_cases hw : w = .sink
        · subst hw
          have h0 := (Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp hG) .sink sfx'
          rcases arrowWalk_head_decomp sfx' with ⟨_, rfl⟩ | ⟨_, _, _, _, _⟩
          · exact hA rfl
          · omega
        · rcases hB hw with hle | ⟨p₀, hp₀, hp_le⟩
          · obtain ⟨bw, hbw, hbw_le⟩ := hb w sfx'
            rw [hbw] at hle
            exact hle.trans (bidirectionalCost_le_of_le S legCost connCost cDelay ε lam i
              (p.cons e) sfx' le_rfl hbw_le)
          · have hih := ih p₀ hp₀ sfx' (Nat.succ.inj (hs.symm.trans hlen))
            have hmono := (walkForwardResource_comp_mono S legCost connCost cDelay ε lam i
              sfx' hp_le).1
            exact hih.trans (WithTop.coe_le_coe.mpr hmono)
  have hall : ∀ r : TauCeti.ArrowWalk G.AdjHom .source .sink,
      (runPricingAlgo S legCost connCost cDelay ε lam i hG b).cStar ≤
        ↑((walkForwardResource S legCost connCost cDelay ε lam i r).reducedCost) := fun r ↦ by
    simpa only [arrowWalk_nil_comp] using
      hsfx r.length (TauCeti.ArrowWalk.nil ConnVertex.source) hsrc r rfl
  refine ⟨hemp, hall, ?_⟩
  rcases hinc with ⟨hr, hc⟩ | ⟨rOpt, hr, hc⟩
  · refine Or.inl ⟨hr, hc, ⟨fun r ↦ ?_⟩⟩
    have h := hall r; unfold runPricingAlgo at h; rw [hc] at h; exact absurd h (by simp)
  · refine Or.inr ⟨rOpt, hr, hc, fun r ↦ ?_⟩
    have h := hall r; unfold runPricingAlgo at h; rw [hc] at h
    exact sub_le_sub_right (WithTop.coe_le_coe.mp h) (mu i)

/-- **Exact global optimality of Algorithm 2 under `backwardBoundMin`** (eqs. (19), (25), (27),
Proposition 2). -/
theorem runPricingAlgo_optimal_backwardBoundMin {D : I → Digraph (ConnVertex V)}
    (hacyc : (D i).IsAcyclic) (mu : I → ℝ) (r : AircraftRoute D i) :
    let res := runPricingAlgo S legCost connCost cDelay ε lam i hacyc
      (backwardBoundMin S legCost connCost cDelay ε lam i hacyc)
    ∃ rOpt : AircraftRoute D i, res.rStar = some rOpt ∧
      res.cStar = ↑((walkForwardResource S legCost connCost cDelay ε lam i rOpt).reducedCost) ∧
      ∀ r' : AircraftRoute D i,
        routeTotalCost S legCost connCost cDelay ε i rOpt -
            (by classical exact ∑ ℓ ∈ S.legsFinset.filter (fun ℓ ↦ routeVisits rOpt ℓ), lam ℓ) -
            mu i ≤
          routeTotalCost S legCost connCost cDelay ε i r' -
            (by classical exact ∑ ℓ ∈ S.legsFinset.filter (fun ℓ ↦ routeVisits r' ℓ), lam ℓ) -
            mu i := by
  obtain ⟨_, _, hres⟩ := runPricingAlgo_optimal S legCost connCost cDelay ε lam i hacyc
    (backwardBoundMin S legCost connCost cDelay ε lam i hacyc)
    (fun v sfx ↦ prop2_backwardBoundMin_le S legCost connCost cDelay ε lam i hacyc sfx) mu
  rcases hres with ⟨_, _, hemp⟩ | ⟨rOpt, hr, hc, hopt⟩
  · exact (hemp.false r).elim
  · refine ⟨rOpt, hr, hc, fun r' ↦ ?_⟩
    rw [← walkForwardResource_route_reducedCost S legCost connCost cDelay ε lam hacyc mu,
      ← walkForwardResource_route_reducedCost S legCost connCost cDelay ε lam hacyc mu]
    exact hopt r'

/-- **Exact global optimality of Algorithm 2 under `backwardBoundConvex`** (eqs. (19), (25),
§4.3.4, Proposition 2). -/
theorem runPricingAlgo_optimal_backwardBoundConvex {D : I → Digraph (ConnVertex V)}
    (hacyc : (D i).IsAcyclic) (mu : I → ℝ) (r : AircraftRoute D i) :
    let res := runPricingAlgo S legCost connCost cDelay ε lam i hacyc
      (backwardBoundConvex S legCost connCost cDelay ε lam i hacyc)
    ∃ rOpt : AircraftRoute D i, res.rStar = some rOpt ∧
      res.cStar = ↑((walkForwardResource S legCost connCost cDelay ε lam i rOpt).reducedCost) ∧
      ∀ r' : AircraftRoute D i,
        routeTotalCost S legCost connCost cDelay ε i rOpt -
            (by classical exact ∑ ℓ ∈ S.legsFinset.filter (fun ℓ ↦ routeVisits rOpt ℓ), lam ℓ) -
            mu i ≤
          routeTotalCost S legCost connCost cDelay ε i r' -
            (by classical exact ∑ ℓ ∈ S.legsFinset.filter (fun ℓ ↦ routeVisits r' ℓ), lam ℓ) -
            mu i := by
  obtain ⟨_, _, hres⟩ := runPricingAlgo_optimal S legCost connCost cDelay ε lam i hacyc
    (backwardBoundConvex S legCost connCost cDelay ε lam i hacyc)
    (fun v sfx ↦ by
      obtain ⟨bc, _, hbc, _, _, hle⟩ :=
        prop2_backwardBoundConvex_le S legCost connCost cDelay ε lam i hacyc sfx
      exact ⟨bc, hbc, hle⟩) mu
  rcases hres with ⟨_, _, hemp⟩ | ⟨rOpt, hr, hc, hopt⟩
  · exact (hemp.false r).elim
  · refine ⟨rOpt, hr, hc, fun r' ↦ ?_⟩
    rw [← walkForwardResource_route_reducedCost S legCost connCost cDelay ε lam hacyc mu,
      ← walkForwardResource_route_reducedCost S legCost connCost cDelay ε lam hacyc mu]
    exact hopt r'

omit [Fintype V] in
private lemma pricingProcessNeighbor_sink_of_lt
    (b : ConnVertex V → Option (BackwardResource Scen)) (st : PricingState V Scen G)
    (v : ConnVertex V) (p : TauCeti.ArrowWalk G.AdjHom .source v) (hadj : G.Adj v .sink)
    (hlt : (↑(forwardExtend S legCost connCost cDelay ε lam i v .sink
      (walkForwardResource S legCost connCost cDelay ε lam i p)).reducedCost : WithTop ℝ) <
      st.cStar) :
    pricingProcessNeighbor S legCost connCost cDelay ε lam i b st v p .sink =
      { st with
        cStar := ↑(forwardExtend S legCost connCost cDelay ε lam i v .sink
          (walkForwardResource S legCost connCost cDelay ε lam i p)).reducedCost
        rStar := some (p.cons ⟨hadj⟩) } := by
  simp only [pricingProcessNeighbor, hadj, ↓reduceDIte, hlt, ↓reduceIte]

omit [Fintype V] in
private lemma pricingProcessNeighbor_of_push
    (b : ConnVertex V → Option (BackwardResource Scen)) (st : PricingState V Scen G)
    (v : ConnVertex V) (p : TauCeti.ArrowWalk G.AdjHom .source v) {w : ConnVertex V}
    (hadj : G.Adj v w) (hw : w ≠ .sink)
    (hpush : (¬ ∃ q ∈ st.M w, q ≤ forwardExtend S legCost connCost cDelay ε lam i v w
        (walkForwardResource S legCost connCost cDelay ε lam i p)) ∧
      bidirectionalCost w (forwardExtend S legCost connCost cDelay ε lam i v w
        (walkForwardResource S legCost connCost cDelay ε lam i p)) w (b w) < st.cStar) :
    pricingProcessNeighbor S legCost connCost cDelay ε lam i b st v p w =
      { st with
        L := by classical exact insert ⟨w, p.cons ⟨hadj⟩⟩ st.L
        M := by
          classical
          let q' := forwardExtend S legCost connCost cDelay ε lam i v w
            (walkForwardResource S legCost connCost cDelay ε lam i p)
          exact Function.update st.M w (insert q' ((st.M w).filter (fun q ↦ ¬ q' ≤ q))) } := by
  classical
  simp only [pricingProcessNeighbor, hadj, hw, ↓reduceDIte, hpush, not_false_eq_true, and_self,
    ↓reduceIte]

omit [Fintype V] in
private lemma pricingProcessNeighbor_of_not_lt
    (b : ConnVertex V → Option (BackwardResource Scen)) (st : PricingState V Scen G)
    (v : ConnVertex V) (p : TauCeti.ArrowWalk G.AdjHom .source v) {w : ConnVertex V}
    (hadj : G.Adj v w) (hw : w ≠ .sink)
    (hnlt : ¬ bidirectionalCost w (forwardExtend S legCost connCost cDelay ε lam i v w
      (walkForwardResource S legCost connCost cDelay ε lam i p)) w (b w) < st.cStar) :
    pricingProcessNeighbor S legCost connCost cDelay ε lam i b st v p w = st := by
  simp only [pricingProcessNeighbor, hadj, hw, ↓reduceDIte, hnlt, and_false, ↓reduceIte]

end Algo2

/-! ### 3. Algorithm 2 Suboptimality Counterexample under Literal Eq. (22) -/

private lemma foldl_id_of_forall {α β : Type*} (f : α → β → α) :
    ∀ (l : List β) (s : α), (∀ x ∈ l, ∀ a, f a x = a) → l.foldl f s = s
  | [], _, _ => rfl
  | x :: xs, s, h => by
    rw [List.foldl_cons, h x List.mem_cons_self s]
    exact foldl_id_of_forall f xs s fun y hy ↦ h y (List.mem_cons_of_mem x hy)

private lemma foldl_id_except_one {α β : Type*} (f : α → β → α) {w₀ : β} :
    ∀ {l : List β}, l.Nodup → w₀ ∈ l → ∀ (s : α),
      (∀ x ∈ l, x ≠ w₀ → ∀ a, f a x = a) → l.foldl f s = f s w₀
  | x :: xs, hl, hw₀, s, h => by
    obtain ⟨hx_not, hxs⟩ := List.nodup_cons.mp hl
    rcases List.mem_cons.mp hw₀ with rfl | hmem
    · rw [List.foldl_cons]
      exact foldl_id_of_forall f xs (f s w₀) fun y hy ↦
        h y (List.mem_cons_of_mem w₀ hy) fun heq ↦ hx_not (heq ▸ hy)
    · have hne : x ≠ w₀ := fun heq ↦ hx_not (heq ▸ hmem)
      rw [List.foldl_cons, h x List.mem_cons_self hne s]
      exact foldl_id_except_one f hxs hmem s fun y hy ↦ h y (List.mem_cons_of_mem x hy)

private lemma foldl_id_except_two {α β : Type*} (f : α → β → α) {w₁ w₂ : β} (hne₁₂ : w₁ ≠ w₂) :
    ∀ {l : List β}, l.Nodup → w₁ ∈ l → w₂ ∈ l → ∀ (s : α),
      (∀ x ∈ l, x ≠ w₁ → x ≠ w₂ → ∀ a, f a x = a) →
      l.foldl f s = f (f s w₁) w₂ ∨ l.foldl f s = f (f s w₂) w₁
  | x :: xs, hl, hw₁, hw₂, s, h => by
    obtain ⟨hx_not, hxs⟩ := List.nodup_cons.mp hl
    rcases List.mem_cons.mp hw₁ with rfl | hm₁
    · have hm₂ : w₂ ∈ xs := (List.mem_cons.mp hw₂).resolve_left hne₁₂.symm
      left; rw [List.foldl_cons]
      exact foldl_id_except_one f hxs hm₂ (f s w₁) fun y hy hy₂ ↦
        h y (List.mem_cons_of_mem w₁ hy) (fun hy₁ ↦ hx_not (hy₁ ▸ hy)) hy₂
    · rcases List.mem_cons.mp hw₂ with rfl | hm₂
      · right; rw [List.foldl_cons]
        exact foldl_id_except_one f hxs hm₁ (f s w₂) fun y hy hy₁ ↦
          h y (List.mem_cons_of_mem w₂ hy) hy₁ (fun hy₂ ↦ hx_not (hy₂ ▸ hy))
      · have hx₁ : x ≠ w₁ := fun heq ↦ hx_not (heq ▸ hm₁)
        have hx₂ : x ≠ w₂ := fun heq ↦ hx_not (heq ▸ hm₂)
        rw [List.foldl_cons, h x List.mem_cons_self hx₁ hx₂ s]
        exact foldl_id_except_two f hne₁₂ hxs hm₁ hm₂ s fun y hy ↦
          h y (List.mem_cons_of_mem x hy)

/-- **Suboptimality of Algorithm 2 under literal eq. (22)** (`main.tex:416, 518`): on an explicit
two-route `aircraftSubdigraph`, Algorithm 2 with `literalEq22BackwardBoundMin` prunes the globally
optimal route `rB` and returns strictly suboptimal `rA`. -/
theorem exists_algo2_literal_eq22_prunes_optimal :
    ∃ (S : ActivitySchedule (Fin 1) (Fin 4) (Fin 3))
      (legCost : Fin 1 → Fin 4 → ℝ)
      (connCost : Fin 1 → ConnVertex (Fin 4) → ConnVertex (Fin 4) → ℝ)
      (cDelay : DelayCostFunction) (ε : Fin 4 → Fin 1 → ℝ) (lam : Fin 4 → ℝ)
      (hG : (S.aircraftSubdigraph (S.sparsifyMandatory S.connectionDigraph) 0).IsAcyclic)
      (rA rB : TauCeti.ArrowWalk
        (S.aircraftSubdigraph (S.sparsifyMandatory S.connectionDigraph) 0).AdjHom .source .sink),
      0 < ε 2 0 ∧ ε 2 0 < S.slack 2 3 ∧
        (walkForwardResource S legCost connCost cDelay ε lam 0 rB).reducedCost <
          (walkForwardResource S legCost connCost cDelay ε lam 0 rA).reducedCost ∧
        (runPricingAlgo S legCost connCost cDelay ε lam 0 hG
          (literalEq22BackwardBoundMin S legCost connCost cDelay ε lam 0 hG)).rStar = some rA ∧
        (runPricingAlgo S legCost connCost cDelay ε lam 0 hG
          (literalEq22BackwardBoundMin S legCost connCost cDelay ε lam 0 hG)).cStar =
          ↑((walkForwardResource S legCost connCost cDelay ε lam 0 rA).reducedCost) := by
  classical
  let S : ActivitySchedule (Fin 1) (Fin 4) (Fin 3) :=
    { legs := Set.univ, maintenances := fun _ ↦ ∅, disjoint_legs_maintenances := fun _ ↦ by simp
      pairwise_disjoint_maintenances := fun _ _ _ ↦ by simp
      mem_legs_or_maintenances := fun _ ↦ Or.inl trivial
      depAirport := ![0, 0, 1, 2], arrAirport := ![0, 1, 2, 0]
      maintenance_airport_eq := fun _ _ h ↦ h.elim
      schedDep := ![0, 4, 8, 20], schedArr := ![2, 6, 10, 22]
      schedDep_lt_schedArr := fun v ↦ by fin_cases v <;> norm_num
      minTurnTime := fun _ ↦ 1, minTurnTime_nonneg := fun _ ↦ by norm_num
      schedTurnTime := fun _ ↦ 2, firstActivity := fun _ ↦ 0
      mandatoryConns := {(1, 2), (2, 3)} }
  let connCost : Fin 1 → ConnVertex (Fin 4) → ConnVertex (Fin 4) → ℝ :=
    fun _ x y ↦ if x = .act 0 ∧ y = .sink then 6 else 0
  let cDelay : DelayCostFunction :=
    { numPieces := 1, breakpoints := ![0], slopes := ![1], first_breakpoint_zero := fun _ ↦ rfl
      strictMono_breakpoints := fun i j h ↦ by fin_cases i; fin_cases j; exact (lt_irrefl 0 h).elim
      slopes_pos := fun i ↦ by fin_cases i; norm_num
      strictMono_slopes := fun i j h ↦ by fin_cases i; fin_cases j; exact (lt_irrefl 0 h).elim }
  let ε : Fin 4 → Fin 1 → ℝ := fun v _ ↦ if v = 2 then 4 else 0
  let G := S.aircraftSubdigraph (S.sparsifyMandatory S.connectionDigraph) 0
  have hG : G.IsAcyclic := S.isAcyclic_aircraftSubdigraph (S.sparsifyMandatory_le _) 0
  have hadj_s0 : G.Adj .source (.act 0) :=
    (S.aircraftSubdigraph_adj _ 0 _ _).mpr ⟨(S.sparsifyMandatory_adj _ _ _).mpr
      ⟨S.connectionDigraph_adj_source_act 0, fun _ _ h ↦ (nomatch h)⟩,
      fun _ _ _ hm ↦ hm.elim, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ hm ↦ hm.elim⟩
  have hadj_0s : G.Adj (.act 0) .sink :=
    (S.aircraftSubdigraph_adj _ 0 _ _).mpr ⟨(S.sparsifyMandatory_adj _ _ _).mpr
      ⟨S.connectionDigraph_adj_act_sink 0, fun u v hu hm ↦ by cases hu; simp [S] at hm⟩,
      fun _ _ _ hm ↦ hm.elim, ⟨fun h ↦ (nomatch h), fun h ↦ (nomatch h)⟩, fun _ hm ↦ hm.elim⟩
  have hadj_01 : G.Adj (.act 0) (.act 1) :=
    (S.aircraftSubdigraph_adj _ 0 _ _).mpr ⟨(S.sparsifyMandatory_adj _ _ _).mpr
      ⟨(S.connectionDigraph_adj_act_act 0 1).mpr ⟨rfl, by norm_num [S]⟩,
        fun u v hu hm ↦ by cases hu; simp [S] at hm⟩,
      fun _ _ _ hm ↦ hm.elim, ⟨fun h ↦ (nomatch h), fun h ↦ by simp [S] at h⟩, fun _ hm ↦ hm.elim⟩
  have hadj_12 : G.Adj (.act 1) (.act 2) :=
    (S.aircraftSubdigraph_adj _ 0 _ _).mpr ⟨(S.sparsifyMandatory_adj _ _ _).mpr
      ⟨(S.connectionDigraph_adj_act_act 1 2).mpr ⟨rfl, by norm_num [S]⟩,
        fun u v hu hm ↦ by cases hu; simpa [S, eq_comm] using hm⟩,
      fun _ _ _ hm ↦ hm.elim, ⟨fun h ↦ (nomatch h), fun h ↦ by simp [S] at h⟩, fun _ hm ↦ hm.elim⟩
  have hadj_23 : G.Adj (.act 2) (.act 3) :=
    (S.aircraftSubdigraph_adj _ 0 _ _).mpr ⟨(S.sparsifyMandatory_adj _ _ _).mpr
      ⟨(S.connectionDigraph_adj_act_act 2 3).mpr ⟨rfl, by norm_num [S]⟩,
        fun u v hu hm ↦ by cases hu; simpa [S, eq_comm] using hm⟩,
      fun _ _ _ hm ↦ hm.elim, ⟨fun h ↦ (nomatch h), fun h ↦ by simp [S] at h⟩, fun _ hm ↦ hm.elim⟩
  have hadj_3s : G.Adj (.act 3) .sink :=
    (S.aircraftSubdigraph_adj _ 0 _ _).mpr ⟨(S.sparsifyMandatory_adj _ _ _).mpr
      ⟨S.connectionDigraph_adj_act_sink 3, fun u v hu hm ↦ by cases hu; simp [S] at hm⟩,
      fun _ _ _ hm ↦ hm.elim, ⟨fun h ↦ (nomatch h), fun h ↦ (nomatch h)⟩, fun _ hm ↦ hm.elim⟩
  have huniq_src : ∀ w, G.Adj .source w → w = .act 0 := fun w hw ↦
    ((S.aircraftSubdigraph_adj _ 0 .source w).mp hw).2.2.1.1 rfl
  have hout_0 : ∀ w, G.Adj (.act 0) w → w = .sink ∨ w = .act 1 := by
    intro w hw; have hsub := (S.aircraftSubdigraph_adj _ 0 (.act 0) w).mp hw
    have hcd := S.sparsifyMandatory_le _ hsub.1
    cases w with
    | source => exact (S.not_connectionDigraph_adj_to_source _ hcd).elim
    | sink => exact Or.inl rfl
    | act v =>
      rw [ActivitySchedule.connectionDigraph_adj_act_act] at hcd
      fin_cases v
      · exact absurd (hsub.2.2.1.2 rfl) (by simp)
      · exact Or.inr rfl
      · exact absurd hcd.1 (by simp [S])
      · exact absurd hcd.1 (by simp [S])
  have huniq_1 : ∀ w, G.Adj (.act 1) w → w = .act 2 := fun w hw ↦
    ((S.sparsifyMandatory_adj _ (.act 1) w).mp ((S.aircraftSubdigraph_le _ 0) hw)).2
      1 2 rfl (Or.inl rfl)
  have huniq_2 : ∀ w, G.Adj (.act 2) w → w = .act 3 := fun w hw ↦
    ((S.sparsifyMandatory_adj _ (.act 2) w).mp ((S.aircraftSubdigraph_le _ 0) hw)).2
      2 3 rfl (Or.inr rfl)
  have huniq_3 : ∀ w, G.Adj (.act 3) w → w = .sink := by
    intro w hw; have hcd := S.sparsifyMandatory_le _ ((S.aircraftSubdigraph_le _ 0) hw)
    cases w with
    | source => exact (S.not_connectionDigraph_adj_to_source _ hcd).elim
    | sink => rfl
    | act v =>
      rw [ActivitySchedule.connectionDigraph_adj_act_act] at hcd
      fin_cases v <;> simp only [S] at hcd <;> norm_num at hcd
  let p_src : TauCeti.ArrowWalk G.AdjHom .source .source := TauCeti.ArrowWalk.nil ConnVertex.source
  let p0 : TauCeti.ArrowWalk G.AdjHom .source (.act 0) := p_src.cons ⟨hadj_s0⟩
  let p1 : TauCeti.ArrowWalk G.AdjHom .source (.act 1) := p0.cons ⟨hadj_01⟩
  let p2 : TauCeti.ArrowWalk G.AdjHom .source (.act 2) := p1.cons ⟨hadj_12⟩
  let rA : TauCeti.ArrowWalk G.AdjHom .source .sink := p0.cons ⟨hadj_0s⟩
  let rB : TauCeti.ArrowWalk G.AdjHom .source .sink := (p2.cons ⟨hadj_23⟩).cons ⟨hadj_3s⟩
  have hc_eval : ∀ x : ℝ, cDelay x = max x 0 := fun x ↦ by
    simp [DelayCostFunction.eval_def, cDelay, DelayCostFunction.prevSlope_def]
  have hslack23 : S.slack 2 3 = 8 := by norm_num [ActivitySchedule.slack_apply, S]
  have hslack01 : S.slack 0 1 = 0 := by norm_num [ActivitySchedule.slack_apply, S]
  have hslack12 : S.slack 1 2 = 0 := by norm_num [ActivitySchedule.slack_apply, S]
  have hq0 : walkForwardResource S 0 connCost cDelay ε 0 0 p0 = sourceForwardResource := by
    rw [show p0 = p_src.cons ⟨hadj_s0⟩ from rfl, walkForwardResource_cons,
      show p_src = TauCeti.ArrowWalk.nil ConnVertex.source from rfl, walkForwardResource_nil]
    ext <;> simp [connCost]
  have hq1 : walkForwardResource S 0 connCost cDelay ε 0 0 p1 = sourceForwardResource := by
    rw [show p1 = p0.cons ⟨hadj_01⟩ from rfl, walkForwardResource_cons, hq0]
    refine ForwardResource.ext ?_ (funext fun _ ↦ ?_)
    · simp [connCost, arcOperationalCost_act_of_mem_legs S 0 connCost 0 (Set.mem_univ _),
        actLegDual_act_of_mem_legs S 0 (Set.mem_univ _),
        actLegDelayCost_of_mem_legs S cDelay (Set.mem_univ _), hc_eval, ε]
    · simp only [forwardExtend_propDelay, sourceForwardResource_propDelay, arcPropDelay_act_act,
        hslack01, ε]; norm_num
  have hq2 : walkForwardResource S 0 connCost cDelay ε 0 0 p2 = sourceForwardResource := by
    rw [show p2 = p1.cons ⟨hadj_12⟩ from rfl, walkForwardResource_cons, hq1]
    refine ForwardResource.ext ?_ (funext fun _ ↦ ?_)
    · simp [connCost, arcOperationalCost_act_of_mem_legs S 0 connCost 0 (Set.mem_univ _),
        actLegDual_act_of_mem_legs S 0 (Set.mem_univ _),
        actLegDelayCost_of_mem_legs S cDelay (Set.mem_univ _), hc_eval, ε]
    · simp only [forwardExtend_propDelay, sourceForwardResource_propDelay, arcPropDelay_act_act,
        hslack12, ε]; norm_num
  have hrA_cost : (walkForwardResource S 0 connCost cDelay ε 0 0 rA).reducedCost = 6 := by
    rw [show rA = p0.cons ⟨hadj_0s⟩ from rfl, walkForwardResource_cons, hq0]
    simp [connCost, arcOperationalCost_act_of_mem_legs S 0 connCost 0 (Set.mem_univ _),
      actLegDual_act_of_mem_legs S 0 (Set.mem_univ _),
      actLegDelayCost_of_mem_legs S cDelay (Set.mem_univ _), hc_eval, ε]
  have hrB_cost : (walkForwardResource S 0 connCost cDelay ε 0 0 rB).reducedCost = 4 := by
    simp only [rB, walkForwardResource_cons, hq2, forwardExtend_reducedCost,
      forwardExtend_propDelay, sourceForwardResource_reducedCost, sourceForwardResource_propDelay,
      arcOperationalCost_act_of_mem_legs S 0 connCost 0 (Set.mem_univ _),
      actLegDual_act_of_mem_legs S 0 (Set.mem_univ _), vertexScenarioDelayCost_act,
      actLegDelayCost_of_mem_legs S cDelay (Set.mem_univ _), arcPropDelay_act_act, hslack23,
      connCost, ε, hc_eval, Fin.sum_univ_one, Fintype.card_fin, Nat.cast_one, Pi.zero_apply]
    norm_num
  let bLit := literalEq22BackwardBoundMin S 0 connCost cDelay ε 0 0 hG
  have hb3 := genBackwardBound_singleton_of_ne G hG .sink sinkBackwardResource
    (literalEq22BackwardExtend S 0 connCost cDelay ε 0 0) (ConnVertex.act_ne_sink 3) hadj_3s
    huniq_3 (genBackwardBound_sink G hG .sink _ _)
  have hb2 := genBackwardBound_singleton_of_ne G hG .sink sinkBackwardResource
    (literalEq22BackwardExtend S 0 connCost cDelay ε 0 0) (ConnVertex.act_ne_sink 2) hadj_23
    huniq_2 hb3
  have hb1 := genBackwardBound_singleton_of_ne G hG .sink sinkBackwardResource
    (literalEq22BackwardExtend S 0 connCost cDelay ε 0 0) (ConnVertex.act_ne_sink 1) hadj_12
    huniq_1 hb2
  obtain ⟨b0, hb0, _⟩ := genBackwardBound_le_of_adj G hG .sink sinkBackwardResource
    (literalEq22BackwardExtend S 0 connCost cDelay ε 0 0) (ConnVertex.act_ne_sink 0) hadj_0s
    (genBackwardBound_sink G hG .sink _ _)
  have hbid2 : bidirectionalCost (ConnVertex.act (2 : Fin 4))
      (sourceForwardResource (Scen := Fin 1)) (.act 2) (bLit (.act 2)) = ↑(8 : ℝ) := by
    rw [show bLit = literalEq22BackwardBoundMin S 0 connCost cDelay ε 0 0 hG from rfl,
      literalEq22BackwardBoundMin_def, hb2, bidirectionalCost_same_some]; congr 1
    simp only [literalEq22BackwardExtend_opCost, literalEq22BackwardExtend_delayFn,
      literalEq22BackwardExtend_dualSum, literalEq22PropDelay_act_act,
      literalEq22PropDelay_act_sink, sourceForwardResource_reducedCost,
      sourceForwardResource_propDelay, arcOperationalCost_act_of_mem_legs S 0 connCost 0
      (Set.mem_univ _), actLegDual_act_of_mem_legs S 0 (Set.mem_univ _),
      vertexScenarioDelayCost_act, actLegDelayCost_of_mem_legs S cDelay (Set.mem_univ _),
      sinkBackwardResource_opCost, sinkBackwardResource_delayFn, sinkBackwardResource_dualSum,
      hslack23, connCost, ε, hc_eval, Fin.sum_univ_one, Fintype.card_fin, Nat.cast_one,
      Pi.zero_apply]; norm_num
  have hbid1 : bidirectionalCost (ConnVertex.act (1 : Fin 4))
      (sourceForwardResource (Scen := Fin 1)) (.act 1) (bLit (.act 1)) = ↑(8 : ℝ) := by
    rw [show bLit = literalEq22BackwardBoundMin S 0 connCost cDelay ε 0 0 hG from rfl,
      literalEq22BackwardBoundMin_def, hb1, bidirectionalCost_same_some]; congr 1
    simp only [literalEq22BackwardExtend_opCost, literalEq22BackwardExtend_delayFn,
      literalEq22BackwardExtend_dualSum, literalEq22PropDelay_act_act,
      literalEq22PropDelay_act_sink, sourceForwardResource_reducedCost,
      sourceForwardResource_propDelay, arcOperationalCost_act_of_mem_legs S 0 connCost 0
      (Set.mem_univ _), actLegDual_act_of_mem_legs S 0 (Set.mem_univ _),
      vertexScenarioDelayCost_act, actLegDelayCost_of_mem_legs S cDelay (Set.mem_univ _),
      sinkBackwardResource_opCost, sinkBackwardResource_delayFn, sinkBackwardResource_dualSum,
      hslack12, hslack23, connCost, ε, hc_eval, Fin.sum_univ_one, Fintype.card_fin, Nat.cast_one,
      Pi.zero_apply]; norm_num
  let proc := pricingProcessNeighbor (G := G) S 0 connCost cDelay ε 0 0 bLit
  let st₀ := initPricingState (Scen := Fin 1) G
  have hL0 : st₀.L.Nonempty := by simp [st₀, initPricingState]
  have hstep1 : pricingStep S 0 connCost cDelay ε 0 0 bLit st₀ hL0 =
      proc { st₀ with L := ∅ } .source p_src (.act 0) := by
    rw [pricingStep_singleton S 0 connCost cDelay ε 0 0 bLit st₀ hL0
      (x := ⟨.source, p_src⟩) (by simp [st₀, initPricingState, p_src])]
    exact foldl_id_except_one (fun s w ↦ proc s .source p_src w) (w₀ := .act 0) (nodup_toList _)
      (mem_toList.mpr (mem_univ _)) _ fun w _ hw a ↦ by
        have hna : ¬ G.Adj .source w := fun h ↦ hw (huniq_src w h)
        simp only [proc, pricingProcessNeighbor, hna, ↓reduceDIte]
  let st₁ := proc { st₀ with L := ∅ } .source p_src (.act 0)
  have hst1_eq : st₁ = { st₀ with
      L := {⟨.act 0, p0⟩}
      M := Function.update st₀.M (.act 0) {sourceForwardResource} } := by
    have hq_p0 : forwardExtend S 0 connCost cDelay ε 0 0 .source (.act 0)
        (walkForwardResource S 0 connCost cDelay ε 0 0 p_src) = sourceForwardResource := by
      rw [← walkForwardResource_cons S 0 connCost cDelay ε 0 0 p_src ⟨hadj_s0⟩]; exact hq0
    have hM0 : st₀.M (.act 0) = ∅ := by simp [st₀, initPricingState]
    have hlt0 : bidirectionalCost (ConnVertex.act (0 : Fin 4))
        (sourceForwardResource (Scen := Fin 1)) (.act 0) (bLit (.act 0)) < st₀.cStar := by
      rw [show bLit = literalEq22BackwardBoundMin S 0 connCost cDelay ε 0 0 hG from rfl,
        literalEq22BackwardBoundMin_def, hb0, bidirectionalCost_same_some, initPricingState_cStar]
      exact WithTop.coe_lt_top _
    change pricingProcessNeighbor S 0 connCost cDelay ε 0 0 bLit
      { st₀ with L := ∅ } .source p_src (.act 0) = _
    rw [pricingProcessNeighbor_of_push S 0 connCost cDelay ε 0 0 bLit _ .source p_src hadj_s0
      (ConnVertex.act_ne_sink 0) ⟨by rw [hq_p0]; simp [hM0], by rw [hq_p0]; exact hlt0⟩]
    congr 1
    funext u; simp only [Function.update_apply, hq_p0, hM0, filter_empty, insert_empty_eq]
    split_ifs <;> rfl
  have hL1 : st₁.L.Nonempty := by rw [hst1_eq]; simp
  let base₁ : PricingState (Fin 4) (Fin 1) G := { st₁ with L := ∅ }
  have hstep2_or : pricingStep S 0 connCost cDelay ε 0 0 bLit st₁ hL1 =
        proc (proc base₁ (.act 0) p0 .sink) (.act 0) p0 (.act 1) ∨
      pricingStep S 0 connCost cDelay ε 0 0 bLit st₁ hL1 =
        proc (proc base₁ (.act 0) p0 (.act 1)) (.act 0) p0 .sink := by
    rw [pricingStep_singleton S 0 connCost cDelay ε 0 0 bLit st₁ hL1
      (x := ⟨.act 0, p0⟩) (by rw [hst1_eq])]
    exact foldl_id_except_two (fun s w ↦ proc s (.act 0) p0 w) (w₁ := .sink) (w₂ := .act 1)
      (ConnVertex.act_ne_sink 1).symm (nodup_toList _) (mem_toList.mpr (mem_univ _))
      (mem_toList.mpr (mem_univ _)) base₁ fun w _ hws hw1 a ↦ by
        have hna : ¬ G.Adj (.act 0) w := fun h ↦ (hout_0 w h).elim hws hw1
        simp only [proc, pricingProcessNeighbor, hna, ↓reduceDIte]
  have hq_rA : forwardExtend S 0 connCost cDelay ε 0 0 (.act 0) .sink
      (walkForwardResource S 0 connCost cDelay ε 0 0 p0) =
      walkForwardResource S 0 connCost cDelay ε 0 0 rA :=
    (walkForwardResource_cons S 0 connCost cDelay ε 0 0 p0 ⟨hadj_0s⟩).symm
  have hq_p1 : forwardExtend S 0 connCost cDelay ε 0 0 (.act 0) (.act 1)
      (walkForwardResource S 0 connCost cDelay ε 0 0 p0) = sourceForwardResource := by
    rw [← walkForwardResource_cons S 0 connCost cDelay ε 0 0 p0 ⟨hadj_01⟩]; exact hq1
  have hbase1_c : base₁.cStar = ⊤ := by simp [base₁, hst1_eq, st₀]
  have hbase1_M1 : base₁.M (.act 1) = ∅ := by simp [base₁, hst1_eq, st₀, initPricingState]
  have hn86 : ¬ (↑(8 : ℝ) < (↑(6 : ℝ) : WithTop ℝ)) := by rw [WithTop.coe_lt_coe]; norm_num
  have hrun : (runPricingAlgo S 0 connCost cDelay ε 0 0 hG bLit).rStar = some rA ∧
      (runPricingAlgo S 0 connCost cDelay ε 0 0 hG bLit).cStar = ↑(6 : ℝ) := by
    unfold runPricingAlgo
    rw [runPricingAlgoFrom_of_nonempty S 0 connCost cDelay ε 0 0 hG bLit st₀ hL0, hstep1,
      runPricingAlgoFrom_of_nonempty S 0 connCost cDelay ε 0 0 hG bLit st₁ hL1]
    rcases hstep2_or with h2 | h2 <;> rw [h2]
    · have hs_sink : proc base₁ (.act 0) p0 .sink =
          { base₁ with cStar := ↑(6 : ℝ), rStar := some rA } := by
        change pricingProcessNeighbor S 0 connCost cDelay ε 0 0 bLit base₁ (.act 0) p0 .sink = _
        rw [pricingProcessNeighbor_sink_of_lt S 0 connCost cDelay ε 0 0 bLit base₁ (.act 0) p0
          hadj_0s (by rw [hq_rA, hrA_cost, hbase1_c]; exact WithTop.coe_lt_top 6), hq_rA, hrA_cost]
      have hs_act1 : proc { base₁ with cStar := ↑(6 : ℝ), rStar := some rA } (.act 0) p0 (.act 1) =
          { base₁ with cStar := ↑(6 : ℝ), rStar := some rA } :=
        pricingProcessNeighbor_of_not_lt S 0 connCost cDelay ε 0 0 bLit _ (.act 0) p0 hadj_01
          (ConnVertex.act_ne_sink 1) (by rw [hq_p1, hbid1]; exact hn86)
      rw [hs_sink, hs_act1, runPricingAlgoFrom_of_empty _ _ _ _ _ _ _ hG bLit _ rfl]
      exact ⟨rfl, rfl⟩
    · have hs_act1 : proc base₁ (.act 0) p0 (.act 1) =
          { base₁ with
            L := {⟨.act 1, p1⟩}
            M := Function.update base₁.M (.act 1) {sourceForwardResource} } := by
        change pricingProcessNeighbor S 0 connCost cDelay ε 0 0 bLit base₁ (.act 0) p0 (.act 1) = _
        rw [pricingProcessNeighbor_of_push S 0 connCost cDelay ε 0 0 bLit base₁ (.act 0) p0
          hadj_01 (ConnVertex.act_ne_sink 1)
          ⟨by rw [hq_p1]; simp [hbase1_M1],
            by rw [hq_p1, hbid1, hbase1_c]; exact WithTop.coe_lt_top 8⟩]
        congr 1
        funext u
        simp only [Function.update_apply, hq_p1, hbase1_M1, filter_empty, insert_empty_eq]
        split_ifs <;> rfl
      let st₂ : PricingState (Fin 4) (Fin 1) G :=
        { base₁ with
          L := {⟨.act 1, p1⟩}
          M := Function.update base₁.M (.act 1) {sourceForwardResource}
          cStar := ↑(6 : ℝ), rStar := some rA }
      have hs_sink : proc (proc base₁ (.act 0) p0 (.act 1)) (.act 0) p0 .sink = st₂ := by
        rw [hs_act1]
        change pricingProcessNeighbor S 0 connCost cDelay ε 0 0 bLit _ (.act 0) p0 .sink = st₂
        rw [pricingProcessNeighbor_sink_of_lt S 0 connCost cDelay ε 0 0 bLit _ (.act 0) p0 hadj_0s
          (by rw [hq_rA, hrA_cost]; change ↑(6 : ℝ) < base₁.cStar; rw [hbase1_c]
              exact WithTop.coe_lt_top 6), hq_rA, hrA_cost]
      rw [hs_sink]
      have hL2 : st₂.L.Nonempty := by simp [st₂]
      rw [runPricingAlgoFrom_of_nonempty S 0 connCost cDelay ε 0 0 hG bLit st₂ hL2]
      have hstep3 : pricingStep S 0 connCost cDelay ε 0 0 bLit st₂ hL2 =
          proc { st₂ with L := ∅ } (.act 1) p1 (.act 2) := by
        rw [pricingStep_singleton S 0 connCost cDelay ε 0 0 bLit st₂ hL2 (x := ⟨.act 1, p1⟩) rfl]
        exact foldl_id_except_one (fun s w ↦ proc s (.act 1) p1 w) (w₀ := .act 2) (nodup_toList _)
          (mem_toList.mpr (mem_univ _)) _ fun w _ hw a ↦ by
            have hna : ¬ G.Adj (.act 1) w := fun h ↦ hw (huniq_1 w h)
            simp only [proc, pricingProcessNeighbor, hna, ↓reduceDIte]
      have hq_p2 : forwardExtend S 0 connCost cDelay ε 0 0 (.act 1) (.act 2)
          (walkForwardResource S 0 connCost cDelay ε 0 0 p1) = sourceForwardResource := by
        rw [← walkForwardResource_cons S 0 connCost cDelay ε 0 0 p1 ⟨hadj_12⟩]; exact hq2
      have hprune2 : proc { st₂ with L := ∅ } (.act 1) p1 (.act 2) = { st₂ with L := ∅ } :=
        pricingProcessNeighbor_of_not_lt S 0 connCost cDelay ε 0 0 bLit _ (.act 1) p1 hadj_12
          (ConnVertex.act_ne_sink 2) (by rw [hq_p2, hbid2]; exact hn86)
      rw [hstep3, hprune2, runPricingAlgoFrom_of_empty _ _ _ _ _ _ _ hG bLit _ rfl]
      exact ⟨rfl, rfl⟩
  refine ⟨S, 0, connCost, cDelay, ε, 0, hG, rA, rB, by norm_num [ε],
    by rw [hslack23]; norm_num [ε], by linarith [hrA_cost, hrB_cost], hrun.1, ?_⟩
  rw [hrun.2, hrA_cost]

end Papers.arxiv_2602_10866
