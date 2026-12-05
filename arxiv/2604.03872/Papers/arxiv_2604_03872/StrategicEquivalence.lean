module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Gierasimczuk, Katrine B. P. Thoft,
   "Strategies in Sabotage Games: Temporal and Epistemic Perspectives", arXiv:2604.03872,
   https://arxiv.org/abs/2604.03872. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_03872.ATLStar
public import Papers.arxiv_2604_03872.SMLCharacterization
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Push

/-!
# ATL* Strategic Equivalences for Reachability and Liveness Sabotage Games

Formalization of Appendix Propositions 3.13, 3.15, and 3.16 from *Strategies in Sabotage Games:
Temporal and Epistemic Perspectives* (`arXiv:2604.03872`), together with the off-by-1
counterexample and sharp repairs for Proposition 3.16.

## Main results

- `prop_3_13`: turn-based RSG winning strategy iff `M^{Rtb}, ((E, v₀), r) ⊨ ⟨⟨{r}⟩⟩ F g`.
- `prop_3_15`: `M^{Rcon}, (E, v₀) ⊨ ⟨⟨{r, d}⟩⟩ F g` implies
  `M^{Rtb}, ((E, v₀), r) ⊨ ⟨⟨{r, d}⟩⟩ F g`.
- `tb_lsg_iff_untilAt`, `prop_3_16_repaired`, `prop_3_16_shifted`: sharp ATL* characterizations
  of turn-based LSG (`⊤ U_{2(b - 1)} (X ⊤)` for `b ≥ 1` moves and `⊤ U_{2b} (X ⊤)` for `b + 1`
  moves).
- `prop_3_16_literal_counterexample`: counterexample on `singleEdgeGraph` (`b = 1`) showing the
  literal `2b` index in Proposition 3.16 requires `b + 1` runner moves.
-/

public section

namespace Papers.arxiv_2604_03872

/-! ### Helper operations for subgraphs and round shifting -/

private def digraphOfEdges {V : Type*} (E' : Set (V × V)) : Digraph V where
  Adj u v := (u, v) ∈ E'

private theorem edgeSet_digraphOfEdges {V : Type*} (E' : Set (V × V)) :
    edgeSet (digraphOfEdges E') = E' := by
  ext ⟨u, v⟩
  rw [mem_edgeSet, digraphOfEdges]

private theorem digraphOfEdges_del {V : Type*} (E' : Set (V × V)) (e : V × V) :
    delEdgeDigraph (digraphOfEdges E') e = digraphOfEdges (E' \ {e}) := by
  ext u v
  have h1 : (u, v) ∈ edgeSet (delEdgeDigraph (digraphOfEdges E') e) ↔
      (u, v) ∈ edgeSet (digraphOfEdges (E' \ {e})) := by
    rw [edgeSet_delEdgeDigraph, edgeSet_digraphOfEdges, edgeSet_digraphOfEdges]
  simpa only [mem_edgeSet] using h1

private def prependTwo {S : Type*} (t₀ t₁ : S) : StateSeq S → StateSeq S
  | .fin l _ => .fin (t₀ :: t₁ :: l) (List.cons_ne_nil _ _)
  | .inf f => .inf (fun | 0 => t₀ | 1 => t₁ | k + 2 => f k)

private theorem prependTwo_head {S : Type*} (t₀ t₁ : S) (seq : StateSeq S) :
    (prependTwo t₀ t₁ seq).head = t₀ := by
  cases seq <;> simp [prependTwo]

private theorem prependTwo_get?_zero {S : Type*} (t₀ t₁ : S) (seq : StateSeq S) :
    (prependTwo t₀ t₁ seq).get? 0 = some t₀ := by
  cases seq <;> simp [prependTwo]

private theorem prependTwo_get?_one {S : Type*} (t₀ t₁ : S) (seq : StateSeq S) :
    (prependTwo t₀ t₁ seq).get? 1 = some t₁ := by
  cases seq <;> simp [prependTwo]

private theorem prependTwo_get?_add_two {S : Type*} (t₀ t₁ : S) (seq : StateSeq S) (k : ℕ) :
    (prependTwo t₀ t₁ seq).get? (k + 2) = seq.get? k := by
  cases seq <;> simp [prependTwo]

private def dropTwo {S : Type*} (seq : StateSeq S) (h2 : (seq.get? 2).isSome) : StateSeq S :=
  match seq, h2 with
  | .fin l _, h2 =>
    .fin (l.drop 2) (by
      intro hnil
      have hlen := congrArg List.length hnil
      simp only [List.length_drop, List.length_nil] at hlen
      rw [StateSeq.get?_fin, Option.isSome_iff_ne_none] at h2
      have hlt : 2 < l.length := by
        by_contra hle
        exact h2 (List.getElem?_eq_none (Nat.le_of_not_lt hle))
      omega)
  | .inf f, _ => .inf (fun k => f (k + 2))

private theorem dropTwo_get? {S : Type*} (seq : StateSeq S) (h2 : (seq.get? 2).isSome) (k : ℕ) :
    (dropTwo seq h2).get? k = seq.get? (k + 2) := by
  cases seq with
  | fin l hne =>
    rw [dropTwo, StateSeq.get?_fin, StateSeq.get?_fin, List.getElem?_drop, Nat.add_comm]
  | inf f =>
    rw [dropTwo, StateSeq.get?_inf, StateSeq.get?_inf]

private theorem dropTwo_consistentPlay {S Act : Type*} {GS : GameStructure S Act}
    {Γ : Set Agent} {str : CoalitionStrategy GS Γ}
    {seq : StateSeq S} (hc : GS.IsConsistentPlay Γ str seq) (h2 : (seq.get? 2).isSome) :
    GS.IsConsistentPlay Γ str (dropTwo seq h2) := by
  rcases (GS.isConsistentPlay_iff Γ str seq).mp hc with ⟨hplay, hstep⟩
  rw [GS.isConsistentPlay_iff]
  refine ⟨(GS.isPlay_iff _).mpr ⟨fun i s s' hi his => ?_, fun i s hi hnone => ?_⟩,
    fun i s s' hi his => ?_⟩
  · rw [dropTwo_get?] at hi his
    exact (GS.isPlay_iff seq).mp hplay |>.1 (i + 2) s s' hi his
  · rw [dropTwo_get?] at hi hnone
    exact (GS.isPlay_iff seq).mp hplay |>.2 (i + 2) s hi hnone
  · rw [dropTwo_get?] at hi his
    exact hstep (i + 2) s s' hi his

private theorem prependTwo_tb_consistent_runner {V : Type*} {G : Digraph V}
    {str : CoalitionStrategy (tbStruct G) {.runner}}
    {s : GameState G} {e₁ e₂ : V × V}
    (he₁ : e₁ ∈ outEdges s.edges s.pos)
    (hchoose : (str .runner rfl).choose ⟨s, .runner⟩ = .edge e₁)
    (he₂ : e₂ ∈ s.edges)
    {seq : StateSeq (TBState G)}
    (hseq : seq ∈ (tbStruct G).PlaysWithStrategy ⟨(s.moveTo e₁.2).deleteEdge e₂, .runner⟩
      {.runner} str) :
    prependTwo ⟨s, .runner⟩ ⟨s.moveTo e₁.2, .demon⟩ seq ∈
      (tbStruct G).PlaysWithStrategy ⟨s, .runner⟩ {.runner} str := by
  rcases ((tbStruct G).mem_playsWithStrategy_iff _ _ _ _).mp hseq with ⟨hc, hhead⟩
  rcases ((tbStruct G).isConsistentPlay_iff _ _ _).mp hc with ⟨hplay, hstep⟩
  have he₂_m : e₂ ∈ (s.moveTo e₁.2).edges := by simpa using he₂
  rw [(tbStruct G).mem_playsWithStrategy_iff]
  refine ⟨((tbStruct G).isConsistentPlay_iff _ _ _).mpr ⟨((tbStruct G).isPlay_iff _).mpr ⟨?_, ?_⟩,
    ?_⟩, prependTwo_head _ _ _⟩
  · intro i t t' hi ht'
    match i with
    | 0 =>
      rw [prependTwo_get?_zero, Option.some.injEq] at hi
      rw [prependTwo_get?_one, Option.some.injEq] at ht'
      subst hi; subst ht'
      refine ⟨mkProfile (.edge e₁) .skip,
        (tbStruct_isLegalProfile_runner_iff G s _).mpr ⟨⟨e₁, he₁, mkProfile_runner _ _⟩,
          mkProfile_demon _ _⟩,
        tbStruct_step_runner_edge G s _ (mkProfile_runner _ _)⟩
    | 1 =>
      rw [prependTwo_get?_one, Option.some.injEq] at hi
      rw [prependTwo_get?_add_two, StateSeq.get?_zero, hhead, Option.some.injEq] at ht'
      subst hi; subst ht'
      refine ⟨mkProfile .skip (.edge e₂),
        (tbStruct_isLegalProfile_demon_iff G (s.moveTo e₁.2) _).mpr ⟨mkProfile_runner _ _,
          e₂, he₂_m, mkProfile_demon _ _⟩,
        tbStruct_step_demon_edge G (s.moveTo e₁.2) _ (mkProfile_demon _ _)⟩
    | k + 2 =>
      rw [prependTwo_get?_add_two] at hi ht'
      exact ((tbStruct G).isPlay_iff seq).mp hplay |>.1 k t t' hi ht'
  · intro i t hi hnone
    match i with
    | 0 =>
      rw [prependTwo_get?_one] at hnone
      cases hnone
    | 1 =>
      rw [prependTwo_get?_add_two, StateSeq.get?_zero] at hnone
      cases hnone
    | k + 2 =>
      rw [prependTwo_get?_add_two] at hi hnone
      exact ((tbStruct G).isPlay_iff seq).mp hplay |>.2 k t hi hnone
  · intro i t t' hi ht'
    match i with
    | 0 =>
      rw [prependTwo_get?_zero, Option.some.injEq] at hi
      rw [prependTwo_get?_one, Option.some.injEq] at ht'
      subst hi; subst ht'
      refine ⟨mkProfile (.edge e₁) .skip,
        (tbStruct_isLegalProfile_runner_iff G s _).mpr ⟨⟨e₁, he₁, mkProfile_runner _ _⟩,
          mkProfile_demon _ _⟩, ?_,
        tbStruct_step_runner_edge G s _ (mkProfile_runner _ _)⟩
      intro a ha
      cases ha
      rw [mkProfile_runner, hchoose]
    | 1 =>
      rw [prependTwo_get?_one, Option.some.injEq] at hi
      rw [prependTwo_get?_add_two, StateSeq.get?_zero, hhead, Option.some.injEq] at ht'
      subst hi; subst ht'
      have hskip : (str .runner rfl).choose ⟨s.moveTo e₁.2, .demon⟩ = .skip :=
        (tbStruct_act_runner_demon_iff G _ _).mp
          ((str .runner rfl).legal ⟨s.moveTo e₁.2, .demon⟩
            ⟨.skip, (tbStruct_act_runner_demon_iff G _ _).mpr rfl⟩)
      refine ⟨mkProfile .skip (.edge e₂),
        (tbStruct_isLegalProfile_demon_iff G (s.moveTo e₁.2) _).mpr ⟨mkProfile_runner _ _,
          e₂, he₂_m, mkProfile_demon _ _⟩, ?_,
        tbStruct_step_demon_edge G (s.moveTo e₁.2) _ (mkProfile_demon _ _)⟩
      intro a ha
      cases ha
      rw [mkProfile_runner, hskip]
    | k + 2 =>
      rw [prependTwo_get?_add_two] at hi ht'
      exact hstep k t t' hi ht'

/-! ### Proposition 3.13 (Appendix, L483-507) -/

/-- Proposition 3.13 (Appendix, L483-507):
Let `G = (V, E)` be a finite directed graph. Runner has a winning strategy in the turn-based RSG
`(G, v₀, v_g)` if and only if `M^{Rtb}, ((E, v₀), r) ⊨ ⟨⟨{r}⟩⟩ F g`. -/
theorem prop_3_13 {V : Type*} [Finite V] (G : Digraph V) (v₀ v_g : V) :
    HasWinningStrategyRSG G v₀ v_g ↔
      (tbReachModel G v_g).SatState ⟨initState G v₀, .runner⟩
        (.coalition {.runner} (.eventually (.state (.atom .goal)))) := by
  rw [tbReachModel_satState_coalition_eventually_goal_iff]
  have hgen : ∀ (n : ℕ) (s : GameState G), s.edges.ncard = n →
      (HasWinningStrategyRSG (digraphOfEdges s.edges) s.pos v_g ↔
        ∃ str : CoalitionStrategy (tbStruct G) {.runner},
          ∀ seq ∈ (tbStruct G).PlaysWithStrategy ⟨s, .runner⟩ {.runner} str,
            ∃ (k : ℕ) (u : TBState G), seq.get? k = some u ∧ u.state.pos = v_g) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro s hcard
      constructor
      · intro hwin
        classical
        let rStrat : AgentStrategy (tbStruct G) .runner :=
          { choose := fun t =>
              match t with
              | ⟨_, .demon⟩ => .skip
              | ⟨u, .runner⟩ =>
                if hw : u.pos ≠ v_g ∧
                    ∃ v₁, (u.pos, v₁) ∈ u.edges ∧
                      (v₁ = v_g ∨ ∀ e ∈ u.edges,
                        HasWinningStrategyRSG (digraphOfEdges (u.edges \ {e})) v₁ v_g) then
                  .edge (u.pos, hw.2.choose)
                else if ho : ∃ e, e ∈ outEdges u.edges u.pos then
                  .edge ho.choose
                else
                  .skip
            legal := fun t hne => by
              cases t with
              | mk u turn =>
                cases turn
                · dsimp only
                  rw [tbStruct_act_runner_runner_iff]
                  split_ifs with hw ho
                  · exact ⟨(u.pos, hw.2.choose), (mem_outEdges _ _ _).mpr ⟨hw.2.choose_spec.1, rfl⟩,
                      rfl⟩
                  · exact ⟨ho.choose, ho.choose_spec, rfl⟩
                  · exfalso
                    rcases hne with ⟨x, hx⟩
                    rcases (tbStruct_act_runner_runner_iff G u x).mp hx with ⟨e, he, _⟩
                    exact ho ⟨e, he⟩
                · exact (tbStruct_act_runner_demon_iff G u _).mpr rfl }
        let str : CoalitionStrategy (tbStruct G) {.runner} := fun a ha => by
          cases ha
          exact rStrat
        have hforce : ∀ (m : ℕ) (u : GameState G), u.edges.ncard = m →
            HasWinningStrategyRSG (digraphOfEdges u.edges) u.pos v_g →
            ∀ seq ∈ (tbStruct G).PlaysWithStrategy ⟨u, .runner⟩ {.runner} str,
              ∃ (k : ℕ) (w : TBState G), seq.get? k = some w ∧ w.state.pos = v_g := by
          intro m
          induction m using Nat.strong_induction_on with
          | ind m ihm =>
            intro u hucard huwin seq hseq
            rcases ((tbStruct G).mem_playsWithStrategy_iff _ _ _ _).mp hseq with ⟨hc, hhead⟩
            rcases ((tbStruct G).isConsistentPlay_iff _ _ _).mp hc with ⟨hplay, hstep⟩
            by_cases hgoal : u.pos = v_g
            · exact ⟨0, ⟨u, .runner⟩, by rw [StateSeq.get?_zero, hhead], hgoal⟩
            · have hrec := (hasWinningStrategyRSG_iff_step (digraphOfEdges u.edges) u.pos v_g).mp
                huwin
              simp only [edgeSet_digraphOfEdges, digraphOfEdges_del] at hrec
              have hex : ∃ v₁, (u.pos, v₁) ∈ u.edges ∧
                  (v₁ = v_g ∨ ∀ e ∈ u.edges,
                    HasWinningStrategyRSG (digraphOfEdges (u.edges \ {e})) v₁ v_g) :=
                hrec.resolve_left hgoal
              have hcond : u.pos ≠ v_g ∧
                  ∃ v₁, (u.pos, v₁) ∈ u.edges ∧
                    (v₁ = v_g ∨ ∀ e ∈ u.edges,
                      HasWinningStrategyRSG (digraphOfEdges (u.edges \ {e})) v₁ v_g) :=
                ⟨hgoal, hex⟩
              let v₁ := hcond.2.choose
              have hv₁_edge : (u.pos, v₁) ∈ u.edges := hcond.2.choose_spec.1
              have hv₁_sub : v₁ = v_g ∨ ∀ e ∈ u.edges,
                  HasWinningStrategyRSG (digraphOfEdges (u.edges \ {e})) v₁ v_g :=
                hcond.2.choose_spec.2
              have hchoose : (str .runner rfl).choose ⟨u, .runner⟩ = .edge (u.pos, v₁) := by
                change rStrat.choose ⟨u, .runner⟩ = .edge (u.pos, v₁)
                dsimp only [rStrat]
                rw [dite_eq_left hcond]
              have h1some : (seq.get? 1).isSome := by
                by_contra hno
                have hnone : seq.get? 1 = none := Option.not_isSome_iff_eq_none.mp hno
                have hdead := ((tbStruct G).isPlay_iff seq).mp hplay |>.2 0 ⟨u, .runner⟩
                  (by rw [StateSeq.get?_zero, hhead]) hnone
                exact hdead ((tbStruct_hasLegalMove_runner_iff G u).mpr
                  ((hasOutgoing_iff _ _).mpr ⟨v₁, hv₁_edge⟩))
              obtain ⟨t₁, ht₁⟩ := Option.isSome_iff_exists.mp h1some
              obtain ⟨α₀, _, hagree₀, hstep₀⟩ :=
                hstep 0 ⟨u, .runner⟩ t₁ (by rw [StateSeq.get?_zero, hhead]) ht₁
              have hr₀ : α₀ .runner = .edge (u.pos, v₁) := (hagree₀ .runner rfl).trans hchoose
              rw [tbStruct_step_runner_edge G u α₀ hr₀] at hstep₀
              subst hstep₀
              rcases hv₁_sub with hv₁_eq | hall
              · exact ⟨1, ⟨u.moveTo v₁, .demon⟩, ht₁, by rw [GameState.moveTo_pos]; exact hv₁_eq⟩
              · have h2some : (seq.get? 2).isSome := by
                  by_contra hno
                  have hnone : seq.get? 2 = none := Option.not_isSome_iff_eq_none.mp hno
                  have hdead := ((tbStruct G).isPlay_iff seq).mp hplay |>.2 1 _ ht₁ hnone
                  exact hdead ((tbStruct_hasLegalMove_demon_iff G (u.moveTo v₁)).mpr
                    ⟨(u.pos, v₁), by simpa using hv₁_edge⟩)
                obtain ⟨t₂, ht₂⟩ := Option.isSome_iff_exists.mp h2some
                obtain ⟨α₁, hα₁, _, hstep₁⟩ := hstep 1 _ t₂ ht₁ ht₂
                rcases (tbStruct_isLegalProfile_demon_iff G (u.moveTo v₁) α₁).mp hα₁ with
                  ⟨_, ed, hed_m, hd₁⟩
                have hed : ed ∈ u.edges := by simpa using hed_m
                rw [tbStruct_step_demon_edge G (u.moveTo v₁) α₁ hd₁] at hstep₁
                subst hstep₁
                have hcard_lt : ((u.moveTo v₁).deleteEdge ed).edges.ncard < m := by
                  rw [GameState.deleteEdge_edges, GameState.moveTo_edges]
                  have h := Set.ncard_sdiff_singleton_add_one hed (Set.toFinite _)
                  omega
                have hsub_seq : dropTwo seq h2some ∈
                    (tbStruct G).PlaysWithStrategy ⟨(u.moveTo v₁).deleteEdge ed, .runner⟩
                      {.runner} str := by
                  rw [(tbStruct G).mem_playsWithStrategy_iff]
                  refine ⟨dropTwo_consistentPlay hc h2some, ?_⟩
                  have h0 := dropTwo_get? seq h2some 0
                  rw [StateSeq.get?_zero, Nat.zero_add, ht₂, Option.some.injEq] at h0
                  exact h0
                have hsub_win :
                    HasWinningStrategyRSG (digraphOfEdges ((u.moveTo v₁).deleteEdge ed).edges)
                      ((u.moveTo v₁).deleteEdge ed).pos v_g := by
                  simpa [GameState.deleteEdge_edges, GameState.deleteEdge_pos,
                    GameState.moveTo_edges, GameState.moveTo_pos] using hall ed hed
                obtain ⟨k, w, hw, hpos⟩ := ihm _ hcard_lt _ rfl hsub_win _ hsub_seq
                rw [dropTwo_get?] at hw
                exact ⟨k + 2, w, hw, hpos⟩
        exact ⟨str, hforce n s hcard hwin⟩
      · rintro ⟨str, hstr⟩
        rw [hasWinningStrategyRSG_iff_step]
        simp only [edgeSet_digraphOfEdges, digraphOfEdges_del]
        by_cases hgoal : s.pos = v_g
        · exact Or.inl hgoal
        · right
          have hout : HasOutgoing s.edges s.pos := by
            by_contra hno
            let seq₀ : StateSeq (TBState G) := StateSeq.fin [⟨s, .runner⟩] (by simp)
            have hseq₀ : seq₀ ∈ (tbStruct G).PlaysWithStrategy ⟨s, .runner⟩ {.runner} str := by
              rw [(tbStruct G).mem_playsWithStrategy_iff]
              refine ⟨((tbStruct G).isConsistentPlay_iff _ _ _).mpr
                ⟨((tbStruct G).isPlay_iff _).mpr ⟨fun i _ _ _ his => by
                  cases i <;> simp [seq₀] at his,
                  fun i t hi _ => by
                    cases i with
                    | zero =>
                      simp only [seq₀, StateSeq.get?_fin, List.getElem?_cons_zero,
                        Option.some.injEq] at hi
                      subst hi
                      rwa [tbStruct_hasLegalMove_runner_iff]
                    | succ k => simp [seq₀] at hi⟩,
                fun i _ _ _ his => by cases i <;> simp [seq₀] at his⟩, by simp [seq₀]⟩
            obtain ⟨k, w, hw, hwpos⟩ := hstr seq₀ hseq₀
            cases k with
            | zero =>
              simp only [seq₀, StateSeq.get?_fin, List.getElem?_cons_zero,
                Option.some.injEq] at hw
              subst hw
              exact hgoal hwpos
            | succ j => simp [seq₀] at hw
          have hact_ne : ((tbStruct G).act .runner ⟨s, .runner⟩).Nonempty := by
            rcases (hasOutgoing_iff_outEdges_nonempty _ _).mp hout with ⟨e, he⟩
            exact ⟨.edge e, (tbStruct_act_runner_runner_iff G s _).mpr ⟨e, he, rfl⟩⟩
          have hleg := (tbStruct_act_runner_runner_iff G s _).mp
            ((str .runner rfl).legal ⟨s, .runner⟩ hact_ne)
          rcases hleg with ⟨e, he, hchoose⟩
          have he_mem : (s.pos, e.2) ∈ s.edges := by
            rcases (mem_outEdges _ _ _).mp he with ⟨hmem, hfst⟩
            simpa [← hfst] using hmem
          refine ⟨e.2, he_mem, ?_⟩
          by_cases h1 : e.2 = v_g
          · exact Or.inl h1
          · right
            intro ed hed
            have hcard_lt : ((s.moveTo e.2).deleteEdge ed).edges.ncard < n := by
              rw [GameState.deleteEdge_edges, GameState.moveTo_edges]
              have h := Set.ncard_sdiff_singleton_add_one hed (Set.toFinite _)
              omega
            have hres := (ih _ hcard_lt ((s.moveTo e.2).deleteEdge ed) rfl).mpr
              ⟨str, fun seq hseq => by
              have hprep := prependTwo_tb_consistent_runner he hchoose hed hseq
              obtain ⟨k, w, hw, hwpos⟩ := hstr _ hprep
              match k with
              | 0 =>
                rw [prependTwo_get?_zero, Option.some.injEq] at hw
                subst hw
                exact absurd hwpos hgoal
              | 1 =>
                rw [prependTwo_get?_one, Option.some.injEq] at hw
                subst hw
                rw [GameState.moveTo_pos] at hwpos
                exact absurd hwpos h1
              | k' + 2 =>
                rw [prependTwo_get?_add_two] at hw
                exact ⟨k', w, hw, hwpos⟩⟩
            simpa [GameState.deleteEdge_edges, GameState.deleteEdge_pos,
              GameState.moveTo_edges, GameState.moveTo_pos] using hres
  have hmain := hgen (edgeSet G).ncard (initState G v₀) (by simp)
  have hdig : digraphOfEdges (initState G v₀).edges = G := by
    ext u v
    simp [digraphOfEdges]
  rw [hdig, initState_pos] at hmain
  exact hmain

/-! ### Proposition 3.15 (Appendix, L510-520) -/

/-- Proposition 3.15 (Appendix, L510-520):
For any finite reachability sabotage game `((V, E), v₀, v_g)`, if the grand coalition `{r, d}`
can enforce `F g` in the concurrent game model `M^{Rcon}`, then it can also enforce `F g` in
the turn-based game model `M^{Rtb}`. -/
theorem prop_3_15 {V : Type*} [Finite V] (G : Digraph V) (v₀ v_g : V) :
    (conReachModel G v_g).SatState (initState G v₀)
      (.coalition {.runner, .demon} (.eventually (.state (.atom .goal)))) →
    (tbReachModel G v_g).SatState ⟨initState G v₀, .runner⟩
      (.coalition {.runner, .demon} (.eventually (.state (.atom .goal)))) := by
  rw [conReachModel_satState_coalition_eventually_goal_iff,
    tbReachModel_satState_coalition_eventually_goal_iff]
  rintro ⟨str, hstr⟩
  obtain ⟨seq, hseq_mem⟩ := (conStruct G).exists_playWithStrategy (initState G v₀)
    {.runner, .demon} str
  obtain ⟨k₀, s₀, hk₀, hs₀_goal⟩ := hstr seq hseq_mem
  have hex_goal : ∃ k, ∃ s, seq.get? k = some s ∧ s.pos = v_g := ⟨k₀, s₀, hk₀, hs₀_goal⟩
  obtain ⟨m, hm_mem, hm_min⟩ :=
    WellFounded.has_min Nat.lt_wfRel.wf { k | ∃ s, seq.get? k = some s ∧ s.pos = v_g } hex_goal
  rcases hm_mem with ⟨sm, hsm, hsm_pos⟩
  rcases ((conStruct G).mem_playsWithStrategy_iff _ _ _ _).mp hseq_mem with ⟨hc, hhead⟩
  rcases ((conStruct G).isConsistentPlay_iff _ _ _).mp hc with ⟨hplay, hstep⟩
  have hdef : ∀ j ≤ m, (seq.get? j).isSome :=
    fun j hj => seq.isSome_of_isSome_le hj (by simp [hsm])
  let st : (j : ℕ) → j ≤ m → GameState G := fun j hj => (seq.get? j).get (hdef j hj)
  have hst_get : ∀ j (hj : j ≤ m), seq.get? j = some (st j hj) :=
    fun j hj => (Option.some_get (hdef j hj)).symm
  have hstep_ne : ∀ j (hj : j < m),
      let sj := st j (Nat.le_of_lt hj)
      let er := (str .runner (Or.inl rfl)).choose sj
      let ed := (str .demon (Or.inr rfl)).choose sj
      er ∈ outEdges sj.edges sj.pos ∧ ed ∈ sj.edges ∧ er ≠ ed ∧
        st (j + 1) hj = (sj.deleteEdge ed).moveTo er.2 := by
    intro j hj
    obtain ⟨α, hα, hagree, hst⟩ :=
      hstep j (st j (Nat.le_of_lt hj)) (st (j + 1) hj)
        (hst_get j (Nat.le_of_lt hj)) (hst_get (j + 1) hj)
    have hαr : α .runner = (str .runner (Or.inl rfl)).choose (st j (Nat.le_of_lt hj)) :=
      hagree .runner (Or.inl rfl)
    have hαd : α .demon = (str .demon (Or.inr rfl)).choose (st j (Nat.le_of_lt hj)) :=
      hagree .demon (Or.inr rfl)
    rcases (conStruct_isLegalProfile_iff G _ α).mp hα with ⟨hr, hd⟩
    rw [hαr] at hr
    rw [hαd] at hd
    have hne : α .runner ≠ α .demon := by
      intro heq
      rw [conStruct_step_eq G _ α heq] at hst
      have hconst : ∀ d : ℕ, seq.get? (j + d) = some (st j (Nat.le_of_lt hj)) := by
        intro d
        induction d with
        | zero => exact hst_get j (Nat.le_of_lt hj)
        | succ r ih =>
          cases hnext : seq.get? (j + r + 1) with
          | none =>
            exfalso
            have hdead := ((conStruct G).isPlay_iff seq).mp hplay |>.2 (j + r) _ ih hnext
            exact hdead ((conStruct_hasLegalMove_iff G _).mpr
              ((hasOutgoing_iff_outEdges_nonempty _ _).mpr ⟨_, hr⟩))
          | some u =>
            obtain ⟨β, _, hbagree, hbst⟩ := hstep (j + r) _ u ih hnext
            have hβr : β .runner = α .runner := (hbagree .runner (Or.inl rfl)).trans hαr.symm
            have hβd : β .demon = α .demon := (hbagree .demon (Or.inr rfl)).trans hαd.symm
            rw [conStruct_step_eq G _ β (by rw [hβr, hβd, heq])] at hbst
            rw [← hbst]
      have hm_eq := hconst (m - j)
      rw [Nat.add_sub_of_le (Nat.le_of_lt hj), hsm, Option.some.injEq] at hm_eq
      have hpos_j : (st j (Nat.le_of_lt hj)).pos = v_g := by rw [← hm_eq, hsm_pos]
      exact hm_min j ⟨st j (Nat.le_of_lt hj), hst_get j (Nat.le_of_lt hj), hpos_j⟩ hj
    rw [conStruct_step_ne G _ α hne, hαr, hαd] at hst
    exact ⟨hr, hd, by rwa [← hαr, ← hαd], hst.symm⟩
  have hcard_st : ∀ j (hj : j ≤ m), (st j hj).edges.ncard + j = (edgeSet G).ncard := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h0 : st 0 hj = initState G v₀ := by
        have h := hst_get 0 hj
        rw [StateSeq.get?_zero, hhead, Option.some.injEq] at h
        exact h.symm
      rw [h0, initState_edges, Nat.add_zero]
    | succ k ih =>
      intro hk
      have hk_lt : k < m := hk
      have hih := ih (Nat.le_of_lt hk_lt)
      rcases hstep_ne k hk_lt with ⟨_, hed, _, heq⟩
      rw [heq, GameState.moveTo_edges, GameState.deleteEdge_edges]
      have hdiff := Set.ncard_sdiff_singleton_add_one hed (Set.toFinite _)
      omega
  have huniq : ∀ j₁ j₂ (h₁ : j₁ ≤ m) (h₂ : j₂ ≤ m),
      (st j₁ h₁).edges = (st j₂ h₂).edges → j₁ = j₂ := by
    intro j₁ j₂ h₁ h₂ heq
    have hc₁ := hcard_st j₁ h₁
    have hc₂ := hcard_st j₂ h₂
    rw [heq] at hc₁
    omega
  classical
  let rStrat : AgentStrategy (tbStruct G) .runner :=
    { choose := fun t =>
        match t with
        | ⟨_, .demon⟩ => .skip
        | ⟨u, .runner⟩ =>
          if h : ∃ (j : ℕ) (hj : j < m), u = st j (Nat.le_of_lt hj) then
            .edge ((str .runner (Or.inl rfl)).choose u)
          else if ho : ∃ e, e ∈ outEdges u.edges u.pos then .edge ho.choose
          else .skip
      legal := fun t hne => by
        cases t with
        | mk u turn =>
          cases turn
          · dsimp only
            rw [tbStruct_act_runner_runner_iff]
            split_ifs with h ho
            · rcases h with ⟨j, hj, rfl⟩
              exact ⟨_, (hstep_ne j hj).1, rfl⟩
            · exact ⟨ho.choose, ho.choose_spec, rfl⟩
            · exfalso
              rcases hne with ⟨x, hx⟩
              rcases (tbStruct_act_runner_runner_iff G u x).mp hx with ⟨e, he, _⟩
              exact ho ⟨e, he⟩
          · exact (tbStruct_act_runner_demon_iff G u _).mpr rfl }
  let dStrat : AgentStrategy (tbStruct G) .demon :=
    { choose := fun t =>
        match t with
        | ⟨_, .runner⟩ => .skip
        | ⟨u, .demon⟩ =>
          if h : ∃ (j : ℕ) (hj : j < m), u.edges = (st j (Nat.le_of_lt hj)).edges then
            let j := h.choose
            let hj := h.choose_spec.choose
            .edge ((str .demon (Or.inr rfl)).choose (st j (Nat.le_of_lt hj)))
          else if he : ∃ e, e ∈ u.edges then .edge he.choose
          else .skip
      legal := fun t hne => by
        cases t with
        | mk u turn =>
          cases turn
          · exact (tbStruct_act_demon_runner_iff G u _).mpr rfl
          · dsimp only
            rw [tbStruct_act_demon_demon_iff]
            split_ifs with h he
            · set j := h.choose
              set hj := h.choose_spec.choose
              have hed : (str .demon (Or.inr rfl)).choose (st j (Nat.le_of_lt hj)) ∈ u.edges := by
                rw [h.choose_spec.choose_spec]
                exact (hstep_ne j hj).2.1
              exact ⟨_, hed, rfl⟩
            · exact ⟨he.choose, he.choose_spec, rfl⟩
            · exfalso
              rcases hne with ⟨x, hx⟩
              rcases (tbStruct_act_demon_demon_iff G u x).mp hx with ⟨e, he_mem, _⟩
              exact he ⟨e, he_mem⟩ }
  let str' : CoalitionStrategy (tbStruct G) {.runner, .demon} := fun a _ =>
    match a with
    | .runner => rStrat
    | .demon => dStrat
  refine ⟨str', fun seq' hseq' => ?_⟩
  rcases ((tbStruct G).mem_playsWithStrategy_iff _ _ _ _).mp hseq' with ⟨hc', hhead'⟩
  rcases ((tbStruct G).isConsistentPlay_iff _ _ _).mp hc' with ⟨hplay', hstep'⟩
  have htrace : ∀ j (hj : j ≤ m), seq'.get? (2 * j) = some ⟨st j hj, .runner⟩ := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h0 : st 0 hj = initState G v₀ := by
        have h := hst_get 0 hj
        rw [StateSeq.get?_zero, hhead, Option.some.injEq] at h
        exact h.symm
      rw [Nat.mul_zero, StateSeq.get?_zero, hhead', h0]
    | succ k ih =>
      intro hk
      have hk_lt : k < m := hk
      have hprev := ih (Nat.le_of_lt hk_lt)
      rcases hstep_ne k hk_lt with ⟨her, hed, _, hnext_st⟩
      set er := (str .runner (Or.inl rfl)).choose (st k (Nat.le_of_lt hk_lt))
      set ed := (str .demon (Or.inr rfl)).choose (st k (Nat.le_of_lt hk_lt))
      have h1some : (seq'.get? (2 * k + 1)).isSome := by
        by_contra hno
        have hnone := Option.not_isSome_iff_eq_none.mp hno
        have hdead := ((tbStruct G).isPlay_iff seq').mp hplay' |>.2 (2 * k) _ hprev hnone
        exact hdead ((tbStruct_hasLegalMove_runner_iff G _).mpr
          ((hasOutgoing_iff_outEdges_nonempty _ _).mpr ⟨er, her⟩))
      obtain ⟨t₁, ht₁⟩ := Option.isSome_iff_exists.mp h1some
      obtain ⟨α₁, _, hagree₁, hstep₁⟩ := hstep' (2 * k) _ t₁ hprev ht₁
      have hr_choose : (str' .runner (Or.inl rfl)).choose ⟨st k (Nat.le_of_lt hk_lt), .runner⟩ =
          .edge er := by
        change rStrat.choose ⟨st k (Nat.le_of_lt hk_lt), .runner⟩ = .edge er
        dsimp only [rStrat]
        have hex : ∃ (j : ℕ) (hj : j < m), st k (Nat.le_of_lt hk_lt) = st j (Nat.le_of_lt hj) :=
          ⟨k, hk_lt, rfl⟩
        rw [dite_eq_left hex]
      have hα₁r : α₁ .runner = .edge er := (hagree₁ .runner (Or.inl rfl)).trans hr_choose
      rw [tbStruct_step_runner_edge G _ α₁ hα₁r] at hstep₁
      subst hstep₁
      have h2some : (seq'.get? (2 * k + 2)).isSome := by
        by_contra hno
        have hnone := Option.not_isSome_iff_eq_none.mp hno
        have hdead := ((tbStruct G).isPlay_iff seq').mp hplay' |>.2 (2 * k + 1) _ ht₁ hnone
        exact hdead ((tbStruct_hasLegalMove_demon_iff G _).mpr ⟨ed, by simpa using hed⟩)
      obtain ⟨t₂, ht₂⟩ := Option.isSome_iff_exists.mp h2some
      obtain ⟨α₂, _, hagree₂, hstep₂⟩ := hstep' (2 * k + 1) _ t₂ ht₁ ht₂
      have hd_choose :
          (str' .demon (Or.inr rfl)).choose ⟨(st k (Nat.le_of_lt hk_lt)).moveTo er.2, .demon⟩ =
            .edge ed := by
        change dStrat.choose ⟨(st k (Nat.le_of_lt hk_lt)).moveTo er.2, .demon⟩ = .edge ed
        dsimp only [dStrat]
        have hex : ∃ (j : ℕ) (hj : j < m),
            ((st k (Nat.le_of_lt hk_lt)).moveTo er.2).edges = (st j (Nat.le_of_lt hj)).edges :=
          ⟨k, hk_lt, GameState.moveTo_edges _ _⟩
        rw [dite_eq_left hex]
        have hjeq : hex.choose = k :=
          huniq hex.choose k (Nat.le_of_lt hex.choose_spec.choose) (Nat.le_of_lt hk_lt)
            (hex.choose_spec.choose_spec.symm.trans (GameState.moveTo_edges _ _))
        have hst_eq : st hex.choose (Nat.le_of_lt hex.choose_spec.choose) =
            st k (Nat.le_of_lt hk_lt) := by
          have h1 : seq.get? k = some (st hex.choose (Nat.le_of_lt hex.choose_spec.choose)) :=
            (congrArg seq.get? hjeq).symm.trans
              (hst_get hex.choose (Nat.le_of_lt hex.choose_spec.choose))
          have h2 := hst_get k (Nat.le_of_lt hk_lt)
          rw [h1, Option.some.injEq] at h2
          exact h2
        rw [hst_eq]
      have hα₂d : α₂ .demon = .edge ed := (hagree₂ .demon (Or.inr rfl)).trans hd_choose
      rw [tbStruct_step_demon_edge G _ α₂ hα₂d] at hstep₂
      have hcomm : ((st k (Nat.le_of_lt hk_lt)).moveTo er.2).deleteEdge ed =
          ((st k (Nat.le_of_lt hk_lt)).deleteEdge ed).moveTo er.2 := by
        apply GameState.ext <;> simp
      rw [hcomm, ← hnext_st] at hstep₂
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, ht₂, hstep₂]
  refine ⟨2 * m, ⟨st m le_rfl, .runner⟩, htrace m le_rfl, ?_⟩
  have heq : st m le_rfl = sm := by
    have h := hst_get m le_rfl
    rw [hsm, Option.some.injEq] at h
    exact h.symm
  rw [heq]
  exact hsm_pos

/-! ### Proposition 3.16 (Appendix, L523-527): Sharp characterizations and counterexample -/

private theorem lsg_le_ncard {V : Type*} [Finite V] {G : Digraph V} {v₀ : V} {b : ℕ}
    (hwin : HasWinningStrategyLSG G v₀ b) : b ≤ (edgeSet G).ncard := by
  rcases (hasWinningStrategyLSG_iff G v₀ b).mp hwin with ⟨σ, hσ⟩
  obtain ⟨p, hpc, hpm⟩ := exists_lsgMatch_consistent G v₀ b σ
  have hw := (runnerWinsLSGMatch_iff p b).mp (hσ p hpc hpm)
  have hlen := p.len_le_two_mul_ncard
  have hrm : runnerMoves p.len ≤ (edgeSet G).ncard := by
    have haux : ∀ n m : ℕ, n ≤ 2 * m → runnerMoves n ≤ m := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro m hnm
        match n with
        | 0 => simp
        | 1 =>
          simp only [runnerMoves_one]
          omega
        | r + 2 =>
          rw [runnerMoves_add_two]
          have hr : r ≤ 2 * (m - 1) := by omega
          have h1 := ih r (by omega) (m - 1) hr
          omega
    exact haux p.len (edgeSet G).ncard hlen
  exact hw.trans hrm

private theorem hasWinningStrategyLSG_mono_aux {V : Type*} :
    ∀ (k : ℕ) (G : Digraph V) (v₀ : V) (b₂ : ℕ),
      k + 1 ≤ b₂ → HasWinningStrategyLSG G v₀ b₂ → HasWinningStrategyLSG G v₀ (k + 1)
  | 0, G, v₀, b₂, hle, hwin => by
    rw [Nat.zero_add, hasWinningStrategyLSG_one_iff]
    cases b₂ with
    | zero => omega
    | succ m =>
      cases m with
      | zero => exact (hasWinningStrategyLSG_one_iff G v₀).mp hwin
      | succ r =>
        rcases (hasWinningStrategyLSG_succ_iff G v₀ (by omega)).mp hwin with ⟨v₁, hv₁, _⟩
        exact (hasOutgoing_iff _ _).mpr ⟨v₁, hv₁⟩
  | j + 1, G, v₀, b₂, hle, hwin => by
    have hj : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
    rw [hasWinningStrategyLSG_succ_iff G v₀ hj]
    obtain ⟨m, rfl⟩ : ∃ m, b₂ = m + 1 := ⟨b₂ - 1, by omega⟩
    have hm : 1 ≤ m := by omega
    rcases (hasWinningStrategyLSG_succ_iff G v₀ hm).mp hwin with ⟨v₁, hv₁, hall⟩
    exact ⟨v₁, hv₁, fun e he =>
      hasWinningStrategyLSG_mono_aux j (delEdgeDigraph G e) v₁ m (by omega) (hall e he)⟩

private theorem hasWinningStrategyLSG_mono {V : Type*} {G : Digraph V} {v₀ : V} {b₁ b₂ : ℕ}
    (hle : b₁ ≤ b₂) (hb₁ : 1 ≤ b₁) (hwin : HasWinningStrategyLSG G v₀ b₂) :
    HasWinningStrategyLSG G v₀ b₁ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hb₁
  exact hasWinningStrategyLSG_mono_aux k G v₀ b₂ hle hwin

/-- General exact-index characterization of turn-based LSG in ATL*:
For any finite graph `G = (V, E)` and `k : ℕ`, runner has a winning strategy in the turn-based LSG
`(G, v₀, k + 1)` if and only if `M^{Ltb}, ((E, v₀), r) ⊨ ⟨⟨{r}⟩⟩ (⊤ U_{2k} (X ⊤))`. -/
theorem tb_lsg_iff_untilAt {V : Type*} [Finite V] (G : Digraph V) (v₀ : V) (k : ℕ) :
    HasWinningStrategyLSG G v₀ (k + 1) ↔
      (tbLiveModel G).SatState ⟨initState G v₀, .runner⟩
        (.coalition {.runner} (.untilAt (2 * k) (.state .top) (.next (.state .top)))) := by
  rw [tbLiveModel_satState_coalition_untilAt_next_top_iff]
  have hgen : ∀ (k : ℕ) (s : GameState G),
      HasWinningStrategyLSG (digraphOfEdges s.edges) s.pos (k + 1) ↔
        ∃ str : CoalitionStrategy (tbStruct G) {.runner},
          ∀ seq ∈ (tbStruct G).PlaysWithStrategy ⟨s, .runner⟩ {.runner} str,
            (seq.get? (2 * k + 1)).isSome := by
    intro k
    induction k with
    | zero =>
      intro s
      rw [hasWinningStrategyLSG_one_iff, edgeSet_digraphOfEdges]
      constructor
      · intro hout
        have : Nonempty (ActSkip V) := ⟨.skip⟩
        obtain ⟨σ⟩ := nonempty_agentStrategy (tbStruct G) .runner
        refine ⟨fun a ha => by cases ha; exact σ, fun seq hseq => ?_⟩
        rcases ((tbStruct G).mem_playsWithStrategy_iff _ _ _ _).mp hseq with ⟨hc, hhead⟩
        rcases ((tbStruct G).isConsistentPlay_iff _ _ _).mp hc with ⟨hplay, _⟩
        by_contra hno
        have hnone := Option.not_isSome_iff_eq_none.mp hno
        have hdead := ((tbStruct G).isPlay_iff seq).mp hplay |>.2 0 ⟨s, .runner⟩
          (by rw [StateSeq.get?_zero, hhead]) hnone
        exact hdead ((tbStruct_hasLegalMove_runner_iff G s).mpr hout)
      · rintro ⟨str, hstr⟩
        by_contra hno
        obtain ⟨seq, hseq⟩ := (tbStruct G).exists_playWithStrategy ⟨s, .runner⟩ {.runner} str
        have h1 := hstr seq hseq
        obtain ⟨t₁, ht₁⟩ := Option.isSome_iff_exists.mp h1
        rcases ((tbStruct G).mem_playsWithStrategy_iff _ _ _ _).mp hseq with ⟨hc, hhead⟩
        rcases ((tbStruct G).isConsistentPlay_iff _ _ _).mp hc with ⟨hplay, _⟩
        obtain ⟨α, hα, _⟩ := ((tbStruct G).isPlay_iff seq).mp hplay |>.1 0 _ t₁
          (by rw [StateSeq.get?_zero, hhead]) ht₁
        exact hno ((tbStruct_hasLegalMove_runner_iff G s).mp
          (((tbStruct G).hasLegalMove_iff _).mpr ⟨α, hα⟩))
    | succ m ih =>
      intro s
      constructor
      · intro hwin
        classical
        let rStrat : AgentStrategy (tbStruct G) .runner :=
          { choose := fun t =>
              match t with
              | ⟨_, .demon⟩ => .skip
              | ⟨u, .runner⟩ =>
                if hmax : ∃ b, 2 ≤ b ∧
                    HasWinningStrategyLSG (digraphOfEdges u.edges) u.pos b ∧
                    ∀ b', HasWinningStrategyLSG (digraphOfEdges u.edges) u.pos b' → b' ≤ b then
                  let b := hmax.choose
                  have hb : 2 ≤ b := hmax.choose_spec.1
                  have hstep := (hasWinningStrategyLSG_succ_iff (digraphOfEdges u.edges) u.pos
                    (b := b - 1) (by omega)).mp (by
                      have heq : b - 1 + 1 = b := by omega
                      rw [heq]; exact hmax.choose_spec.2.1)
                  .edge (u.pos, hstep.choose)
                else if ho : ∃ e, e ∈ outEdges u.edges u.pos then .edge ho.choose
                else .skip
            legal := fun t hne => by
              cases t with
              | mk u turn =>
                cases turn
                · dsimp only
                  rw [tbStruct_act_runner_runner_iff]
                  split_ifs with hmax ho
                  · set b := hmax.choose
                    have hb : 2 ≤ b := hmax.choose_spec.1
                    have hstep := (hasWinningStrategyLSG_succ_iff (digraphOfEdges u.edges) u.pos
                      (b := b - 1) (by omega)).mp (by
                        have heq : b - 1 + 1 = b := by omega
                        rw [heq]; exact hmax.choose_spec.2.1)
                    have hmem : (u.pos, hstep.choose) ∈ u.edges := by
                      simpa [edgeSet_digraphOfEdges] using hstep.choose_spec.1
                    exact ⟨(u.pos, hstep.choose), (mem_outEdges _ _ _).mpr ⟨hmem, rfl⟩, rfl⟩
                  · exact ⟨ho.choose, ho.choose_spec, rfl⟩
                  · exfalso
                    rcases hne with ⟨x, hx⟩
                    rcases (tbStruct_act_runner_runner_iff G u x).mp hx with ⟨e, he, _⟩
                    exact ho ⟨e, he⟩
                · exact (tbStruct_act_runner_demon_iff G u _).mpr rfl }
        let str : CoalitionStrategy (tbStruct G) {.runner} := fun a ha => by
          cases ha
          exact rStrat
        have hforce : ∀ (r : ℕ) (u : GameState G),
            HasWinningStrategyLSG (digraphOfEdges u.edges) u.pos (r + 1) →
            ∀ seq ∈ (tbStruct G).PlaysWithStrategy ⟨u, .runner⟩ {.runner} str,
              (seq.get? (2 * r + 1)).isSome := by
          intro r
          induction r with
          | zero =>
            intro u huwin seq hseq
            have hout : HasOutgoing u.edges u.pos := by
              rw [← edgeSet_digraphOfEdges u.edges]
              exact (hasWinningStrategyLSG_one_iff _ _).mp huwin
            rcases ((tbStruct G).mem_playsWithStrategy_iff _ _ _ _).mp hseq with ⟨hc, hhead⟩
            rcases ((tbStruct G).isConsistentPlay_iff _ _ _).mp hc with ⟨hplay, _⟩
            by_contra hno
            have hnone := Option.not_isSome_iff_eq_none.mp hno
            have hdead := ((tbStruct G).isPlay_iff seq).mp hplay |>.2 0 ⟨u, .runner⟩
              (by rw [StateSeq.get?_zero, hhead]) hnone
            exact hdead ((tbStruct_hasLegalMove_runner_iff G u).mpr hout)
          | succ r' ihr =>
            intro u huwin seq hseq
            have hbdd : ∀ b', HasWinningStrategyLSG (digraphOfEdges u.edges) u.pos b' →
                b' ≤ u.edges.ncard := fun b' h => by
              have hle := lsg_le_ncard h
              rwa [edgeSet_digraphOfEdges] at hle
            have hex_max : ∃ b, 2 ≤ b ∧
                HasWinningStrategyLSG (digraphOfEdges u.edges) u.pos b ∧
                ∀ b', HasWinningStrategyLSG (digraphOfEdges u.edges) u.pos b' → b' ≤ b := by
              have hne_set : ({ d : ℕ | HasWinningStrategyLSG (digraphOfEdges u.edges) u.pos
                  (u.edges.ncard - d) }).Nonempty :=
                ⟨u.edges.ncard - (r' + 2), by
                  have hle := hbdd (r' + 2) huwin
                  have heq : u.edges.ncard - (u.edges.ncard - (r' + 2)) = r' + 2 := by omega
                  change HasWinningStrategyLSG (digraphOfEdges u.edges) u.pos _
                  rw [heq]; exact huwin⟩
              obtain ⟨d, hd_mem, hd_min⟩ := WellFounded.has_min Nat.lt_wfRel.wf _ hne_set
              refine ⟨u.edges.ncard - d, ?_, hd_mem, fun b' hb' => ?_⟩
              · have hle := hbdd (r' + 2) huwin
                by_contra hlt
                have hlt_d : u.edges.ncard - (r' + 2) < d := by omega
                have hmem' : u.edges.ncard - (r' + 2) ∈
                    { d' | HasWinningStrategyLSG (digraphOfEdges u.edges) u.pos
                      (u.edges.ncard - d') } := by
                  have heq : u.edges.ncard - (u.edges.ncard - (r' + 2)) = r' + 2 := by omega
                  change HasWinningStrategyLSG (digraphOfEdges u.edges) u.pos _
                  rw [heq]; exact huwin
                exact hd_min _ hmem' hlt_d
              · have hle' := hbdd b' hb'
                by_contra hgt
                have hlt_d : u.edges.ncard - b' < d := by omega
                have hmem' : u.edges.ncard - b' ∈
                    { d' | HasWinningStrategyLSG (digraphOfEdges u.edges) u.pos
                      (u.edges.ncard - d') } := by
                  have heq : u.edges.ncard - (u.edges.ncard - b') = b' := by omega
                  change HasWinningStrategyLSG (digraphOfEdges u.edges) u.pos _
                  rw [heq]; exact hb'
                exact hd_min _ hmem' hlt_d
            let b := hex_max.choose
            have hb2 : 2 ≤ b := hex_max.choose_spec.1
            have hb_ge : r' + 2 ≤ b := hex_max.choose_spec.2.2 (r' + 2) huwin
            have hstep_b := (hasWinningStrategyLSG_succ_iff (digraphOfEdges u.edges) u.pos
              (b := b - 1) (by omega)).mp (by
                have heq : b - 1 + 1 = b := by omega
                rw [heq]; exact hex_max.choose_spec.2.1)
            let v₁ := hstep_b.choose
            have hv₁_edge : (u.pos, v₁) ∈ u.edges := by
              rw [← edgeSet_digraphOfEdges u.edges]
              exact hstep_b.choose_spec.1
            have hv₁_all : ∀ e ∈ edgeSet (digraphOfEdges u.edges),
                HasWinningStrategyLSG (delEdgeDigraph (digraphOfEdges u.edges) e) v₁ (b - 1) :=
              hstep_b.choose_spec.2
            have hchoose : (str .runner rfl).choose ⟨u, .runner⟩ = .edge (u.pos, v₁) := by
              change rStrat.choose ⟨u, .runner⟩ = .edge (u.pos, v₁)
              dsimp only [rStrat]
              rw [dite_eq_left hex_max]
            rcases ((tbStruct G).mem_playsWithStrategy_iff _ _ _ _).mp hseq with ⟨hc, hhead⟩
            rcases ((tbStruct G).isConsistentPlay_iff _ _ _).mp hc with ⟨hplay, hstep⟩
            have h1some : (seq.get? 1).isSome := by
              by_contra hno
              have hnone := Option.not_isSome_iff_eq_none.mp hno
              have hdead := ((tbStruct G).isPlay_iff seq).mp hplay |>.2 0 ⟨u, .runner⟩
                (by rw [StateSeq.get?_zero, hhead]) hnone
              exact hdead ((tbStruct_hasLegalMove_runner_iff G u).mpr
                ((hasOutgoing_iff _ _).mpr ⟨v₁, hv₁_edge⟩))
            obtain ⟨t₁, ht₁⟩ := Option.isSome_iff_exists.mp h1some
            obtain ⟨α₀, _, hagree₀, hstep₀⟩ :=
              hstep 0 ⟨u, .runner⟩ t₁ (by rw [StateSeq.get?_zero, hhead]) ht₁
            have hr₀ : α₀ .runner = .edge (u.pos, v₁) := (hagree₀ .runner rfl).trans hchoose
            rw [tbStruct_step_runner_edge G u α₀ hr₀] at hstep₀
            subst hstep₀
            have h2some : (seq.get? 2).isSome := by
              by_contra hno
              have hnone := Option.not_isSome_iff_eq_none.mp hno
              have hdead := ((tbStruct G).isPlay_iff seq).mp hplay |>.2 1 _ ht₁ hnone
              exact hdead ((tbStruct_hasLegalMove_demon_iff G (u.moveTo v₁)).mpr
                ⟨(u.pos, v₁), by simpa using hv₁_edge⟩)
            obtain ⟨t₂, ht₂⟩ := Option.isSome_iff_exists.mp h2some
            obtain ⟨α₁, hα₁, _, hstep₁⟩ := hstep 1 _ t₂ ht₁ ht₂
            rcases (tbStruct_isLegalProfile_demon_iff G (u.moveTo v₁) α₁).mp hα₁ with
              ⟨_, ed, hed_m, hd₁⟩
            have hed : ed ∈ edgeSet (digraphOfEdges u.edges) := by
              rw [edgeSet_digraphOfEdges]
              simpa using hed_m
            rw [tbStruct_step_demon_edge G (u.moveTo v₁) α₁ hd₁] at hstep₁
            subst hstep₁
            have hsub_win : HasWinningStrategyLSG
                (digraphOfEdges ((u.moveTo v₁).deleteEdge ed).edges)
                ((u.moveTo v₁).deleteEdge ed).pos (r' + 1) := by
              rw [GameState.deleteEdge_edges, GameState.deleteEdge_pos,
                GameState.moveTo_edges, GameState.moveTo_pos, ← digraphOfEdges_del]
              exact hasWinningStrategyLSG_mono (by omega) (by omega) (hv₁_all ed hed)
            have hsub_seq : dropTwo seq h2some ∈
                (tbStruct G).PlaysWithStrategy ⟨(u.moveTo v₁).deleteEdge ed, .runner⟩
                  {.runner} str := by
              rw [(tbStruct G).mem_playsWithStrategy_iff]
              refine ⟨dropTwo_consistentPlay hc h2some, ?_⟩
              have h0 := dropTwo_get? seq h2some 0
              rw [StateSeq.get?_zero, Nat.zero_add, ht₂, Option.some.injEq] at h0
              exact h0
            have hres := ihr ((u.moveTo v₁).deleteEdge ed) hsub_win (dropTwo seq h2some) hsub_seq
            rw [dropTwo_get?] at hres
            simpa [show 2 * (r' + 1) + 1 = 2 * r' + 1 + 2 by omega] using hres
        exact ⟨str, hforce (m + 1) s hwin⟩
      · rintro ⟨str, hstr⟩
        rw [show m + 1 + 1 = (m + 1) + 1 by rfl,
          hasWinningStrategyLSG_succ_iff (digraphOfEdges s.edges) s.pos (by omega)]
        simp only [edgeSet_digraphOfEdges, digraphOfEdges_del]
        have hout : HasOutgoing s.edges s.pos := by
          obtain ⟨seq, hseq⟩ := (tbStruct G).exists_playWithStrategy ⟨s, .runner⟩ {.runner} str
          have h1 := seq.isSome_of_isSome_le (by omega : 1 ≤ 2 * (m + 1) + 1) (hstr seq hseq)
          obtain ⟨t₁, ht₁⟩ := Option.isSome_iff_exists.mp h1
          rcases ((tbStruct G).mem_playsWithStrategy_iff _ _ _ _).mp hseq with ⟨hc, hhead⟩
          rcases ((tbStruct G).isConsistentPlay_iff _ _ _).mp hc with ⟨hplay, _⟩
          obtain ⟨α, hα, _⟩ := ((tbStruct G).isPlay_iff seq).mp hplay |>.1 0 _ t₁
            (by rw [StateSeq.get?_zero, hhead]) ht₁
          exact (tbStruct_hasLegalMove_runner_iff G s).mp
            (((tbStruct G).hasLegalMove_iff _).mpr ⟨α, hα⟩)
        have hact_ne : ((tbStruct G).act .runner ⟨s, .runner⟩).Nonempty := by
          rcases (hasOutgoing_iff_outEdges_nonempty _ _).mp hout with ⟨e, he⟩
          exact ⟨.edge e, (tbStruct_act_runner_runner_iff G s _).mpr ⟨e, he, rfl⟩⟩
        rcases (tbStruct_act_runner_runner_iff G s _).mp
            ((str .runner rfl).legal ⟨s, .runner⟩ hact_ne) with ⟨e, he, hchoose⟩
        have he_mem : (s.pos, e.2) ∈ s.edges := by
          rcases (mem_outEdges _ _ _).mp he with ⟨hmem, hfst⟩
          simpa [← hfst] using hmem
        refine ⟨e.2, he_mem, fun ed hed => ?_⟩
        have hres := (ih ((s.moveTo e.2).deleteEdge ed)).mpr ⟨str, fun seq hseq => by
          have hprep := prependTwo_tb_consistent_runner he hchoose hed hseq
          have hr := hstr _ hprep
          rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, prependTwo_get?_add_two] at hr
          exact hr⟩
        simpa [GameState.deleteEdge_edges, GameState.deleteEdge_pos,
          GameState.moveTo_edges, GameState.moveTo_pos] using hres
  have hmain := hgen k (initState G v₀)
  have hdig : digraphOfEdges (initState G v₀).edges = G := by
    ext u v
    simp [digraphOfEdges]
  rw [hdig, initState_pos] at hmain
  exact hmain

/-- Proposition 3.16 (sharp repair for `b ≥ 1`):
Runner has a winning strategy in the turn-based LSG `(G, v₀, b)` if and only if
`M^{Rtb}, ((E, v₀), r) ⊨ ⟨⟨{r}⟩⟩ (⊤ U_{2(b - 1)} (X ⊤))`. -/
theorem prop_3_16_repaired {V : Type*} [Finite V] (G : Digraph V) (v₀ v_g : V)
    {b : ℕ} (hb : 1 ≤ b) :
    HasWinningStrategyLSG G v₀ b ↔
      (tbReachModel G v_g).SatState ⟨initState G v₀, .runner⟩
        (.coalition {.runner} (.untilAt (2 * (b - 1)) (.state .top) (.next (.state .top)))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hb
  rw [show k + 1 - 1 = k by omega, tb_lsg_iff_untilAt G v₀ k,
    tbLiveModel_satState_coalition_untilAt_next_top_iff,
    tbReachModel_satState_coalition_untilAt_next_top_iff]

/-- Proposition 3.16 (shifted `2b` characterization):
The formula `⟨⟨{r}⟩⟩ (⊤ U_{2b} (X ⊤))` characterizes winning strategies in `LSG(G, v₀, b + 1)`. -/
theorem prop_3_16_shifted {V : Type*} [Finite V] (G : Digraph V) (v₀ v_g : V) (b : ℕ) :
    HasWinningStrategyLSG G v₀ (b + 1) ↔
      (tbReachModel G v_g).SatState ⟨initState G v₀, .runner⟩
        (.coalition {.runner} (.untilAt (2 * b) (.state .top) (.next (.state .top)))) := by
  rw [tb_lsg_iff_untilAt G v₀ b,
    tbLiveModel_satState_coalition_untilAt_next_top_iff,
    tbReachModel_satState_coalition_untilAt_next_top_iff]

/-- Formalization Note witness for Proposition 3.16 (Appendix, L524):
On `singleEdgeGraph` (`0 → 1` on `Fin 2`) with `b = 1`, runner has a winning strategy in the
turn-based LSG `(G, 0, 1)`, yet `M^{Rtb}, ((E, 0), r) ⊭ ⟨⟨{r}⟩⟩ (⊤ U_2 (X ⊤))` (because after
runner moves `0 → 1` and demon deletes `(0, 1)`, the play terminates at index `2` with no next
state). -/
theorem prop_3_16_literal_counterexample :
    HasWinningStrategyLSG singleEdgeGraph 0 1 ∧
      ¬ (tbReachModel singleEdgeGraph 1).SatState ⟨initState singleEdgeGraph 0, .runner⟩
          (.coalition {.runner} (.untilAt 2 (.state .top) (.next (.state .top)))) := by
  constructor
  · rw [hasWinningStrategyLSG_one_iff, hasOutgoing_iff]
    exact ⟨1, (mem_edgeSet _ _).mpr ((singleEdgeGraph_adj_iff 0 1).mpr ⟨rfl, rfl⟩)⟩
  · rw [← prop_3_16_shifted singleEdgeGraph 0 1 1]
    intro hwin
    have hle := lsg_le_ncard hwin
    have hedges_eq : edgeSet singleEdgeGraph = {((0 : Fin 2), (1 : Fin 2))} := by
      ext ⟨u, v⟩
      simp [mem_edgeSet, singleEdgeGraph_adj_iff]
    rw [hedges_eq, Set.ncard_singleton] at hle
    omega

end Papers.arxiv_2604_03872
