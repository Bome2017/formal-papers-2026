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
public import Papers.arxiv_2604_03872.StrategicEquivalence
import Mathlib.Data.Set.Card

/-!
# Knowledge in Sabotage Games (Section 4)

This module formalizes the epistemic sabotage game results from Section 4 of
*Strategies in Sabotage Games: Temporal and Epistemic Perspectives* (`arXiv:2604.03872`):

1. **Perfect-information ATEL** (Section 4, L332): In `E^{Rtb}(G, v_g)` with identity
   accessibility relations, if `v₀ ≠ v_g` and `(v₀, v_g) ∉ E`, then
   `E^{Rtb}, ((E, v₀), r) ⊨ E_{AG} ⟨⟨{d}⟩⟩ G ¬g` (and likewise `C_{AG} ⟨⟨{d}⟩⟩ G ¬g`).
2. **Local symmetric imperfect information** (Section 4, Example 4.1 `ex:local_symmetric`):
   When agents only observe the out-degree `|E(v)|` of the runner's current position, on the path
   `v → u → v_g` (`pathTwoGraph`), `E^{Rtb}, ((E, u), r) ⊨ ⟨⟨{r}⟩⟩ F g ∧ ¬ K_r ⟨⟨{r}⟩⟩ F g`.
3. **Asymmetric imperfect information** (Section 4, Example 4.2 `ex:asymmetric`):
   On the diamond graph `v₀ → u → g`, `v₀ → w → g` (`diamondGraph`), when runner has perfect
   information and demon loses track of runner's vertex after step 0, under uniform-strategy
   imperfect-information semantics `E^{Rtb}, ((E, v₀), r) ⊭_imp ⟨⟨{d}⟩⟩ G ¬g`, whereas under
   original ATEL semantics `E^{Rtb}, ((E, v₀), r) ⊨ K_d ⟨⟨{d}⟩⟩ G ¬g`. We also record the
   compiling witness `example_4_2_literal_fg_counterexample` showing that for the literal formula
   `F g` printed at L375, demon *does* have a uniform strategy forcing `F g`.
4. **Joint non-vacuity witness** (`nonvacuity_sabotage_games`): An unconditional witness on
   concrete non-degenerate finite graphs showing that all core sabotage game predicates, models,
   and main theorem hypotheses are jointly satisfiable.
-/

public section

namespace Papers.arxiv_2604_03872

universe u

/-! ### General ATEL helper lemmas -/

/-- Under perfect information, group knowledge `E_Γ φ` for any nonempty coalition `Γ` coincides
with `M, s ⊨ φ`. -/
theorem perfectInfo_satState_everyoneKnows_iff {S Act : Type*} {Atom : Type u}
    (M : GameModel S Act Atom) (s : S) {Γ : Set Agent} (hΓ : Γ.Nonempty)
    (φ : StateFormula Atom) :
    M.toPerfectInfo.SatState s (.everyoneKnows Γ φ) ↔ M.SatState s φ := by
  rw [EpistemicGameModel.satState_everyoneKnows_iff, GameModel.satState_iff_toPerfectInfo]
  constructor
  · intro h
    rcases hΓ with ⟨a, ha⟩
    exact h s ((everyoneRel_iff _ _ _ _).mpr ⟨a, ha, (M.toPerfectInfo_equiv a s s).mpr rfl⟩)
  · intro h t ht
    rcases (everyoneRel_iff _ _ _ _).mp ht with ⟨a, _, hst⟩
    rw [(M.toPerfectInfo_equiv a s t).mp hst] at h
    exact h

/-- Under perfect information, common knowledge `C_Γ φ` for any nonempty coalition `Γ` coincides
with `M, s ⊨ φ`. -/
theorem perfectInfo_satState_commonKnows_iff {S Act : Type*} {Atom : Type u}
    (M : GameModel S Act Atom) (s : S) {Γ : Set Agent} (hΓ : Γ.Nonempty)
    (φ : StateFormula Atom) :
    M.toPerfectInfo.SatState s (.commonKnows Γ φ) ↔ M.SatState s φ := by
  rw [EpistemicGameModel.satState_commonKnows_iff, GameModel.satState_iff_toPerfectInfo]
  constructor
  · intro h
    rcases hΓ with ⟨a, ha⟩
    exact h s ((commonRel_iff _ _ _ _).mpr
      (Relation.TransGen.single ((everyoneRel_iff _ _ _ _).mpr
        ⟨a, ha, (M.toPerfectInfo_equiv a s s).mpr rfl⟩)))
  · intro h t ht
    have hst : s = t := by
      have htrans := (commonRel_iff _ _ _ _).mp ht
      clear ht
      induction htrans with
      | single h1 =>
        rcases (everyoneRel_iff _ _ _ _).mp h1 with ⟨a, _, heq⟩
        exact (M.toPerfectInfo_equiv a _ _).mp heq
      | tail _ hstep ih =>
        rcases (everyoneRel_iff _ _ _ _).mp hstep with ⟨a, _, heq⟩
        exact ih.trans ((M.toPerfectInfo_equiv a _ _).mp heq)
    subst hst
    exact h

/-- Mutual exclusivity of demon forcing `G ¬p` and runner forcing `F p` in any epistemic game
model. -/
theorem not_runner_eventually_of_demon_globally {S Act : Type*} {Atom : Type u}
    (E : EpistemicGameModel S Act Atom) (s : S) (p : Atom)
    (hd : E.SatState s (.coalition {.demon} (.globally (.state (.neg (.atom p)))))) :
    ¬ E.SatState s (.coalition {.runner} (.eventually (.state (.atom p)))) := by
  rw [EpistemicGameModel.satState_coalition_globally_neg_atom_iff] at hd
  rw [EpistemicGameModel.satState_coalition_eventually_atom_iff]
  rintro ⟨str_r, hstr_r⟩
  rcases hd with ⟨str_d, hstr_d⟩
  let comb : CoalitionStrategy E.struct {.runner, .demon} := fun a _ =>
    match a with
    | .runner => str_r .runner rfl
    | .demon => str_d .demon rfl
  obtain ⟨seq, hseq⟩ := E.struct.exists_playWithStrategy s {.runner, .demon} comb
  rcases (E.struct.mem_playsWithStrategy_iff _ _ _ _).mp hseq with ⟨hc, hhead⟩
  rcases (E.struct.isConsistentPlay_iff _ _ _).mp hc with ⟨hplay, hstep⟩
  have hseq_r : seq ∈ E.struct.PlaysWithStrategy s {.runner} str_r := by
    rw [E.struct.mem_playsWithStrategy_iff]
    refine ⟨(E.struct.isConsistentPlay_iff _ _ _).mpr ⟨hplay, fun i u u' hu hu' => ?_⟩, hhead⟩
    obtain ⟨α, hα, hagree, hst⟩ := hstep i u u' hu hu'
    refine ⟨α, hα, fun a ha => ?_, hst⟩
    cases ha
    exact hagree .runner (Or.inl rfl)
  have hseq_d : seq ∈ E.struct.PlaysWithStrategy s {.demon} str_d := by
    rw [E.struct.mem_playsWithStrategy_iff]
    refine ⟨(E.struct.isConsistentPlay_iff _ _ _).mpr ⟨hplay, fun i u u' hu hu' => ?_⟩, hhead⟩
    obtain ⟨α, hα, hagree, hst⟩ := hstep i u u' hu hu'
    refine ⟨α, hα, fun a ha => ?_, hst⟩
    cases ha
    exact hagree .demon (Or.inr rfl)
  obtain ⟨k, u, hu, hp⟩ := hstr_r seq hseq_r
  exact hstr_d seq hseq_d k u hu hp

/-! ### Perfect-information epistemic sabotage games (Section 4, L332) -/

/-- Perfect-information turn-based reachability epistemic sabotage game model
`E^{Rtb}(G, v_g)` (Section 4, L332). -/
def tbPerfectInfoModel {V : Type*} (G : Digraph V) (v_g : V) :
    EpistemicGameModel (TBState G) (ActSkip V) (StructAtom V) :=
  (tbReachModel G v_g).toPerfectInfo

/-- Section 4 perfect-information claim (L332):
If `((V, E), v₀, v_g)` is a reachability sabotage game with `v₀ ≠ v_g` and `(v₀, v_g) ∉ E`, then
in the perfect-information epistemic model `E^{Rtb}(G, v_g)`,
`E^{Rtb}, ((E, v₀), r) ⊨ E_{AG} ⟨⟨{d}⟩⟩ G ¬g`. -/
theorem sec4_perfect_info_demon_winning {V : Type*} (G : Digraph V) (v₀ v_g : V)
    (hne : v₀ ≠ v_g) (hnadj : ¬ G.Adj v₀ v_g) :
    (tbPerfectInfoModel G v_g).SatState ⟨initState G v₀, .runner⟩
      (.everyoneKnows Set.univ
        (.coalition {.demon} (.globally (.state (.neg (.atom .goal)))))) := by
  rw [tbPerfectInfoModel, perfectInfo_satState_everyoneKnows_iff _ _ ⟨.runner, trivial⟩]
  exact prop_tb_demon_winning G v₀ v_g hne hnadj

/-- Common-knowledge corollary of Section 4 (L332) under perfect information:
if `v₀ ≠ v_g` and `(v₀, v_g) ∉ E`, then
`E^{Rtb}, ((E, v₀), r) ⊨ C_{AG} ⟨⟨{d}⟩⟩ G ¬g`. -/
theorem sec4_perfect_info_demon_winning_common {V : Type*} (G : Digraph V) (v₀ v_g : V)
    (hne : v₀ ≠ v_g) (hnadj : ¬ G.Adj v₀ v_g) :
    (tbPerfectInfoModel G v_g).SatState ⟨initState G v₀, .runner⟩
      (.commonKnows Set.univ
        (.coalition {.demon} (.globally (.state (.neg (.atom .goal)))))) := by
  rw [tbPerfectInfoModel, perfectInfo_satState_commonKnows_iff _ _ ⟨.runner, trivial⟩]
  exact prop_tb_demon_winning G v₀ v_g hne hnadj

/-! ### Local symmetric imperfect information & Example 4.1 (`ex:local_symmetric`, L340-354) -/

/-- Local symmetric indistinguishability relation on turn-based states (Section 4, L340):
agents observe only the number of outgoing edges `|E(v)|` from runner's current position
(preserving the active turn on `TBState G`). -/
def localSymEquiv {V : Type*} (G : Digraph V) : Agent → TBState G → TBState G → Prop :=
  fun _ s t =>
    (outEdges s.state.edges s.state.pos).ncard =
      (outEdges t.state.edges t.state.pos).ncard ∧ s.turn = t.turn

/-- `localSymEquiv G a` is an equivalence relation for every agent `a`. -/
theorem localSymEquiv_isEquiv {V : Type*} (G : Digraph V) (a : Agent) :
    Equivalence (localSymEquiv G a) where
  refl _ := ⟨rfl, rfl⟩
  symm h := ⟨h.1.symm, h.2.symm⟩
  trans h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

/-- Turn-based reachability epistemic sabotage game model with local symmetric imperfect
information (`E^{Rtb}(G, v_g)` of Example 4.1, L340-354). -/
def tbLocalSymModel {V : Type*} (G : Digraph V) (v_g : V) :
    EpistemicGameModel (TBState G) (ActSkip V) (StructAtom V) where
  struct := tbStruct G
  label := tbReachLabel v_g
  equiv := localSymEquiv G
  isEquiv := localSymEquiv_isEquiv G

/-- Accessibility relation of `tbLocalSymModel`. -/
@[simp]
theorem tbLocalSymModel_equiv {V : Type*} (G : Digraph V) (v_g : V) (a : Agent)
    (s t : TBState G) :
    (tbLocalSymModel G v_g).equiv a s t ↔
      (outEdges s.state.edges s.state.pos).ncard =
        (outEdges t.state.edges t.state.pos).ncard ∧ s.turn = t.turn :=
  Iff.rfl

/-- Characterization of `⟨⟨Γ⟩⟩ F g` on `tbLocalSymModel`. -/
theorem tbLocalSymModel_satState_coalition_eventually_goal_iff {V : Type*} (G : Digraph V)
    (v_g : V) (s : TBState G) (Γ : Set Agent) :
    (tbLocalSymModel G v_g).SatState s (.coalition Γ (.eventually (.state (.atom .goal)))) ↔
      ∃ str : CoalitionStrategy (tbStruct G) Γ,
        ∀ seq ∈ (tbStruct G).PlaysWithStrategy s Γ str,
          ∃ (k : ℕ) (u : TBState G), seq.get? k = some u ∧ u.state.pos = v_g := by
  have h := (tbLocalSymModel G v_g).satState_coalition_eventually_atom_iff s Γ .goal
  change _ ↔ ∃ str : CoalitionStrategy (tbStruct G) Γ,
    ∀ seq ∈ (tbStruct G).PlaysWithStrategy s Γ str,
      ∃ (k : ℕ) (u : TBState G), seq.get? k = some u ∧ .goal ∈ tbReachLabel v_g u at h
  simpa [mem_tbReachLabel_goal] using h

/-- Characterization of `⟨⟨Γ⟩⟩ G ¬g` on `tbLocalSymModel`. -/
theorem tbLocalSymModel_satState_coalition_globally_neg_goal_iff {V : Type*} (G : Digraph V)
    (v_g : V) (s : TBState G) (Γ : Set Agent) :
    (tbLocalSymModel G v_g).SatState s
        (.coalition Γ (.globally (.state (.neg (.atom .goal))))) ↔
      ∃ str : CoalitionStrategy (tbStruct G) Γ,
        ∀ seq ∈ (tbStruct G).PlaysWithStrategy s Γ str,
          ∀ (k : ℕ) (u : TBState G), seq.get? k = some u → u.state.pos ≠ v_g := by
  have h := (tbLocalSymModel G v_g).satState_coalition_globally_neg_atom_iff s Γ .goal
  change _ ↔ ∃ str : CoalitionStrategy (tbStruct G) Γ,
    ∀ seq ∈ (tbStruct G).PlaysWithStrategy s Γ str,
      ∀ (k : ℕ) (u : TBState G), seq.get? k = some u → .goal ∉ tbReachLabel v_g u at h
  simpa [mem_tbReachLabel_goal] using h

/-- Example 4.1 (`ex:local_symmetric`, Section 4, L341-354):
On the directed path `0 → 1 → 2` (`pathTwoGraph`, with `v = 0`, `u = 1`, `v_g = 2`), under local
symmetric imperfect information,
`E^{Rtb}(G, v_g), ((E, u), r) ⊨ ⟨⟨{r}⟩⟩ F g ∧ ¬ K_r ⟨⟨{r}⟩⟩ F g`. -/
theorem example_4_1_local_symmetric :
    (tbLocalSymModel pathTwoGraph 2).SatState ⟨initState pathTwoGraph 1, .runner⟩
      (.and
        (.coalition {.runner} (.eventually (.state (.atom .goal))))
        (.neg (.knows .runner (.coalition {.runner} (.eventually (.state (.atom .goal))))))) := by
  rw [EpistemicGameModel.satState_and_iff, EpistemicGameModel.satState_neg,
    EpistemicGameModel.satState_knows_iff]
  constructor
  · rw [tbLocalSymModel_satState_coalition_eventually_goal_iff,
      ← tbReachModel_satState_coalition_eventually_goal_iff, ← prop_3_13,
      hasWinningStrategyRSG_iff_step]
    right
    refine ⟨2, ?_, Or.inl rfl⟩
    rw [mem_edgeSet, pathTwoGraph_adj_iff]
    exact Or.inr ⟨rfl, rfl⟩
  · intro hknows
    have hout1 : outEdges (edgeSet pathTwoGraph) (1 : Fin 3) = {(1, 2)} := by
      ext e
      simp only [mem_outEdges, mem_edgeSet, pathTwoGraph_adj_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨h0, h1⟩ | ⟨h1, h2⟩, hfst⟩
        · exact absurd (hfst.symm.trans h0) (by decide)
        · exact Prod.ext h1 h2
      · rintro rfl
        exact ⟨Or.inr ⟨rfl, rfl⟩, rfl⟩
    have hout0 : outEdges (edgeSet pathTwoGraph) (0 : Fin 3) = {(0, 1)} := by
      ext e
      simp only [mem_outEdges, mem_edgeSet, pathTwoGraph_adj_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨h0, h1⟩ | ⟨h1, h2⟩, hfst⟩
        · exact Prod.ext h0 h1
        · exact absurd (hfst.symm.trans h1) (by decide)
      · rintro rfl
        exact ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩
    have hequiv : (tbLocalSymModel pathTwoGraph 2).equiv .runner
        ⟨initState pathTwoGraph 1, .runner⟩ ⟨initState pathTwoGraph 0, .runner⟩ := by
      rw [tbLocalSymModel_equiv]
      refine ⟨?_, rfl⟩
      simp only [initState_edges, initState_pos, hout1, hout0, Set.ncard_singleton]
    have hsat0 := hknows ⟨initState pathTwoGraph 0, .runner⟩ hequiv
    have hdemon0 : (tbLocalSymModel pathTwoGraph 2).SatState ⟨initState pathTwoGraph 0, .runner⟩
        (.coalition {.demon} (.globally (.state (.neg (.atom .goal))))) := by
      rw [tbLocalSymModel_satState_coalition_globally_neg_goal_iff,
        ← tbReachModel_satState_coalition_globally_neg_goal_iff]
      refine prop_tb_demon_winning pathTwoGraph 0 2 (by decide) ?_
      rw [pathTwoGraph_adj_iff]
      rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)
    exact not_runner_eventually_of_demon_globally _ _ StructAtom.goal hdemon0 hsat0

/-! ### Asymmetric imperfect information & Example 4.2 (`ex:asymmetric`, L358-376) -/

/-- Asymmetric indistinguishability relation on turn-based states (Section 4, L358):
runner has perfect information (`s = t`), while demon knows the initial state `((E, v₀), r)` and
thereafter observes only the remaining edge set and whose turn it is (obscuring runner's vertex). -/
def asymEquiv {V : Type*} (G : Digraph V) (v₀ : V) : Agent → TBState G → TBState G → Prop
  | .runner, s, t => s = t
  | .demon, s, t =>
      let s₀ : TBState G := ⟨initState G v₀, .runner⟩
      (s = s₀ ↔ t = s₀) ∧ (s ≠ s₀ → s.state.edges = t.state.edges ∧ s.turn = t.turn)

/-- `asymEquiv G v₀ a` is an equivalence relation for every agent `a`. -/
theorem asymEquiv_isEquiv {V : Type*} (G : Digraph V) (v₀ : V) (a : Agent) :
    Equivalence (asymEquiv G v₀ a) := by
  cases a with
  | runner => exact eq_equivalence
  | demon =>
    refine ⟨fun s => ⟨Iff.rfl, fun _ => ⟨rfl, rfl⟩⟩, ?_, ?_⟩
    · rintro s t ⟨hiff, himp⟩
      refine ⟨hiff.symm, fun ht => ?_⟩
      have hs : s ≠ ⟨initState G v₀, .runner⟩ := fun h => ht (hiff.mp h)
      exact ⟨(himp hs).1.symm, (himp hs).2.symm⟩
    · rintro s t u ⟨hiff₁, himp₁⟩ ⟨hiff₂, himp₂⟩
      refine ⟨hiff₁.trans hiff₂, fun hs => ?_⟩
      have ht : t ≠ ⟨initState G v₀, .runner⟩ := fun h => hs (hiff₁.mpr h)
      exact ⟨(himp₁ hs).1.trans (himp₂ ht).1, (himp₁ hs).2.trans (himp₂ ht).2⟩

/-- Turn-based reachability epistemic sabotage game model with asymmetric imperfect information
(`E^{Rtb}(G, v_g)` of Example 4.2, L358-376). -/
def tbAsymModel {V : Type*} (G : Digraph V) (v₀ v_g : V) :
    EpistemicGameModel (TBState G) (ActSkip V) (StructAtom V) where
  struct := tbStruct G
  label := tbReachLabel v_g
  equiv := asymEquiv G v₀
  isEquiv := asymEquiv_isEquiv G v₀

/-- Demon accessibility relation of `tbAsymModel`. -/
theorem tbAsymModel_equiv_demon_iff {V : Type*} (G : Digraph V) (v₀ v_g : V) (s t : TBState G) :
    (tbAsymModel G v₀ v_g).equiv .demon s t ↔
      (s = ⟨initState G v₀, .runner⟩ ↔ t = ⟨initState G v₀, .runner⟩) ∧
        (s ≠ ⟨initState G v₀, .runner⟩ → s.state.edges = t.state.edges ∧ s.turn = t.turn) :=
  Iff.rfl

/-- Characterization of `E, s ⊨ ⟨⟨Γ⟩⟩ G ¬g` on `tbAsymModel`. -/
theorem tbAsymModel_satState_coalition_globally_neg_goal_iff {V : Type*} (G : Digraph V)
    (v₀ v_g : V) (s : TBState G) (Γ : Set Agent) :
    (tbAsymModel G v₀ v_g).SatState s
        (.coalition Γ (.globally (.state (.neg (.atom .goal))))) ↔
      ∃ str : CoalitionStrategy (tbStruct G) Γ,
        ∀ seq ∈ (tbStruct G).PlaysWithStrategy s Γ str,
          ∀ (k : ℕ) (u : TBState G), seq.get? k = some u → u.state.pos ≠ v_g := by
  have h := (tbAsymModel G v₀ v_g).satState_coalition_globally_neg_atom_iff s Γ .goal
  change _ ↔ ∃ str : CoalitionStrategy (tbStruct G) Γ,
    ∀ seq ∈ (tbStruct G).PlaysWithStrategy s Γ str,
      ∀ (k : ℕ) (u : TBState G), seq.get? k = some u → .goal ∉ tbReachLabel v_g u at h
  simpa [mem_tbReachLabel_goal] using h

/-- Characterization of `E, s ⊨_imp ⟨⟨Γ⟩⟩ G ¬g` on `tbAsymModel`. -/
theorem tbAsymModel_impSatState_coalition_globally_neg_goal_iff {V : Type*} (G : Digraph V)
    (v₀ v_g : V) (s : TBState G) (Γ : Set Agent) :
    (tbAsymModel G v₀ v_g).ImpSatState s
        (.coalition Γ (.globally (.state (.neg (.atom .goal))))) ↔
      ∃ str : CoalitionStrategy (tbStruct G) Γ,
        (∀ a (ha : a ∈ Γ), IsUniformStrategy (asymEquiv G v₀ a) (str a ha)) ∧
        ∀ t, (t = s ∨ everyoneRel (asymEquiv G v₀) Γ s t) →
          ∀ seq ∈ (tbStruct G).PlaysWithStrategy t Γ str,
            ∀ (k : ℕ) (u : TBState G), seq.get? k = some u → u.state.pos ≠ v_g := by
  have h := (tbAsymModel G v₀ v_g).impSatState_coalition_globally_neg_atom_iff s Γ .goal
  change _ ↔ ∃ str : CoalitionStrategy (tbStruct G) Γ,
    (∀ a (ha : a ∈ Γ), IsUniformStrategy (asymEquiv G v₀ a) (str a ha)) ∧
    ∀ t, (t = s ∨ everyoneRel (asymEquiv G v₀) Γ s t) →
      ∀ seq ∈ (tbStruct G).PlaysWithStrategy t Γ str,
        ∀ (k : ℕ) (u : TBState G), seq.get? k = some u → .goal ∉ tbReachLabel v_g u at h
  simpa [mem_tbReachLabel_goal] using h

/-- Characterization of `E, s ⊨_imp ⟨⟨Γ⟩⟩ F g` on `tbAsymModel`. -/
theorem tbAsymModel_impSatState_coalition_eventually_goal_iff {V : Type*} (G : Digraph V)
    (v₀ v_g : V) (s : TBState G) (Γ : Set Agent) :
    (tbAsymModel G v₀ v_g).ImpSatState s
        (.coalition Γ (.eventually (.state (.atom .goal)))) ↔
      ∃ str : CoalitionStrategy (tbStruct G) Γ,
        (∀ a (ha : a ∈ Γ), IsUniformStrategy (asymEquiv G v₀ a) (str a ha)) ∧
        ∀ t, (t = s ∨ everyoneRel (asymEquiv G v₀) Γ s t) →
          ∀ seq ∈ (tbStruct G).PlaysWithStrategy t Γ str,
            ∃ (k : ℕ) (u : TBState G), seq.get? k = some u ∧ u.state.pos = v_g := by
  have h := (tbAsymModel G v₀ v_g).impSatState_coalition_eventually_atom_iff s Γ .goal
  change _ ↔ ∃ str : CoalitionStrategy (tbStruct G) Γ,
    (∀ a (ha : a ∈ Γ), IsUniformStrategy (asymEquiv G v₀ a) (str a ha)) ∧
    ∀ t, (t = s ∨ everyoneRel (asymEquiv G v₀) Γ s t) →
      ∀ seq ∈ (tbStruct G).PlaysWithStrategy t Γ str,
        ∃ (k : ℕ) (u : TBState G), seq.get? k = some u ∧ .goal ∈ tbReachLabel v_g u at h
  simpa [mem_tbReachLabel_goal] using h

/-- The four-vertex diamond graph of Example 4.2 (`ex:asymmetric`, L360-374):
vertices `v₀ = 0`, `u = 1`, `w = 2`, `g = 3` and directed edges `(0, 1)`, `(0, 2)`, `(1, 3)`,
`(2, 3)`. -/
def diamondGraph : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3)

/-- Adjacency characterization of `diamondGraph`. -/
theorem diamondGraph_adj_iff (u v : Fin 4) :
    diamondGraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3) := by
  rw [diamondGraph]

private theorem diamond_runner_reaches_goal
    (str : CoalitionStrategy (tbStruct diamondGraph) {.demon})
    (mid : Fin 4) (ed : Fin 4 × Fin 4)
    (h0m : ((0 : Fin 4), mid) ∈ edgeSet diamondGraph)
    (hm3 : (mid, (3 : Fin 4)) ∈ edgeSet diamondGraph)
    (hed_mem : ed ∈ edgeSet diamondGraph)
    (hed_ne : ed ≠ (mid, 3))
    (hchoose : (str .demon rfl).choose ⟨(initState diamondGraph 0).moveTo mid, .demon⟩ =
      .edge ed) :
    ∃ seq ∈ (tbStruct diamondGraph).PlaysWithStrategy
        ⟨initState diamondGraph 0, .runner⟩ {.demon} str,
      ∃ (k : ℕ) (u : TBState diamondGraph), seq.get? k = some u ∧ u.state.pos = 3 := by
  classical
  let s₀ : TBState diamondGraph := ⟨initState diamondGraph 0, .runner⟩
  let rStrat : AgentStrategy (tbStruct diamondGraph) .runner :=
    { choose := fun t =>
        match t with
        | ⟨_, .demon⟩ => .skip
        | ⟨s, .runner⟩ =>
          if s.pos = 0 ∧ (0, mid) ∈ s.edges then .edge (0, mid)
          else if s.pos = mid ∧ (mid, 3) ∈ s.edges then .edge (mid, 3)
          else if ho : ∃ e, e ∈ outEdges s.edges s.pos then .edge ho.choose
          else .skip
      legal := fun t hne => by
        cases t with
        | mk s turn =>
          cases turn with
          | demon => exact (tbStruct_act_runner_demon_iff diamondGraph s _).mpr rfl
          | runner =>
            dsimp only
            rw [tbStruct_act_runner_runner_iff]
            split_ifs with h1 h2 ho
            · exact ⟨(0, mid), (mem_outEdges _ _ _).mpr ⟨h1.2, h1.1.symm⟩, rfl⟩
            · exact ⟨(mid, 3), (mem_outEdges _ _ _).mpr ⟨h2.2, h2.1.symm⟩, rfl⟩
            · exact ⟨ho.choose, ho.choose_spec, rfl⟩
            · exfalso
              rcases hne with ⟨x, hx⟩
              rcases (tbStruct_act_runner_runner_iff diamondGraph s x).mp hx with ⟨e, he, _⟩
              exact ho ⟨e, he⟩ }
  let comb : CoalitionStrategy (tbStruct diamondGraph) {.runner, .demon} := fun a _ =>
    match a with
    | .runner => rStrat
    | .demon => str .demon rfl
  obtain ⟨seq, hseq⟩ := (tbStruct diamondGraph).exists_playWithStrategy s₀ {.runner, .demon} comb
  rcases ((tbStruct diamondGraph).mem_playsWithStrategy_iff _ _ _ _).mp hseq with ⟨hc, hhead⟩
  rcases ((tbStruct diamondGraph).isConsistentPlay_iff _ _ _).mp hc with ⟨hplay, hstep⟩
  have hseq_d : seq ∈ (tbStruct diamondGraph).PlaysWithStrategy s₀ {.demon} str := by
    rw [(tbStruct diamondGraph).mem_playsWithStrategy_iff]
    refine ⟨((tbStruct diamondGraph).isConsistentPlay_iff _ _ _).mpr
      ⟨hplay, fun i u u' hu hu' => ?_⟩, hhead⟩
    obtain ⟨α, hα, hagree, hst⟩ := hstep i u u' hu hu'
    refine ⟨α, hα, fun a ha => ?_, hst⟩
    cases ha
    exact hagree .demon (Or.inr rfl)
  have h0 : seq.get? 0 = some s₀ := by rw [StateSeq.get?_zero, hhead]
  have h1some : (seq.get? 1).isSome := by
    by_contra hno
    have hdead := ((tbStruct diamondGraph).isPlay_iff seq).mp hplay |>.2 0 s₀ h0
      (Option.not_isSome_iff_eq_none.mp hno)
    exact hdead ((tbStruct_hasLegalMove_runner_iff diamondGraph _).mpr
      ((hasOutgoing_iff _ _).mpr ⟨mid, by simpa using h0m⟩))
  obtain ⟨t₁, ht₁⟩ := Option.isSome_iff_exists.mp h1some
  obtain ⟨α₀, _, hagree₀, hst₀⟩ := hstep 0 s₀ t₁ h0 ht₁
  have hr₀ : α₀ .runner = .edge (0, mid) := by
    have h1 := hagree₀ .runner (Or.inl rfl)
    change α₀ .runner = rStrat.choose s₀ at h1
    rw [h1]
    dsimp only [rStrat, s₀]
    simp only [initState_pos, initState_edges, h0m, and_self, ↓reduceIte]
  rw [tbStruct_step_runner_edge diamondGraph _ α₀ hr₀] at hst₀
  subst hst₀
  have h2some : (seq.get? 2).isSome := by
    by_contra hno
    have hdead := ((tbStruct diamondGraph).isPlay_iff seq).mp hplay |>.2 1 _ ht₁
      (Option.not_isSome_iff_eq_none.mp hno)
    exact hdead ((tbStruct_hasLegalMove_demon_iff diamondGraph _).mpr ⟨ed, by simpa using hed_mem⟩)
  obtain ⟨t₂, ht₂⟩ := Option.isSome_iff_exists.mp h2some
  obtain ⟨α₁, _, hagree₁, hst₁⟩ := hstep 1 _ t₂ ht₁ ht₂
  have hd₁ : α₁ .demon = .edge ed := (hagree₁ .demon (Or.inr rfl)).trans hchoose
  rw [tbStruct_step_demon_edge diamondGraph _ α₁ hd₁] at hst₁
  subst hst₁
  have hm3_rem :
      (mid, (3 : Fin 4)) ∈ (((initState diamondGraph 0).moveTo mid).deleteEdge ed).edges := by
    simp only [GameState.deleteEdge_edges, GameState.moveTo_edges, initState_edges, Set.mem_sdiff,
      Set.mem_singleton_iff]
    exact ⟨hm3, hed_ne.symm⟩
  have h3some : (seq.get? 3).isSome := by
    by_contra hno
    have hdead := ((tbStruct diamondGraph).isPlay_iff seq).mp hplay |>.2 2 _ ht₂
      (Option.not_isSome_iff_eq_none.mp hno)
    exact hdead ((tbStruct_hasLegalMove_runner_iff diamondGraph _).mpr
      ((hasOutgoing_iff _ _).mpr ⟨3, by simpa using hm3_rem⟩))
  obtain ⟨t₃, ht₃⟩ := Option.isSome_iff_exists.mp h3some
  obtain ⟨α₂, _, hagree₂, hst₂⟩ := hstep 2 _ t₃ ht₂ ht₃
  have hmid_ne0 : mid ≠ 0 := by
    intro h
    subst h
    rw [mem_edgeSet, diamondGraph_adj_iff] at h0m
    rcases h0m with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by decide)
  have hr₂ : α₂ .runner = .edge (mid, 3) := by
    have h1 := hagree₂ .runner (Or.inl rfl)
    change α₂ .runner = rStrat.choose _ at h1
    rw [h1]
    dsimp only [rStrat]
    simp only [GameState.deleteEdge_pos, GameState.moveTo_pos, hmid_ne0, false_and, ↓reduceIte,
      hm3_rem, and_self]
  rw [tbStruct_step_runner_edge diamondGraph _ α₂ hr₂] at hst₂
  subst hst₂
  exact ⟨seq, hseq_d, 3, _, ht₃, by simp⟩

/-- Example 4.2 (`ex:asymmetric`, Section 4, L360-376, repaired with demon's winning condition
`G ¬g`):
On `diamondGraph` with asymmetric imperfect information (runner has perfect information, demon
loses track of runner's position after step 0):
1. Under uniform-strategy imperfect-information ATEL semantics,
   `E^{Rtb}(G, g), ((E, v₀), r) ⊭_imp ⟨⟨{d}⟩⟩ G ¬g`.
2. Under original ATEL semantics,
   `E^{Rtb}(G, g), ((E, v₀), r) ⊨ K_d ⟨⟨{d}⟩⟩ G ¬g`. -/
theorem example_4_2_asymmetric_repaired :
    ¬ (tbAsymModel diamondGraph 0 3).ImpSatState ⟨initState diamondGraph 0, .runner⟩
        (.coalition {.demon} (.globally (.state (.neg (.atom .goal))))) ∧
      (tbAsymModel diamondGraph 0 3).SatState ⟨initState diamondGraph 0, .runner⟩
        (.knows .demon
          (.coalition {.demon} (.globally (.state (.neg (.atom .goal)))))) := by
  have h01 : ((0 : Fin 4), (1 : Fin 4)) ∈ edgeSet diamondGraph := by
    rw [mem_edgeSet, diamondGraph_adj_iff]; exact Or.inl ⟨rfl, rfl⟩
  have h02 : ((0 : Fin 4), (2 : Fin 4)) ∈ edgeSet diamondGraph := by
    rw [mem_edgeSet, diamondGraph_adj_iff]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h13 : ((1 : Fin 4), (3 : Fin 4)) ∈ edgeSet diamondGraph := by
    rw [mem_edgeSet, diamondGraph_adj_iff]; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h23 : ((2 : Fin 4), (3 : Fin 4)) ∈ edgeSet diamondGraph := by
    rw [mem_edgeSet, diamondGraph_adj_iff]; exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  constructor
  · rw [tbAsymModel_impSatState_coalition_globally_neg_goal_iff]
    rintro ⟨str, hunif, hall⟩
    let t₁ : TBState diamondGraph := ⟨(initState diamondGraph 0).moveTo 1, .demon⟩
    let t₂ : TBState diamondGraph := ⟨(initState diamondGraph 0).moveTo 2, .demon⟩
    have ht₁_ne : t₁ ≠ ⟨initState diamondGraph 0, .runner⟩ := by
      intro h; have := congrArg TBState.turn h; cases this
    have ht₂_ne : t₂ ≠ ⟨initState diamondGraph 0, .runner⟩ := by
      intro h; have := congrArg TBState.turn h; cases this
    have hequiv₁₂ : asymEquiv diamondGraph 0 .demon t₁ t₂ := by
      rw [asymEquiv]
      refine ⟨⟨fun h => absurd h ht₁_ne, fun h => absurd h ht₂_ne⟩,
        fun _ => ⟨by simp [t₁, t₂], rfl⟩⟩
    have hact_ne : ((tbStruct diamondGraph).act .demon t₁).Nonempty :=
      ⟨.edge (0, 1), (tbStruct_act_demon_demon_iff diamondGraph _ _).mpr
        ⟨(0, 1), by simpa [t₁] using h01, rfl⟩⟩
    have hleg := (str .demon rfl).legal t₁ hact_ne
    rcases (tbStruct_act_demon_demon_iff diamondGraph _ _).mp hleg with ⟨ed, hed_t₁, hchoose₁⟩
    have hed_mem : ed ∈ edgeSet diamondGraph := by simpa [t₁] using hed_t₁
    have hchoose₂ : (str .demon rfl).choose t₂ = .edge ed :=
      (((isUniformStrategy_iff _ _).mp (hunif .demon rfl)) t₁ t₂ hequiv₁₂).symm.trans hchoose₁
    by_cases heq : ed = (1, 3)
    · have hed_ne : ed ≠ (2, 3) := by rw [heq]; decide
      obtain ⟨seq, hseq, k, u, hu, hpos⟩ :=
        diamond_runner_reaches_goal str 2 ed h02 h23 hed_mem hed_ne hchoose₂
      exact hall _ (Or.inl rfl) seq hseq k u hu hpos
    · obtain ⟨seq, hseq, k, u, hu, hpos⟩ :=
        diamond_runner_reaches_goal str 1 ed h01 h13 hed_mem heq hchoose₁
      exact hall _ (Or.inl rfl) seq hseq k u hu hpos
  · rw [EpistemicGameModel.satState_knows_iff]
    intro t ht
    rw [tbAsymModel_equiv_demon_iff] at ht
    have hteq : t = ⟨initState diamondGraph 0, .runner⟩ := ht.1.mp rfl
    subst hteq
    rw [tbAsymModel_satState_coalition_globally_neg_goal_iff,
      ← tbReachModel_satState_coalition_globally_neg_goal_iff]
    refine prop_tb_demon_winning diamondGraph 0 3 (by decide) ?_
    rw [diamondGraph_adj_iff]
    rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)

/-- Formalization Note witness for Example 4.2 (`ex:asymmetric`, L375):
For the literal formula `⟨⟨{d}⟩⟩ F g` printed at L375 (rather than demon's winning condition
`⟨⟨{d}⟩⟩ G ¬g`), demon *does* possess a uniform strategy on `diamondGraph` forcing `F g`
(uniformly deleting `(0, 1)` whenever present leaves both `(1, 3)` and `(2, 3)` intact, forcing
runner to reach `g = 3` in two moves). -/
theorem example_4_2_literal_fg_counterexample :
    (tbAsymModel diamondGraph 0 3).ImpSatState ⟨initState diamondGraph 0, .runner⟩
      (.coalition {.demon} (.eventually (.state (.atom .goal)))) := by
  classical
  have h01 : ((0 : Fin 4), (1 : Fin 4)) ∈ edgeSet diamondGraph := by
    rw [mem_edgeSet, diamondGraph_adj_iff]; exact Or.inl ⟨rfl, rfl⟩
  have h13 : ((1 : Fin 4), (3 : Fin 4)) ∈ edgeSet diamondGraph := by
    rw [mem_edgeSet, diamondGraph_adj_iff]; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h23 : ((2 : Fin 4), (3 : Fin 4)) ∈ edgeSet diamondGraph := by
    rw [mem_edgeSet, diamondGraph_adj_iff]; exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  rw [tbAsymModel_impSatState_coalition_eventually_goal_iff]
  let dStrat : AgentStrategy (tbStruct diamondGraph) .demon :=
    { choose := fun t =>
        match t with
        | ⟨_, .runner⟩ => .skip
        | ⟨s, .demon⟩ =>
          if (0, 1) ∈ s.edges then .edge (0, 1)
          else if he : ∃ e, e ∈ s.edges then .edge he.choose
          else .skip
      legal := fun t hne => by
        cases t with
        | mk s turn =>
          cases turn with
          | runner => exact (tbStruct_act_demon_runner_iff diamondGraph s _).mpr rfl
          | demon =>
            dsimp only
            rw [tbStruct_act_demon_demon_iff]
            split_ifs with h1 he
            · exact ⟨(0, 1), h1, rfl⟩
            · exact ⟨he.choose, he.choose_spec, rfl⟩
            · exfalso
              rcases hne with ⟨x, hx⟩
              rcases (tbStruct_act_demon_demon_iff diamondGraph s x).mp hx with ⟨e, he', _⟩
              exact he ⟨e, he'⟩ }
  let str : CoalitionStrategy (tbStruct diamondGraph) {.demon} := fun a ha => by
    cases ha; exact dStrat
  refine ⟨str, fun a ha => ?_, fun t ht seq hseq => ?_⟩
  · cases ha
    rw [isUniformStrategy_iff]
    intro s₁ s₂ hrel
    rw [asymEquiv] at hrel
    by_cases hs₁ : s₁ = ⟨initState diamondGraph 0, .runner⟩
    · have hs₂ : s₂ = ⟨initState diamondGraph 0, .runner⟩ := hrel.1.mp hs₁
      rw [hs₁, hs₂]
    · obtain ⟨hedges, hturn⟩ := hrel.2 hs₁
      change dStrat.choose s₁ = dStrat.choose s₂
      cases s₁ with
      | mk st₁ turn₁ =>
        cases s₂ with
        | mk st₂ turn₂ =>
          dsimp only at hedges hturn
          subst hturn
          cases turn₁ with
          | runner => rfl
          | demon =>
            dsimp only [dStrat]
            simp only [hedges]
  · have hteq : t = ⟨initState diamondGraph 0, .runner⟩ := by
      rcases ht with rfl | hev
      · rfl
      · rcases (everyoneRel_iff _ _ _ _).mp hev with ⟨a, ha, hrel⟩
        cases ha
        rw [asymEquiv] at hrel
        exact hrel.1.mp rfl
    subst hteq
    rcases ((tbStruct diamondGraph).mem_playsWithStrategy_iff _ _ _ _).mp hseq with ⟨hc, hhead⟩
    rcases ((tbStruct diamondGraph).isConsistentPlay_iff _ _ _).mp hc with ⟨hplay, hstep⟩
    have h0 : seq.get? 0 = some ⟨initState diamondGraph 0, .runner⟩ := by
      rw [StateSeq.get?_zero, hhead]
    have h1some : (seq.get? 1).isSome := by
      by_contra hno
      have hdead := ((tbStruct diamondGraph).isPlay_iff seq).mp hplay |>.2 0 _ h0
        (Option.not_isSome_iff_eq_none.mp hno)
      exact hdead ((tbStruct_hasLegalMove_runner_iff diamondGraph _).mpr
        ((hasOutgoing_iff _ _).mpr ⟨1, by simpa using h01⟩))
    obtain ⟨t₁, ht₁⟩ := Option.isSome_iff_exists.mp h1some
    obtain ⟨α₀, hα₀, _, hst₀⟩ := hstep 0 _ t₁ h0 ht₁
    rcases (tbStruct_isLegalProfile_runner_iff diamondGraph _ α₀).mp hα₀ with ⟨⟨e₀, he₀, hr₀⟩, _⟩
    rw [tbStruct_step_runner_edge diamondGraph _ α₀ hr₀] at hst₀
    subst hst₀
    rcases (mem_outEdges _ _ _).mp he₀ with ⟨he₀_mem, he₀_fst⟩
    rw [initState_edges, mem_edgeSet, diamondGraph_adj_iff] at he₀_mem
    rw [initState_pos] at he₀_fst
    have hv₁_cases : e₀.2 = 1 ∨ e₀.2 = 2 := by
      rcases he₀_mem with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (he₀_fst.symm.trans h) (by decide)
      · exact absurd (he₀_fst.symm.trans h) (by decide)
    have h2some : (seq.get? 2).isSome := by
      by_contra hno
      have hdead := ((tbStruct diamondGraph).isPlay_iff seq).mp hplay |>.2 1 _ ht₁
        (Option.not_isSome_iff_eq_none.mp hno)
      exact hdead ((tbStruct_hasLegalMove_demon_iff diamondGraph _).mpr
        ⟨(0, 1), by simpa using h01⟩)
    obtain ⟨t₂, ht₂⟩ := Option.isSome_iff_exists.mp h2some
    obtain ⟨α₁, _, hagree₁, hst₁⟩ := hstep 1 _ t₂ ht₁ ht₂
    have hd₁ : α₁ .demon = .edge (0, 1) := by
      have h1 := hagree₁ .demon rfl
      change α₁ .demon = dStrat.choose _ at h1
      rw [h1]
      dsimp only [dStrat]
      simp only [GameState.moveTo_edges, initState_edges, h01, ↓reduceIte]
    rw [tbStruct_step_demon_edge diamondGraph _ α₁ hd₁] at hst₁
    subst hst₁
    have hrem : (e₀.2, (3 : Fin 4)) ∈
        (((initState diamondGraph 0).moveTo e₀.2).deleteEdge (0, 1)).edges := by
      simp only [GameState.deleteEdge_edges, GameState.moveTo_edges, initState_edges,
        Set.mem_sdiff, Set.mem_singleton_iff]
      rcases hv₁_cases with h | h
      · rw [h]; exact ⟨h13, by decide⟩
      · rw [h]; exact ⟨h23, by decide⟩
    have h3some : (seq.get? 3).isSome := by
      by_contra hno
      have hdead := ((tbStruct diamondGraph).isPlay_iff seq).mp hplay |>.2 2 _ ht₂
        (Option.not_isSome_iff_eq_none.mp hno)
      exact hdead ((tbStruct_hasLegalMove_runner_iff diamondGraph _).mpr
        ((hasOutgoing_iff _ _).mpr ⟨3, by simpa using hrem⟩))
    obtain ⟨t₃, ht₃⟩ := Option.isSome_iff_exists.mp h3some
    obtain ⟨α₂, hα₂, _, hst₂⟩ := hstep 2 _ t₃ ht₂ ht₃
    rcases (tbStruct_isLegalProfile_runner_iff diamondGraph _ α₂).mp hα₂ with ⟨⟨e₂, he₂, hr₂⟩, _⟩
    rw [tbStruct_step_runner_edge diamondGraph _ α₂ hr₂] at hst₂
    subst hst₂
    rcases (mem_outEdges _ _ _).mp he₂ with ⟨he₂_mem, he₂_fst⟩
    simp only [GameState.deleteEdge_edges, GameState.deleteEdge_pos, GameState.moveTo_edges,
      GameState.moveTo_pos, initState_edges, Set.mem_sdiff, Set.mem_singleton_iff, mem_edgeSet,
      diamondGraph_adj_iff] at he₂_mem he₂_fst
    have he₂_snd : e₂.2 = 3 := by
      rcases hv₁_cases with h | h <;> rw [h] at he₂_fst
      · rcases he₂_mem.1 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h3⟩ | ⟨h2, _⟩
        · exact absurd (he₂_fst.symm.trans h0) (by decide)
        · exact absurd (he₂_fst.symm.trans h0) (by decide)
        · exact h3
        · exact absurd (he₂_fst.symm.trans h2) (by decide)
      · rcases he₂_mem.1 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, h3⟩
        · exact absurd (he₂_fst.symm.trans h0) (by decide)
        · exact absurd (he₂_fst.symm.trans h0) (by decide)
        · exact absurd (he₂_fst.symm.trans h1) (by decide)
        · exact h3
    exact ⟨3, _, ht₃, by simpa using he₂_snd⟩

/-! ### Unconditional joint non-vacuity witness on non-degenerate graphs -/

/-- A three-vertex directed graph (`0 → 1`, `1 → 0`, `1 → 2`) on which runner has a winning
strategy in the two-move liveness sabotage game `LSG(G, 0, 2)`. -/
def liveTwoGraph : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2)

/-- Adjacency characterization of `liveTwoGraph`. -/
theorem liveTwoGraph_adj_iff (u v : Fin 3) :
    liveTwoGraph.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) := by
  rw [liveTwoGraph]

/-- Unconditional non-degenerate joint-hypothesis non-vacuity witness covering all major sabotage
game carriers and theorems on `diamondGraph` (4 vertices, 4 edges) and `liveTwoGraph` (3 vertices,
3 edges):
- `diamondGraph` has `2 ≤ |E|`, so `Plays(S^{con})` is infinite (Proposition 3.5(3) repair);
- runner wins `RSG(diamondGraph, 1, 3)` (SML `ρ` and turn-based ATL* `⟨⟨{r}⟩⟩ F g`);
- demon wins `RSG(diamondGraph, 0, 3)` and everyone knows it under perfect information;
- the grand coalition `{r, d}` enforces `F g` concurrently (and thus turn-based by Prop 3.15);
- runner wins `LSG(liveTwoGraph, 0, 2)` (SML `γ₂` and turn-based ATL* `⟨⟨{r}⟩⟩ (⊤ U_2 (X ⊤))`). -/
theorem nonvacuity_sabotage_games :
    (2 ≤ (edgeSet diamondGraph).ncard ∧
      (conStruct diamondGraph).Plays.Infinite) ∧
    (HasWinningStrategyRSG diamondGraph 1 3 ∧
      (tbReachModel diamondGraph 3).SatState ⟨initState diamondGraph 1, .runner⟩
        (.coalition {.runner} (.eventually (.state (.atom .goal))))) ∧
    (tbPerfectInfoModel diamondGraph 3).SatState ⟨initState diamondGraph 0, .runner⟩
      (.everyoneKnows Set.univ
        (.coalition {.demon} (.globally (.state (.neg (.atom .goal)))))) ∧
    ((conReachModel diamondGraph 3).SatState (initState diamondGraph 0)
        (.coalition {.runner, .demon} (.eventually (.state (.atom .goal)))) ∧
      (tbReachModel diamondGraph 3).SatState ⟨initState diamondGraph 0, .runner⟩
        (.coalition {.runner, .demon} (.eventually (.state (.atom .goal))))) ∧
    (HasWinningStrategyLSG liveTwoGraph 0 2 ∧
      (tbLiveModel liveTwoGraph).SatState ⟨initState liveTwoGraph 0, .runner⟩
        (.coalition {.runner} (.untilAt 2 (.state .top) (.next (.state .top))))) := by
  classical
  have h01 : ((0 : Fin 4), (1 : Fin 4)) ∈ edgeSet diamondGraph := by
    rw [mem_edgeSet, diamondGraph_adj_iff]; exact Or.inl ⟨rfl, rfl⟩
  have h02 : ((0 : Fin 4), (2 : Fin 4)) ∈ edgeSet diamondGraph := by
    rw [mem_edgeSet, diamondGraph_adj_iff]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h13 : ((1 : Fin 4), (3 : Fin 4)) ∈ edgeSet diamondGraph := by
    rw [mem_edgeSet, diamondGraph_adj_iff]; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h23 : ((2 : Fin 4), (3 : Fin 4)) ∈ edgeSet diamondGraph := by
    rw [mem_edgeSet, diamondGraph_adj_iff]; exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hcard2 : 2 ≤ (edgeSet diamondGraph).ncard := by
    have hsub : ({((0 : Fin 4), (1 : Fin 4)), (0, 2)} : Set (Fin 4 × Fin 4)) ⊆
        edgeSet diamondGraph := by
      intro e he
      rcases he with rfl | rfl
      · exact h01
      · exact h02
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_pair (by decide)] at hle
    exact hle
  have hwin_r1 : HasWinningStrategyRSG diamondGraph 1 3 :=
    (hasWinningStrategyRSG_iff_step diamondGraph 1 3).mpr (Or.inr ⟨3, h13, Or.inl rfl⟩)
  have hcon_grand : (conReachModel diamondGraph 3).SatState (initState diamondGraph 0)
      (.coalition {.runner, .demon} (.eventually (.state (.atom .goal)))) := by
    rw [conReachModel_satState_coalition_eventually_goal_iff]
    let rStrat : AgentStrategy (conStruct diamondGraph) .runner :=
      { choose := fun s =>
          if s.pos = 0 ∧ (0, 1) ∈ s.edges then (0, 1)
          else if s.pos = 1 ∧ (1, 3) ∈ s.edges then (1, 3)
          else if ho : ∃ e, e ∈ outEdges s.edges s.pos then ho.choose
          else (0, 0)
        legal := fun s hne => by
          rw [conStruct_act_runner]
          split_ifs with h1 h2 ho
          · exact (mem_outEdges _ _ _).mpr ⟨h1.2, h1.1.symm⟩
          · exact (mem_outEdges _ _ _).mpr ⟨h2.2, h2.1.symm⟩
          · exact ho.choose_spec
          · exfalso
            rcases hne with ⟨e, he⟩
            rw [conStruct_act_runner] at he
            exact ho ⟨e, he⟩ }
    let dStrat : AgentStrategy (conStruct diamondGraph) .demon :=
      { choose := fun s =>
          if (0, 2) ∈ s.edges then (0, 2)
          else if (2, 3) ∈ s.edges then (2, 3)
          else if he : ∃ e, e ∈ s.edges then he.choose
          else (0, 0)
        legal := fun s hne => by
          rw [conStruct_act_demon]
          split_ifs with h1 h2 he
          · exact h1
          · exact h2
          · exact he.choose_spec
          · exfalso
            rcases hne with ⟨e, he'⟩
            rw [conStruct_act_demon] at he'
            exact he ⟨e, he'⟩ }
    let str : CoalitionStrategy (conStruct diamondGraph) {.runner, .demon} := fun a _ =>
      match a with
      | .runner => rStrat
      | .demon => dStrat
    refine ⟨str, fun seq hseq => ?_⟩
    rcases ((conStruct diamondGraph).mem_playsWithStrategy_iff _ _ _ _).mp hseq with ⟨hc, hhead⟩
    rcases ((conStruct diamondGraph).isConsistentPlay_iff _ _ _).mp hc with ⟨hplay, hstep⟩
    have h0 : seq.get? 0 = some (initState diamondGraph 0) := by rw [StateSeq.get?_zero, hhead]
    have h1some : (seq.get? 1).isSome := by
      by_contra hno
      have hdead := ((conStruct diamondGraph).isPlay_iff seq).mp hplay |>.2 0 _ h0
        (Option.not_isSome_iff_eq_none.mp hno)
      exact hdead ((conStruct_hasLegalMove_iff diamondGraph _).mpr
        ((hasOutgoing_iff _ _).mpr ⟨1, by simpa using h01⟩))
    obtain ⟨s₁, hs₁⟩ := Option.isSome_iff_exists.mp h1some
    obtain ⟨α₀, _, hagree₀, hst₀⟩ := hstep 0 _ s₁ h0 hs₁
    have hr₀ : α₀ .runner = (0, 1) := by
      have h1 := hagree₀ .runner (Or.inl rfl)
      change α₀ .runner = rStrat.choose _ at h1
      rw [h1]; dsimp only [rStrat]
      simp only [initState_pos, initState_edges, h01, and_self, ↓reduceIte]
    have hd₀ : α₀ .demon = (0, 2) := by
      have h1 := hagree₀ .demon (Or.inr rfl)
      change α₀ .demon = dStrat.choose _ at h1
      rw [h1]; dsimp only [dStrat]
      simp only [initState_edges, h02, ↓reduceIte]
    rw [conStruct_step_ne diamondGraph _ α₀ (by rw [hr₀, hd₀]; decide), hr₀, hd₀] at hst₀
    subst hst₀
    have h13_s1 : ((1 : Fin 4), (3 : Fin 4)) ∈
        (((initState diamondGraph 0).deleteEdge (0, 2)).moveTo 1).edges := by
      simp only [GameState.moveTo_edges, GameState.deleteEdge_edges, initState_edges,
        Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨h13, by decide⟩
    have h23_s1 : ((2 : Fin 4), (3 : Fin 4)) ∈
        (((initState diamondGraph 0).deleteEdge (0, 2)).moveTo 1).edges := by
      simp only [GameState.moveTo_edges, GameState.deleteEdge_edges, initState_edges,
        Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨h23, by decide⟩
    have h02_ns1 : ((0 : Fin 4), (2 : Fin 4)) ∉
        (((initState diamondGraph 0).deleteEdge (0, 2)).moveTo 1).edges := by
      simp
    have h2some : (seq.get? 2).isSome := by
      by_contra hno
      have hdead := ((conStruct diamondGraph).isPlay_iff seq).mp hplay |>.2 1 _ hs₁
        (Option.not_isSome_iff_eq_none.mp hno)
      exact hdead ((conStruct_hasLegalMove_iff diamondGraph _).mpr
        ((hasOutgoing_iff _ _).mpr ⟨3, by simpa using h13_s1⟩))
    obtain ⟨s₂, hs₂⟩ := Option.isSome_iff_exists.mp h2some
    obtain ⟨α₁, _, hagree₁, hst₁⟩ := hstep 1 _ s₂ hs₁ hs₂
    have hr₁ : α₁ .runner = (1, 3) := by
      have h1 := hagree₁ .runner (Or.inl rfl)
      change α₁ .runner = rStrat.choose _ at h1
      rw [h1]; dsimp only [rStrat]
      simp only [GameState.moveTo_pos, (by decide : (1 : Fin 4) ≠ 0), false_and, ↓reduceIte,
        h13_s1, and_self]
    have hd₁ : α₁ .demon = (2, 3) := by
      have h1 := hagree₁ .demon (Or.inr rfl)
      change α₁ .demon = dStrat.choose _ at h1
      rw [h1]; dsimp only [dStrat]
      simp only [h02_ns1, ↓reduceIte, h23_s1]
    rw [conStruct_step_ne diamondGraph _ α₁ (by rw [hr₁, hd₁]; decide), hr₁] at hst₁
    subst hst₁
    exact ⟨2, _, hs₂, by simp⟩
  have hlive2 : HasWinningStrategyLSG liveTwoGraph 0 2 := by
    rw [hasWinningStrategyLSG_succ_iff liveTwoGraph 0 (b := 1) le_rfl]
    refine ⟨1, by rw [mem_edgeSet, liveTwoGraph_adj_iff]; exact Or.inl ⟨rfl, rfl⟩, fun e _ => ?_⟩
    rw [hasWinningStrategyLSG_one_iff, edgeSet_delEdgeDigraph, hasOutgoing_iff]
    by_cases h10 : e = (1, 0)
    · refine ⟨2, Set.mem_sdiff_singleton.mpr ⟨?_, by rw [h10]; decide⟩⟩
      rw [mem_edgeSet, liveTwoGraph_adj_iff]; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · refine ⟨0, Set.mem_sdiff_singleton.mpr ⟨?_, Ne.symm h10⟩⟩
      rw [mem_edgeSet, liveTwoGraph_adj_iff]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  refine ⟨⟨hcard2, prop_3_5_part3_con_infinite_of_two_edges diamondGraph h01 h02 (by decide)⟩,
    ⟨hwin_r1, (prop_3_13 diamondGraph 1 3).mp hwin_r1⟩,
    sec4_perfect_info_demon_winning diamondGraph 0 3 (by decide) (by
      rw [diamondGraph_adj_iff]
      rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)),
    ⟨hcon_grand, prop_3_15 diamondGraph 0 3 hcon_grand⟩,
    ⟨hlive2, (tb_lsg_iff_untilAt liveTwoGraph 0 1).mp hlive2⟩⟩

end Papers.arxiv_2604_03872
