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

public import Mathlib.Logic.Relation
public import Papers.arxiv_2604_03872.GameStructures
import Mathlib.Tactic.Push

/-!
# ATL* and ATEL Syntax, Semantics, and Sabotage Game Models

Formalization of positional coalition strategies, ATL* and ATEL syntax and semantics (both
standard perfect-information strategy semantics `⊨` and Jamroga-style imperfect-information
uniform-strategy semantics `⊨_imp`), the concrete sabotage game models `M^{Rtb}`, `M^{Rcon}`,
and `M^{Ltb}`, and the turn-based demon-winning theorem referenced in Section 4
(`arXiv:2604.03872`).

## Main definitions

- `AgentStrategy`, `CoalitionStrategy`, `GameStructure.IsConsistentPlay`,
  `GameStructure.PlaysWithStrategy`, `IsUniformStrategy`: positional strategies and consistent
  maximal plays.
- `GameModel`, `EpistemicGameModel`, `everyoneRel`, `commonRel`: ATL* and ATEL models.
- `StateFormula`, `PathFormula`, `EpistemicGameModel.SatState`, `EpistemicGameModel.ImpSatState`,
  `GameModel.SatState`: syntax and semantics of ATL* / ATEL.
- `tbReachModel`, `conReachModel`, `tbLiveModel`: sabotage game models `M^{Rtb}`, `M^{Rcon}`,
  and `M^{Ltb}`.

## Main results

- `GameStructure.exists_playWithStrategy`: every coalition strategy admits at least one
  consistent maximal play.
- `prop_tb_demon_winning`: if `v₀ ≠ v_g` and `¬ G.Adj v₀ v_g`, then
  `M^{Rtb}, ((E, v₀), r) ⊨ ⟨⟨{d}⟩⟩ G ¬g` (stronger demon-winning form of Proposition 3.14,
  cited at Section 4, L332).
- `prop_3_14`: Proposition 3.14 (`prop:tb-demonwinning`), `M^{Rtb}, ((E, v₀), r) ⊭ ⟨⟨{r}⟩⟩ F g`.
-/

public section

namespace Papers.arxiv_2604_03872

/-! ### Positional strategies and consistent maximal plays -/

/-- A positional (memoryless) strategy for agent `a` in a game structure `GS`: whenever
`GS.act a s` is nonempty, it selects a legal action in `GS.act a s`. -/
structure AgentStrategy {S Act : Type*} (GS : GameStructure S Act) (a : Agent) where
  /-- Action selected by agent `a` at state `s`. -/
  choose : S → Act
  /-- Selected action is legal whenever at least one action is available. -/
  legal : ∀ s : S, (GS.act a s).Nonempty → choose s ∈ GS.act a s

/-- A collective positional strategy for a coalition `Γ ⊆ AG`. -/
abbrev CoalitionStrategy {S Act : Type*} (GS : GameStructure S Act) (Γ : Set Agent) : Type _ :=
  ∀ a : Agent, a ∈ Γ → AgentStrategy GS a

/-- A legal positional strategy exists for any agent whenever `Act` is nonempty. -/
theorem nonempty_agentStrategy {S Act : Type*} [Nonempty Act]
    (GS : GameStructure S Act) (a : Agent) : Nonempty (AgentStrategy GS a) := by
  classical
  refine ⟨⟨fun s => if h : (GS.act a s).Nonempty then h.choose else Classical.arbitrary Act, ?_⟩⟩
  intro s h
  simp only [h, ↓reduceDIte]
  exact h.choose_spec

/-- A maximal play `λ` is consistent with a coalition strategy `str` for `Γ`. -/
def GameStructure.IsConsistentPlay {S Act : Type*} (GS : GameStructure S Act)
    (Γ : Set Agent) (str : CoalitionStrategy GS Γ) (seq : StateSeq S) : Prop :=
  GS.IsPlay seq ∧
    ∀ i s s', seq.get? i = some s → seq.get? (i + 1) = some s' →
      ∃ α, GS.IsLegalProfile s α ∧
        (∀ a (ha : a ∈ Γ), α a = (str a ha).choose s) ∧
        GS.step s α = s'

/-- Semantic characterization of `GameStructure.IsConsistentPlay`. -/
theorem GameStructure.isConsistentPlay_iff {S Act : Type*} (GS : GameStructure S Act)
    (Γ : Set Agent) (str : CoalitionStrategy GS Γ) (seq : StateSeq S) :
    GS.IsConsistentPlay Γ str seq ↔
      GS.IsPlay seq ∧
        ∀ i s s', seq.get? i = some s → seq.get? (i + 1) = some s' →
          ∃ α, GS.IsLegalProfile s α ∧
            (∀ a (ha : a ∈ Γ), α a = (str a ha).choose s) ∧
            GS.step s α = s' := by
  cases GS
  exact Iff.rfl

/-- The set `Plays(S, s, str_Γ)` of maximal plays from `s` consistent with `str`. -/
def GameStructure.PlaysWithStrategy {S Act : Type*} (GS : GameStructure S Act)
    (s : S) (Γ : Set Agent) (str : CoalitionStrategy GS Γ) : Set (StateSeq S) :=
  { seq | GS.IsConsistentPlay Γ str seq ∧ seq.head = s }

/-- Membership in `GS.PlaysWithStrategy s Γ str`. -/
theorem GameStructure.mem_playsWithStrategy_iff {S Act : Type*} (GS : GameStructure S Act)
    (s : S) (Γ : Set Agent) (str : CoalitionStrategy GS Γ) (seq : StateSeq S) :
    seq ∈ GS.PlaysWithStrategy s Γ str ↔ GS.IsConsistentPlay Γ str seq ∧ seq.head = s := by
  cases GS
  exact Iff.rfl

/-- Every coalition strategy admits at least one consistent maximal play from any state `s`. -/
theorem GameStructure.exists_playWithStrategy {S Act : Type*} (GS : GameStructure S Act)
    (s : S) (Γ : Set Agent) (str : CoalitionStrategy GS Γ) :
    ∃ seq, seq ∈ GS.PlaysWithStrategy s Γ str := by
  classical
  let R : S → S → Prop := fun u v =>
    ∃ α, GS.IsLegalProfile u α ∧
      (∀ a (ha : a ∈ Γ), α a = (str a ha).choose u) ∧ GS.step u α = v
  obtain ⟨seq, hhead, hstep, hstop⟩ := exists_maximal_stateSeq R s
  refine ⟨seq, (GS.mem_playsWithStrategy_iff s Γ str seq).mpr ⟨?_, hhead⟩⟩
  rw [GS.isConsistentPlay_iff]
  refine ⟨(GS.isPlay_iff seq).mpr ⟨fun i u v hu hv => ?_, fun i u hu hnone hmove => ?_⟩, hstep⟩
  · rcases hstep i u v hu hv with ⟨α, hα, _, hs⟩
    exact ⟨α, hα, hs⟩
  · rcases (GS.hasLegalMove_iff u).mp hmove with ⟨β, hβ⟩
    let α : Agent → Act := fun a => if ha : a ∈ Γ then (str a ha).choose u else β a
    have hα_leg : GS.IsLegalProfile u α := by
      rw [GS.isLegalProfile_iff]
      intro a
      dsimp only [α]
      split_ifs with ha
      · exact (str a ha).legal u ⟨β a, (GS.isLegalProfile_iff u β).mp hβ a⟩
      · exact (GS.isLegalProfile_iff u β).mp hβ a
    have hα_agree : ∀ a (ha : a ∈ Γ), α a = (str a ha).choose u := by
      intro a ha
      dsimp only [α]
      simp only [ha, ↓reduceDIte]
    exact hstop i u hu hnone ⟨GS.step u α, α, hα_leg, hα_agree, rfl⟩

/-- An agent's positional strategy is uniform with respect to an indistinguishability relation `rel`
(Jamroga 2003 imperfect-information strategies, Section 4, L375). -/
def IsUniformStrategy {S Act : Type*} {GS : GameStructure S Act} {a : Agent}
    (rel : S → S → Prop) (σ : AgentStrategy GS a) : Prop :=
  ∀ s t : S, rel s t → σ.choose s = σ.choose t

/-- Semantic characterization of `IsUniformStrategy`. -/
theorem isUniformStrategy_iff {S Act : Type*} {GS : GameStructure S Act} {a : Agent}
    (rel : S → S → Prop) (σ : AgentStrategy GS a) :
    IsUniformStrategy rel σ ↔ ∀ s t : S, rel s t → σ.choose s = σ.choose t :=
  Iff.rfl

/-! ### ATL* and ATEL models, syntax, and semantics -/

/-- An ATL* game model `M = (S, L)` consisting of a game structure and atomic labeling. -/
structure GameModel (S : Type*) (Act : Type*) (Atom : Type*) where
  /-- Underlying concurrent game structure. -/
  struct : GameStructure S Act
  /-- Atomic proposition labeling `L : S → Set Atom`. -/
  label : S → Set Atom

/-- An epistemic game model `E = (S, L, (~_a)_{a ∈ AG})` for ATEL (Section 4, L329). -/
structure EpistemicGameModel (S : Type*) (Act : Type*) (Atom : Type*)
    extends GameModel S Act Atom where
  /-- Epistemic indistinguishability setoid `~_a` for each agent `a ∈ AG`. -/
  equivSetoid : Agent → Setoid S

/-- Epistemic indistinguishability relation `~_a` for agent `a ∈ AG` in `E`. -/
def EpistemicGameModel.equiv {S Act Atom : Type*} (E : EpistemicGameModel S Act Atom)
    (a : Agent) (s t : S) : Prop :=
  (E.equivSetoid a).r s t

/-- Unfolding lemma for `EpistemicGameModel.equiv`. -/
theorem EpistemicGameModel.equiv_iff {S Act Atom : Type*} (E : EpistemicGameModel S Act Atom)
    (a : Agent) (s t : S) : E.equiv a s t ↔ (E.equivSetoid a).r s t := by
  rw [EpistemicGameModel.equiv]

/-- Each agent's accessibility relation in `E` is an equivalence relation. -/
theorem EpistemicGameModel.isEquiv {S Act Atom : Type*} (E : EpistemicGameModel S Act Atom)
    (a : Agent) : Equivalence (E.equiv a) :=
  (E.equivSetoid a).iseqv

/-- Equip any ATL* `GameModel` with perfect-information (identity) accessibility relations. -/
def GameModel.toPerfectInfo {S Act Atom : Type*} (M : GameModel S Act Atom) :
    EpistemicGameModel S Act Atom where
  toGameModel := M
  equivSetoid := fun _ => ⟨Eq, eq_equivalence⟩

/-- Underlying game structure of `M.toPerfectInfo` is `M.struct`. -/
@[simp]
theorem GameModel.toPerfectInfo_struct {S Act Atom : Type*} (M : GameModel S Act Atom) :
    M.toPerfectInfo.struct = M.struct := by
  cases M
  rw [GameModel.toPerfectInfo]

/-- Labeling of `M.toPerfectInfo` is `M.label`. -/
@[simp]
theorem GameModel.toPerfectInfo_label {S Act Atom : Type*} (M : GameModel S Act Atom) :
    M.toPerfectInfo.label = M.label := by
  cases M
  rw [GameModel.toPerfectInfo]

/-- Accessibility relation of `M.toPerfectInfo` is equality. -/
@[simp]
theorem GameModel.toPerfectInfo_equiv {S Act Atom : Type*} (M : GameModel S Act Atom)
    (a : Agent) (s t : S) : M.toPerfectInfo.equiv a s t ↔ s = t := by
  cases M
  rw [EpistemicGameModel.equiv, GameModel.toPerfectInfo]
  rfl

/-- Group accessibility relation `~^E_Γ = ⋃_{a ∈ Γ} ~_a` (Section 4, L330). -/
def everyoneRel {S : Type*} (equiv : Agent → S → S → Prop) (Γ : Set Agent) (s t : S) : Prop :=
  ∃ a ∈ Γ, equiv a s t

/-- Semantic characterization of `everyoneRel`. -/
theorem everyoneRel_iff {S : Type*} (equiv : Agent → S → S → Prop) (Γ : Set Agent) (s t : S) :
    everyoneRel equiv Γ s t ↔ ∃ a ∈ Γ, equiv a s t :=
  Iff.rfl

/-- Common-knowledge accessibility relation `~^C_Γ`, the transitive closure of `~^E_Γ`
(Section 4, L330). -/
def commonRel {S : Type*} (equiv : Agent → S → S → Prop) (Γ : Set Agent) : S → S → Prop :=
  Relation.TransGen (everyoneRel equiv Γ)

/-- Semantic characterization of `commonRel`. -/
theorem commonRel_iff {S : Type*} (equiv : Agent → S → S → Prop) (Γ : Set Agent) (s t : S) :
    commonRel equiv Γ s t ↔ Relation.TransGen (everyoneRel equiv Γ) s t :=
  Iff.rfl

universe u

mutual
  /-- State formulas of ATL* / ATEL over atomic proposition type `Atom`. -/
  inductive StateFormula (Atom : Type u) : Type u
    /-- Truth constant `⊤`. -/
    | top : StateFormula Atom
    /-- Atomic proposition `p`. -/
    | atom (p : Atom) : StateFormula Atom
    /-- Negation `¬φ`. -/
    | neg (φ : StateFormula Atom) : StateFormula Atom
    /-- Conjunction `φ ∧ ψ`. -/
    | and (φ ψ : StateFormula Atom) : StateFormula Atom
    /-- Strategic coalition modality `⟨⟨Γ⟩⟩ ψ`. -/
    | coalition (Γ : Set Agent) (ψ : PathFormula Atom) : StateFormula Atom
    /-- Individual knowledge `K_a φ`. -/
    | knows (a : Agent) (φ : StateFormula Atom) : StateFormula Atom
    /-- Everybody knows `E_Γ φ`. -/
    | everyoneKnows (Γ : Set Agent) (φ : StateFormula Atom) : StateFormula Atom
    /-- Common knowledge `C_Γ φ`. -/
    | commonKnows (Γ : Set Agent) (φ : StateFormula Atom) : StateFormula Atom

  /-- Path formulas of ATL* / ATEL over atomic proposition type `Atom`. -/
  inductive PathFormula (Atom : Type u) : Type u
    /-- State formula lifted to a path formula. -/
    | state (φ : StateFormula Atom) : PathFormula Atom
    /-- Path negation `¬ψ`. -/
    | neg (ψ : PathFormula Atom) : PathFormula Atom
    /-- Path conjunction `ψ₁ ∧ ψ₂`. -/
    | and (ψ₁ ψ₂ : PathFormula Atom) : PathFormula Atom
    /-- Next operator `X ψ`. -/
    | next (ψ : PathFormula Atom) : PathFormula Atom
    /-- Until operator `ψ₁ U ψ₂`. -/
    | until (ψ₁ ψ₂ : PathFormula Atom) : PathFormula Atom
    /-- Exact-step bounded until operator `ψ₁ U_n ψ₂` (Proposition 3.16). -/
    | untilAt (n : ℕ) (ψ₁ ψ₂ : PathFormula Atom) : PathFormula Atom
end

/-- Derived eventually operator `F ψ := ⊤ U ψ`. -/
def PathFormula.eventually {Atom : Type u} (ψ : PathFormula Atom) : PathFormula Atom :=
  .until (.state .top) ψ

/-- Derived globally operator `G ψ := ¬ F ¬ ψ`. -/
def PathFormula.globally {Atom : Type u} (ψ : PathFormula Atom) : PathFormula Atom :=
  .neg (.eventually (.neg ψ))

mutual
  /-- Satisfaction of ATEL state formulas (`imp = false` is standard ATEL `⊨`; `imp = true` is
  imperfect-information uniform-strategy semantics `⊨_imp`, Jamroga 2003). -/
  def EpistemicGameModel.SatStateAux {S Act : Type*} {Atom : Type u}
      (E : EpistemicGameModel S Act Atom) (imp : Bool) : S → StateFormula Atom → Prop
    | _, .top => True
    | s, .atom p => p ∈ E.label s
    | s, .neg φ => ¬ E.SatStateAux imp s φ
    | s, .and φ₁ φ₂ => E.SatStateAux imp s φ₁ ∧ E.SatStateAux imp s φ₂
    | s, .coalition Γ ψ =>
      if imp then
        ∃ str : CoalitionStrategy E.struct Γ,
          (∀ a (ha : a ∈ Γ), IsUniformStrategy (E.equiv a) (str a ha)) ∧
          ∀ t, (t = s ∨ everyoneRel E.equiv Γ s t) →
            ∀ seq ∈ E.struct.PlaysWithStrategy t Γ str, E.SatPathAux true seq 0 ψ
      else
        ∃ str : CoalitionStrategy E.struct Γ,
          ∀ seq ∈ E.struct.PlaysWithStrategy s Γ str, E.SatPathAux false seq 0 ψ
    | s, .knows a φ => ∀ t, E.equiv a s t → E.SatStateAux imp t φ
    | s, .everyoneKnows Γ φ => ∀ t, everyoneRel E.equiv Γ s t → E.SatStateAux imp t φ
    | s, .commonKnows Γ φ => ∀ t, commonRel E.equiv Γ s t → E.SatStateAux imp t φ

  /-- Satisfaction of ATEL path formulas at position `i` of a play `seq`. -/
  def EpistemicGameModel.SatPathAux {S Act : Type*} {Atom : Type u}
      (E : EpistemicGameModel S Act Atom) (imp : Bool) :
      StateSeq S → ℕ → PathFormula Atom → Prop
    | seq, i, .state φ => ∃ s, seq.get? i = some s ∧ E.SatStateAux imp s φ
    | seq, i, .neg ψ => ¬ E.SatPathAux imp seq i ψ
    | seq, i, .and ψ₁ ψ₂ => E.SatPathAux imp seq i ψ₁ ∧ E.SatPathAux imp seq i ψ₂
    | seq, i, .next ψ => (seq.get? (i + 1)).isSome ∧ E.SatPathAux imp seq (i + 1) ψ
    | seq, i, .until ψ₁ ψ₂ =>
      ∃ k, i ≤ k ∧ (seq.get? k).isSome ∧ E.SatPathAux imp seq k ψ₂ ∧
        ∀ j, i ≤ j → j < k → E.SatPathAux imp seq j ψ₁
    | seq, i, .untilAt n ψ₁ ψ₂ =>
      (seq.get? (i + n)).isSome ∧ E.SatPathAux imp seq (i + n) ψ₂ ∧
        ∀ j, i ≤ j → j < i + n → E.SatPathAux imp seq j ψ₁
end

/-- Standard ATEL state satisfaction `E, s ⊨ φ`. -/
def EpistemicGameModel.SatState {S Act : Type*} {Atom : Type u}
    (E : EpistemicGameModel S Act Atom) (s : S) (φ : StateFormula Atom) : Prop :=
  E.SatStateAux false s φ

/-- Imperfect-information (uniform-strategy) ATEL satisfaction `E, s ⊨_imp φ` (Section 4, L375). -/
def EpistemicGameModel.ImpSatState {S Act : Type*} {Atom : Type u}
    (E : EpistemicGameModel S Act Atom) (s : S) (φ : StateFormula Atom) : Prop :=
  E.SatStateAux true s φ

/-- Standard ATL* state satisfaction `M, s ⊨ φ` on a `GameModel`. -/
def GameModel.SatState {S Act : Type*} {Atom : Type u}
    (M : GameModel S Act Atom) (s : S) (φ : StateFormula Atom) : Prop :=
  M.toPerfectInfo.SatState s φ

/-- `GameModel.SatState` coincides with satisfaction on its perfect-information epistemic model. -/
theorem GameModel.satState_iff_toPerfectInfo {S Act : Type*} {Atom : Type u}
    (M : GameModel S Act Atom) (s : S) (φ : StateFormula Atom) :
    M.SatState s φ ↔ M.toPerfectInfo.SatState s φ := by
  cases M
  exact Iff.rfl

/-! ### Semantic API lemmas for ATL* / ATEL satisfaction -/

/-- `E.SatState` of conjunction. -/
theorem EpistemicGameModel.satState_and_iff {S Act : Type*} {Atom : Type u}
    (E : EpistemicGameModel S Act Atom) (s : S) (φ₁ φ₂ : StateFormula Atom) :
    E.SatState s (.and φ₁ φ₂) ↔ E.SatState s φ₁ ∧ E.SatState s φ₂ := by
  simp only [EpistemicGameModel.SatState]
  rw [EpistemicGameModel.SatStateAux]

/-- `E.SatState` of negation. -/
@[simp]
theorem EpistemicGameModel.satState_neg {S Act : Type*} {Atom : Type u}
    (E : EpistemicGameModel S Act Atom) (s : S) (φ : StateFormula Atom) :
    E.SatState s (.neg φ) ↔ ¬ E.SatState s φ := by
  simp only [EpistemicGameModel.SatState]
  rw [EpistemicGameModel.SatStateAux]

/-- `E.SatState` of individual knowledge `K_a φ`. -/
theorem EpistemicGameModel.satState_knows_iff {S Act : Type*} {Atom : Type u}
    (E : EpistemicGameModel S Act Atom) (s : S) (a : Agent) (φ : StateFormula Atom) :
    E.SatState s (.knows a φ) ↔ ∀ t, E.equiv a s t → E.SatState t φ := by
  simp only [EpistemicGameModel.SatState]
  rw [EpistemicGameModel.SatStateAux]

/-- `E.SatState` of group knowledge `E_Γ φ`. -/
theorem EpistemicGameModel.satState_everyoneKnows_iff {S Act : Type*} {Atom : Type u}
    (E : EpistemicGameModel S Act Atom) (s : S) (Γ : Set Agent) (φ : StateFormula Atom) :
    E.SatState s (.everyoneKnows Γ φ) ↔ ∀ t, everyoneRel E.equiv Γ s t → E.SatState t φ := by
  simp only [EpistemicGameModel.SatState]
  rw [EpistemicGameModel.SatStateAux]

/-- `E.SatState` of common knowledge `C_Γ φ`. -/
theorem EpistemicGameModel.satState_commonKnows_iff {S Act : Type*} {Atom : Type u}
    (E : EpistemicGameModel S Act Atom) (s : S) (Γ : Set Agent) (φ : StateFormula Atom) :
    E.SatState s (.commonKnows Γ φ) ↔ ∀ t, commonRel E.equiv Γ s t → E.SatState t φ := by
  simp only [EpistemicGameModel.SatState]
  rw [EpistemicGameModel.SatStateAux]

/-- Characterization of `E, s ⊨ ⟨⟨Γ⟩⟩ F p` for an atomic proposition `p`. -/
theorem EpistemicGameModel.satState_coalition_eventually_atom_iff {S Act : Type*} {Atom : Type u}
    (E : EpistemicGameModel S Act Atom) (s : S) (Γ : Set Agent) (p : Atom) :
    E.SatState s (.coalition Γ (.eventually (.state (.atom p)))) ↔
      ∃ str : CoalitionStrategy E.struct Γ,
        ∀ seq ∈ E.struct.PlaysWithStrategy s Γ str,
          ∃ (k : ℕ) (u : S), seq.get? k = some u ∧ p ∈ E.label u := by
  rw [EpistemicGameModel.SatState, EpistemicGameModel.SatStateAux]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine exists_congr fun str => forall_congr' fun seq => imp_congr_right fun _ => ?_
  rw [PathFormula.eventually, EpistemicGameModel.SatPathAux]
  constructor
  · rintro ⟨k, _, _, hst, _⟩
    rw [EpistemicGameModel.SatPathAux] at hst
    rcases hst with ⟨u, hu, hp⟩
    rw [EpistemicGameModel.SatStateAux] at hp
    exact ⟨k, u, hu, hp⟩
  · rintro ⟨k, u, hu, hp⟩
    refine ⟨k, Nat.zero_le k, by simp [hu], ?_, fun j _ hjk => ?_⟩
    · rw [EpistemicGameModel.SatPathAux]
      exact ⟨u, hu, by rw [EpistemicGameModel.SatStateAux]; exact hp⟩
    · rw [EpistemicGameModel.SatPathAux]
      have hsome : (seq.get? j).isSome :=
        seq.isSome_of_isSome_le (Nat.le_of_lt hjk) (by simp [hu])
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
      exact ⟨w, hw, by rw [EpistemicGameModel.SatStateAux]; trivial⟩

/-- Characterization of `E, s ⊨ ⟨⟨Γ⟩⟩ G ¬p` for an atomic proposition `p`. -/
theorem EpistemicGameModel.satState_coalition_globally_neg_atom_iff {S Act : Type*} {Atom : Type u}
    (E : EpistemicGameModel S Act Atom) (s : S) (Γ : Set Agent) (p : Atom) :
    E.SatState s (.coalition Γ (.globally (.state (.neg (.atom p))))) ↔
      ∃ str : CoalitionStrategy E.struct Γ,
        ∀ seq ∈ E.struct.PlaysWithStrategy s Γ str,
          ∀ (k : ℕ) (u : S), seq.get? k = some u → p ∉ E.label u := by
  rw [EpistemicGameModel.SatState, EpistemicGameModel.SatStateAux]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine exists_congr fun str => forall_congr' fun seq => imp_congr_right fun _ => ?_
  rw [PathFormula.globally, PathFormula.eventually, EpistemicGameModel.SatPathAux,
    EpistemicGameModel.SatPathAux]
  constructor
  · intro h k u hu hp
    apply h
    refine ⟨k, Nat.zero_le k, by simp [hu], ?_, fun j _ hjk => ?_⟩
    · rw [EpistemicGameModel.SatPathAux, EpistemicGameModel.SatPathAux]
      rintro ⟨u', hu', hnot⟩
      rw [EpistemicGameModel.SatStateAux, EpistemicGameModel.SatStateAux] at hnot
      rw [hu, Option.some.injEq] at hu'
      subst hu'
      exact hnot hp
    · rw [EpistemicGameModel.SatPathAux]
      have hsome : (seq.get? j).isSome :=
        seq.isSome_of_isSome_le (Nat.le_of_lt hjk) (by simp [hu])
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
      exact ⟨w, hw, by rw [EpistemicGameModel.SatStateAux]; trivial⟩
  · rintro hall ⟨k, _, hsome, hneg, _⟩
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hsome
    rw [EpistemicGameModel.SatPathAux, EpistemicGameModel.SatPathAux] at hneg
    apply hneg
    refine ⟨u, hu, ?_⟩
    rw [EpistemicGameModel.SatStateAux, EpistemicGameModel.SatStateAux]
    exact hall k u hu

/-- Characterization of `E, s ⊨_imp ⟨⟨Γ⟩⟩ F p` under uniform strategies. -/
theorem EpistemicGameModel.impSatState_coalition_eventually_atom_iff {S Act : Type*}
    {Atom : Type u} (E : EpistemicGameModel S Act Atom) (s : S) (Γ : Set Agent) (p : Atom) :
    E.ImpSatState s (.coalition Γ (.eventually (.state (.atom p)))) ↔
      ∃ str : CoalitionStrategy E.struct Γ,
        (∀ a (ha : a ∈ Γ), IsUniformStrategy (E.equiv a) (str a ha)) ∧
        ∀ t, (t = s ∨ everyoneRel E.equiv Γ s t) →
          ∀ seq ∈ E.struct.PlaysWithStrategy t Γ str,
            ∃ (k : ℕ) (u : S), seq.get? k = some u ∧ p ∈ E.label u := by
  rw [EpistemicGameModel.ImpSatState, EpistemicGameModel.SatStateAux]
  simp only [↓reduceIte]
  refine exists_congr fun str => and_congr_right fun _ =>
    forall_congr' fun t => imp_congr_right fun _ =>
    forall_congr' fun seq => imp_congr_right fun _ => ?_
  rw [PathFormula.eventually, EpistemicGameModel.SatPathAux]
  constructor
  · rintro ⟨k, _, _, hst, _⟩
    rw [EpistemicGameModel.SatPathAux] at hst
    rcases hst with ⟨u, hu, hp⟩
    rw [EpistemicGameModel.SatStateAux] at hp
    exact ⟨k, u, hu, hp⟩
  · rintro ⟨k, u, hu, hp⟩
    refine ⟨k, Nat.zero_le k, by simp [hu], ?_, fun j _ hjk => ?_⟩
    · rw [EpistemicGameModel.SatPathAux]
      exact ⟨u, hu, by rw [EpistemicGameModel.SatStateAux]; exact hp⟩
    · rw [EpistemicGameModel.SatPathAux]
      have hsome : (seq.get? j).isSome :=
        seq.isSome_of_isSome_le (Nat.le_of_lt hjk) (by simp [hu])
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
      exact ⟨w, hw, by rw [EpistemicGameModel.SatStateAux]; trivial⟩

/-- Characterization of `E, s ⊨_imp ⟨⟨Γ⟩⟩ G ¬p` under uniform strategies. -/
theorem EpistemicGameModel.impSatState_coalition_globally_neg_atom_iff {S Act : Type*}
    {Atom : Type u} (E : EpistemicGameModel S Act Atom) (s : S) (Γ : Set Agent) (p : Atom) :
    E.ImpSatState s (.coalition Γ (.globally (.state (.neg (.atom p))))) ↔
      ∃ str : CoalitionStrategy E.struct Γ,
        (∀ a (ha : a ∈ Γ), IsUniformStrategy (E.equiv a) (str a ha)) ∧
        ∀ t, (t = s ∨ everyoneRel E.equiv Γ s t) →
          ∀ seq ∈ E.struct.PlaysWithStrategy t Γ str,
            ∀ (k : ℕ) (u : S), seq.get? k = some u → p ∉ E.label u := by
  rw [EpistemicGameModel.ImpSatState, EpistemicGameModel.SatStateAux]
  simp only [↓reduceIte]
  refine exists_congr fun str => and_congr_right fun _ =>
    forall_congr' fun t => imp_congr_right fun _ =>
    forall_congr' fun seq => imp_congr_right fun _ => ?_
  rw [PathFormula.globally, PathFormula.eventually, EpistemicGameModel.SatPathAux,
    EpistemicGameModel.SatPathAux]
  constructor
  · intro h k u hu hp
    apply h
    refine ⟨k, Nat.zero_le k, by simp [hu], ?_, fun j _ hjk => ?_⟩
    · rw [EpistemicGameModel.SatPathAux, EpistemicGameModel.SatPathAux]
      rintro ⟨u', hu', hnot⟩
      rw [EpistemicGameModel.SatStateAux, EpistemicGameModel.SatStateAux] at hnot
      rw [hu, Option.some.injEq] at hu'
      subst hu'
      exact hnot hp
    · rw [EpistemicGameModel.SatPathAux]
      have hsome : (seq.get? j).isSome :=
        seq.isSome_of_isSome_le (Nat.le_of_lt hjk) (by simp [hu])
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
      exact ⟨w, hw, by rw [EpistemicGameModel.SatStateAux]; trivial⟩
  · rintro hall ⟨k, _, hsome, hneg, _⟩
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hsome
    rw [EpistemicGameModel.SatPathAux, EpistemicGameModel.SatPathAux] at hneg
    apply hneg
    refine ⟨u, hu, ?_⟩
    rw [EpistemicGameModel.SatStateAux, EpistemicGameModel.SatStateAux]
    exact hall k u hu

/-- Characterization of `M, s ⊨ ⟨⟨Γ⟩⟩ F p` on a `GameModel`. -/
theorem GameModel.satState_coalition_eventually_atom_iff {S Act : Type*} {Atom : Type u}
    (M : GameModel S Act Atom) (s : S) (Γ : Set Agent) (p : Atom) :
    M.SatState s (.coalition Γ (.eventually (.state (.atom p)))) ↔
      ∃ str : CoalitionStrategy M.struct Γ,
        ∀ seq ∈ M.struct.PlaysWithStrategy s Γ str,
          ∃ (k : ℕ) (u : S), seq.get? k = some u ∧ p ∈ M.label u :=
  M.toPerfectInfo.satState_coalition_eventually_atom_iff s Γ p

/-- Characterization of `M, s ⊨ ⟨⟨Γ⟩⟩ G ¬p` on a `GameModel`. -/
theorem GameModel.satState_coalition_globally_neg_atom_iff {S Act : Type*} {Atom : Type u}
    (M : GameModel S Act Atom) (s : S) (Γ : Set Agent) (p : Atom) :
    M.SatState s (.coalition Γ (.globally (.state (.neg (.atom p))))) ↔
      ∃ str : CoalitionStrategy M.struct Γ,
        ∀ seq ∈ M.struct.PlaysWithStrategy s Γ str,
          ∀ (k : ℕ) (u : S), seq.get? k = some u → p ∉ M.label u :=
  M.toPerfectInfo.satState_coalition_globally_neg_atom_iff s Γ p

/-- Characterization of `M, s ⊨ ⟨⟨Γ⟩⟩ (⊤ U_n (X ⊤))` on a `GameModel`. -/
theorem GameModel.satState_coalition_untilAt_next_top_iff {S Act : Type*} {Atom : Type u}
    (M : GameModel S Act Atom) (s : S) (Γ : Set Agent) (n : ℕ) :
    M.SatState s (.coalition Γ (.untilAt n (.state .top) (.next (.state .top)))) ↔
      ∃ str : CoalitionStrategy M.struct Γ,
        ∀ seq ∈ M.struct.PlaysWithStrategy s Γ str, (seq.get? (n + 1)).isSome := by
  rw [GameModel.SatState, EpistemicGameModel.SatState, EpistemicGameModel.SatStateAux]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine exists_congr fun str => forall_congr' fun seq => imp_congr_right fun _ => ?_
  rw [EpistemicGameModel.SatPathAux, Nat.zero_add]
  constructor
  · rintro ⟨_, hnext, _⟩
    rw [EpistemicGameModel.SatPathAux] at hnext
    exact hnext.1
  · intro hsome1
    have hsome0 : (seq.get? n).isSome := seq.isSome_of_isSome_le (Nat.le_succ n) hsome1
    refine ⟨hsome0, ?_, fun j _ hjn => ?_⟩
    · rw [EpistemicGameModel.SatPathAux, EpistemicGameModel.SatPathAux]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome1
      exact ⟨hsome1, ⟨w, hw, by rw [EpistemicGameModel.SatStateAux]; trivial⟩⟩
    · rw [EpistemicGameModel.SatPathAux]
      have hj : (seq.get? j).isSome := seq.isSome_of_isSome_le (by omega) hsome1
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hj
      exact ⟨w, hw, by rw [EpistemicGameModel.SatStateAux]; trivial⟩

/-! ### Concrete sabotage game models `M^{Rtb}`, `M^{Rcon}`, and `M^{Ltb}` -/

/-- Turn-based reachability sabotage game model `M^{Rtb}(G, v_g)` (Proposition 3.13). -/
def tbReachModel {V : Type*} (G : Digraph V) (v_g : V) :
    GameModel (TBState G) (ActSkip V) (StructAtom V) where
  struct := tbStruct G
  label := tbReachLabel v_g

/-- Underlying structure of `tbReachModel`. -/
@[simp]
theorem tbReachModel_struct {V : Type*} (G : Digraph V) (v_g : V) :
    (tbReachModel G v_g).struct = tbStruct G := by
  rw [tbReachModel]

/-- Labeling of `tbReachModel`. -/
@[simp]
theorem tbReachModel_label {V : Type*} (G : Digraph V) (v_g : V) :
    (tbReachModel G v_g).label = tbReachLabel v_g := by
  rw [tbReachModel]

/-- Concurrent reachability sabotage game model `M^{Rcon}(G, v_g)` (Proposition 3.15). -/
noncomputable def conReachModel {V : Type*} (G : Digraph V) (v_g : V) :
    GameModel (GameState G) (V × V) (StructAtom V) where
  struct := conStruct G
  label := reachLabel v_g

/-- Underlying structure of `conReachModel`. -/
@[simp]
theorem conReachModel_struct {V : Type*} (G : Digraph V) (v_g : V) :
    (conReachModel G v_g).struct = conStruct G := by
  rw [conReachModel]

/-- Labeling of `conReachModel`. -/
@[simp]
theorem conReachModel_label {V : Type*} (G : Digraph V) (v_g : V) :
    (conReachModel G v_g).label = reachLabel v_g := by
  rw [conReachModel]

/-- Turn-based liveness sabotage game model `M^{Ltb}(G)` (Proposition 3.16). -/
def tbLiveModel {V : Type*} (G : Digraph V) :
    GameModel (TBState G) (ActSkip V) (StructAtom V) where
  struct := tbStruct G
  label := tbStructLabel

/-- Underlying structure of `tbLiveModel`. -/
@[simp]
theorem tbLiveModel_struct {V : Type*} (G : Digraph V) :
    (tbLiveModel G).struct = tbStruct G := by
  rw [tbLiveModel]

/-- Labeling of `tbLiveModel`. -/
@[simp]
theorem tbLiveModel_label {V : Type*} (G : Digraph V) :
    (tbLiveModel G).label = tbStructLabel := by
  rw [tbLiveModel]

/-- Characterization of `M^{Rtb}, s ⊨ ⟨⟨Γ⟩⟩ F g`. -/
theorem tbReachModel_satState_coalition_eventually_goal_iff {V : Type*} (G : Digraph V) (v_g : V)
    (s : TBState G) (Γ : Set Agent) :
    (tbReachModel G v_g).SatState s (.coalition Γ (.eventually (.state (.atom .goal)))) ↔
      ∃ str : CoalitionStrategy (tbStruct G) Γ,
        ∀ seq ∈ (tbStruct G).PlaysWithStrategy s Γ str,
          ∃ (k : ℕ) (u : TBState G), seq.get? k = some u ∧ u.state.pos = v_g := by
  have h := (tbReachModel G v_g).satState_coalition_eventually_atom_iff s Γ .goal
  change _ ↔ ∃ str : CoalitionStrategy (tbStruct G) Γ,
    ∀ seq ∈ (tbStruct G).PlaysWithStrategy s Γ str,
      ∃ (k : ℕ) (u : TBState G), seq.get? k = some u ∧ .goal ∈ tbReachLabel v_g u at h
  simpa [mem_tbReachLabel_goal] using h

/-- Characterization of `M^{Rtb}, s ⊨ ⟨⟨Γ⟩⟩ G ¬g`. -/
theorem tbReachModel_satState_coalition_globally_neg_goal_iff {V : Type*} (G : Digraph V) (v_g : V)
    (s : TBState G) (Γ : Set Agent) :
    (tbReachModel G v_g).SatState s (.coalition Γ (.globally (.state (.neg (.atom .goal))))) ↔
      ∃ str : CoalitionStrategy (tbStruct G) Γ,
        ∀ seq ∈ (tbStruct G).PlaysWithStrategy s Γ str,
          ∀ (k : ℕ) (u : TBState G), seq.get? k = some u → u.state.pos ≠ v_g := by
  have h := (tbReachModel G v_g).satState_coalition_globally_neg_atom_iff s Γ .goal
  change _ ↔ ∃ str : CoalitionStrategy (tbStruct G) Γ,
    ∀ seq ∈ (tbStruct G).PlaysWithStrategy s Γ str,
      ∀ (k : ℕ) (u : TBState G), seq.get? k = some u → .goal ∉ tbReachLabel v_g u at h
  simpa [mem_tbReachLabel_goal] using h

/-- Characterization of `M^{Rtb}, s ⊨ ⟨⟨Γ⟩⟩ (⊤ U_n (X ⊤))`. -/
theorem tbReachModel_satState_coalition_untilAt_next_top_iff {V : Type*} (G : Digraph V) (v_g : V)
    (s : TBState G) (Γ : Set Agent) (n : ℕ) :
    (tbReachModel G v_g).SatState s
        (.coalition Γ (.untilAt n (.state .top) (.next (.state .top)))) ↔
      ∃ str : CoalitionStrategy (tbStruct G) Γ,
        ∀ seq ∈ (tbStruct G).PlaysWithStrategy s Γ str, (seq.get? (n + 1)).isSome :=
  (tbReachModel G v_g).satState_coalition_untilAt_next_top_iff s Γ n

/-- Characterization of `M^{Rcon}, s ⊨ ⟨⟨Γ⟩⟩ F g`. -/
theorem conReachModel_satState_coalition_eventually_goal_iff {V : Type*} (G : Digraph V) (v_g : V)
    (s : GameState G) (Γ : Set Agent) :
    (conReachModel G v_g).SatState s (.coalition Γ (.eventually (.state (.atom .goal)))) ↔
      ∃ str : CoalitionStrategy (conStruct G) Γ,
        ∀ seq ∈ (conStruct G).PlaysWithStrategy s Γ str,
          ∃ (k : ℕ) (u : GameState G), seq.get? k = some u ∧ u.pos = v_g := by
  have h := (conReachModel G v_g).satState_coalition_eventually_atom_iff s Γ .goal
  change _ ↔ ∃ str : CoalitionStrategy (conStruct G) Γ,
    ∀ seq ∈ (conStruct G).PlaysWithStrategy s Γ str,
      ∃ (k : ℕ) (u : GameState G), seq.get? k = some u ∧ .goal ∈ reachLabel v_g u at h
  simpa [mem_reachLabel_goal] using h

/-- Characterization of `M^{Ltb}, s ⊨ ⟨⟨Γ⟩⟩ (⊤ U_n (X ⊤))`. -/
theorem tbLiveModel_satState_coalition_untilAt_next_top_iff {V : Type*} (G : Digraph V)
    (s : TBState G) (Γ : Set Agent) (n : ℕ) :
    (tbLiveModel G).SatState s
        (.coalition Γ (.untilAt n (.state .top) (.next (.state .top)))) ↔
      ∃ str : CoalitionStrategy (tbStruct G) Γ,
        ∀ seq ∈ (tbStruct G).PlaysWithStrategy s Γ str, (seq.get? (n + 1)).isSome :=
  (tbLiveModel G).satState_coalition_untilAt_next_top_iff s Γ n

/-! ### Turn-based demon-winning theorem and Proposition 3.14 (`prop:tb-demonwinning`) -/

/-- Mutual exclusivity of demon forcing `G ¬p` and runner forcing `F p` in any epistemic game
model. -/
theorem EpistemicGameModel.not_runner_eventually_of_demon_globally {S Act : Type*} {Atom : Type u}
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

/-- Turn-based demon-winning theorem on simple directed graphs (stronger demon-winning form of
Proposition 3.14 `prop:tb-demonwinning`, cited at Section 4, L332):
If `v₀ ≠ v_g` and `(v₀, v_g) ∉ E`, then demon has a positional strategy in `M^{Rtb}(G, v_g)`
enforcing `G ¬g` (preventing runner from ever reaching `v_g`). -/
theorem prop_tb_demon_winning {V : Type*} (G : Digraph V) (v₀ v_g : V)
    (hne : v₀ ≠ v_g) (hnadj : ¬ G.Adj v₀ v_g) :
    (tbReachModel G v_g).SatState ⟨initState G v₀, .runner⟩
      (.coalition {.demon} (.globally (.state (.neg (.atom .goal))))) := by
  classical
  rw [GameModel.satState_coalition_globally_neg_atom_iff]
  simp only [tbReachModel_label, mem_tbReachLabel_goal]
  let dStrat : AgentStrategy (tbStruct G) .demon :=
    { choose := fun t =>
        match t with
        | ⟨_, .runner⟩ => .skip
        | ⟨s, .demon⟩ =>
          if (s.pos, v_g) ∈ s.edges then .edge (s.pos, v_g)
          else if hne_e : ∃ e, e ∈ s.edges then .edge hne_e.choose
          else .skip
      legal := fun t hne_act => by
        cases t with
        | mk s turn =>
          cases turn
          · exact (tbStruct_act_demon_runner_iff G s _).mpr rfl
          · dsimp only
            rw [tbStruct_act_demon_demon_iff]
            split_ifs with hmem hne_e
            · exact ⟨(s.pos, v_g), hmem, rfl⟩
            · exact ⟨hne_e.choose, hne_e.choose_spec, rfl⟩
            · exfalso
              rcases hne_act with ⟨x, hx⟩
              rcases (tbStruct_act_demon_demon_iff G s x).mp hx with ⟨e, he, _⟩
              exact hne_e ⟨e, he⟩ }
  let str : CoalitionStrategy (tbStruct G) {.demon} := fun a ha => by
    cases ha
    exact dStrat
  refine ⟨str, fun seq hseq => ?_⟩
  rcases ((tbStruct G).mem_playsWithStrategy_iff _ _ _ _).mp hseq with ⟨hc, hhead⟩
  rcases ((tbStruct G).isConsistentPlay_iff _ _ _).mp hc with ⟨_, hstep⟩
  have hinv : ∀ (k : ℕ) (t : TBState G), seq.get? k = some t →
      t.state.pos ≠ v_g ∧ (t.turn = .runner → (t.state.pos, v_g) ∉ t.state.edges) := by
    intro k
    induction k with
    | zero =>
      intro t ht
      rw [StateSeq.get?_zero, hhead, Option.some.injEq] at ht
      subst ht
      refine ⟨by simpa using hne, fun _ hmem => ?_⟩
      rw [initState_edges, initState_pos, mem_edgeSet] at hmem
      exact hnadj hmem
    | succ j ih =>
      intro t' ht'
      have hjsome : (seq.get? j).isSome := seq.isSome_of_isSome_le (Nat.le_succ j) (by simp [ht'])
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hjsome
      have ⟨hpos_ne, hno_edge⟩ := ih t ht
      obtain ⟨α, hα, hagree, hst⟩ := hstep j t t' ht ht'
      cases t with
      | mk s turn =>
        cases turn
        · rcases (tbStruct_isLegalProfile_runner_iff G s α).mp hα with ⟨⟨e, he, hr⟩, _⟩
          rw [tbStruct_step_runner_edge G s α hr] at hst
          subst hst
          refine ⟨?_, fun h => by cases h⟩
          intro hgoal
          rw [GameState.moveTo_pos] at hgoal
          have hmem : (s.pos, v_g) ∈ s.edges := by
            rcases (mem_outEdges _ _ _).mp he with ⟨he_s, hfst⟩
            have heq : e = (s.pos, v_g) := Prod.ext hfst hgoal
            rwa [← heq]
          exact hno_edge rfl hmem
        · rcases (tbStruct_isLegalProfile_demon_iff G s α).mp hα with ⟨_, e, he, hd⟩
          have hd_eq : α .demon = dStrat.choose ⟨s, .demon⟩ := hagree .demon rfl
          rw [tbStruct_step_demon_edge G s α hd] at hst
          subst hst
          refine ⟨by simpa using hpos_ne, fun _ hmem => ?_⟩
          rw [GameState.deleteEdge_edges, GameState.deleteEdge_pos, Set.mem_sdiff,
            Set.mem_singleton_iff] at hmem
          have hchoose : dStrat.choose ⟨s, .demon⟩ = .edge (s.pos, v_g) := by
            dsimp only [dStrat]
            simp only [hmem.1, ↓reduceIte]
          rw [hchoose, hd, ActSkip.edge.injEq] at hd_eq
          exact hmem.2 hd_eq.symm
  intro k t ht
  exact (hinv k t ht).1

/-- Proposition 3.14 (`prop:tb-demonwinning`, referenced at Section 4, L332):
If `((V, E), v₀, v_g)` is a reachability sabotage game with `v₀ ≠ v_g` and `(v₀, v_g) ∉ E`, then
`M^{Rtb}, ((E, v₀), r) ⊭ ⟨⟨{r}⟩⟩ F g`. -/
theorem prop_3_14 {V : Type*} (G : Digraph V) (v₀ v_g : V)
    (hne : v₀ ≠ v_g) (hnadj : ¬ G.Adj v₀ v_g) :
    ¬ (tbReachModel G v_g).SatState ⟨initState G v₀, .runner⟩
      (.coalition {.runner} (.eventually (.state (.atom .goal)))) :=
  (tbReachModel G v_g).toPerfectInfo.not_runner_eventually_of_demon_globally
    ⟨initState G v₀, .runner⟩ .goal (prop_tb_demon_winning G v₀ v_g hne hnadj)

end Papers.arxiv_2604_03872
