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

public import Papers.arxiv_2602_10866.PricingAlgorithm

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-Degenerate Air France Schedule Witness and Operational-Delay Trade-Off

Multi-aircraft Air France-style tail-assignment instance under standard Lean axioms instantiating
schedule, preprocessing, delay propagation, SAA, set-partitioning, and bidirectional pricing
(`arXiv:2602.10866v1`, §§2–4, §5.2.2, §5.4 / Result 3, `main.tex:121–874`).
-/

public section
open Finset
namespace Papers.arxiv_2602_10866

/-! ### 1. Multi-Aircraft Air France-Style Schedule and Preprocessed Route Space -/

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

/-- Six-activity, two-aircraft, two-airport schedule (`0` = hub CDG, `1` = outstation): five legs
`{0, 1, 2, 3, 5}`, hub maintenance `4` for aircraft `0`, initial `![0, 1]`, mandatory `(2, 5)`. -/
def airFranceDemoSchedule : ActivitySchedule (Fin 2) (Fin 6) (Fin 2) where
  legs := {0, 1, 2, 3, 5}
  maintenances i := if i = 0 then {4} else ∅
  disjoint_legs_maintenances i := by
    rw [Set.disjoint_left]; rcases fin2_cases i with rfl | rfl <;> intro v hv hm
    · cases (by simpa using hm : v = 4); simp at hv
    · simp at hm
  pairwise_disjoint_maintenances i j hij := by fin_cases i <;> fin_cases j <;> simp_all
  mem_legs_or_maintenances v := by
    fin_cases v <;> first | exact Or.inl (by decide) | exact Or.inr ⟨0, by simp⟩
  depAirport := ![0, 0, 1, 1, 0, 0]; arrAirport := ![1, 1, 0, 0, 0, 0]
  maintenance_airport_eq i m hm := by
    rcases fin2_cases i with rfl | rfl
    · cases (by simpa using hm : m = 4); rfl
    · simp at hm
  schedDep := ![0, 0, 85, 100, 255, 175]; schedArr := ![60, 40, 145, 160, 305, 225]
  schedDep_lt_schedArr v := by fin_cases v <;> norm_num
  minTurnTime _ := 20; minTurnTime_nonneg _ := by norm_num
  schedTurnTime _ := 20; firstActivity := ![0, 1]; mandatoryConns := {(2, 5)}
private lemma mem_demo_legs (v : Fin 6) : v ∈ airFranceDemoSchedule.legs ↔ v ≠ 4 := by
  fin_cases v <;> simp [airFranceDemoSchedule]
private lemma mem_demo_mand {u v : Fin 6} :
    (u, v) ∈ airFranceDemoSchedule.mandatoryConns ↔ u = 2 ∧ v = 5 := by simp [airFranceDemoSchedule]
private lemma mem_demo_maint {i : Fin 2} {m : Fin 6} :
    m ∈ airFranceDemoSchedule.maintenances i ↔ i = 0 ∧ m = 4 := by
  rcases fin2_cases i with rfl | rfl <;> simp [airFranceDemoSchedule]
/-- Mandatory-connection sparsified connection digraph of `airFranceDemoSchedule`. -/
def demoSparsifiedDigraph : Digraph (ConnVertex (Fin 6)) :=
  airFranceDemoSchedule.sparsifyMandatory airFranceDemoSchedule.connectionDigraph
/-- Aircraft-specific preprocessed subdigraphs of `airFranceDemoSchedule`. -/
def demoPreprocessedDigraph (i : Fin 2) : Digraph (ConnVertex (Fin 6)) :=
  airFranceDemoSchedule.aircraftSubdigraph demoSparsifiedDigraph i
private lemma demoSparsified_le :
    demoSparsifiedDigraph ≤ airFranceDemoSchedule.connectionDigraph :=
  airFranceDemoSchedule.sparsifyMandatory_le _
/-- Every aircraft's preprocessed subdigraph in `airFranceDemoSchedule` is directed acyclic. -/
theorem isAcyclic_demoPreprocessedDigraph (i : Fin 2) : (demoPreprocessedDigraph i).IsAcyclic :=
  airFranceDemoSchedule.isAcyclic_aircraftSubdigraph demoSparsified_le i
/-- `ConnVertex.source` is a source vertex of `demoPreprocessedDigraph i`. -/
theorem isSource_demoPreprocessedDigraph_source (i : Fin 2) :
    (demoPreprocessedDigraph i).IsSource .source :=
  airFranceDemoSchedule.isSource_aircraftSubdigraph_source demoSparsified_le i
/-- `ConnVertex.sink` is a sink vertex of `demoPreprocessedDigraph i`. -/
theorem isSink_demoPreprocessedDigraph_sink (i : Fin 2) :
    (demoPreprocessedDigraph i).IsSink .sink :=
  airFranceDemoSchedule.isSink_aircraftSubdigraph_sink demoSparsified_le i
private lemma demo_zero_adj_imp {x y : ConnVertex (Fin 6)}
    (h : (demoPreprocessedDigraph 0).Adj x y) :
    (x = .source ∧ y = .act 0) ∨ (x = .act 0 ∧ (y = .act 2 ∨ y = .act 3)) ∨
      (x = .act 1 ∧ (y = .act 2 ∨ y = .act 3)) ∨ (x = .act 2 ∧ y = .act 5) ∨
      (x = .act 5 ∧ y = .act 4) ∨ (x = .act 3 ∧ y = .act 4) ∨ (x = .act 4 ∧ y = .sink) := by
  rw [demoPreprocessedDigraph, demoSparsifiedDigraph, airFranceDemoSchedule.aircraftSubdigraph_adj,
    airFranceDemoSchedule.sparsifyMandatory_adj] at h
  cases x with
  | source => exact Or.inl ⟨rfl, h.2.2.1.1 rfl⟩
  | sink => exact (airFranceDemoSchedule.not_connectionDigraph_adj_sink _ h.1.1).elim
  | act u => cases y with
    | source => exact (airFranceDemoSchedule.not_connectionDigraph_adj_to_source _ h.1.1).elim
    | sink =>
      have hu4 : u = 4 := by
        by_contra hu; refine h.2.2.2 4 (mem_demo_maint.mpr ⟨rfl, rfl⟩)
          ⟨mt ConnVertex.act_inj.mp hu, ConnVertex.sink_ne_act 4, Or.inr ⟨u, rfl, ?_⟩, Or.inl rfl⟩
        fin_cases u <;> revert hu <;> norm_num [airFranceDemoSchedule]
      exact hu4 ▸ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
    | act v =>
      have hconn := (airFranceDemoSchedule.connectionDigraph_adj_act_act u v).mp h.1.1
      have hmand : u = 2 → v = 5 := fun hu2 ↦ ConnVertex.act_inj.mp
        (h.1.2 2 5 (congrArg ConnVertex.act hu2) (mem_demo_mand.mpr ⟨rfl, rfl⟩))
      simp only [ConnVertex.act_inj, ConnVertex.act_ne_source, ConnVertex.act_ne_sink, false_and,
        and_false, false_or, or_false]
      fin_cases u <;> fin_cases v <;> revert hconn hmand <;> norm_num [airFranceDemoSchedule]
/-- `sparsifyMandatory` strictly shrinks `airFranceDemoSchedule.connectionDigraph`. -/
theorem demoSparsifiedDigraph_strict_lt :
    demoSparsifiedDigraph < airFranceDemoSchedule.connectionDigraph :=
  lt_of_le_not_ge demoSparsified_le fun hle ↦ ConnVertex.sink_ne_act 5
    (((airFranceDemoSchedule.sparsifyMandatory_adj _ _ _).mp
      (hle (airFranceDemoSchedule.connectionDigraph_adj_act_sink 2))).2 2 5 rfl
      (mem_demo_mand.mpr ⟨rfl, rfl⟩))
/-- `aircraftSubdigraph` strictly shrinks `demoSparsifiedDigraph` for every aircraft `i`. -/
theorem demoPreprocessedDigraph_strict_lt (i : Fin 2) :
    demoPreprocessedDigraph i < demoSparsifiedDigraph := by
  refine lt_of_le_not_ge (airFranceDemoSchedule.aircraftSubdigraph_le _ i) fun hle ↦ ?_
  rcases fin2_cases i with rfl | rfl
  · have hsp : demoSparsifiedDigraph.Adj (.act 3) .sink := by
      rw [demoSparsifiedDigraph, airFranceDemoSchedule.sparsifyMandatory_adj]
      exact ⟨airFranceDemoSchedule.connectionDigraph_adj_act_sink 3, fun _ _ hx hm ↦
        by cases ConnVertex.act_inj.mp hx; exact absurd (mem_demo_mand.mp hm).1 (by decide)⟩
    rcases demo_zero_adj_imp (hle hsp) with
      ⟨h, _⟩ | ⟨_, h | h⟩ | ⟨_, h | h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> first
        | exact ConnVertex.act_ne_source _ h | exact ConnVertex.sink_ne_act _ h
        | exact absurd (ConnVertex.act_inj.mp h) (by decide)
  · have hsp : demoSparsifiedDigraph.Adj (.act 3) (.act 4) := by
      rw [demoSparsifiedDigraph, airFranceDemoSchedule.sparsifyMandatory_adj,
        airFranceDemoSchedule.connectionDigraph_adj_act_act]
      exact ⟨by norm_num [airFranceDemoSchedule], fun _ _ hx hm ↦
        by cases ConnVertex.act_inj.mp hx; exact absurd (mem_demo_mand.mp hm).1 (by decide)⟩
    exact (((airFranceDemoSchedule.aircraftSubdigraph_adj _ 1 _ _).mp (hle hsp)).2.1 0
      (by decide) 4 (mem_demo_maint.mpr ⟨rfl, rfl⟩)).2 rfl
private lemma demo_adj {i : Fin 2} {x y : ConnVertex (Fin 6)}
    (hc : airFranceDemoSchedule.connectionDigraph.Adj x y)
    (hm : ∀ u, x = .act u → u = 2 → y = .act 5)
    (hf : (x = .source → y = .act (airFranceDemoSchedule.firstActivity i)) ∧
      (y = .act (airFranceDemoSchedule.firstActivity i) → x = .source))
    (h4 : i = 1 → x ≠ .act 4 ∧ y ≠ .act 4) (hm4 : i = 0 → x ≠ .act 4 → y ≠ .act 4 → ∃ w : Fin 6,
      y = .act w ∧ airFranceDemoSchedule.schedDep w < airFranceDemoSchedule.schedDep 4) :
    (demoPreprocessedDigraph i).Adj x y := by
  rw [demoPreprocessedDigraph, demoSparsifiedDigraph,
    airFranceDemoSchedule.aircraftSubdigraph_adj, airFranceDemoSchedule.sparsifyMandatory_adj]
  refine ⟨⟨hc, fun _ _ hx h ↦ ?_⟩, fun j hj _ h ↦ ?_, hf, fun _ h hc4 ↦ ?_⟩
  · rcases mem_demo_mand.mp h with ⟨rfl, rfl⟩; exact hm 2 hx rfl
  · rcases mem_demo_maint.mp h with ⟨rfl, rfl⟩
    rcases fin2_cases i with rfl | rfl <;> [exact absurd rfl hj; exact h4 rfl]
  · rcases mem_demo_maint.mp h with ⟨hi, rfl⟩; rcases hm4 hi hc4.1 hc4.2.1 with ⟨w, hwe, hw⟩
    rcases hc4.2.2.2 with h0 | ⟨w', hw', _⟩
    · exact ConnVertex.act_ne_sink w (hwe ▸ h0)
    · rw [ConnVertex.act_inj.mp (hwe.symm.trans hw')] at hw; linarith
private lemma mk_adj (i : Fin 2) (u v : Fin 6) (hm : u = 2 → v = 5 := by decide)
    (h4 : i = 1 → u ≠ 4 ∧ v ≠ 4 := by decide) (hf : v ≠ (if i = 0 then 0 else 1) := by decide)
    (hle : i = 0 → v ≠ 4 → airFranceDemoSchedule.schedDep v < airFranceDemoSchedule.schedDep 4 := by
      intros; norm_num [airFranceDemoSchedule])
    (hc : airFranceDemoSchedule.arrAirport u = airFranceDemoSchedule.depAirport v ∧
      airFranceDemoSchedule.schedArr u + airFranceDemoSchedule.minTurnTime v ≤
        airFranceDemoSchedule.schedDep v := by norm_num [airFranceDemoSchedule]) :
    (demoPreprocessedDigraph i).Adj (.act u) (.act v) := by
  rcases fin2_cases i with rfl | rfl <;> exact demo_adj
    ((airFranceDemoSchedule.connectionDigraph_adj_act_act u v).mpr hc)
    (fun _ hx hu ↦ congrArg ConnVertex.act (hm (ConnVertex.act_inj.mp hx ▸ hu)))
    ⟨fun h ↦ (ConnVertex.act_ne_source u h).elim,
      fun h ↦ absurd (ConnVertex.act_inj.mp h) (by simpa [airFranceDemoSchedule] using hf)⟩
    (fun hi ↦ ⟨mt ConnVertex.act_inj.mp (h4 hi).1, mt ConnVertex.act_inj.mp (h4 hi).2⟩)
    (fun hi _ hv4 ↦ ⟨v, rfl, hle hi (mt (congrArg ConnVertex.act) hv4)⟩)
private lemma adj_src0 : (demoPreprocessedDigraph 0).Adj .source (.act 0) :=
  demo_adj (airFranceDemoSchedule.connectionDigraph_adj_source_act 0)
    (fun _ h _ ↦ (ConnVertex.source_ne_act _ h).elim) ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    (fun h ↦ absurd h (by decide)) (fun _ _ _ ↦ ⟨0, rfl, by norm_num [airFranceDemoSchedule]⟩)
private lemma adj_src1 : (demoPreprocessedDigraph 1).Adj .source (.act 1) :=
  demo_adj (airFranceDemoSchedule.connectionDigraph_adj_source_act 1)
    (fun _ h _ ↦ (ConnVertex.source_ne_act _ h).elim) ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    (fun _ ↦ ⟨ConnVertex.source_ne_act 4, mt ConnVertex.act_inj.mp (by decide)⟩)
    (fun h ↦ absurd h (by decide))
private lemma adj_sink (i : Fin 2) (u : Fin 6) (hu2 : u ≠ 2 := by decide)
    (h4 : i = 0 → u = 4 := by decide) (h4' : i = 1 → u ≠ 4 := by decide) :
    (demoPreprocessedDigraph i).Adj (.act u) .sink := by
  rcases fin2_cases i with rfl | rfl
  · cases h4 rfl; exact demo_adj (airFranceDemoSchedule.connectionDigraph_adj_act_sink 4)
      (fun _ hx hu ↦ absurd (ConnVertex.act_inj.mp hx ▸ hu) (by decide))
      ⟨fun h ↦ (ConnVertex.act_ne_source 4 h).elim, fun h ↦ (ConnVertex.sink_ne_act 0 h).elim⟩
      (fun h ↦ absurd h (by decide)) (fun _ h _ ↦ (h rfl).elim)
  · exact demo_adj (airFranceDemoSchedule.connectionDigraph_adj_act_sink u)
      (fun _ hx hu ↦ absurd (ConnVertex.act_inj.mp hx ▸ hu) hu2)
      ⟨fun h ↦ (ConnVertex.act_ne_source u h).elim, fun h ↦ (ConnVertex.sink_ne_act 1 h).elim⟩
      (fun _ ↦ ⟨mt ConnVertex.act_inj.mp (h4' rfl), ConnVertex.sink_ne_act 4⟩)
      (fun h ↦ absurd h (by decide))
private abbrev demoNil (i : Fin 2) :
    TauCeti.ArrowWalk (demoPreprocessedDigraph i).AdjHom .source .source := .nil _
/-- Deterministic operational-cost-optimal fleet routing decision (`0 → 2 → 5 → 4` and `1 → 3`). -/
def demoDetRoutes : ∀ i : Fin 2, AircraftRoute demoPreprocessedDigraph i
  | 0 => ((((((demoNil 0).cons ⟨adj_src0⟩).cons ⟨mk_adj 0 0 2⟩).cons ⟨mk_adj 0 2 5
      (hm := fun _ ↦ rfl)⟩).cons ⟨mk_adj 0 5 4 (hle := fun _ h ↦ (h rfl).elim)⟩).cons
      ⟨adj_sink 0 4⟩)
  | 1 => ((((demoNil 1).cons ⟨adj_src1⟩).cons ⟨mk_adj 1 1 3⟩).cons ⟨adj_sink 1 3⟩)
/-- Stochastic SAA-optimal fleet routing decision (`0 → 3 → 4` and `1 → 2 → 5`). -/
def demoStochRoutes : ∀ i : Fin 2, AircraftRoute demoPreprocessedDigraph i
  | 0 => (((((demoNil 0).cons ⟨adj_src0⟩).cons ⟨mk_adj 0 0 3⟩).cons ⟨mk_adj 0 3 4
      (hle := fun _ h ↦ (h rfl).elim)⟩).cons ⟨adj_sink 0 4⟩)
  | 1 => (((((demoNil 1).cons ⟨adj_src1⟩).cons ⟨mk_adj 1 1 2⟩).cons ⟨mk_adj 1 2 5
      (hm := fun _ ↦ rfl)⟩).cons ⟨adj_sink 1 5⟩)
private lemma demo_visits (i : Fin 2) (v : Fin 6) :
    (routeVisits (demoDetRoutes i) v ↔ (i = 0 ∧ v ∈ ([0, 2, 5, 4] : List (Fin 6))) ∨
      (i = 1 ∧ v ∈ ([1, 3] : List (Fin 6)))) ∧
    (routeVisits (demoStochRoutes i) v ↔ (i = 0 ∧ v ∈ ([0, 3, 4] : List (Fin 6))) ∨
      (i = 1 ∧ v ∈ ([1, 2, 5] : List (Fin 6)))) :=
  ⟨by rcases fin2_cases i with rfl | rfl <;> simp [routeVisits_iff, demoDetRoutes],
   by rcases fin2_cases i with rfl | rfl <;> simp [routeVisits_iff, demoStochRoutes]⟩
private lemma mk_demo_feasible {routes : ∀ i : Fin 2, AircraftRoute demoPreprocessedDigraph i}
    {L0 L1 : List (Fin 6)}
    (hv : ∀ i v, routeVisits (routes i) v ↔ (i = 0 ∧ v ∈ L0) ∨ (i = 1 ∧ v ∈ L1))
    (hpart : ∀ v : Fin 6, (v ∈ L0 ∧ v ∉ L1) ∨ (v ∈ L1 ∧ v ∉ L0)) :
    IsFeasibleDecision demoPreprocessedDigraph routes := by
  rw [isFeasibleDecision_iff]; intro v; rcases hpart v with ⟨h0, h1⟩ | ⟨h1, h0⟩
  · exact ⟨0, (hv 0 v).mpr (.inl ⟨rfl, h0⟩), fun j hj ↦ by
      rcases fin2_cases j with rfl | rfl <;> [rfl; exact absurd ((hv 1 v).mp hj) (by simp [h1])]⟩
  · exact ⟨1, (hv 1 v).mpr (.inr ⟨rfl, h1⟩), fun j hj ↦ by
      rcases fin2_cases j with rfl | rfl <;> [exact absurd ((hv 0 v).mp hj) (by simp [h0]); rfl]⟩
/-- `demoDetRoutes` is a feasible fleet routing decision partitioning all activities in `Fin 6`. -/
theorem isFeasibleDecision_demoDetRoutes :
    IsFeasibleDecision demoPreprocessedDigraph demoDetRoutes :=
  mk_demo_feasible (fun i v ↦ (demo_visits i v).1) (by decide)
/-- `demoStochRoutes` is a feasible fleet routing decision partitioning `Fin 6`. -/
theorem isFeasibleDecision_demoStochRoutes :
    IsFeasibleDecision demoPreprocessedDigraph demoStochRoutes :=
  mk_demo_feasible (fun i v ↦ (demo_visits i v).2) (by decide)
/-- The deterministic and stochastic routing decisions are distinct. -/
theorem demoDetRoutes_ne_demoStochRoutes : demoDetRoutes ≠ demoStochRoutes := fun heq ↦ by
  have h2 := (demo_visits 0 2).1.mpr (.inl ⟨rfl, by decide⟩)
  rw [heq] at h2; exact absurd ((demo_visits 0 2).2.mp h2) (by decide)
/-- Exact route classification for aircraft `0`: `demoPreprocessedDigraph 0` admits precisely two
`source`-to-`sink` routes, namely `demoDetRoutes 0` and `demoStochRoutes 0`. -/
theorem aircraftRoute_demoPreprocessedDigraph_zero_iff
    (r : AircraftRoute demoPreprocessedDigraph 0) :
    r = demoDetRoutes 0 ∨ r = demoStochRoutes 0 := by
  have fin0 (q : TauCeti.ArrowWalk (demoPreprocessedDigraph 0).AdjHom .source (.act 0)) :
      q = (demoNil 0).cons ⟨adj_src0⟩ := by
    cases q with | @cons u _ q' e =>
    have hu : u = .source := by simpa [ConnVertex.act_ne_sink] using demo_zero_adj_imp e.down
    subst hu; cases q' with | nil => rfl | @cons w _ _ e' =>
      exact ((isSource_demoPreprocessedDigraph_source 0).not_adj w e'.down).elim
  have hno1 (q : TauCeti.ArrowWalk (demoPreprocessedDigraph 0).AdjHom .source (.act 1)) : False :=
    by cases q with | @cons _ _ _ e =>
      simpa [ConnVertex.act_ne_sink] using demo_zero_adj_imp e.down
  cases r with | @cons u₁ _ q₁ e₁ =>
  have hu₁ : u₁ = .act 4 := by simpa [ConnVertex.sink_ne_act] using demo_zero_adj_imp e₁.down
  subst hu₁; cases q₁ with | @cons u₂ _ q₂ e₂ =>
  rcases (by simpa [ConnVertex.act_ne_sink] using demo_zero_adj_imp e₂.down :
      u₂ = .act 5 ∨ u₂ = .act 3) with rfl | rfl
  · cases q₂ with | @cons u₃ _ q₃ e₃ =>
    have hu₃ : u₃ = .act 2 := by simpa [ConnVertex.act_ne_sink] using demo_zero_adj_imp e₃.down
    subst hu₃; cases q₃ with | @cons u₄ _ q₄ e₄ =>
    rcases (by simpa [ConnVertex.act_ne_sink] using demo_zero_adj_imp e₄.down :
        u₄ = .act 0 ∨ u₄ = .act 1) with rfl | rfl <;>
      [exact Or.inl (by rw [fin0 q₄]; rfl); exact (hno1 q₄).elim]
  · cases q₂ with | @cons u₃ _ q₃ e₃ =>
    rcases (by simpa [ConnVertex.act_ne_sink] using demo_zero_adj_imp e₃.down :
        u₃ = .act 0 ∨ u₃ = .act 1) with rfl | rfl <;>
      [exact Or.inr (by rw [fin0 q₃]; rfl); exact (hno1 q₃).elim]

/-! ### 2. Two-Piece Convex Delay Cost, Two Scenarios, and Delay Propagation Regimes -/
/-- Two-piece convex piecewise-linear delay cost function (`![0, 10]`, slopes `![2, 6]`). -/
def demoDelayCost : DelayCostFunction where
  numPieces := 2; breakpoints := ![0, 10]; slopes := ![2, 6]; first_breakpoint_zero _ := rfl
  strictMono_breakpoints a b hab := by
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | norm_num
  slopes_pos j := by fin_cases j <;> norm_num
  strictMono_slopes a b hab := by
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | norm_num
/-- Explicit two-hinge formula and affine slope `6` on `[10, +∞)`. -/
theorem demoDelayCost_eval_eq (x : ℝ) :
    demoDelayCost x = 2 * max x 0 + 4 * max (x - 10) 0 ∧
      (10 ≤ x → demoDelayCost x = 20 + (x - 10) * 6) := by
  have hf (y : ℝ) : demoDelayCost y = 2 * max y 0 + 4 * max (y - 10) 0 := by
    simp only [DelayCostFunction.eval_def, DelayCostFunction.prevSlope_def, demoDelayCost,
      Fin.sum_univ_two]; norm_num
  refine ⟨hf x, fun hx ↦ ?_⟩
  have hp := demoDelayCost.eval_on_piece ⟨1, by decide⟩ (by simpa [demoDelayCost] using hx)
    (fun ⟨k, hk_lt⟩ hk ↦ by change 1 < k at hk; change k < 2 at hk_lt; omega)
  have h10 : demoDelayCost (demoDelayCost.breakpoints ⟨1, by decide⟩) = 20 := by
    change demoDelayCost 10 = 20; rw [hf]; norm_num
  rw [hp, h10]; rfl
/-- Intrinsic scenario departure delays (`Fin 6 → Fin 2 → ℝ`). -/
def demoRootDep : Fin 6 → Fin 2 → ℝ | 0, 0 => 15 | 0, 1 => 10 | _, _ => 0
/-- Intrinsic scenario arrival delays (`Fin 6 → Fin 2 → ℝ`), including `-5` on leg `1` (`s = 1`). -/
def demoRootArr : Fin 6 → Fin 2 → ℝ | 0, 0 => 10 | 0, 1 => 5 | 1, 1 => -5 | _, _ => 0
/-- Combined scenario root delays (`ε_{0, 0} = 25`, `ε_{0, 1} = 15`, `ε_{1, 1} = -5`). -/
def demoRootDelay : Fin 6 → Fin 2 → ℝ := scenarioRootDelay demoRootDep demoRootArr
/-- Timestamp propagation along connection `0 → 2` of `airFranceDemoSchedule` in scenario `0`. -/
theorem demo_timestamp_propagation :
    depDelay (airFranceDemoSchedule.schedDep 0 + demoRootDep 0 0)
        (airFranceDemoSchedule.schedDep 0) = 15 ∧
      arrDelay 85 (airFranceDemoSchedule.schedArr 0) = 25 ∧
      depDelay (max (airFranceDemoSchedule.schedDep 2)
          (85 + airFranceDemoSchedule.schedTurnTime 2) + demoRootDep 2 0)
        (airFranceDemoSchedule.schedDep 2) = 20 := by
  have h0 := firstLeg_depDelay_eq airFranceDemoSchedule (v := 0) (rootDep := demoRootDep 0 0) rfl
  have ha := (depArrPropagation_eq (obsDep := 15) (obsArr := 85)
    (schedDep := airFranceDemoSchedule.schedDep 0) (schedArr := airFranceDemoSchedule.schedArr 0)
    (rootArr := demoRootArr 0 0) (by norm_num [airFranceDemoSchedule, demoRootArr])).2
  have h2 := (arrDepPropagation_eq airFranceDemoSchedule (u := 0) (v := 2) (obsArrPrev := 85)
    (prevArrDelay := 25) (obsDep := max (airFranceDemoSchedule.schedDep 2)
      (85 + airFranceDemoSchedule.schedTurnTime 2) + demoRootDep 2 0)
    (rootDep := demoRootDep 2 0) (by norm_num [airFranceDemoSchedule]) rfl).2
  exact ⟨by rw [h0]; rfl, by rw [ha]; norm_num [airFranceDemoSchedule, demoRootArr],
    by rw [h2]; norm_num [airFranceDemoSchedule, demoRootDep]⟩
private lemma demo_arrDelays :
    let hs := isFeasibleDecision_demoStochRoutes; let hd := isFeasibleDecision_demoDetRoutes
    (decisionArrDelay airFranceDemoSchedule demoRootDelay 1 hs 0 = 15 ∧
      decisionArrDelay airFranceDemoSchedule demoRootDelay 1 hs 3 = 0 ∧
      decisionArrDelay airFranceDemoSchedule demoRootDelay 1 hs 1 = -5 ∧
      decisionArrDelay airFranceDemoSchedule demoRootDelay 1 hs 2 = 0) ∧
    (decisionArrDelay airFranceDemoSchedule demoRootDelay 0 hd 0 = 25 ∧
      decisionArrDelay airFranceDemoSchedule demoRootDelay 0 hd 2 = 20 ∧
      decisionArrDelay airFranceDemoSchedule demoRootDelay 0 hd 5 = 10) := by
  have src {r s i v c} (hf : IsFeasibleDecision demoPreprocessedDigraph r)
      (h : (demoPreprocessedDigraph i).Adj .source (.act v))
      (ha : ⟨.source, ⟨.act v, ⟨h⟩⟩⟩ ∈ (r i).arrows) (hc : demoRootDelay v s = c) :=
    (decisionArrDelay_eq_of_source_arrow airFranceDemoSchedule demoRootDelay s
      isAcyclic_demoPreprocessedDigraph hf ha).trans hc
  have act {r s i u v cu cv} (hf : IsFeasibleDecision demoPreprocessedDigraph r)
      (h : (demoPreprocessedDigraph i).Adj (.act u) (.act v))
      (ha : ⟨.act u, ⟨.act v, ⟨h⟩⟩⟩ ∈ (r i).arrows)
      (hu : decisionArrDelay airFranceDemoSchedule demoRootDelay s hf u = cu)
      (hc : demoRootDelay v s + max (cu - airFranceDemoSchedule.slack u v) 0 = cv) :=
    (decisionArrDelay_eq_of_act_arrow airFranceDemoSchedule demoRootDelay s
      isAcyclic_demoPreprocessedDigraph hf ha).trans (by rw [hu, hc])
  have hs0 := src isFeasibleDecision_demoStochRoutes adj_src0 (by simp [demoStochRoutes])
    (s := 1) (c := 15) (by norm_num [demoRootDelay, demoRootDep, demoRootArr])
  have hs1 := src isFeasibleDecision_demoStochRoutes adj_src1 (by simp [demoStochRoutes])
    (s := 1) (c := -5) (by norm_num [demoRootDelay, demoRootDep, demoRootArr])
  have hd0 := src isFeasibleDecision_demoDetRoutes adj_src0 (by simp [demoDetRoutes])
    (s := 0) (c := 25) (by norm_num [demoRootDelay, demoRootDep, demoRootArr])
  have hd2 := act _ (mk_adj 0 0 2) (by simp [demoDetRoutes]) hd0 (cv := 20)
    (by norm_num [airFranceDemoSchedule, demoRootDelay, demoRootDep, demoRootArr])
  refine ⟨⟨hs0, ?_, hs1, ?_⟩, hd0, hd2, ?_⟩ <;>
  · first
    | refine act _ (mk_adj 0 0 3) (by simp [demoStochRoutes]) hs0 ?_
    | refine act _ (mk_adj 1 1 2) (by simp [demoStochRoutes]) hs1 ?_
    | refine act _ (mk_adj 0 2 5 (hm := fun _ ↦ rfl)) (by simp [demoDetRoutes]) hd2 ?_
    norm_num [airFranceDemoSchedule, demoRootDelay, demoRootDep, demoRootArr]
/-- **Slack absorption regime (Figure 1a)**: in scenario `1` under `demoStochRoutes`, leg `0`'s
15-minute delay is absorbed by `slack 0 3 = 20`, and leg `1`'s `-5` arrival is absorbed on `1 → 2`.
-/
theorem demo_slack_absorption_regime :
    let hfeas := isFeasibleDecision_demoStochRoutes
    decisionArrDelay airFranceDemoSchedule demoRootDelay 1 hfeas 0 ≤
        airFranceDemoSchedule.slack 0 3 ∧
      max (decisionArrDelay airFranceDemoSchedule demoRootDelay 1 hfeas 0 -
        airFranceDemoSchedule.slack 0 3) 0 = 0 ∧
      decisionArrDelay airFranceDemoSchedule demoRootDelay 1 hfeas 3 = 0 ∧
      decisionArrDelay airFranceDemoSchedule demoRootDelay 1 hfeas 1 = -5 ∧
      decisionArrDelay airFranceDemoSchedule demoRootDelay 1 hfeas 2 = 0 := by
  dsimp only; obtain ⟨⟨h0, h3, h1, h2⟩, _⟩ := demo_arrDelays
  have hle := h0 ▸ (by norm_num [airFranceDemoSchedule] :
    (15 : ℝ) ≤ airFranceDemoSchedule.slack 0 3)
  exact ⟨hle, propagatedDelay_eq_zero_iff.mpr hle, h3, h1, h2⟩
/-- **Snowballed delay propagation regime (Figure 1b)**: in scenario `0` under `demoDetRoutes`,
leg `0`'s `25`-minute delay cascades `20` minutes into leg `2` and `10` minutes into leg `5`. -/
theorem demo_snowball_propagation_regime :
    let hfeas := isFeasibleDecision_demoDetRoutes
    airFranceDemoSchedule.slack 0 2 <
        decisionArrDelay airFranceDemoSchedule demoRootDelay 0 hfeas 0 ∧
      0 < max (decisionArrDelay airFranceDemoSchedule demoRootDelay 0 hfeas 0 -
        airFranceDemoSchedule.slack 0 2) 0 ∧
      decisionArrDelay airFranceDemoSchedule demoRootDelay 0 hfeas 2 = 20 ∧
      0 < max (decisionArrDelay airFranceDemoSchedule demoRootDelay 0 hfeas 2 -
        airFranceDemoSchedule.slack 2 5) 0 ∧
      decisionArrDelay airFranceDemoSchedule demoRootDelay 0 hfeas 5 = 10 := by
  dsimp only; obtain ⟨_, ⟨h0, h2, h5⟩⟩ := demo_arrDelays
  have h02 := h0 ▸ (by norm_num [airFranceDemoSchedule] : airFranceDemoSchedule.slack 0 2 < 25)
  have h25 := h2 ▸ (by norm_num [airFranceDemoSchedule] : airFranceDemoSchedule.slack 2 5 < 20)
  exact ⟨h02, propagatedDelay_pos_iff.mpr h02, h2, propagatedDelay_pos_iff.mpr h25, h5⟩
/-! ### 3. Operational vs. Stochastic SAA Trade-Off (§5.2.2 & §5.4, Result 3) -/
/-- Leg operational costs: aircraft `0` is cheaper on leg `2` (`10` vs. `25`), `10` elsewhere. -/
def demoLegCost (i : Fin 2) (v : Fin 6) : ℝ := if i = 1 ∧ v = 2 then 25 else 10
/-- Turnaround connection costs: `2` on activity-to-activity transitions, `0` otherwise. -/
def demoConnCost (_ : Fin 2) (x y : ConnVertex (Fin 6)) : ℝ :=
  match x, y with | .act _, .act _ => 2 | _, _ => 0
private lemma demo_arcOpCost_act (i : Fin 2) (u : Fin 6) (y : ConnVertex (Fin 6)) :
    arcOperationalCost airFranceDemoSchedule demoLegCost demoConnCost i (.act u) y =
      (if u = 4 then 0 else demoLegCost i u) + demoConnCost i (.act u) y := by
  by_cases hu : u = 4 <;> simp [mem_demo_legs, hu]
private lemma demo_actLegDelayCost (u : Fin 6) (x : ℝ) :
    actLegDelayCost airFranceDemoSchedule demoDelayCost u x =
      if u = 4 then 0 else 2 * max x 0 + 4 * max (x - 10) 0 := by
  by_cases hu : u = 4
  · subst hu; rw [actLegDelayCost_of_not_mem_legs _ _ ((mem_demo_legs 4).not.mpr (by decide))]; simp
  · rw [actLegDelayCost_of_mem_legs _ _ ((mem_demo_legs u).mpr hu), (demoDelayCost_eval_eq x).1]
    simp [hu]
private lemma demo_routes_costs :
    let op := routeOperationalCost airFranceDemoSchedule demoLegCost demoConnCost
    let dc {i : Fin 2} (r : AircraftRoute demoPreprocessedDigraph i) :=
      routeSAADelayCost airFranceDemoSchedule demoDelayCost demoRootDelay r
    op 0 (demoDetRoutes 0) = 36 ∧ op 1 (demoDetRoutes 1) = 22 ∧
      dc (demoDetRoutes 0) = 140 ∧ dc (demoDetRoutes 1) = 0 ∧
      op 0 (demoStochRoutes 0) = 24 ∧ op 1 (demoStochRoutes 1) = 49 ∧
      dc (demoStochRoutes 0) = 85 ∧ dc (demoStochRoutes 1) = 0 := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
    | (rw [routeOperationalCost_eq_walkOperationalCost _ _ _ (isAcyclic_demoPreprocessedDigraph _)]
       simp only [demoDetRoutes, demoStochRoutes, walkOperationalCost_cons, walkOperationalCost_nil,
         arcOperationalCost_source, demo_arcOpCost_act]; norm_num [demoLegCost, demoConnCost])
    | (rw [routeSAADelayCost_def, Fin.sum_univ_two, Fintype.card_fin]
       simp only [demoDetRoutes, demoStochRoutes, walkScenarioDelayCost_cons,
         walkScenarioDelayCost_nil, vertexScenarioDelayCost_source, vertexScenarioDelayCost_act,
         walkPropDelay_cons, walkPropDelay_nil, arcPropDelay_source, arcPropDelay_act_act,
         demo_actLegDelayCost]
       norm_num [airFranceDemoSchedule, demoRootDelay, demoRootDep, demoRootArr])
/-- **Section 5.4 / Result 3 Trade-Off Theorem**: `demoStochRoutes` incurs strictly higher
operational cost (`58 < 73`) than `demoDetRoutes`, while achieving strictly lower SAA expected
delay cost (`85 < 140`) and strictly lower total SAA cost (`158 < 198`). -/
theorem result3_stochastic_vs_deterministic_tradeoff :
    (∑ i : Fin 2, routeOperationalCost airFranceDemoSchedule demoLegCost demoConnCost i
      (demoDetRoutes i) = 58) ∧
    (∑ i : Fin 2, routeOperationalCost airFranceDemoSchedule demoLegCost demoConnCost i
      (demoStochRoutes i) = 73) ∧
    (∑ i : Fin 2, routeOperationalCost airFranceDemoSchedule demoLegCost demoConnCost i
        (demoDetRoutes i) <
      ∑ i : Fin 2, routeOperationalCost airFranceDemoSchedule demoLegCost demoConnCost i
        (demoStochRoutes i)) ∧
    (∑ i : Fin 2, routeSAADelayCost airFranceDemoSchedule demoDelayCost demoRootDelay
        (demoStochRoutes i) <
      ∑ i : Fin 2, routeSAADelayCost airFranceDemoSchedule demoDelayCost demoRootDelay
        (demoDetRoutes i)) ∧
    decisionTotalSAACost airFranceDemoSchedule demoLegCost demoConnCost demoDelayCost demoRootDelay
        demoStochRoutes = 158 ∧
    decisionTotalSAACost airFranceDemoSchedule demoLegCost demoConnCost demoDelayCost demoRootDelay
        demoDetRoutes = 198 ∧
    decisionTotalSAACost airFranceDemoSchedule demoLegCost demoConnCost demoDelayCost demoRootDelay
        demoStochRoutes <
      decisionTotalSAACost airFranceDemoSchedule demoLegCost demoConnCost demoDelayCost
        demoRootDelay demoDetRoutes := by
  obtain ⟨hdo0, hdo1, hdd0, hdd1, hso0, hso1, hsd0, hsd1⟩ := demo_routes_costs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [decisionTotalSAACost_def, routeTotalCost_def,
    Fin.sum_univ_two, hdo0, hdo1, hdd0, hdd1, hso0, hso1, hsd0, hsd1] <;> norm_num
/-- Binary indicator witness showing `demoStochRoutes` satisfies `IsSetPartitioningMIPFeasible`
over `allRoutesFinset` with `setPartitioningMIPObj = 158`. -/
theorem demoStochRoutes_setPartitioningMIP_witness :
    let Rset := fun i : Fin 2 ↦ allRoutesFinset (isAcyclic_demoPreprocessedDigraph i)
    let y : ∀ i : Fin 2, AircraftRoute demoPreprocessedDigraph i → ℝ := fun i r ↦
      by classical exact if r = demoStochRoutes i then 1 else 0
    IsSetPartitioningMIPFeasible airFranceDemoSchedule Rset y ∧
      setPartitioningMIPObj airFranceDemoSchedule demoLegCost demoConnCost demoDelayCost
        demoRootDelay Rset y = 158 := by
  classical
  dsimp only; obtain ⟨_, _, _, _, hso0, hso1, hsd0, hsd1⟩ := demo_routes_costs
  rw [isSetPartitioningMIPFeasible_def, setPartitioningMIPObj_def]
  refine ⟨⟨fun i r _ ↦ ?_, fun ℓ _ ↦ ?_, fun i ↦ ?_⟩, ?_⟩
  · rw [Optimization.isBinary_iff]; by_cases hr : r = demoStochRoutes i <;> simp [hr]
  · obtain ⟨i₀, hi₀, huniq⟩ := isFeasibleDecision_iff.mp isFeasibleDecision_demoStochRoutes ℓ
    simp_rw [Finset.sum_ite_eq', mem_filter, mem_allRoutesFinset, true_and]
    rw [Finset.sum_eq_single i₀]
    · rw [routeVisits_iff] at hi₀; simp [hi₀]
    · exact fun j _ hj ↦ by simp [show ConnVertex.act ℓ ∉ (demoStochRoutes j).vertices from
        fun h ↦ hj (huniq j (routeVisits_iff.mpr h))]
    · exact fun hmem ↦ (hmem (mem_univ i₀)).elim
  · rw [Finset.sum_ite_eq']; simp [mem_allRoutesFinset]
  · simp_rw [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_allRoutesFinset, ite_true,
      Fin.sum_univ_two, routeTotalCost_def, hso0, hso1, hsd0, hsd1]; norm_num
/-! ### 4. Joint Instantiation of Bidirectional Pricing Bounds and Algorithm 2 -/
/-- Non-zero leg dual multipliers `λ ∈ ℝ^6` (`20` on leg `2`, `5` elsewhere, `0` on `4`). -/
def demoDualLam : Fin 6 → ℝ := ![5, 5, 20, 5, 0, 5]
/-- Non-zero aircraft convexity-constraint dual multipliers `μ ∈ ℝ^2`. -/
def demoDualMu : Fin 2 → ℝ := ![10, 10]
/-- Joint instantiation of Proposition 2 (`prop2_backwardBoundConvex_le`,
`prop2_backwardBoundMin_le`) and Remark 5 (`backwardBound_opCost_delayFn_indep_of_lam`) on
`demoPreprocessedDigraph 0`. -/
theorem demo_prop2_and_remark5 :
    let hG := isAcyclic_demoPreprocessedDigraph 0
    (∃ bc bm : BackwardResource (Fin 2),
      backwardBoundConvex airFranceDemoSchedule demoLegCost demoConnCost demoDelayCost
          demoRootDelay demoDualLam 0 hG .source = some bc ∧
        backwardBoundMin airFranceDemoSchedule demoLegCost demoConnCost demoDelayCost
          demoRootDelay demoDualLam 0 hG .source = some bm ∧ bc ≤ bm ∧
        bc ≤ walkBackwardResource airFranceDemoSchedule demoLegCost demoConnCost demoDelayCost
          demoRootDelay demoDualLam 0 (demoStochRoutes 0) ∧
        bm ≤ walkBackwardResource airFranceDemoSchedule demoLegCost demoConnCost demoDelayCost
          demoRootDelay demoDualLam 0 (demoDetRoutes 0)) ∧
    (backwardBoundConvex airFranceDemoSchedule demoLegCost demoConnCost demoDelayCost
        demoRootDelay demoDualLam 0 hG (.act 3)).map BackwardResource.delayFn =
      (backwardBoundConvex airFranceDemoSchedule demoLegCost demoConnCost demoDelayCost
        demoRootDelay 0 0 hG (.act 3)).map BackwardResource.delayFn := by
  dsimp only; have hG := isAcyclic_demoPreprocessedDigraph 0
  obtain ⟨bc, bm, hbc, hbm, hle, hst⟩ := prop2_backwardBoundConvex_le airFranceDemoSchedule
    demoLegCost demoConnCost demoDelayCost demoRootDelay demoDualLam 0 hG (demoStochRoutes 0)
  obtain ⟨bm', hbm', hdet⟩ := prop2_backwardBoundMin_le airFranceDemoSchedule demoLegCost
    demoConnCost demoDelayCost demoRootDelay demoDualLam 0 hG (demoDetRoutes 0)
  rw [hbm] at hbm'; cases hbm'
  exact ⟨⟨bc, bm, hbc, hbm, hle, hst, hdet⟩, (backwardBound_opCost_delayFn_indep_of_lam
    airFranceDemoSchedule demoLegCost demoConnCost demoDelayCost demoRootDelay demoDualLam 0 0 hG
    (.act 3)).2.2.2⟩
private lemma demo_actLegDual_act (u : Fin 6) :
    actLegDual airFranceDemoSchedule demoDualLam (.act u) =
      if u = 4 then 0 else demoDualLam u := by by_cases hu : u = 4 <;> simp [mem_demo_legs, hu]
/-- Exact Algorithm 2 certification on `demoPreprocessedDigraph 0`: under both `backwardBoundMin`
and `backwardBoundConvex` with duals `(demoDualLam, demoDualMu)`, `runPricingAlgo` returns
`.rStar = some (demoStochRoutes 0)` and `.cStar = ↑(99 : ℝ)`. -/
theorem demo_runPricingAlgo_returns_stochastic_route :
    let hG := isAcyclic_demoPreprocessedDigraph 0
    let resMin := runPricingAlgo airFranceDemoSchedule demoLegCost demoConnCost demoDelayCost
      demoRootDelay demoDualLam 0 hG
      (backwardBoundMin airFranceDemoSchedule demoLegCost demoConnCost
        demoDelayCost demoRootDelay demoDualLam 0 hG)
    let resConv := runPricingAlgo airFranceDemoSchedule demoLegCost demoConnCost demoDelayCost
      demoRootDelay demoDualLam 0 hG
      (backwardBoundConvex airFranceDemoSchedule demoLegCost demoConnCost
        demoDelayCost demoRootDelay demoDualLam 0 hG)
    resMin.rStar = some (demoStochRoutes 0) ∧ resMin.cStar = ↑(99 : ℝ) ∧
      resConv.rStar = some (demoStochRoutes 0) ∧ resConv.cStar = ↑(99 : ℝ) := by
  dsimp only; have hG := isAcyclic_demoPreprocessedDigraph 0
  obtain ⟨hdo0, _, hdd0, _, hso0, _, hsd0, _⟩ := demo_routes_costs
  have hrc {r : AircraftRoute demoPreprocessedDigraph 0} {op dc x : ℝ}
      (hop : routeOperationalCost airFranceDemoSchedule demoLegCost demoConnCost 0 r = op)
      (hdc : routeSAADelayCost airFranceDemoSchedule demoDelayCost demoRootDelay r = dc)
      (hx : op + dc - (r.arrows.map (fun e ↦ actLegDual airFranceDemoSchedule demoDualLam e.1)).sum
        = x) : (walkForwardResource airFranceDemoSchedule demoLegCost demoConnCost demoDelayCost
          demoRootDelay demoDualLam 0 r).reducedCost = x := by
    rw [walkForwardResource_reducedCost_eq, ← routeOperationalCost_eq_walkOperationalCost _ _ _ hG,
      ← routeSAADelayCost_def, hop, hdc]; exact hx
  have ⟨hrc_det, hrc_st⟩ : (walkForwardResource airFranceDemoSchedule demoLegCost demoConnCost
        demoDelayCost demoRootDelay demoDualLam 0 (demoDetRoutes 0)).reducedCost = 146 ∧
      (walkForwardResource airFranceDemoSchedule demoLegCost demoConnCost demoDelayCost
        demoRootDelay demoDualLam 0 (demoStochRoutes 0)).reducedCost = 99 := by
    refine ⟨hrc hdo0 hdd0 ?_, hrc hso0 hsd0 ?_⟩ <;>
    · simp only [demoDetRoutes, demoStochRoutes, TauCeti.ArrowWalk.arrows_cons,
        TauCeti.ArrowWalk.arrows_nil, List.nil_append, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton, actLegDual_source, demo_actLegDual_act]
      norm_num [demoDualLam]
  obtain ⟨rMin, hrMin, hcMin, hoptMin⟩ := runPricingAlgo_optimal_backwardBoundMin
    airFranceDemoSchedule demoLegCost demoConnCost demoDelayCost demoRootDelay demoDualLam 0 hG
    demoDualMu (demoDetRoutes 0)
  obtain ⟨rConv, hrConv, hcConv, hoptConv⟩ := runPricingAlgo_optimal_backwardBoundConvex
    airFranceDemoSchedule demoLegCost demoConnCost demoDelayCost demoRootDelay demoDualLam 0 hG
    demoDualMu (demoDetRoutes 0)
  rcases aircraftRoute_demoPreprocessedDigraph_zero_iff rMin with rfl | rfl
  · have h := hoptMin (demoStochRoutes 0)
    rw [← walkForwardResource_route_reducedCost _ _ _ _ _ _ hG _ (demoDetRoutes 0),
      ← walkForwardResource_route_reducedCost _ _ _ _ _ _ hG _ (demoStochRoutes 0),
      hrc_det, hrc_st] at h; linarith
  · rcases aircraftRoute_demoPreprocessedDigraph_zero_iff rConv with rfl | rfl
    · have h := hoptConv (demoStochRoutes 0)
      rw [← walkForwardResource_route_reducedCost _ _ _ _ _ _ hG _ (demoDetRoutes 0),
        ← walkForwardResource_route_reducedCost _ _ _ _ _ _ hG _ (demoStochRoutes 0),
        hrc_det, hrc_st] at h; linarith
    · exact ⟨hrMin, hcMin.trans (by rw [hrc_st]), hrConv, hcConv.trans (by rw [hrc_st])⟩
end Papers.arxiv_2602_10866
