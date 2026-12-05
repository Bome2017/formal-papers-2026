module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilge Varol, Tınaz Ekim, Kübra Tanınmış,
   "A Benders Decomposition Approach for the k-Defensive Domination Problem", arXiv:2605.17982,
   https://arxiv.org/abs/2605.17982. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17982.Formulation
public import PaperLib.Optimization.IntegerProgramming.Farkas

/-!
# Benders Decomposition Formulation and Farkas Duality

Formalization of Section 3.1 (master problem `MP`, aggregated and disaggregated primal/dual
subproblems `SP`, `DSP`, `DSP_A`, and Farkas LP-duality feasibility cut characterizations) of
Varol, Ekim, and Taninmis, *"A Benders Decomposition Approach for the k-Defensive Domination
Problem"* (`arXiv:2605.17982`), verified under standard Lean axioms.

## Main declarations

- **Master problem & subproblems**: `Papers.«arxiv-2605.17982».IsMPCandidate`,
  `Papers.«arxiv-2605.17982».MasterProblem`, `Papers.«arxiv-2605.17982».IsMPFeasible`,
  `Papers.«arxiv-2605.17982».MasterProblem.IsFeasible`,
  `Papers.«arxiv-2605.17982».MasterProblem.IsValidCut`,
  `Papers.«arxiv-2605.17982».IsAggSPFeasible`,
  `Papers.«arxiv-2605.17982».IsScenarioSPFeasible`.
- **Dual polyhedra & cuts**: `Papers.«arxiv-2605.17982».aggDualPolyhedron`,
  `Papers.«arxiv-2605.17982».aggDualObj`, `Papers.«arxiv-2605.17982».aggDualCut`,
  `Papers.«arxiv-2605.17982».disaggDualPolyhedron`,
  `Papers.«arxiv-2605.17982».disaggDualCone`, `Papers.«arxiv-2605.17982».salient_disaggDualCone`,
  `Papers.«arxiv-2605.17982».disaggDualObj`, `Papers.«arxiv-2605.17982».disaggDualCut`.
- **Farkas duality & optimality**:
  `Papers.«arxiv-2605.17982».isScenarioSPFeasible_iff_forall_disaggDualObj_le_zero`,
  `Papers.«arxiv-2605.17982».isAggSPFeasible_iff_forall_aggDualObj_le_zero`,
  `Papers.«arxiv-2605.17982».aggDualCut_valid`,
  `Papers.«arxiv-2605.17982».disaggDualCut_valid`,
  `Papers.«arxiv-2605.17982».isMPFeasible_iff_forall_disaggDualCut`,
  `Papers.«arxiv-2605.17982».masterProblem_allDisaggCuts_optValue`.

## Source correspondence

- `arXiv:2605.17982`, Section 3.1 (`\label{section:BasicBenders}`): master problem `MP`
  (`\eqref{model:4.6}`–`\eqref{model:4.8}`), primal subproblem `SP`
  (`\eqref{model:4.9}`–`\eqref{model:4.12}`), aggregated dual `DSP`
  (`\eqref{model:4.13}`–`\eqref{model:4.16}`), feasibility cut `(229)`, and disaggregated dual
  `DSP_A` (`\eqref{model:4.21}`–`\eqref{model:4.24}`).
-/

@[expose] public section

namespace Papers.arxiv_2605_17982

open scoped Matrix

/-! ### 1. Master Problem, Subproblems, Duals, and Farkas Duality -/

section BendersFormulation

variable {V : Type*}

private lemma mem_closedNeighborFinset_comm [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (i j : V) :
    i ∈ G.closedNeighborFinset j ↔ j ∈ G.closedNeighborFinset i := by
  simp only [SimpleGraph.mem_closedNeighborFinset]
  exact ⟨fun h ↦ h.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h.symm),
    fun h ↦ h.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h.symm)⟩

private lemma mem_finsetClosedNeighborFinset_of_mem [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A : Finset V} {i j : V} (hj : j ∈ A)
    (hij : i ∈ G.closedNeighborFinset j) : i ∈ G.finsetClosedNeighborFinset A := by
  rw [SimpleGraph.finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset]
  exact Finset.mem_biUnion.mpr ⟨j, hj, hij⟩

/-- Binary `{0, 1}` integrality condition for candidate vectors `x : V → ℝ` of `MP`. -/
def IsMPCandidate (x : V → ℝ) : Prop := ∀ i : V, x i = 0 ∨ x i = 1

lemma isMPCandidate_def (x : V → ℝ) : IsMPCandidate x = (∀ i : V, x i = 0 ∨ x i = 1) := rfl

lemma isMPCandidate_iff {x : V → ℝ} : IsMPCandidate x ↔ ∀ i : V, x i = 0 ∨ x i = 1 := Iff.rfl

lemma isMPCandidate_defenderIndicator [DecidableEq V] (D : Finset V) :
    IsMPCandidate (defenderIndicator D) := defenderIndicator_eq_zero_or_one D

/-- Benders master problem `MP` for graph `graph`, attack size `k`, and cut family `cuts`. -/
@[ext]
structure MasterProblem (V : Type*) where
  /-- The underlying simple graph. -/
  graph : SimpleGraph V
  /-- The number `k` of simultaneously attacked vertices. -/
  k : ℕ
  /-- The collection of feasibility-cut regions enforced in the master problem. -/
  cuts : Set (Set (V → ℝ))

/-- Exact feasibility predicate for `MP`: binary indicator of a `k`-defensive dominating set. -/
def IsMPFeasible [DecidableEq V] (G : SimpleGraph V) (k : ℕ) (x : V → ℝ) : Prop :=
  IsMPCandidate x ∧
    ∃ D : Finset V, x = defenderIndicator D ∧ G.IsKDefensiveDominatingSet k (D : Set V)

lemma isMPFeasible_def [DecidableEq V] (G : SimpleGraph V) (k : ℕ) (x : V → ℝ) :
    IsMPFeasible G k x = (IsMPCandidate x ∧
      ∃ D : Finset V, x = defenderIndicator D ∧ G.IsKDefensiveDominatingSet k (D : Set V)) := rfl

lemma isMPFeasible_iff [DecidableEq V] {G : SimpleGraph V} {k : ℕ} {x : V → ℝ} :
    IsMPFeasible G k x ↔ IsMPCandidate x ∧
      ∃ D : Finset V, x = defenderIndicator D ∧ G.IsKDefensiveDominatingSet k (D : Set V) := Iff.rfl

@[simp] lemma isMPFeasible_defenderIndicator_iff [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (D : Finset V) :
    IsMPFeasible G k (defenderIndicator D) ↔ G.IsKDefensiveDominatingSet k (D : Set V) :=
  ⟨fun ⟨_, _, hEq, hD'⟩ ↦ defenderIndicator_injective hEq ▸ hD',
    fun hD ↦ ⟨isMPCandidate_defenderIndicator D, D, rfl, hD⟩⟩

/-- Exact equivalence between `IsMPFeasible G k x` and existence of an integral `(kDD)` assignment
`y` for `x`. -/
theorem isMPFeasible_iff_exists_isKDDFeasible [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) (x : V → ℝ) : IsMPFeasible G k x ↔ ∃ y, IsKDDFeasible G k x y := by
  rw [isKDDFeasible_iff_exists_isKDefensiveDominatingSet]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨D, hEq, hD⟩ ↦ ⟨hEq ▸ isMPCandidate_defenderIndicator D, D, hEq, hD⟩⟩

/-- Exact equivalence between `IsMPFeasible G k x` and existence of a continuous relaxed `(kDD)`
assignment `y` for `x`. -/
theorem isMPFeasible_iff_exists_isKDDRelaxedFeasible [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (x : V → ℝ) :
    IsMPFeasible G k x ↔ ∃ y, IsKDDRelaxedFeasible G k x y := by
  rw [isKDDRelaxedFeasible_iff_exists_isKDDFeasible, isMPFeasible_iff_exists_isKDDFeasible]

namespace MasterProblem

/-- Feasibility of `x` in master problem `mp`: `x` is binary and satisfies all cuts in `mp.cuts`. -/
def IsFeasible (mp : MasterProblem V) (x : V → ℝ) : Prop := IsMPCandidate x ∧ ∀ C ∈ mp.cuts, x ∈ C

lemma isFeasible_def (mp : MasterProblem V) (x : V → ℝ) :
    mp.IsFeasible x = (IsMPCandidate x ∧ ∀ C ∈ mp.cuts, x ∈ C) := rfl

lemma isFeasible_iff {mp : MasterProblem V} {x : V → ℝ} :
    mp.IsFeasible x ↔ IsMPCandidate x ∧ ∀ C ∈ mp.cuts, x ∈ C := Iff.rfl

/-- A cut region `C` is valid for `mp` if every `k`-defensive dominating indicator lies in `C`. -/
def IsValidCut [DecidableEq V] (mp : MasterProblem V) (C : Set (V → ℝ)) : Prop :=
  ∀ x : V → ℝ, IsMPFeasible mp.graph mp.k x → x ∈ C

lemma isValidCut_def [DecidableEq V] (mp : MasterProblem V) (C : Set (V → ℝ)) :
    mp.IsValidCut C = (∀ x : V → ℝ, IsMPFeasible mp.graph mp.k x → x ∈ C) := rfl

/-- Any valid-cut master problem `mp` relaxes exact feasibility: every exact `MP` solution is
feasible for `mp`. -/
theorem isMPFeasible_imp_isFeasible_of_valid [DecidableEq V] (mp : MasterProblem V)
    (hvalid : ∀ C ∈ mp.cuts, mp.IsValidCut C) {x : V → ℝ} (hx : IsMPFeasible mp.graph mp.k x) :
    mp.IsFeasible x := ⟨hx.1, fun C hC ↦ hvalid C hC x hx⟩

/-- When all cuts in `mp.cuts` are valid, the infimum objective of `mp` lower-bounds
`G.kDefDomNumber k`. -/
theorem optValue_le_kDefDomNumber_of_valid [Fintype V] [DecidableEq V] (mp : MasterProblem V)
    (hvalid : ∀ C ∈ mp.cuts, mp.IsValidCut C) :
    sInf { obj : ℝ | ∃ x, mp.IsFeasible x ∧ kddObjective x = obj } ≤
      (mp.graph.kDefDomNumber mp.k : ℝ) := by
  obtain ⟨D, hD, hcard⟩ := mp.graph.exists_isKDefensiveDominatingSet_card_eq_kDefDomNumber mp.k
  refine csInf_le ⟨0, fun _ ⟨x, hxf, hobj⟩ ↦ hobj ▸ Finset.sum_nonneg fun i _ ↦ ?_⟩
    ⟨defenderIndicator D, isMPFeasible_imp_isFeasible_of_valid mp hvalid
      ((isMPFeasible_defenderIndicator_iff mp.graph mp.k D).mpr hD),
      by rw [kddObjective_defenderIndicator, hcard]⟩
  rcases hxf.1 i with h0 | h1 <;> [exact h0.symm.le; exact h1 ▸ zero_le_one]

/-- Whenever `mp.IsFeasible` characterizes exact `IsMPFeasible`, the infimum objective of `mp`
equals `G.kDefDomNumber k`. -/
theorem optValue_eq_kDefDomNumber_of_iff [Fintype V] [DecidableEq V] (mp : MasterProblem V)
    (heq : ∀ x, mp.IsFeasible x ↔ IsMPFeasible mp.graph mp.k x) :
    sInf { obj : ℝ | ∃ x, mp.IsFeasible x ∧ kddObjective x = obj } =
      (mp.graph.kDefDomNumber mp.k : ℝ) := by
  have hset : { obj : ℝ | ∃ x, mp.IsFeasible x ∧ kddObjective x = obj } =
      { obj : ℝ | ∃ x y, IsKDDFeasible mp.graph mp.k x y ∧ kddObjective x = obj } := by
    ext obj; simp only [Set.mem_ofPred_eq, heq, isMPFeasible_iff_exists_isKDDFeasible]
    exact ⟨fun ⟨x, ⟨y, hy⟩, h⟩ ↦ ⟨x, y, hy, h⟩, fun ⟨x, y, hy, h⟩ ↦ ⟨x, ⟨y, hy⟩, h⟩⟩
  rw [hset, kddOptValue_eq_kDefDomNumber]

end MasterProblem

/-- Feasibility predicate for the aggregated Benders subproblem `SP(x₀)`. -/
def IsAggSPFeasible [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (x₀ : V → ℝ) : Prop :=
  ∃ y : Finset V → V → V → ℝ,
    (∀ A ∈ allKAttacks V k, ∀ j ∈ A, ∑ i ∈ G.closedNeighborFinset j, y A i j = 1) ∧
    (∀ A ∈ allKAttacks V k, ∀ i ∈ G.finsetClosedNeighborFinset A,
      ∑ j ∈ A ∩ G.closedNeighborFinset i, y A i j ≤ x₀ i) ∧
    (∀ A ∈ allKAttacks V k, ∀ i : V, ∀ j ∈ A, 0 ≤ y A i j)

lemma isAggSPFeasible_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) (x₀ : V → ℝ) :
    IsAggSPFeasible G k x₀ = (∃ y : Finset V → V → V → ℝ,
      (∀ A ∈ allKAttacks V k, ∀ j ∈ A, ∑ i ∈ G.closedNeighborFinset j, y A i j = 1) ∧
      (∀ A ∈ allKAttacks V k, ∀ i ∈ G.finsetClosedNeighborFinset A,
        ∑ j ∈ A ∩ G.closedNeighborFinset i, y A i j ≤ x₀ i) ∧
      (∀ A ∈ allKAttacks V k, ∀ i : V, ∀ j ∈ A, 0 ≤ y A i j)) := rfl

lemma isAggSPFeasible_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ} {x₀ : V → ℝ} :
    IsAggSPFeasible G k x₀ ↔ ∃ y : Finset V → V → V → ℝ,
      (∀ A ∈ allKAttacks V k, ∀ j ∈ A, ∑ i ∈ G.closedNeighborFinset j, y A i j = 1) ∧
      (∀ A ∈ allKAttacks V k, ∀ i ∈ G.finsetClosedNeighborFinset A,
        ∑ j ∈ A ∩ G.closedNeighborFinset i, y A i j ≤ x₀ i) ∧
      (∀ A ∈ allKAttacks V k, ∀ i : V, ∀ j ∈ A, 0 ≤ y A i j) := Iff.rfl

/-- For a binary candidate `x₀`, `SP(x₀)` is feasible iff `x₀` extends to a `y`-relaxed `(kDD)`
solution. -/
theorem isAggSPFeasible_iff_exists_isKDDRelaxedFeasible [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} {x₀ : V → ℝ} (hx : IsMPCandidate x₀) :
    IsAggSPFeasible G k x₀ ↔ ∃ y, IsKDDRelaxedFeasible G k x₀ y :=
  ⟨fun ⟨y, h1, h2, h3⟩ ↦ ⟨y, h1, h2, hx, h3⟩, fun ⟨y, h1, h2, _, h3⟩ ↦ ⟨y, h1, h2, h3⟩⟩

/-- For `x₀ = defenderIndicator D`, `SP(x₀)` is feasible iff `D` is a `k`-defensive dominating set
of `G`. -/
theorem isAggSPFeasible_defenderIndicator_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) (D : Finset V) :
    IsAggSPFeasible G k (defenderIndicator D) ↔ G.IsKDefensiveDominatingSet k (D : Set V) := by
  rw [isAggSPFeasible_iff_exists_isKDDRelaxedFeasible (isMPCandidate_defenderIndicator D),
    isKDDRelaxedFeasible_defenderIndicator_iff]

/-- Decomposition of exact master feasibility into binary integrality `IsMPCandidate` and
subproblem feasibility `IsAggSPFeasible`. -/
theorem isMPFeasible_iff_isMPCandidate_and_isAggSPFeasible [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (x : V → ℝ) :
    IsMPFeasible G k x ↔ IsMPCandidate x ∧ IsAggSPFeasible G k x :=
  ⟨fun h ↦ ⟨h.1, (isAggSPFeasible_iff_exists_isKDDRelaxedFeasible h.1).mpr
      ((isMPFeasible_iff_exists_isKDDRelaxedFeasible G k x).mp h)⟩,
    fun ⟨hx, hsp⟩ ↦ (isMPFeasible_iff_exists_isKDDRelaxedFeasible G k x).mpr
      ((isAggSPFeasible_iff_exists_isKDDRelaxedFeasible hx).mp hsp)⟩

/-- Feasible cone of the aggregated Benders dual subproblem `DSP(x₀)`. -/
def aggDualPolyhedron [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    Set ((Finset V → V → ℝ) × (Finset V → V → ℝ)) :=
  { p | (∀ A ∈ allKAttacks V k, ∀ j ∈ A, ∀ i ∈ G.closedNeighborFinset j, p.1 A j + p.2 A i ≤ 0) ∧
        (∀ A ∈ allKAttacks V k, ∀ i ∈ G.finsetClosedNeighborFinset A, p.2 A i ≤ 0) }

lemma aggDualPolyhedron_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    aggDualPolyhedron G k = { p |
      (∀ A ∈ allKAttacks V k, ∀ j ∈ A, ∀ i ∈ G.closedNeighborFinset j, p.1 A j + p.2 A i ≤ 0) ∧
      (∀ A ∈ allKAttacks V k, ∀ i ∈ G.finsetClosedNeighborFinset A, p.2 A i ≤ 0) } := rfl

@[simp, grind =] lemma mem_aggDualPolyhedron_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} {p : (Finset V → V → ℝ) × (Finset V → V → ℝ)} : p ∈ aggDualPolyhedron G k ↔
      (∀ A ∈ allKAttacks V k, ∀ j ∈ A, ∀ i ∈ G.closedNeighborFinset j, p.1 A j + p.2 A i ≤ 0) ∧
      (∀ A ∈ allKAttacks V k, ∀ i ∈ G.finsetClosedNeighborFinset A, p.2 A i ≤ 0) := Iff.rfl

/-- Convexity of the aggregated dual feasible region `aggDualPolyhedron G k`. -/
theorem convex_aggDualPolyhedron [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    Convex ℝ (aggDualPolyhedron G k) := by
  rintro ⟨α₁, β₁⟩ ⟨h11, h12⟩ ⟨α₂, β₂⟩ ⟨h21, h22⟩ a b _ _ _
  exact ⟨fun A hA j hj i hij ↦ by dsimp; nlinarith [h11 A hA j hj i hij, h21 A hA j hj i hij],
    fun A hA i hi ↦ by dsimp; nlinarith [h12 A hA i hi, h22 A hA i hi]⟩

/-- Objective function of `DSP(x₀)`. -/
noncomputable def aggDualObj [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) (x₀ : V → ℝ)
    (α β : Finset V → V → ℝ) : ℝ :=
  (∑ A ∈ allKAttacks V k, ∑ j ∈ A, α A j) +
    ∑ A ∈ allKAttacks V k, ∑ i ∈ G.finsetClosedNeighborFinset A, β A i * x₀ i

lemma aggDualObj_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) (x₀ : V → ℝ)
    (α β : Finset V → V → ℝ) : aggDualObj G k x₀ α β =
      (∑ A ∈ allKAttacks V k, ∑ j ∈ A, α A j) +
        ∑ A ∈ allKAttacks V k, ∑ i ∈ G.finsetClosedNeighborFinset A, β A i * x₀ i := rfl

@[simp, grind =] lemma aggDualObj_apply [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (x₀ : V → ℝ) (α β : Finset V → V → ℝ) : aggDualObj G k x₀ α β =
      (∑ A ∈ allKAttacks V k, ∑ j ∈ A, α A j) +
        ∑ A ∈ allKAttacks V k, ∑ i ∈ G.finsetClosedNeighborFinset A, β A i * x₀ i := rfl

/-- Aggregated Benders feasibility cut region `{ x | aggDualObj G k x α β ≤ 0 }`. -/
def aggDualCut [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (α β : Finset V → V → ℝ) : Set (V → ℝ) := { x | aggDualObj G k x α β ≤ 0 }

lemma aggDualCut_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (α β : Finset V → V → ℝ) : aggDualCut G k α β = { x | aggDualObj G k x α β ≤ 0 } := rfl

@[simp, grind =] lemma mem_aggDualCut_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {α β : Finset V → V → ℝ} {x : V → ℝ} :
    x ∈ aggDualCut G k α β ↔ aggDualObj G k x α β ≤ 0 := Iff.rfl

/-- Feasibility predicate for the single-scenario primal subproblem `SP_A(x₀)`. -/
def IsScenarioSPFeasible [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A : Finset V)
    (x₀ : V → ℝ) : Prop :=
  ∃ y : V → V → ℝ,
    (∀ j ∈ A, ∑ i ∈ G.closedNeighborFinset j, y i j = 1) ∧
    (∀ i ∈ G.finsetClosedNeighborFinset A, ∑ j ∈ A ∩ G.closedNeighborFinset i, y i j ≤ x₀ i) ∧
    (∀ i : V, ∀ j ∈ A, 0 ≤ y i j)

lemma isScenarioSPFeasible_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A : Finset V)
    (x₀ : V → ℝ) : IsScenarioSPFeasible G A x₀ = (∃ y : V → V → ℝ,
      (∀ j ∈ A, ∑ i ∈ G.closedNeighborFinset j, y i j = 1) ∧
      (∀ i ∈ G.finsetClosedNeighborFinset A, ∑ j ∈ A ∩ G.closedNeighborFinset i, y i j ≤ x₀ i) ∧
      (∀ i : V, ∀ j ∈ A, 0 ≤ y i j)) := rfl

lemma isScenarioSPFeasible_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A : Finset V}
    {x₀ : V → ℝ} : IsScenarioSPFeasible G A x₀ ↔ ∃ y : V → V → ℝ,
      (∀ j ∈ A, ∑ i ∈ G.closedNeighborFinset j, y i j = 1) ∧
      (∀ i ∈ G.finsetClosedNeighborFinset A, ∑ j ∈ A ∩ G.closedNeighborFinset i, y i j ≤ x₀ i) ∧
      (∀ i : V, ∀ j ∈ A, 0 ≤ y i j) := Iff.rfl

/-- Scenario-wise decomposition of `SP(x₀)`: `IsAggSPFeasible G k x₀` holds iff `SP_A(x₀)` is
feasible for every `k`-attack `A`. -/
theorem isAggSPFeasible_iff_forall_isScenarioSPFeasible [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (x₀ : V → ℝ) :
    IsAggSPFeasible G k x₀ ↔ ∀ A ∈ allKAttacks V k, IsScenarioSPFeasible G A x₀ := by
  classical
  refine ⟨fun ⟨y, hcov, hcap, hy0⟩ A hA ↦ ⟨y A, hcov A hA, hcap A hA, hy0 A hA⟩, fun h ↦ ?_⟩
  choose yA hyA using (fun A : ↥(allKAttacks V k) ↦ h A.1 A.2)
  exact ⟨fun A ↦ if hA : A ∈ allKAttacks V k then yA ⟨A, hA⟩ else 0,
    fun A hA j hj ↦ by simpa [hA] using (hyA ⟨A, hA⟩).1 j hj,
    fun A hA i hi ↦ by simpa [hA] using (hyA ⟨A, hA⟩).2.1 i hi,
    fun A hA i j hj ↦ by simpa [hA] using (hyA ⟨A, hA⟩).2.2 i j hj⟩

private abbrev BipartiteAdjEdge [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (L R : Finset V) : Type _ :=
  { p : ↥L × ↥R // p.1.1 ∈ G.closedNeighborFinset p.2.1 }

private lemma sum_filter_adjEdge_snd [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (L R : Finset V) (j : ↥R) (f : V → ℝ) :
    ∑ i ∈ (G.closedNeighborFinset j.1).filter (· ∈ L), f i =
      ∑ e ∈ Finset.univ.filter (fun e : BipartiteAdjEdge G L R ↦ e.1.2 = j), f e.1.1.1 :=
  Finset.sum_bij' (fun i hi ↦ ⟨(⟨i, (Finset.mem_filter.mp hi).2⟩, j), (Finset.mem_filter.mp hi).1⟩)
    (fun e _ ↦ e.1.1.1) (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    (fun e he ↦ Finset.mem_filter.mpr ⟨by simpa only [(Finset.mem_filter.mp he).2] using e.2,
      e.1.1.2⟩) (fun _ _ ↦ rfl)
    (fun _ he ↦ Subtype.ext (Prod.ext rfl (Finset.mem_filter.mp he).2.symm)) fun _ _ ↦ rfl

private lemma sum_filter_adjEdge_fst [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (L R : Finset V) (i : ↥L) (g : V → ℝ) :
    ∑ j ∈ R ∩ G.closedNeighborFinset i.1, g j =
      ∑ e ∈ Finset.univ.filter (fun e : BipartiteAdjEdge G L R ↦ e.1.1 = i), g e.1.2.1 :=
  Finset.sum_bij' (fun j hj ↦ ⟨(i, ⟨j, (Finset.mem_inter.mp hj).1⟩),
      (mem_closedNeighborFinset_comm G i.1 j).mpr (Finset.mem_inter.mp hj).2⟩)
    (fun e _ ↦ e.1.2.1) (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    (fun e he ↦ Finset.mem_inter.mpr ⟨e.1.2.2, (mem_closedNeighborFinset_comm G i.1 e.1.2.1).mp
      (by simpa only [(Finset.mem_filter.mp he).2] using e.2)⟩) (fun _ _ ↦ rfl)
    (fun _ he ↦ Subtype.ext (Prod.ext (Finset.mem_filter.mp he).2.symm rfl)) fun _ _ ↦ rfl

private lemma sum_closedNeighbor_eq_filter_adjEdge [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) (j : ↥A) (f : V → ℝ) :
    ∑ i ∈ G.closedNeighborFinset j.1, f i =
      ∑ e ∈ Finset.univ.filter (fun e : BipartiteAdjEdge G (G.finsetClosedNeighborFinset A) A ↦
        e.1.2 = j), f e.1.1.1 := by
  rw [← sum_filter_adjEdge_snd, Finset.filter_eq_self.mpr fun i hi ↦
    mem_finsetClosedNeighborFinset_of_mem j.2 hi]

/-- For `x₀ = defenderIndicator D`, `SP_A(x₀)` is feasible iff `scenarioMatchingPolyhedron G D A`
is nonempty. -/
theorem isScenarioSPFeasible_defenderIndicator_iff_nonempty [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D A : Finset V) :
    IsScenarioSPFeasible G A (defenderIndicator D) ↔
      (scenarioMatchingPolyhedron G D A).Nonempty := by
  constructor
  · rintro ⟨y, hcov, hcap, hy0⟩
    have hy_zero : ∀ i ∉ D, ∀ j ∈ A, i ∈ G.closedNeighborFinset j → y i j = 0 := fun i hD j hj h ↦
      le_antisymm ((Finset.single_le_sum (fun j' hj' ↦ hy0 i j' (Finset.mem_inter.mp hj').1)
        (Finset.mem_inter.mpr ⟨hj, (mem_closedNeighborFinset_comm G i j).mp h⟩)).trans
        (by have hc := hcap i (mem_finsetClosedNeighborFinset_of_mem hj h)
            rwa [defenderIndicator_of_notMem hD] at hc)) (hy0 i j hj)
    refine ⟨fun e ↦ y e.1.1.1 e.1.2.1, (mem_scenarioMatchingPolyhedron_iff).mpr
      ⟨fun e ↦ hy0 _ _ e.1.2.2, fun j ↦ ?_, fun i ↦ ?_⟩⟩
    · rw [← hcov j.1 j.2, show ∑ i ∈ G.closedNeighborFinset j.1, y i j.1 =
          ∑ i ∈ (G.closedNeighborFinset j.1).filter (· ∈ D), y i j.1 by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun i hi ↦ by
          by_cases hiD : i ∈ D <;> [simp [hiD]; simp [hiD, hy_zero i hiD j.1 j.2 hi]],
        sum_filter_adjEdge_snd G D A j (fun i ↦ y i j.1)]
      exact Finset.sum_congr rfl fun _ he ↦ by rw [(Finset.mem_filter.mp he).2]
    · by_cases hiN : i.1 ∈ G.finsetClosedNeighborFinset A
      · have hle := hcap i.1 hiN; rw [defenderIndicator_of_mem i.2] at hle
        rw [show ∑ e ∈ Finset.univ.filter (fun e : AttackDefenderEdge G D A ↦ e.1.1 = i),
              y e.1.1.1 e.1.2.1 =
            ∑ j ∈ A ∩ G.closedNeighborFinset i.1, y i.1 j from
          (Finset.sum_congr rfl fun _ he ↦ by rw [(Finset.mem_filter.mp he).2]).trans
            (sum_filter_adjEdge_fst G D A i (fun j ↦ y i.1 j)).symm]
        exact hle
      · rw [Finset.filter_eq_empty_iff.mpr fun e _ heq ↦ hiN (by
          have heq' : e.1.1 = i := heq; subst heq'
          exact mem_finsetClosedNeighborFinset_of_mem e.1.2.2 e.2), Finset.sum_empty]
        exact zero_le_one
  · rintro ⟨z, hz⟩; rw [mem_scenarioMatchingPolyhedron_iff] at hz
    let y : V → V → ℝ := fun i j ↦
      if hi : i ∈ D then if hj : j ∈ A then if hij : i ∈ G.closedNeighborFinset j then
        z ⟨(⟨i, hi⟩, ⟨j, hj⟩), hij⟩ else 0 else 0 else 0
    refine ⟨y, fun j hj ↦ ?_, fun i _ ↦ ?_, fun i j hj ↦ ?_⟩
    · rw [← hz.2.1 ⟨j, hj⟩, show ∑ i ∈ G.closedNeighborFinset j, y i j =
          ∑ i ∈ (G.closedNeighborFinset j).filter (· ∈ D), y i j by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun i _ ↦ by by_cases hiD : i ∈ D <;> simp [y, hiD],
        sum_filter_adjEdge_snd G D A ⟨j, hj⟩ (fun i ↦ y i j)]
      exact Finset.sum_congr rfl fun e he ↦ by
        have hEq := (Finset.mem_filter.mp he).2
        simp only [y, e.1.1.2, hj, show e.1.1.1 ∈ G.closedNeighborFinset j from by
          simpa only [hEq] using e.2, ↓reduceDIte]
        exact congrArg z (Subtype.ext (Prod.ext rfl hEq.symm))
    · by_cases hiD : i ∈ D
      · rw [defenderIndicator_of_mem hiD, sum_filter_adjEdge_fst G D A ⟨i, hiD⟩ (fun j ↦ y i j),
          show ∑ e ∈ Finset.univ.filter (fun e : AttackDefenderEdge G D A ↦ e.1.1 = ⟨i, hiD⟩),
              y i e.1.2.1 =
            ∑ e ∈ Finset.univ.filter (fun e : AttackDefenderEdge G D A ↦ e.1.1 = ⟨i, hiD⟩),
              z e from Finset.sum_congr rfl fun e he ↦ by
            have hEq := (Finset.mem_filter.mp he).2
            simp only [y, hiD, e.1.2.2, show i ∈ G.closedNeighborFinset e.1.2.1 from by
              simpa only [hEq] using e.2, ↓reduceDIte]
            exact congrArg z (Subtype.ext (Prod.ext hEq.symm rfl))]
        exact hz.2.2 ⟨i, hiD⟩
      · rw [defenderIndicator_of_notMem hiD]
        exact (Finset.sum_eq_zero fun j _ ↦ by simp [y, hiD]).le
    · by_cases hiD : i ∈ D <;> by_cases hij : i ∈ G.closedNeighborFinset j <;>
        simp only [y, hiD, hj, hij, ↓reduceDIte] <;> [exact hz.1 _; exact le_rfl; exact le_rfl;
          exact le_rfl]

/-- For `x₀ = defenderIndicator D`, `SP_A(x₀)` is feasible iff `D` defends `A` in `G`. -/
theorem isScenarioSPFeasible_defenderIndicator_iff_defends [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D A : Finset V) :
    IsScenarioSPFeasible G A (defenderIndicator D) ↔ G.Defends (D : Set V) (A : Set V) := by
  rw [isScenarioSPFeasible_defenderIndicator_iff_nonempty,
    scenarioMatchingPolyhedron_nonempty_iff_defends]

/-- Feasible cone of the disaggregated dual subproblem `DSP_A(x₀)`. -/
def disaggDualPolyhedron [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A : Finset V) :
    Set ((↥A → ℝ) × (↥(G.finsetClosedNeighborFinset A) → ℝ)) :=
  { p | (∀ (j : ↥A) (i : ↥(G.finsetClosedNeighborFinset A)),
          i.1 ∈ G.closedNeighborFinset j.1 → p.1 j + p.2 i ≤ 0) ∧
        (∀ i : ↥(G.finsetClosedNeighborFinset A), p.2 i ≤ 0) }

lemma disaggDualPolyhedron_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A : Finset V) :
    disaggDualPolyhedron G A = { p |
      (∀ (j : ↥A) (i : ↥(G.finsetClosedNeighborFinset A)),
        i.1 ∈ G.closedNeighborFinset j.1 → p.1 j + p.2 i ≤ 0) ∧
      (∀ i : ↥(G.finsetClosedNeighborFinset A), p.2 i ≤ 0) } := rfl

@[simp, grind =] lemma mem_disaggDualPolyhedron_iff [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A : Finset V} {p : (↥A → ℝ) × (↥(G.finsetClosedNeighborFinset A) → ℝ)} :
    p ∈ disaggDualPolyhedron G A ↔
      (∀ (j : ↥A) (i : ↥(G.finsetClosedNeighborFinset A)),
        i.1 ∈ G.closedNeighborFinset j.1 → p.1 j + p.2 i ≤ 0) ∧
      (∀ i : ↥(G.finsetClosedNeighborFinset A), p.2 i ≤ 0) := Iff.rfl

lemma add_mem_disaggDualPolyhedron [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A : Finset V} {p q : (↥A → ℝ) × (↥(G.finsetClosedNeighborFinset A) → ℝ)}
    (hp : p ∈ disaggDualPolyhedron G A) (hq : q ∈ disaggDualPolyhedron G A) :
    p + q ∈ disaggDualPolyhedron G A :=
  ⟨fun j i hij ↦ by dsimp; linarith [hp.1 j i hij, hq.1 j i hij],
    fun i ↦ by dsimp; linarith [hp.2 i, hq.2 i]⟩

lemma smul_mem_disaggDualPolyhedron [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A : Finset V} {c : ℝ} (hc : 0 ≤ c)
    {p : (↥A → ℝ) × (↥(G.finsetClosedNeighborFinset A) → ℝ)} (hp : p ∈ disaggDualPolyhedron G A) :
    c • p ∈ disaggDualPolyhedron G A :=
  ⟨fun j i hij ↦ by dsimp; nlinarith [hp.1 j i hij],
    fun i ↦ by dsimp; exact mul_nonpos_of_nonneg_of_nonpos hc (hp.2 i)⟩

/-- Convexity of the disaggregated dual feasible cone `disaggDualPolyhedron G A`. -/
theorem convex_disaggDualPolyhedron [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A : Finset V) :
    Convex ℝ (disaggDualPolyhedron G A) :=
  fun _ hp _ hq _ _ ha hb _ ↦ add_mem_disaggDualPolyhedron
    (smul_mem_disaggDualPolyhedron ha hp) (smul_mem_disaggDualPolyhedron hb hq)

/-- `disaggDualPolyhedron G A` packaged as a `PointedCone ℝ`. -/
def disaggDualCone [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A : Finset V) :
    PointedCone ℝ ((↥A → ℝ) × (↥(G.finsetClosedNeighborFinset A) → ℝ)) where
  carrier := disaggDualPolyhedron G A
  add_mem' hp hq := add_mem_disaggDualPolyhedron hp hq
  zero_mem' := by simp
  smul_mem' c _ hx := smul_mem_disaggDualPolyhedron c.2 hx

@[simp] lemma mem_disaggDualCone_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A : Finset V}
    {p : (↥A → ℝ) × (↥(G.finsetClosedNeighborFinset A) → ℝ)} :
    p ∈ disaggDualCone G A ↔ p ∈ disaggDualPolyhedron G A := Iff.rfl

/-- `disaggDualCone G A` is salient (pointed): it contains no nonzero pair `p` and `-p`. -/
theorem salient_disaggDualCone [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A : Finset V) :
    ((disaggDualCone G A : PointedCone ℝ ((↥A → ℝ) ×
      (↥(G.finsetClosedNeighborFinset A) → ℝ))).toConvexCone).Salient := by
  rintro ⟨α, β⟩ hp hne hneg
  have hβ : ∀ i : ↥(G.finsetClosedNeighborFinset A), β i = 0 :=
    fun i ↦ le_antisymm (hp.2 i) (neg_nonpos.mp (hneg.2 i))
  have hα : ∀ j : ↥A, α j = 0 := fun j ↦ by
    let i : ↥(G.finsetClosedNeighborFinset A) :=
      ⟨j.1, mem_finsetClosedNeighborFinset_of_mem j.2 (G.self_mem_closedNeighborFinset j.1)⟩
    have h1 : α j + β i ≤ 0 := hp.1 j i (G.self_mem_closedNeighborFinset j.1)
    have h2 : -α j + -β i ≤ 0 := hneg.1 j i (G.self_mem_closedNeighborFinset j.1)
    rw [hβ i] at h1 h2; linarith
  exact hne (Prod.ext (funext hα) (funext hβ))

/-- Objective function of `DSP_A(x₀)`. -/
noncomputable def disaggDualObj [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A : Finset V)
    (x₀ : V → ℝ) (α : ↥A → ℝ) (β : ↥(G.finsetClosedNeighborFinset A) → ℝ) : ℝ :=
  (∑ j : ↥A, α j) + ∑ i : ↥(G.finsetClosedNeighborFinset A), β i * x₀ i.1

lemma disaggDualObj_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A : Finset V)
    (x₀ : V → ℝ) (α : ↥A → ℝ) (β : ↥(G.finsetClosedNeighborFinset A) → ℝ) :
    disaggDualObj G A x₀ α β =
      (∑ j : ↥A, α j) + ∑ i : ↥(G.finsetClosedNeighborFinset A), β i * x₀ i.1 := rfl

@[simp, grind =] lemma disaggDualObj_apply [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A : Finset V) (x₀ : V → ℝ) (α : ↥A → ℝ) (β : ↥(G.finsetClosedNeighborFinset A) → ℝ) :
    disaggDualObj G A x₀ α β =
      (∑ j : ↥A, α j) + ∑ i : ↥(G.finsetClosedNeighborFinset A), β i * x₀ i.1 := rfl

/-- Disaggregated Benders feasibility cut region `{ x | disaggDualObj G A x α β ≤ 0 }`. -/
noncomputable def disaggDualCut [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A : Finset V)
    (α : ↥A → ℝ) (β : ↥(G.finsetClosedNeighborFinset A) → ℝ) : Set (V → ℝ) :=
  { x | disaggDualObj G A x α β ≤ 0 }

lemma disaggDualCut_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A : Finset V)
    (α : ↥A → ℝ) (β : ↥(G.finsetClosedNeighborFinset A) → ℝ) :
    disaggDualCut G A α β = { x | disaggDualObj G A x α β ≤ 0 } := rfl

@[simp, grind =] lemma mem_disaggDualCut_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A : Finset V} {α : ↥A → ℝ} {β : ↥(G.finsetClosedNeighborFinset A) → ℝ} {x : V → ℝ} :
    x ∈ disaggDualCut G A α β ↔ disaggDualObj G A x α β ≤ 0 := Iff.rfl

/-- **Scenario Farkas / LP Duality Theorem.** `SP_A(x₀)` is feasible iff `DSP_A(x₀)` is bounded
above by `0` on `disaggDualPolyhedron G A`. -/
theorem isScenarioSPFeasible_iff_forall_disaggDualObj_le_zero [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) (x₀ : V → ℝ) :
    IsScenarioSPFeasible G A x₀ ↔
      ∀ p ∈ disaggDualPolyhedron G A, disaggDualObj G A x₀ p.1 p.2 ≤ 0 := by
  let m₁ := ↥(G.finsetClosedNeighborFinset A); let m₂ := ↥A
  let n := BipartiteAdjEdge G (G.finsetClosedNeighborFinset A) A
  let Amat : Matrix m₁ n ℝ := Matrix.of fun i e ↦ if e.1.1 = i then 1 else 0
  let Emat : Matrix m₂ n ℝ := Matrix.of fun j e ↦ if e.1.2 = j then 1 else 0
  let b : m₁ → ℝ := fun i ↦ x₀ i.1; let d : m₂ → ℝ := fun _ ↦ 1
  have hAz_eq (z : n → ℝ) (i : m₁) : (Amat *ᵥ z) i =
      ∑ e ∈ Finset.univ.filter (fun e : n ↦ e.1.1 = i), z e := by
    simp [Amat, Matrix.mulVec, dotProduct, Finset.sum_filter]
  have hEz_eq (z : n → ℝ) (j : m₂) : (Emat *ᵥ z) j =
      ∑ e ∈ Finset.univ.filter (fun e : n ↦ e.1.2 = j), z e := by
    simp [Emat, Matrix.mulVec, dotProduct, Finset.sum_filter]
  have hprimal :
      IsScenarioSPFeasible G A x₀ ↔ ∃ z : n → ℝ, 0 ≤ z ∧ Amat *ᵥ z ≤ b ∧ Emat *ᵥ z = d := by
    constructor
    · rintro ⟨y, hcov, hcap, hy0⟩
      refine ⟨fun e ↦ y e.1.1.1 e.1.2.1, fun e ↦ hy0 _ _ e.1.2.2, fun i ↦ ?_, funext fun j ↦ ?_⟩
      · rw [hAz_eq, Finset.sum_congr rfl fun _ he ↦ by rw [(Finset.mem_filter.mp he).2],
          ← sum_filter_adjEdge_fst G _ A i (fun j ↦ y i.1 j)]; exact hcap i.1 i.2
      · rw [hEz_eq, Finset.sum_congr rfl fun _ he ↦ by rw [(Finset.mem_filter.mp he).2],
          ← sum_closedNeighbor_eq_filter_adjEdge G A j (fun i ↦ y i j.1)]; exact hcov j.1 j.2
    · rintro ⟨z, hz0, hAz, hEz⟩
      let y : V → V → ℝ := fun i j ↦
        if hi : i ∈ G.finsetClosedNeighborFinset A then
          if hj : j ∈ A then if hij : i ∈ G.closedNeighborFinset j then
            z ⟨(⟨i, hi⟩, ⟨j, hj⟩), hij⟩ else 0 else 0 else 0
      refine ⟨y, fun j hj ↦ ?_, fun i hi ↦ ?_, fun i j hj ↦ ?_⟩
      · rw [sum_closedNeighbor_eq_filter_adjEdge G A ⟨j, hj⟩ (fun i ↦ y i j),
          Finset.sum_congr rfl fun e he ↦ by
            have hEq := (Finset.mem_filter.mp he).2
            simp only [y, e.1.1.2, hj, show e.1.1.1 ∈ G.closedNeighborFinset j from by
              simpa only [hEq] using e.2, ↓reduceDIte]
            exact congrArg z (Subtype.ext (Prod.ext rfl hEq.symm)), ← hEz_eq]
        exact congrFun hEz ⟨j, hj⟩
      · rw [sum_filter_adjEdge_fst G _ A ⟨i, hi⟩ (fun j ↦ y i j),
          Finset.sum_congr rfl fun e he ↦ by
            have hEq := (Finset.mem_filter.mp he).2
            simp only [y, hi, e.1.2.2, show i ∈ G.closedNeighborFinset e.1.2.1 from by
              simpa only [hEq] using e.2, ↓reduceDIte]
            exact congrArg z (Subtype.ext (Prod.ext hEq.symm rfl)), ← hAz_eq]
        exact hAz ⟨i, hi⟩
      · by_cases hi : i ∈ G.finsetClosedNeighborFinset A <;>
          by_cases hij : i ∈ G.closedNeighborFinset j <;>
          simp only [y, hi, hj, hij, ↓reduceDIte] <;>
          [exact hz0 _; exact le_rfl; exact le_rfl; exact le_rfl]
  rw [hprimal, Amat.exists_nonneg_mulVec_le_and_eq_iff b Emat d]
  have hAt (u : m₁ → ℝ) (e : n) : (Amatᵀ *ᵥ u) e = u e.1.1 := by
    simp [Amat, Matrix.mulVec, dotProduct]
  have hEt (v : m₂ → ℝ) (e : n) : (Ematᵀ *ᵥ v) e = v e.1.2 := by
    simp [Emat, Matrix.mulVec, dotProduct]
  have hdot (u : m₁ → ℝ) (v : m₂ → ℝ) :
      b ⬝ᵥ u + d ⬝ᵥ v = -disaggDualObj G A x₀ (-v) (-u) := by
    rw [dotProduct, dotProduct, disaggDualObj_def,
      show ∑ i : m₁, b i * u i = -(∑ i : m₁, (-u) i * x₀ i.1) from by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [b]; ring,
      show ∑ j : m₂, d j * v j = -(∑ j : m₂, (-v) j) from by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [d]; ring]
    ring
  constructor
  · rintro h ⟨α, β⟩ ⟨hαβ, hβ⟩
    have hdu := h (-β) (-α) (fun i ↦ neg_nonneg.mpr (hβ i)) fun e ↦ by
      simp only [Pi.zero_apply, Pi.add_apply, hAt, hEt, Pi.neg_apply]
      linarith [hαβ e.1.2 e.1.1 e.2]
    have hobj := hdot (-β) (-α); simp only [neg_neg] at hobj; linarith
  · intro h u v hu huv
    have hle := h (-v, -u) ⟨fun j i hij ↦ by
      have he := huv ⟨(i, j), hij⟩
      simp only [Pi.zero_apply, Pi.add_apply, hAt, hEt] at he; simp only [Pi.neg_apply]; linarith,
      fun i ↦ neg_nonpos.mpr (hu i)⟩
    have hobj := hdot u v; dsimp only at hle; linarith

/-- Disaggregated Farkas characterization of `G.Defends (D : Set V) (A : Set V)`. -/
theorem defends_iff_forall_disaggDualObj_le_zero [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (D A : Finset V) : G.Defends (D : Set V) (A : Set V) ↔
      ∀ p ∈ disaggDualPolyhedron G A, disaggDualObj G A (defenderIndicator D) p.1 p.2 ≤ 0 := by
  rw [← isScenarioSPFeasible_defenderIndicator_iff_defends,
    isScenarioSPFeasible_iff_forall_disaggDualObj_le_zero]

/-- `scenarioMatchingPolyhedron G D A` is nonempty iff every feasible disaggregated dual vector for
`A` has nonpositive objective at `defenderIndicator D`. -/
theorem scenarioMatchingPolyhedron_nonempty_iff_forall_disaggDualObj_le_zero [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (D A : Finset V) :
    (scenarioMatchingPolyhedron G D A).Nonempty ↔
      ∀ p ∈ disaggDualPolyhedron G A, disaggDualObj G A (defenderIndicator D) p.1 p.2 ≤ 0 := by
  rw [scenarioMatchingPolyhedron_nonempty_iff_defends, defends_iff_forall_disaggDualObj_le_zero]

/-- Disaggregated Farkas characterization of `IsAggSPFeasible G k x₀` across all `k`-attacks `A`.
-/
theorem isAggSPFeasible_iff_forall_disaggDualObj_le_zero [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (x₀ : V → ℝ) : IsAggSPFeasible G k x₀ ↔
      ∀ A ∈ allKAttacks V k, ∀ p ∈ disaggDualPolyhedron G A, disaggDualObj G A x₀ p.1 p.2 ≤ 0 := by
  rw [isAggSPFeasible_iff_forall_isScenarioSPFeasible]
  exact forall₂_congr fun A _ ↦ isScenarioSPFeasible_iff_forall_disaggDualObj_le_zero G A x₀

/-- **Aggregated Farkas / LP Duality Feasibility Theorem.** `SP(x₀)` is feasible iff `DSP(x₀)` is
bounded above by `0` on `aggDualPolyhedron G k`. -/
theorem isAggSPFeasible_iff_forall_aggDualObj_le_zero [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (x₀ : V → ℝ) : IsAggSPFeasible G k x₀ ↔
      ∀ p ∈ aggDualPolyhedron G k, aggDualObj G k x₀ p.1 p.2 ≤ 0 := by
  classical
  rw [isAggSPFeasible_iff_forall_disaggDualObj_le_zero]
  constructor
  · intro h ⟨α, β⟩ hp; dsimp only; rw [aggDualObj_def, ← Finset.sum_add_distrib]
    refine Finset.sum_nonpos fun A hA ↦ ?_
    rw [show (∑ j ∈ A, α A j) + ∑ i ∈ G.finsetClosedNeighborFinset A, β A i * x₀ i =
        disaggDualObj G A x₀ (fun j ↦ α A j.1) (fun i ↦ β A i.1) by
      rw [disaggDualObj_def, ← Finset.sum_coe_sort A,
        ← Finset.sum_coe_sort (G.finsetClosedNeighborFinset A)]]
    exact h A hA ((fun j ↦ α A j.1), (fun i ↦ β A i.1))
      ⟨fun j i hij ↦ hp.1 A hA j.1 j.2 i.1 hij, fun i ↦ hp.2 A hA i.1 i.2⟩
  · intro h A hA ⟨αA, βA⟩ hpA
    let α : Finset V → V → ℝ := fun A' j ↦ if A' = A then if hj : j ∈ A then αA ⟨j, hj⟩ else 0
      else 0
    let β : Finset V → V → ℝ := fun A' i ↦
      if A' = A then if hi : i ∈ G.finsetClosedNeighborFinset A then βA ⟨i, hi⟩ else 0 else 0
    have hle := h (α, β) ⟨fun A' _ j hj i hij ↦ by
      by_cases hEq : A' = A
      · subst hEq; have hiN := mem_finsetClosedNeighborFinset_of_mem hj hij
        simp only [α, β, ↓reduceIte, hj, ↓reduceDIte, hiN]; exact hpA.1 ⟨j, hj⟩ ⟨i, hiN⟩ hij
      · simp [α, β, hEq], fun A' _ i hi ↦ by
      by_cases hEq : A' = A
      · subst hEq; simp only [β, ↓reduceIte, hi, ↓reduceDIte]; exact hpA.2 ⟨i, hi⟩
      · simp [β, hEq]⟩
    have hsum1 : (∑ A' ∈ allKAttacks V k, ∑ j ∈ A', α A' j) = ∑ j : ↥A, αA j :=
      (Finset.sum_eq_single A (fun _ _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [α, hne])
        fun hn ↦ False.elim (hn hA)).trans ((Finset.sum_coe_sort A _).symm.trans
        (Finset.sum_congr rfl fun j _ ↦ by simp only [α, ↓reduceIte, j.2, ↓reduceDIte]))
    have hsum2 : (∑ A' ∈ allKAttacks V k, ∑ i ∈ G.finsetClosedNeighborFinset A', β A' i * x₀ i) =
        ∑ i : ↥(G.finsetClosedNeighborFinset A), βA i * x₀ i.1 :=
      (Finset.sum_eq_single A (fun _ _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [β, hne])
        fun hn ↦ False.elim (hn hA)).trans ((Finset.sum_coe_sort (G.finsetClosedNeighborFinset A)
        _).symm.trans (Finset.sum_congr rfl fun i _ ↦ by
          simp only [β, ↓reduceIte, i.2, ↓reduceDIte]))
    dsimp only at hle; rwa [aggDualObj_def, hsum1, hsum2] at hle

/-- Disaggregated Farkas characterization of `k`-defensive dominating finsets `D`. -/
theorem isKDefensiveDominatingSet_iff_forall_disaggDualObj_le_zero [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (D : Finset V) :
    G.IsKDefensiveDominatingSet k (D : Set V) ↔
      ∀ A ∈ allKAttacks V k, ∀ p ∈ disaggDualPolyhedron G A,
        disaggDualObj G A (defenderIndicator D) p.1 p.2 ≤ 0 := by
  rw [← isAggSPFeasible_defenderIndicator_iff, isAggSPFeasible_iff_forall_disaggDualObj_le_zero]

/-- Validity of any aggregated dual feasibility cut generated by `(α, β) ∈ aggDualPolyhedron G k`.
-/
theorem aggDualCut_valid [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    {α β : Finset V → V → ℝ} (hp : (α, β) ∈ aggDualPolyhedron G k) {x : V → ℝ}
    (hx : IsMPFeasible G k x) : x ∈ aggDualCut G k α β :=
  (isAggSPFeasible_iff_forall_aggDualObj_le_zero G k x).mp
    ((isMPFeasible_iff_isMPCandidate_and_isAggSPFeasible G k x).mp hx).2 (α, β) hp

/-- Validity of any disaggregated dual feasibility cut generated for `A ∈ allKAttacks V k` by
`(α, β) ∈ disaggDualPolyhedron G A`. -/
theorem disaggDualCut_valid [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    {A : Finset V} (hA : A ∈ allKAttacks V k) {α : ↥A → ℝ}
    {β : ↥(G.finsetClosedNeighborFinset A) → ℝ} (hp : (α, β) ∈ disaggDualPolyhedron G A)
    {x : V → ℝ} (hx : IsMPFeasible G k x) : x ∈ disaggDualCut G A α β :=
  (isAggSPFeasible_iff_forall_disaggDualObj_le_zero G k x).mp
    ((isMPFeasible_iff_isMPCandidate_and_isAggSPFeasible G k x).mp hx).2 A hA (α, β) hp

/-- Exact equivalence between `IsMPFeasible G k x` and binary vectors satisfying all aggregated
Benders feasibility cuts. -/
theorem isMPFeasible_iff_forall_aggDualCut [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (x : V → ℝ) : IsMPFeasible G k x ↔
      IsMPCandidate x ∧ ∀ p ∈ aggDualPolyhedron G k, x ∈ aggDualCut G k p.1 p.2 := by
  rw [isMPFeasible_iff_isMPCandidate_and_isAggSPFeasible,
    isAggSPFeasible_iff_forall_aggDualObj_le_zero]; rfl

/-- Exact equivalence between `IsMPFeasible G k x` and binary vectors satisfying all disaggregated
Benders feasibility cuts. -/
theorem isMPFeasible_iff_forall_disaggDualCut [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) (x : V → ℝ) : IsMPFeasible G k x ↔ IsMPCandidate x ∧
      ∀ A ∈ allKAttacks V k, ∀ p ∈ disaggDualPolyhedron G A, x ∈ disaggDualCut G A p.1 p.2 := by
  rw [isMPFeasible_iff_isMPCandidate_and_isAggSPFeasible,
    isAggSPFeasible_iff_forall_disaggDualObj_le_zero]; rfl

/-- Optimizing the Benders master problem with all disaggregated feasibility cuts attains exact
optimum `G.kDefDomNumber k`. -/
theorem masterProblem_allDisaggCuts_optValue [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) :
    let mp : MasterProblem V :=
      { graph := G, k := k,
        cuts := { C | ∃ A ∈ allKAttacks V k, ∃ p ∈ disaggDualPolyhedron G A,
          C = disaggDualCut G A p.1 p.2 } }
    sInf { obj : ℝ | ∃ x, mp.IsFeasible x ∧ kddObjective x = obj } =
      (G.kDefDomNumber k : ℝ) := by
  intro mp; refine mp.optValue_eq_kDefDomNumber_of_iff fun x ↦ ?_
  rw [MasterProblem.isFeasible_iff, isMPFeasible_iff_forall_disaggDualCut]
  exact and_congr_right fun _ ↦
    ⟨fun h A hA p hp ↦ h _ ⟨A, hA, p, hp, rfl⟩, fun h C ⟨A, hA, p, hp, hEq⟩ ↦ hEq ▸ h A hA p hp⟩

end BendersFormulation

end Papers.arxiv_2605_17982
