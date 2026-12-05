module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Lucci, Diego Delle Donne, Mariana
   Escalante, "Capacitated power dominating set problem: a solution approach based on forbidden
   propagation sets", arXiv:2605.18533, https://arxiv.org/abs/2605.18533v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_18533.ForbiddenSets
public import Mathlib.Order.Int.ConditionallyCompleteOrder

/-!
# Integer Linear Programming Formulations and Tightening for CPDS

Formalization under standard Lean axioms of the integer linear programming formulations for the
capacitated power dominating set problem (CPDS), incoming/outgoing propagation tightening, and
the extended forbidden propagation set formulation:

1. **Decision variables, domains, and FPS-based IP**: `domArcSet`, `minimalFPSFamily`,
   `IsBinaryVec`, `ipObjective`, `SatisfiesCoverR1`, `SatisfiesCapR2`, `SatisfiesFPSCuts`,
   `IsFPSIPSubFeasible`, `IsFPSIPFeasible`.
2. **Decoding, unmonitored-cycle lemma, and formulation correctness**: `decodeDomAssignment`,
   `activePropSet`, `isKCapacitated_decodeDomAssignment`,
   `ipObjective_eq_ncard_dom_decodeDomAssignment`,
   `fps_and_unmonitored_cycle_of_cover_and_cap`,
   `fps_and_unmonitored_cycle_of_isFPSIPSubFeasible`,
   `isKCapPowerDom_decodeDomAssignment_of_isFPSIPFeasible`,
   `exists_isFPSIPFeasible_of_isKCapPowerDom`, `isLeast_fpsip_ipObjective`,
   `sInf_fpsip_ipObjective_eq_cpdsNumber`.
3. **Incoming/outgoing tightening and extended FPS formulation**: `SatisfiesInP`,
   `SatisfiesJovOutP`, `SatisfiesOutP`, `SatisfiesEFPSCuts`, `IsEFPSIPSubFeasible`,
   `IsEFPSIPFeasible`, `satisfiesEFPSCuts_imp_satisfiesFPSCuts_real`,
   `IsEFPSIPFeasible.isFPSIPFeasible`, `exists_domFirst_encoding_of_isKCapPowerDom`, and
   exact `IsLeast` optimality across all tightened and extended variants, together with
   concrete feasibility and optimality evaluations on `exampleGraph`.

## Source correspondence
- `main.tex`, Section 4 (`\label{sec.fpsip}`, lines 1204–1347):
  - Lines 1206–1230: `domArcSet`, `minimalFPSFamily`, `IsBinaryVec`, `ipObjective`,
    `SatisfiesCoverR1`, `SatisfiesCapR2`, `SatisfiesFPSCuts`, `IsFPSIPSubFeasible`,
    `IsFPSIPFeasible`.
  - Lines 1231–1252: `decodeDomAssignment`,
    `activePropSet`, `fps_and_unmonitored_cycle_of_cover_and_cap`,
    `fps_and_unmonitored_cycle_of_isFPSIPSubFeasible`.
  - Lines 1254–1295:
    `isKCapPowerDom_decodeDomAssignment_of_isFPSIPFeasible`,
    `exists_isFPSIPFeasible_of_isKCapPowerDom`, `isLeast_fpsip_ipObjective`,
    `sInf_fpsip_ipObjective_eq_cpdsNumber`.
  - Lines 1298–1327: `SatisfiesInP`, `SatisfiesJovOutP`, `SatisfiesOutP`,
    and degree-2 / higher-degree dominance lemmas.
  - Lines 1328–1347: `SatisfiesEFPSCuts`, `IsEFPSIPSubFeasible`,
    `IsEFPSIPFeasible`, `satisfiesEFPSCuts_imp_satisfiesFPSCuts_real`,
    `IsEFPSIPFeasible.isFPSIPFeasible`, `exists_domFirst_encoding_of_isKCapPowerDom`, and
    optimality theorems.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2605_18533

/-! ### 1. Decision Variables, Domains, and FPS-Based Integer Programming Formulations -/

section FormulationDefs

variable {V : Type*}

/-- The set $A_D = \{(u, v) : u \in V,\, \delta(u) > k,\, v \in N(u)\}$ of high-degree domination
arcs on which individual neighbor-monitoring variables `w` are defined. -/
def domArcSet (G : SimpleGraph V) (k : ℕ) : Set (V × V) :=
  {e | (G.neighborSet e.1).Finite ∧ k < (G.neighborSet e.1).ncard ∧ e.2 ∈ G.neighborSet e.1}

theorem domArcSet_def (G : SimpleGraph V) (k : ℕ) :
    domArcSet G k =
      {e | (G.neighborSet e.1).Finite ∧ k < (G.neighborSet e.1).ncard ∧ e.2 ∈ G.neighborSet e.1} :=
  rfl

@[grind =]
theorem mem_domArcSet {G : SimpleGraph V} {k : ℕ} {e : V × V} :
    e ∈ domArcSet G k ↔
      (G.neighborSet e.1).Finite ∧ k < (G.neighborSet e.1).ncard ∧ e.2 ∈ G.neighborSet e.1 :=
  .rfl

@[simp]
theorem mem_domArcSet_finite [Finite V] {G : SimpleGraph V} {k : ℕ} {e : V × V} :
    e ∈ domArcSet G k ↔ k < (G.neighborSet e.1).ncard ∧ G.Adj e.1 e.2 :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨Set.toFinite _, h⟩⟩

/-- The family $\mathscr{F}(G, V_P)$ of all minimal forbidden propagation sets of `(G, V_P)`. -/
def minimalFPSFamily (G : SimpleGraph V) (V_P : Set V) : Set (Set (V × V)) :=
  {F | IsMinimalFPS G V_P F}

theorem minimalFPSFamily_def (G : SimpleGraph V) (V_P : Set V) :
    minimalFPSFamily G V_P = {F | IsMinimalFPS G V_P F} := rfl

@[simp, grind =]
theorem mem_minimalFPSFamily {G : SimpleGraph V} {V_P : Set V} {F : Set (V × V)} :
    F ∈ minimalFPSFamily G V_P ↔ IsMinimalFPS G V_P F := .rfl

/-- Binary `{0, 1}`-integrality predicate for an integer-valued decision vector. -/
def IsBinaryVec {α : Type*} (z : α → ℤ) : Prop :=
  ∀ a : α, z a = 0 ∨ z a = 1

theorem isBinaryVec_def {α : Type*} (z : α → ℤ) :
    IsBinaryVec z = ∀ a : α, z a = 0 ∨ z a = 1 := rfl

@[simp, grind =]
theorem isBinaryVec_iff {α : Type*} {z : α → ℤ} :
    IsBinaryVec z ↔ ∀ a : α, z a = 0 ∨ z a = 1 := .rfl

theorem nonneg_of_isBinaryVec {α : Type*} {z : α → ℤ} (hz : IsBinaryVec z) (a : α) :
    0 ≤ z a := by
  rcases hz a with h | h <;> omega

theorem le_one_of_isBinaryVec {α : Type*} {z : α → ℤ} (hz : IsBinaryVec z) (a : α) :
    z a ≤ 1 := by
  rcases hz a with h | h <;> omega

/-- Linear objective function $\sum_{v \in V} s_v$ counting selected PMU locations. -/
noncomputable def ipObjective [Finite V] (s : V → ℤ) : ℤ :=
  ∑ v ∈ (Set.toFinite (Set.univ : Set V)).toFinset, s v

theorem ipObjective_def [Finite V] (s : V → ℤ) :
    ipObjective s = ∑ v ∈ (Set.toFinite (Set.univ : Set V)).toFinset, s v := rfl

@[simp]
theorem ipObjective_eq_sum [Fintype V] (s : V → ℤ) :
    ipObjective s = ∑ v : V, s v := by
  classical
  change ∑ v ∈ (Set.toFinite (Set.univ : Set V)).toFinset, s v = ∑ v : V, s v
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext v; simp

/-- Monitoring coverage constraint `(R1)` at every vertex `v : V`, combining self-domination,
low-degree neighbor domination, high-degree neighbor domination, and zero-injection propagation. -/
def SatisfiesCoverR1 [Finite V] (G : SimpleGraph V) (V_P : Set V) (k : ℕ) (s : V → ℤ)
    (w : domArcSet G k → ℤ) (y : potProp G V_P → ℤ) : Prop :=
  ∀ v : V,
    1 ≤ s v +
      (∑ u ∈ (Set.toFinite {u ∈ G.neighborSet v | (G.neighborSet u).ncard ≤ k}).toFinset, s u) +
      (∑ e ∈ (Set.toFinite {e : domArcSet G k | e.1.2 = v}).toFinset, w e) +
      (∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1.2 = v}).toFinset, y p)

theorem satisfiesCoverR1_def [Finite V] (G : SimpleGraph V) (V_P : Set V) (k : ℕ) (s : V → ℤ)
    (w : domArcSet G k → ℤ) (y : potProp G V_P → ℤ) :
    SatisfiesCoverR1 G V_P k s w y =
      (∀ v : V,
        1 ≤ s v +
          (∑ u ∈ (Set.toFinite
            {u ∈ G.neighborSet v | (G.neighborSet u).ncard ≤ k}).toFinset, s u) +
          (∑ e ∈ (Set.toFinite {e : domArcSet G k | e.1.2 = v}).toFinset, w e) +
          (∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1.2 = v}).toFinset, y p)) := rfl

@[grind =]
theorem satisfiesCoverR1_iff [Finite V] {G : SimpleGraph V} {V_P : Set V} {k : ℕ} {s : V → ℤ}
    {w : domArcSet G k → ℤ} {y : potProp G V_P → ℤ} :
    SatisfiesCoverR1 G V_P k s w y ↔
      ∀ v : V,
        1 ≤ s v +
          (∑ u ∈ (Set.toFinite
            {u ∈ G.neighborSet v | (G.neighborSet u).ncard ≤ k}).toFinset, s u) +
          (∑ e ∈ (Set.toFinite {e : domArcSet G k | e.1.2 = v}).toFinset, w e) +
          (∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1.2 = v}).toFinset, y p) := .rfl

/-- Capacity constraint `(R2)` at every high-degree vertex `v` (`(G.neighborSet v).ncard > k`). -/
def SatisfiesCapR2 [Finite V] (G : SimpleGraph V) (k : ℕ) (s : V → ℤ)
    (w : domArcSet G k → ℤ) : Prop :=
  ∀ v : V, k < (G.neighborSet v).ncard →
    ∑ e ∈ (Set.toFinite {e : domArcSet G k | e.1.1 = v}).toFinset, w e ≤ (k : ℤ) * s v

theorem satisfiesCapR2_def [Finite V] (G : SimpleGraph V) (k : ℕ) (s : V → ℤ)
    (w : domArcSet G k → ℤ) :
    SatisfiesCapR2 G k s w =
      (∀ v : V, k < (G.neighborSet v).ncard →
        ∑ e ∈ (Set.toFinite {e : domArcSet G k | e.1.1 = v}).toFinset, w e ≤ (k : ℤ) * s v) :=
  rfl

@[grind =]
theorem satisfiesCapR2_iff [Finite V] {G : SimpleGraph V} {k : ℕ} {s : V → ℤ}
    {w : domArcSet G k → ℤ} :
    SatisfiesCapR2 G k s w ↔
      ∀ v : V, k < (G.neighborSet v).ncard →
        ∑ e ∈ (Set.toFinite {e : domArcSet G k | e.1.1 = v}).toFinset, w e ≤ (k : ℤ) * s v :=
  .rfl

/-- Forbidden propagation set cuts indexed by a family `F_sub` of arc sets. -/
def SatisfiesFPSCuts [Finite V] (G : SimpleGraph V) (V_P : Set V)
    (F_sub : Set (Set (V × V))) (y : potProp G V_P → ℤ) : Prop :=
  ∀ F ∈ F_sub, ∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1 ∈ F}).toFinset, y p ≤ (F.ncard : ℤ) - 1

theorem satisfiesFPSCuts_def [Finite V] (G : SimpleGraph V) (V_P : Set V)
    (F_sub : Set (Set (V × V))) (y : potProp G V_P → ℤ) :
    SatisfiesFPSCuts G V_P F_sub y =
      (∀ F ∈ F_sub,
        ∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1 ∈ F}).toFinset, y p ≤ (F.ncard : ℤ) - 1) :=
  rfl

@[grind =]
theorem satisfiesFPSCuts_iff [Finite V] {G : SimpleGraph V} {V_P : Set V}
    {F_sub : Set (Set (V × V))} {y : potProp G V_P → ℤ} :
    SatisfiesFPSCuts G V_P F_sub y ↔
      ∀ F ∈ F_sub,
        ∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1 ∈ F}).toFinset, y p ≤ (F.ncard : ℤ) - 1 :=
  .rfl

theorem SatisfiesFPSCuts.mono [Finite V] {G : SimpleGraph V} {V_P : Set V}
    {F₁ F₂ : Set (Set (V × V))} (hsub : F₁ ⊆ F₂) {y : potProp G V_P → ℤ}
    (hy : SatisfiesFPSCuts G V_P F₂ y) : SatisfiesFPSCuts G V_P F₁ y :=
  fun F hF ↦ hy F (hsub hF)

/-- Feasibility predicate for the partial formulation parameterized by a subfamily `F_sub` of FPS
cuts. -/
def IsFPSIPSubFeasible [Finite V] (G : SimpleGraph V) (V_P : Set V) (k : ℕ)
    (F_sub : Set (Set (V × V))) (s : V → ℤ) (w : domArcSet G k → ℤ)
    (y : potProp G V_P → ℤ) : Prop :=
  IsBinaryVec s ∧ IsBinaryVec w ∧ IsBinaryVec y ∧
    SatisfiesCoverR1 G V_P k s w y ∧ SatisfiesCapR2 G k s w ∧ SatisfiesFPSCuts G V_P F_sub y

theorem isFPSIPSubFeasible_def [Finite V] (G : SimpleGraph V) (V_P : Set V) (k : ℕ)
    (F_sub : Set (Set (V × V))) (s : V → ℤ) (w : domArcSet G k → ℤ)
    (y : potProp G V_P → ℤ) :
    IsFPSIPSubFeasible G V_P k F_sub s w y =
      (IsBinaryVec s ∧ IsBinaryVec w ∧ IsBinaryVec y ∧
        SatisfiesCoverR1 G V_P k s w y ∧ SatisfiesCapR2 G k s w ∧
        SatisfiesFPSCuts G V_P F_sub y) := rfl

@[grind =]
theorem isFPSIPSubFeasible_iff [Finite V] {G : SimpleGraph V} {V_P : Set V} {k : ℕ}
    {F_sub : Set (Set (V × V))} {s : V → ℤ} {w : domArcSet G k → ℤ} {y : potProp G V_P → ℤ} :
    IsFPSIPSubFeasible G V_P k F_sub s w y ↔
      IsBinaryVec s ∧ IsBinaryVec w ∧ IsBinaryVec y ∧
        SatisfiesCoverR1 G V_P k s w y ∧ SatisfiesCapR2 G k s w ∧
        SatisfiesFPSCuts G V_P F_sub y := .rfl

/-- Feasibility predicate for the full minimal-FPS integer programming formulation. -/
def IsFPSIPFeasible [Finite V] (G : SimpleGraph V) (V_P : Set V) (k : ℕ)
    (s : V → ℤ) (w : domArcSet G k → ℤ) (y : potProp G V_P → ℤ) : Prop :=
  IsFPSIPSubFeasible G V_P k (minimalFPSFamily G V_P) s w y

theorem isFPSIPFeasible_def [Finite V] (G : SimpleGraph V) (V_P : Set V) (k : ℕ)
    (s : V → ℤ) (w : domArcSet G k → ℤ) (y : potProp G V_P → ℤ) :
    IsFPSIPFeasible G V_P k s w y =
      IsFPSIPSubFeasible G V_P k (minimalFPSFamily G V_P) s w y := rfl

@[grind =]
theorem isFPSIPFeasible_iff [Finite V] {G : SimpleGraph V} {V_P : Set V} {k : ℕ}
    {s : V → ℤ} {w : domArcSet G k → ℤ} {y : potProp G V_P → ℤ} :
    IsFPSIPFeasible G V_P k s w y ↔
      IsFPSIPSubFeasible G V_P k (minimalFPSFamily G V_P) s w y := .rfl

theorem IsFPSIPFeasible.subFeasible [Finite V] {G : SimpleGraph V} {V_P : Set V} {k : ℕ}
    {F_sub : Set (Set (V × V))} (hsub : F_sub ⊆ minimalFPSFamily G V_P) {s : V → ℤ}
    {w : domArcSet G k → ℤ} {y : potProp G V_P → ℤ} (h : IsFPSIPFeasible G V_P k s w y) :
    IsFPSIPSubFeasible G V_P k F_sub s w y :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.mono hsub⟩

end FormulationDefs

/-! ### 2. Decoding, Unmonitored-Cycle Lemma, and Formulation Correctness -/

section DecodingAndCorrectness

variable {V : Type*}

/-- Decodes decision vectors `(s, w)` into a PMU assignment `ρ` with `ρ.dom = {v | s v = 1}`,
setting `ρ u = G.neighborSet u` when `δ(u) ≤ k` and `ρ u = {v | ∃ h : (u, v) ∈ A_D, w ⟨_, h⟩ = 1}`
when `δ(u) > k` (and `∅` for `u ∉ ρ.dom`). -/
noncomputable def decodeDomAssignment (G : SimpleGraph V) (k : ℕ) (s : V → ℤ)
    (w : domArcSet G k → ℤ) : DomAssignment G where
  dom := {v : V | s v = 1}
  neighbors u :=
    {v : V | s u = 1 ∧
      (((G.neighborSet u).Finite ∧ (G.neighborSet u).ncard ≤ k ∧ v ∈ G.neighborSet u) ∨
        (¬ ((G.neighborSet u).Finite ∧ (G.neighborSet u).ncard ≤ k) ∧
          ∃ h : (u, v) ∈ domArcSet G k, w ⟨(u, v), h⟩ = 1))}
  neighbors_subset_of_mem u _ v hv := by
    rcases hv.2 with ⟨_, _, hvN⟩ | ⟨_, hmem, _⟩
    · exact hvN
    · exact hmem.2.2
  neighbors_eq_empty_of_notMem u hu := by
    ext v
    exact ⟨fun hv ↦ absurd hv.1 hu, fun hv ↦ False.elim hv⟩

@[simp]
theorem decodeDomAssignment_dom (G : SimpleGraph V) (k : ℕ) (s : V → ℤ)
    (w : domArcSet G k → ℤ) :
    (decodeDomAssignment G k s w).dom = {v : V | s v = 1} := rfl

theorem decodeDomAssignment_apply_le [Finite V] {G : SimpleGraph V} {k : ℕ} {s : V → ℤ}
    {w : domArcSet G k → ℤ} {u : V} (hsu : s u = 1) (hdeg : (G.neighborSet u).ncard ≤ k) :
    decodeDomAssignment G k s w u = G.neighborSet u := by
  ext v
  refine ⟨fun hv ↦ ?_, fun hv ↦ ⟨hsu, Or.inl ⟨Set.toFinite _, hdeg, hv⟩⟩⟩
  rcases hv.2 with ⟨_, _, hvN⟩ | ⟨hnot, _⟩
  · exact hvN
  · exact absurd ⟨Set.toFinite _, hdeg⟩ hnot

theorem decodeDomAssignment_apply_gt {G : SimpleGraph V} {k : ℕ} {s : V → ℤ}
    {w : domArcSet G k → ℤ} {u : V} (hsu : s u = 1) (hdeg : k < (G.neighborSet u).ncard) :
    decodeDomAssignment G k s w u =
      {v : V | ∃ h : (u, v) ∈ domArcSet G k, w ⟨(u, v), h⟩ = 1} := by
  ext v
  refine ⟨fun hv ↦ ?_, fun ⟨hmem, hw⟩ ↦ ⟨hsu, Or.inr ⟨fun h ↦ (not_le_of_gt hdeg) h.2, hmem, hw⟩⟩⟩
  rcases hv.2 with ⟨_, hle, _⟩ | ⟨_, hmem, hw⟩
  · exact absurd hle (not_le_of_gt hdeg)
  · exact ⟨hmem, hw⟩

/-- The set $F = \{(u, v) \in A_P : \tilde y_{uv} = 1\}$ of propagations activated by `y`. -/
def activePropSet {G : SimpleGraph V} {V_P : Set V} (y : potProp G V_P → ℤ) : Set (V × V) :=
  {p | ∃ hp : p ∈ potProp G V_P, y ⟨p, hp⟩ = 1}

theorem activePropSet_def {G : SimpleGraph V} {V_P : Set V} (y : potProp G V_P → ℤ) :
    activePropSet y = {p | ∃ hp : p ∈ potProp G V_P, y ⟨p, hp⟩ = 1} := rfl

@[simp, grind =]
theorem mem_activePropSet {G : SimpleGraph V} {V_P : Set V} {y : potProp G V_P → ℤ}
    {p : V × V} :
    p ∈ activePropSet y ↔ ∃ hp : p ∈ potProp G V_P, y ⟨p, hp⟩ = 1 := .rfl

theorem activePropSet_subset_potProp {G : SimpleGraph V} {V_P : Set V}
    (y : potProp G V_P → ℤ) : activePropSet y ⊆ potProp G V_P :=
  fun _ ⟨hp, _⟩ ↦ hp

/-- Helper relating binary indicator sums over finite sets to set cardinality. -/
lemma sum_binary_eq_ncard_filter {α : Type*} {A : Set α} (hA : A.Finite)
    {z : α → ℤ} (hz : IsBinaryVec z) :
    (∑ a ∈ hA.toFinset, z a) = ({a ∈ A | z a = 1}.ncard : ℤ) := by
  classical
  have hsub : {a ∈ A | z a = 1} ⊆ A := fun _ h ↦ h.1
  have hfin : {a ∈ A | z a = 1}.Finite := hA.subset hsub
  have hfilter : hfin.toFinset = hA.toFinset.filter (fun a ↦ z a = 1) := by ext a; simp
  have hcard : ({a ∈ A | z a = 1}.ncard : ℤ) = (hfin.toFinset.card : ℤ) := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  rw [hcard, hfilter, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rcases hz a with h | h <;> simp [h]

private lemma ncard_image_of_injOn_finite {α β : Type*} {f : α → β} {s : Set α}
    (hs : s.Finite) (hinj : Set.InjOn f s) : (f '' s).ncard = s.ncard := by
  classical
  have hcoe : f '' s = ((hs.toFinset.image f : Finset β) : Set β) := by ext; simp
  rw [hcoe, Set.ncard_coe_finset, Finset.card_image_of_injOn (by simpa using hinj),
    ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]

/-- Helper evaluating a binary vector sum on a subset `F ⊆ potProp G V_P` whose elements all
have `y = 1`. -/
lemma sum_filter_val_eq_ncard [Finite V] {G : SimpleGraph V} {V_P : Set V}
    {F : Set (V × V)} (hF : F ⊆ potProp G V_P) {y : potProp G V_P → ℤ} (hy : IsBinaryVec y)
    (hsub : ∀ p ∈ F, ∃ hp, y ⟨p, hp⟩ = 1) :
    ∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1 ∈ F}).toFinset, y p = (F.ncard : ℤ) := by
  rw [sum_binary_eq_ncard_filter (Set.toFinite _) hy]
  have hsub_eq : {a : potProp G V_P | a ∈ {p : potProp G V_P | p.1 ∈ F} ∧ y a = 1} =
      {p : potProp G V_P | p.1 ∈ F} := by
    ext ⟨p, hp⟩
    exact ⟨fun h ↦ h.1, fun hpF ↦ ⟨hpF, (hsub p hpF).choose_spec⟩⟩
  have himg : Subtype.val '' {p : potProp G V_P | p.1 ∈ F} = F := by
    ext p
    exact ⟨fun ⟨_, hq, hqe⟩ ↦ hqe ▸ hq, fun hpF ↦ ⟨⟨p, hF hpF⟩, hpF, rfl⟩⟩
  rw [hsub_eq]
  congr 1
  exact (ncard_image_of_injOn_finite (Set.toFinite _) Subtype.val_injective.injOn).symm.trans
    (congrArg Set.ncard himg)

/-- For binary `w` and any `s` satisfying `(R2)`, the decoded assignment
`decodeDomAssignment G k s w` is `k`-capacitated. -/
theorem isKCapacitated_decodeDomAssignment [Finite V] {G : SimpleGraph V} {k : ℕ}
    {s : V → ℤ} {w : domArcSet G k → ℤ} (hw : IsBinaryVec w)
    (hR2 : SatisfiesCapR2 G k s w) :
    (decodeDomAssignment G k s w).IsKCapacitated k := by
  classical
  rw [DomAssignment.isKCapacitated_iff_ncard]
  intro u hu
  have hsu : s u = 1 := hu
  by_cases hdeg : (G.neighborSet u).ncard ≤ k
  · rwa [decodeDomAssignment_apply_le hsu hdeg]
  · have hgt : k < (G.neighborSet u).ncard := lt_of_not_ge hdeg
    rw [decodeDomAssignment_apply_gt hsu hgt]
    let S : Set (domArcSet G k) := {e : domArcSet G k | e.1.1 = u}
    let f : domArcSet G k → V := fun e ↦ e.1.2
    have himg : f '' {e ∈ S | w e = 1} =
        {v : V | ∃ h : (u, v) ∈ domArcSet G k, w ⟨(u, v), h⟩ = 1} := by
      ext v
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨⟨a, b⟩, hab⟩, ⟨heq, hw1⟩, rfl⟩
        change a = u at heq; subst heq; exact ⟨hab, hw1⟩
      · rintro ⟨hmem, hw1⟩; exact ⟨⟨(u, v), hmem⟩, ⟨rfl, hw1⟩, rfl⟩
    have hinj : Set.InjOn f {e ∈ S | w e = 1} := by
      rintro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨ha₁, _⟩ ⟨⟨a₂, b₂⟩, h₂⟩ ⟨ha₂, _⟩ hfeq
      change a₁ = u at ha₁; change a₂ = u at ha₂; change b₁ = b₂ at hfeq
      subst ha₁ ha₂ hfeq; rfl
    have hcard_eq :
        {v : V | ∃ h : (u, v) ∈ domArcSet G k, w ⟨(u, v), h⟩ = 1}.ncard =
          {e ∈ S | w e = 1}.ncard := by
      rw [← himg, ncard_image_of_injOn_finite (Set.toFinite _) hinj]
    have hsum : ∑ e ∈ (Set.toFinite S).toFinset, w e =
        ({e ∈ S | w e = 1}.ncard : ℤ) :=
      sum_binary_eq_ncard_filter (Set.toFinite S) hw
    have hR2u : ∑ e ∈ (Set.toFinite S).toFinset, w e ≤ (k : ℤ) * s u := hR2 u hgt
    rw [hsu, mul_one, hsum, ← hcard_eq] at hR2u
    exact_mod_cast hR2u

/-- For binary `s`, the IP objective `ipObjective s` equals
`(decodeDomAssignment G k s w).dom.ncard`. -/
theorem ipObjective_eq_ncard_dom_decodeDomAssignment [Finite V] {G : SimpleGraph V} {k : ℕ}
    {s : V → ℤ} (w : domArcSet G k → ℤ) (hs : IsBinaryVec s) :
    ipObjective s = ((decodeDomAssignment G k s w).dom.ncard : ℤ) := by
  rw [ipObjective_def, sum_binary_eq_ncard_filter (Set.toFinite Set.univ) hs]
  congr 2; ext v; simp

private lemma eq_zero_of_sum_nonpos {α : Type*} {F : Finset α} {z : α → ℤ}
    (hnonneg : ∀ a ∈ F, 0 ≤ z a) (hsum : ∑ a ∈ F, z a ≤ 0) {a : α} (ha : a ∈ F) :
    z a = 0 := by
  have hle := Finset.single_le_sum hnonneg ha; have h0 := hnonneg a ha; omega

private lemma exists_pos_of_one_le_sum {α : Type*} {F : Finset α} {z : α → ℤ}
    (h1 : 1 ≤ ∑ a ∈ F, z a) : ∃ a ∈ F, 0 < z a := by
  by_contra hnone; push Not at hnone
  have hle := Finset.sum_nonpos fun a ha ↦ hnone a ha; omega

private lemma exists_unmonitored_pred_of_cover_and_cap [Finite V] {G : SimpleGraph V}
    {V_P : Set V} {k : ℕ} {s : V → ℤ} {w : domArcSet G k → ℤ} {y : potProp G V_P → ℤ}
    (hs : IsBinaryVec s) (hw : IsBinaryVec w) (hy : IsBinaryVec y)
    (hR1 : SatisfiesCoverR1 G V_P k s w y) (hR2 : SatisfiesCapR2 G k s w) :
    let ρ := decodeDomAssignment G k s w
    ∀ v ∉ ρ.monitoredSet V_P,
      ∃ v' ∉ ρ.monitoredSet V_P, (precDigraph G (activePropSet y)).Adj v' v := by
  classical
  intro ρ v hvM
  have hv_not_dom : v ∉ ρ.dom := fun hv ↦ hvM (ρ.mem_monitoredSet_self hv)
  have hsv : s v = 0 := (hs v).resolve_right fun h1 ↦ hv_not_dom h1
  have hlow_zero :
      ∑ u ∈ (Set.toFinite {u ∈ G.neighborSet v | (G.neighborSet u).ncard ≤ k}).toFinset,
        s u = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [Set.Finite.mem_toFinset] at hu
    rcases hs u with h0 | h1
    · exact h0
    · have hv_mem : v ∈ ρ u := by
        dsimp only [ρ]; rw [decodeDomAssignment_apply_le h1 hu.2]; exact hu.1.symm
      exact (hvM (ρ.mem_monitoredSet_of_mem_apply hv_mem)).elim
  have hhigh_zero :
      ∑ e ∈ (Set.toFinite {e : domArcSet G k | e.1.2 = v}).toFinset, w e = 0 := by
    refine Finset.sum_eq_zero fun ⟨⟨u, b⟩, hmem⟩ he ↦ ?_
    rw [Set.Finite.mem_toFinset] at he; change b = v at he; subst he
    rcases hw ⟨(u, b), hmem⟩ with h0 | h1
    · exact h0
    · have hu_dom : s u = 1 := by
        by_contra hne
        have hsu0 : s u = 0 := (hs u).resolve_right hne
        have hsum_le :
            ∑ e ∈ (Set.toFinite {e : domArcSet G k | e.1.1 = u}).toFinset, w e ≤ 0 := by
          simpa [hsu0] using hR2 u hmem.2.1
        have hwe0 : w ⟨(u, b), hmem⟩ = 0 :=
          eq_zero_of_sum_nonpos (fun a _ ↦ nonneg_of_isBinaryVec hw a) hsum_le
            ((Set.Finite.mem_toFinset _).mpr rfl)
        omega
      have hv_mem : b ∈ ρ u := by
        dsimp only [ρ]; rw [decodeDomAssignment_apply_gt hu_dom hmem.2.1]; exact ⟨hmem, h1⟩
      exact (hvM (ρ.mem_monitoredSet_of_mem_apply hv_mem)).elim
  have hR1v := hR1 v
  rw [hsv, hlow_zero, hhigh_zero, zero_add, add_zero, zero_add] at hR1v
  obtain ⟨⟨⟨u, b⟩, hp_pot⟩, hpb, hy_pos⟩ := exists_pos_of_one_le_sum hR1v
  rw [Set.Finite.mem_toFinset] at hpb; change b = v at hpb; subst hpb
  have hy1 : y ⟨(u, b), hp_pot⟩ = 1 := (hy ⟨(u, b), hp_pot⟩).resolve_left fun h0 ↦ by omega
  have hu_act : (u, b) ∈ activePropSet y := ⟨hp_pot, hy1⟩
  by_cases huM : u ∈ ρ.monitoredSet V_P
  · have hnot_rem : ¬ G.neighborSet u \ {b} ⊆ ρ.monitoredSet V_P := fun hrem ↦
      hvM (ρ.mem_monitoredSet_of_prop hp_pot.1 huM hp_pot.2 hrem)
    obtain ⟨v', ⟨huv', hv'ne⟩, hv'M⟩ := Set.not_subset.mp hnot_rem
    refine ⟨v', hv'M, mem_psi.mpr ⟨(u, b), hu_act, rfl, Or.inr huv', hv'ne⟩⟩
  · exact ⟨u, huM, mem_psi.mpr ⟨(u, b), hu_act, self_mem_psiSingle_of_ne G hp_pot.2.ne⟩⟩

private lemma exists_cycle_of_forall_pred [Finite V] {D : Digraph V} {N : Set V}
    (hN : N.Nonempty) (hpred : ∀ v ∈ N, ∃ v' ∈ N, D.Adj v' v) :
    ∃ C ∈ cycles D, cycleVerts C ⊆ N := by
  classical
  have hstep : ∀ v : N, ∃ v' : N, D.Adj v'.1 v.1 := fun ⟨v, hv⟩ ↦ by
    obtain ⟨v', hv', hadj⟩ := hpred v hv; exact ⟨⟨v', hv'⟩, hadj⟩
  let f : N → N := fun v ↦ Classical.choose (hstep v)
  have hf_adj : ∀ v : N, D.Adj (f v).1 v.1 := fun v ↦ Classical.choose_spec (hstep v)
  obtain ⟨v₀⟩ := hN.to_subtype
  let seq : ℕ → N := fun n ↦ f^[n] v₀
  have hnot_inj : ¬ Function.Injective seq := fun hinj ↦ by
    have hinf : Infinite N := Infinite.of_injective seq hinj
    exact False.elim (not_finite N)
  rw [Function.not_injective_iff] at hnot_inj
  obtain ⟨i, j, hseq_eq, hij_ne⟩ := hnot_inj
  wlog hij : i < j generalizing i j
  · exact this j i hseq_eq.symm hij_ne.symm (lt_of_le_of_ne (le_of_not_gt hij) hij_ne.symm)
  let P : ℕ → Prop := fun d ↦ 0 < d ∧ ∃ a : ℕ, seq (a + d) = seq a
  have hex : ∃ d : ℕ, P d := ⟨j - i, Nat.sub_pos_of_lt hij, i, by
    rw [Nat.add_sub_of_le hij.le, hseq_eq]⟩
  let d := Nat.find hex
  have hd_spec : P d := Nat.find_spec hex
  have hd_pos : 0 < d := hd_spec.1
  obtain ⟨a, ha_eq⟩ := hd_spec.2
  have hseq_inj : ∀ x y : ℕ, x < d → y < d → seq (a + x) = seq (a + y) → x = y := by
    intro x y hx hy hxy; by_contra hne
    wlog hlt : x < y generalizing x y
    · exact this y x hy hx hxy.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
    have hP : P (y - x) := ⟨Nat.sub_pos_of_lt hlt, a + x, by
      rw [Nat.add_assoc, Nat.add_sub_of_le hlt.le, hxy]⟩
    exact Nat.find_min hex (show y - x < d by omega) hP
  let L : List V := (List.range d).reverse.map fun idx ↦ (seq (a + idx)).1
  have hL_ne : L ≠ [] := by
    simp only [L, ne_eq, List.map_eq_nil_iff, List.reverse_eq_nil_iff, List.range_eq_nil]; omega
  have hL_len : L.length = d := by simp [L]
  have hget : ∀ z (hz : z < L.length), L[z] = (seq (a + (d - 1 - z))).1 := fun z hz ↦ by
    have hz' : z < d := by simpa [hL_len] using hz
    simp only [L, List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range]
  have hL_nd : L.Nodup := by
    refine List.nodup_iff_injective_getElem.mpr fun ⟨x, hx⟩ ⟨y, hy⟩ heq ↦ ?_
    have hx' : x < d := by simpa [hL_len] using hx
    have hy' : y < d := by simpa [hL_len] using hy
    change L[x] = L[y] at heq; rw [hget x hx, hget y hy] at heq
    have hsub_eq := hseq_inj (d - 1 - x) (d - 1 - y) (by omega) (by omega) (Subtype.ext heq)
    have hxy_eq : x = y := by omega
    exact Fin.ext hxy_eq
  have hL_cyc : D.IsDirectedCycle L := by
    refine isDirectedCycle_iff_cycleArcList.mpr ⟨hL_ne, hL_nd, fun e he ↦ ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem he
    have hr' : r < d := by simpa [length_cycleArcList, hL_len] using hr
    have h1 : (cycleArcList L)[r] =
        (L[r]'(by simpa using hr), (L.rotate 1)[r]'(by simpa using hr)) := by
      have hzip : cycleArcList L = L.zip (L.rotate 1) := by
        cases L <;> simp [List.rotate_cons_succ]
      simp only [hzip, List.getElem_zip]
    rw [h1]
    by_cases hlast : r + 1 < d
    · have hrot : (L.rotate 1)[r]'(by simpa using hr) =
          L[r + 1]'(by simpa [hL_len] using hlast) := by
        rw [List.getElem_rotate]; congr 1; exact Nat.mod_eq_of_lt (by simpa [hL_len] using hlast)
      rw [hrot]
      change D.Adj (L[r]'(by simpa [hL_len] using hr')) (L[r + 1]'(by simpa [hL_len] using hlast))
      rw [hget r (by simpa [hL_len] using hr'), hget (r + 1) (by simpa [hL_len] using hlast)]
      have hsucc : d - 1 - r = (d - 1 - (r + 1)) + 1 := by omega
      have hstep_eq : seq (a + (d - 1 - r)) = f (seq (a + (d - 1 - (r + 1)))) := by
        rw [hsucc, ← Nat.add_assoc]; exact Function.iterate_succ_apply' f _ v₀
      rw [hstep_eq]; exact hf_adj _
    · have hreq : r = d - 1 := by omega
      have hrot : (L.rotate 1)[r]'(by simpa using hr) =
          L[0]'(by simpa [hL_len] using hd_pos) := by
        rw [List.getElem_rotate]; congr 1
        rw [hL_len, hreq, show d - 1 + 1 = d by omega, Nat.mod_self]
      rw [hrot]
      change D.Adj (L[r]'(by simpa [hL_len] using hr')) (L[0]'(by simpa [hL_len] using hd_pos))
      rw [hget r (by simpa [hL_len] using hr'), hget 0 (by simpa [hL_len] using hd_pos),
        hreq, Nat.sub_self, Nat.add_zero, Nat.sub_zero]
      have hwrap : seq a = f (seq (a + (d - 1))) := by
        rw [← ha_eq, show a + d = a + (d - 1) + 1 by omega]
        exact Function.iterate_succ_apply' f _ v₀
      rw [hwrap]; exact hf_adj _
  refine ⟨cycleArcSet L, ⟨L, hL_cyc, rfl⟩, fun v hv ↦ ?_⟩
  obtain ⟨w, hvw⟩ := mem_cycleVerts_iff.mp hv
  have hv_mem : v ∈ L := by rw [← map_fst_cycleArcList L]; exact List.mem_map.mpr ⟨(v, w), hvw, rfl⟩
  obtain ⟨idx, -, hx_eq⟩ := List.mem_map.mp hv_mem
  rw [← hx_eq]; exact (seq (a + idx)).2

/-- Core unmonitored-predecessor and cycle lemma: for any binary `(s, w, y)` satisfying `(R1)` and
`(R2)`, if the decoded assignment `decodeDomAssignment G k s w` is not a `k`-CPDF of `(G, V_P)`,
then `activePropSet y` is an FPS containing a directed cycle wholly inside
`(decodeDomAssignment G k s w).monitoredSet V_P`ᶜ. -/
theorem fps_and_unmonitored_cycle_of_cover_and_cap [Finite V] {G : SimpleGraph V} {V_P : Set V}
    {k : ℕ} {s : V → ℤ} {w : domArcSet G k → ℤ} {y : potProp G V_P → ℤ}
    (hs : IsBinaryVec s) (hw : IsBinaryVec w) (hy : IsBinaryVec y)
    (hR1 : SatisfiesCoverR1 G V_P k s w y) (hR2 : SatisfiesCapR2 G k s w)
    (hnot : ¬ (decodeDomAssignment G k s w).IsKCapPowerDom V_P k) :
    IsFPS G V_P (activePropSet y) ∧
      ∃ C ∈ cycles (precDigraph G (activePropSet y)),
        cycleVerts C ⊆ ((decodeDomAssignment G k s w).monitoredSet V_P)ᶜ := by
  let ρ := decodeDomAssignment G k s w
  have hcap : ρ.IsKCapacitated k := isKCapacitated_decodeDomAssignment hw hR2
  have hN_ne : (ρ.monitoredSet V_P)ᶜ.Nonempty := Set.nonempty_compl.mpr fun h ↦ hnot ⟨hcap, h⟩
  obtain ⟨C, hC, hverts⟩ := exists_cycle_of_forall_pred hN_ne
    (exists_unmonitored_pred_of_cover_and_cap hs hw hy hR1 hR2)
  exact ⟨⟨activePropSet_subset_potProp y, ⟨C, hC⟩⟩, C, hC, hverts⟩

/-- Characterization of non-CPDF solutions to partial FPS formulations: every `F_sub`-feasible
solution whose decoded assignment `ρ` is not a `k`-CPDF activates an FPS `activePropSet y` whose
precedence digraph contains a cycle entirely in `(ρ.monitoredSet V_P)ᶜ`. -/
theorem fps_and_unmonitored_cycle_of_isFPSIPSubFeasible [Finite V] {G : SimpleGraph V}
    {V_P : Set V} {k : ℕ} {F_sub : Set (Set (V × V))}
    {s : V → ℤ} {w : domArcSet G k → ℤ} {y : potProp G V_P → ℤ}
    (hfeas : IsFPSIPSubFeasible G V_P k F_sub s w y)
    (hnot : ¬ (decodeDomAssignment G k s w).IsKCapPowerDom V_P k) :
    IsFPS G V_P (activePropSet y) ∧
      ∃ C ∈ cycles (precDigraph G (activePropSet y)),
        cycleVerts C ⊆ ((decodeDomAssignment G k s w).monitoredSet V_P)ᶜ :=
  fps_and_unmonitored_cycle_of_cover_and_cap hfeas.1 hfeas.2.1 hfeas.2.2.1 hfeas.2.2.2.1
    hfeas.2.2.2.2.1 hnot

/-- Soundness of `FPS-IP`: every feasible `(s, w, y)` decodes to a `k`-CPDF `ρ` with
`(ρ.dom.ncard : ℤ) = ipObjective s`. -/
theorem isKCapPowerDom_decodeDomAssignment_of_isFPSIPFeasible [Finite V] {G : SimpleGraph V}
    {V_P : Set V} {k : ℕ} {s : V → ℤ} {w : domArcSet G k → ℤ} {y : potProp G V_P → ℤ}
    (hfeas : IsFPSIPFeasible G V_P k s w y) :
    (decodeDomAssignment G k s w).IsKCapPowerDom V_P k ∧
      ((decodeDomAssignment G k s w).dom.ncard : ℤ) = ipObjective s := by
  refine ⟨?_, (ipObjective_eq_ncard_dom_decodeDomAssignment w hfeas.1).symm⟩
  by_contra hnot
  obtain ⟨hF, -⟩ := fps_and_unmonitored_cycle_of_isFPSIPSubFeasible hfeas hnot
  obtain ⟨F', hF'sub, hF'min⟩ := exists_isMinimalFPS_subset hF (Set.toFinite _)
  have hcut := hfeas.2.2.2.2.2 F' hF'min
  have hsum := sum_filter_val_eq_ncard hF'min.1.1 hfeas.2.2.1 fun p hp ↦ hF'sub hp
  omega

private theorem exists_encoding_of_properCalc [Finite V] {G : SimpleGraph V} {V_P : Set V} {k : ℕ}
    {ρ : DomAssignment G} (hρ : ρ.IsKCapPowerDom V_P k) {steps : List (RuleStep V)}
    (hprop : IsProperCalculation G V_P ρ steps) :
    ∃ (s : V → ℤ) (w : domArcSet G k → ℤ) (y : potProp G V_P → ℤ),
      (decodeDomAssignment G k s w).dom = ρ.dom ∧ ipObjective s = (ρ.dom.ncard : ℤ) ∧
      IsBinaryVec s ∧ IsBinaryVec w ∧ IsBinaryVec y ∧
      SatisfiesCoverR1 G V_P k s w y ∧ SatisfiesCapR2 G k s w ∧
      (∀ C ∈ cycles (fullPrecDigraph G V_P),
        ∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1 ∈ phiCycle G V_P C}).toFinset, y p ≤
          (C.ncard : ℤ) - 1) ∧
      (∀ p : potProp G V_P, y p = 1 ↔ p.1 ∈ appliedPropagations steps) := by
  classical
  let s : V → ℤ := fun v ↦ if v ∈ ρ.dom then 1 else 0
  let w : domArcSet G k → ℤ := fun e ↦ if e.1.2 ∈ ρ e.1.1 then 1 else 0
  let y : potProp G V_P → ℤ := fun p ↦ if p.1 ∈ appliedPropagations steps then 1 else 0
  have hs_bin : IsBinaryVec s := fun v ↦ by dsimp only [s]; split_ifs <;> simp
  have hw_bin : IsBinaryVec w := fun e ↦ by dsimp only [w]; split_ifs <;> simp
  have hy_bin : IsBinaryVec y := fun p ↦ by dsimp only [y]; split_ifs <;> simp
  have hdom_eq : (decodeDomAssignment G k s w).dom = ρ.dom := by
    ext v; simp [decodeDomAssignment, s]
  have hobj : ipObjective s = (ρ.dom.ncard : ℤ) := by
    rw [ipObjective_eq_ncard_dom_decodeDomAssignment w hs_bin, hdom_eq]
  have hy_iff : ∀ p : potProp G V_P, y p = 1 ↔ p.1 ∈ appliedPropagations steps := fun p ↦ by
    dsimp only [y]; split_ifs with h <;> simp [h]
  have hR1 : SatisfiesCoverR1 G V_P k s w y := by
    intro v
    have hv_eval : v ∈ evalSteps steps := by
      rw [(isCalculation_iff_evalSteps_eq_monitoredSet.mp hprop.1).2, hρ.2]; trivial
    obtain ⟨st, hst_mem, hst_target⟩ := List.mem_map.mp hv_eval
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hst_mem
    have hval := hprop.1.1 ⟨i, hi⟩; rw [Fin.getElem_fin, hget] at hval
    have hnonneg_u : ∀ a ∈ (Set.toFinite
        {u ∈ G.neighborSet v | (G.neighborSet u).ncard ≤ k}).toFinset, 0 ≤ s a :=
      fun a _ ↦ nonneg_of_isBinaryVec hs_bin a
    have hnonneg_w : ∀ e ∈ (Set.toFinite {e : domArcSet G k | e.1.2 = v}).toFinset, 0 ≤ w e :=
      fun e _ ↦ nonneg_of_isBinaryVec hw_bin e
    have hnonneg_y : ∀ p ∈ (Set.toFinite {p : potProp G V_P | p.1.2 = v}).toFinset, 0 ≤ y p :=
      fun p _ ↦ nonneg_of_isBinaryVec hy_bin p
    have hsum_u0 := Finset.sum_nonneg hnonneg_u
    have hsum_w0 := Finset.sum_nonneg hnonneg_w
    have hsum_y0 := Finset.sum_nonneg hnonneg_y
    have hsv0 := nonneg_of_isBinaryVec hs_bin v
    cases hst : st with
    | dom u t =>
      rw [hst] at hval hst_target; dsimp only [RuleStep.target_dom] at hst_target
      have htv : t = v := hst_target; subst htv
      rcases hval with ⟨hu_dom, ht_mem⟩
      rcases ht_mem with hvρ | hvu
      · have huv : G.Adj u t := ρ.apply_subset_neighborSet u hvρ
        by_cases hdeg : (G.neighborSet u).ncard ≤ k
        · have hu_fin : u ∈ (Set.toFinite
              {u ∈ G.neighborSet t | (G.neighborSet u).ncard ≤ k}).toFinset := by
            rw [Set.Finite.mem_toFinset]; exact ⟨huv.symm, hdeg⟩
          have hle := Finset.single_le_sum hnonneg_u hu_fin
          have hsu1 : s u = 1 := by simp [s, hu_dom]
          omega
        · have he_dom : (u, t) ∈ domArcSet G k :=
            mem_domArcSet_finite.mpr ⟨lt_of_not_ge hdeg, huv⟩
          have he_fin : (⟨(u, t), he_dom⟩ : domArcSet G k) ∈
              (Set.toFinite {e : domArcSet G k | e.1.2 = t}).toFinset := by
            rw [Set.Finite.mem_toFinset]; rfl
          have hle := Finset.single_le_sum hnonneg_w he_fin
          have hwe1 : w ⟨(u, t), he_dom⟩ = 1 := by simp [w, hvρ]
          omega
      · have htu : t = u := hvu; subst htu
        have hst1 : s t = 1 := by simp [s, hu_dom]
        omega
    | prop u t =>
      rw [hst] at hval hst_target; dsimp only [RuleStep.target_prop] at hst_target
      have htv : t = v := hst_target; subst htv
      have hp_pot : (u, t) ∈ potProp G V_P := ⟨hval.1.1, hval.2.1⟩
      have hp_fin : (⟨(u, t), hp_pot⟩ : potProp G V_P) ∈
          (Set.toFinite {p : potProp G V_P | p.1.2 = t}).toFinset := by
        rw [Set.Finite.mem_toFinset]; rfl
      have hle := Finset.single_le_sum hnonneg_y hp_fin
      have hst_in : RuleStep.prop u t ∈ steps := by rw [← hst, ← hget]; exact List.getElem_mem hi
      have hyp1 : y ⟨(u, t), hp_pot⟩ = 1 := (hy_iff ⟨(u, t), hp_pot⟩).mpr hst_in
      omega
  have hR2 : SatisfiesCapR2 G k s w := by
    intro v hdeg
    by_cases hv_dom : v ∈ ρ.dom
    · have hsv1 : s v = 1 := by simp [s, hv_dom]
      let S : Set (domArcSet G k) := {e : domArcSet G k | e.1.1 = v}
      let f : domArcSet G k → V := fun e ↦ e.1.2
      have himg : f '' {e ∈ S | w e = 1} ⊆ ρ v := by
        rintro _ ⟨⟨⟨a, b⟩, hab⟩, ⟨ha, hwe1⟩, rfl⟩
        change a = v at ha; subst ha
        change (if b ∈ ρ a then (1 : ℤ) else 0) = 1 at hwe1
        by_cases hb : b ∈ ρ a
        · exact hb
        · simp [hb] at hwe1
      have hinj : Set.InjOn f {e ∈ S | w e = 1} := by
        rintro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨ha₁, _⟩ ⟨⟨a₂, b₂⟩, h₂⟩ ⟨ha₂, _⟩ hfeq
        change a₁ = v at ha₁; change a₂ = v at ha₂; change b₁ = b₂ at hfeq
        subst ha₁ ha₂ hfeq; rfl
      have hcard_le : {e ∈ S | w e = 1}.ncard ≤ (ρ v).ncard := by
        rw [← ncard_image_of_injOn_finite (Set.toFinite _) hinj]
        exact Set.ncard_le_ncard himg (Set.toFinite _)
      have hsum : ∑ e ∈ (Set.toFinite S).toFinset, w e = ({e ∈ S | w e = 1}.ncard : ℤ) :=
        sum_binary_eq_ncard_filter (Set.toFinite S) hw_bin
      rw [hsv1, mul_one, hsum]
      exact_mod_cast hcard_le.trans (hρ.1 v hv_dom).2
    · have hsv0 : s v = 0 := by simp [s, hv_dom]
      have hsum0 : ∑ e ∈ (Set.toFinite {e : domArcSet G k | e.1.1 = v}).toFinset, w e = 0 := by
        refine Finset.sum_eq_zero fun ⟨⟨a, b⟩, hab⟩ he ↦ ?_
        rw [Set.Finite.mem_toFinset] at he; change a = v at he; subst he
        have hnot : b ∉ ρ a := fun hb ↦ hv_dom (ρ.mem_dom_and_adj_of_mem_apply hb).1
        simp [w, hnot]
      rw [hsv0, mul_zero, hsum0]
  have hEFPS : ∀ C ∈ cycles (fullPrecDigraph G V_P),
      ∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1 ∈ phiCycle G V_P C}).toFinset, y p ≤
        (C.ncard : ℤ) - 1 := by
    intro C hC
    let A : Set (potProp G V_P) := {p : potProp G V_P | p.1 ∈ phiCycle G V_P C}
    have hsum : ∑ p ∈ (Set.toFinite A).toFinset, y p = ({p ∈ A | y p = 1}.ncard : ℤ) :=
      sum_binary_eq_ncard_filter (Set.toFinite A) hy_bin
    have himg : Subtype.val '' {p ∈ A | y p = 1} =
        appliedPropagations steps ∩ phiCycle G V_P C := by
      ext q
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨p, hp⟩, ⟨hqC, hyp1⟩, rfl⟩
        exact ⟨(hy_iff ⟨p, hp⟩).mp hyp1, hqC⟩
      · rintro ⟨hqR, hqC⟩
        have hq_pot : q ∈ potProp G V_P := appliedPropagations_subset_potProp hprop.1.1 hqR
        exact ⟨⟨q, hq_pot⟩, ⟨hqC, (hy_iff ⟨q, hq_pot⟩).mpr hqR⟩, rfl⟩
    have hcard_eq :
        {p ∈ A | y p = 1}.ncard = (appliedPropagations steps ∩ phiCycle G V_P C).ncard := by
      rw [← himg, ncard_image_of_injOn_finite (Set.toFinite _) Subtype.val_injective.injOn]
    have hle := ncard_appliedPropagations_inter_phiCycle_le hC hprop
    have hpos : 0 < C.ncard := pos_ncard_of_mem_cycles hC
    rw [hsum, hcard_eq]; omega
  exact ⟨s, w, y, hdom_eq, hobj, hs_bin, hw_bin, hy_bin, hR1, hR2, hEFPS, hy_iff⟩

/-- Completeness of `FPS-IP`: every `k`-CPDF `ρ` admits a feasible `(s, w, y)` of `FPS-IP` with
`(decodeDomAssignment G k s w).dom = ρ.dom` and `ipObjective s = (ρ.dom.ncard : ℤ)`. -/
theorem exists_isFPSIPFeasible_of_isKCapPowerDom [Finite V] {G : SimpleGraph V} {V_P : Set V}
    {k : ℕ} {ρ : DomAssignment G} (hρ : ρ.IsKCapPowerDom V_P k) :
    ∃ (s : V → ℤ) (w : domArcSet G k → ℤ) (y : potProp G V_P → ℤ),
      IsFPSIPFeasible G V_P k s w y ∧ (decodeDomAssignment G k s w).dom = ρ.dom ∧
      ipObjective s = (ρ.dom.ncard : ℤ) := by
  obtain ⟨steps, hprop⟩ := exists_isProperCalculation G V_P ρ
  obtain ⟨s, w, y, hdom, hobj, hs, hw, hy, hR1, hR2, hEFPS, -⟩ :=
    exists_encoding_of_properCalc hρ hprop
  have hFPS : SatisfiesFPSCuts G V_P (minimalFPSFamily G V_P) y := by
    intro F hF
    obtain ⟨hCfull, -, hsub_phi, hcard_eq⟩ := hF.subset_phiCycle_uniqueCycle
    have hle_sum :
        ∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1 ∈ F}).toFinset, y p ≤
          ∑ p ∈ (Set.toFinite
            {p : potProp G V_P | p.1 ∈ phiCycle G V_P (uniqueCycleOfMinimalFPS G V_P F)}).toFinset,
            y p := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ ↦ nonneg_of_isBinaryVec hy p)
      intro p hp; rw [Set.Finite.mem_toFinset] at hp ⊢; exact hsub_phi hp
    have hCcut := hEFPS _ hCfull
    omega
  exact ⟨s, w, y, ⟨hs, hw, hy, hR1, hR2, hFPS⟩, hdom, hobj⟩

/-- Exact optimality characterization for `FPS-IP`: `(cpdsNumber G V_P k : ℤ)` is the least
objective value achieved by feasible solutions `(s, w, y)`. -/
theorem isLeast_fpsip_ipObjective [Finite V] (G : SimpleGraph V) (V_P : Set V) (k : ℕ) :
    IsLeast {z : ℤ | ∃ s w y, IsFPSIPFeasible G V_P k s w y ∧ ipObjective s = z}
      (cpdsNumber G V_P k : ℤ) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨ρ, hρ, hcard⟩ := exists_isKCapPowerDom_ncard_eq_cpdsNumber G V_P k
    obtain ⟨s, w, y, hfeas, -, hobj⟩ := exists_isFPSIPFeasible_of_isKCapPowerDom hρ
    exact ⟨s, w, y, hfeas, hobj.trans (congrArg Nat.cast hcard)⟩
  · rintro z ⟨s, w, y, hfeas, rfl⟩
    obtain ⟨hρ, hcard⟩ := isKCapPowerDom_decodeDomAssignment_of_isFPSIPFeasible hfeas
    rw [← hcard]; exact_mod_cast cpdsNumber_le_of_isKCapPowerDom hρ

/-- Conditional-infimum formulation of exact `FPS-IP` optimality. -/
theorem sInf_fpsip_ipObjective_eq_cpdsNumber [Finite V] (G : SimpleGraph V) (V_P : Set V)
    (k : ℕ) :
    sInf {z : ℤ | ∃ s w y, IsFPSIPFeasible G V_P k s w y ∧ ipObjective s = z} =
      (cpdsNumber G V_P k : ℤ) :=
  (isLeast_fpsip_ipObjective G V_P k).csInf_eq

end DecodingAndCorrectness

/-! ### 3. Incoming/Outgoing Tightening (`InP`, `OutP`) and Extended FPS Formulation (`EFPS-IP`) -/

section TighteningAndEFPS

variable {V : Type*}

/-- Incoming propagation tightening `(InP)`: at most one propagation in `y` enters any vertex `v`.
-/
def SatisfiesInP [Finite V] (G : SimpleGraph V) (V_P : Set V) (y : potProp G V_P → ℤ) : Prop :=
  ∀ v : V, ∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1.2 = v}).toFinset, y p ≤ 1

theorem satisfiesInP_def [Finite V] (G : SimpleGraph V) (V_P : Set V) (y : potProp G V_P → ℤ) :
    SatisfiesInP G V_P y =
      (∀ v : V, ∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1.2 = v}).toFinset, y p ≤ 1) := rfl

@[grind =]
theorem satisfiesInP_iff [Finite V] {G : SimpleGraph V} {V_P : Set V} {y : potProp G V_P → ℤ} :
    SatisfiesInP G V_P y ↔
      ∀ v : V, ∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1.2 = v}).toFinset, y p ≤ 1 := .rfl

/-- Unstrengthened outgoing propagation constraint at zero-injection vertices: at most one
propagation leaves each `v ∈ V_P`. -/
def SatisfiesJovOutP [Finite V] (G : SimpleGraph V) (V_P : Set V)
    (y : potProp G V_P → ℤ) : Prop :=
  ∀ v ∈ V_P, ∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1.1 = v}).toFinset, y p ≤ 1

theorem satisfiesJovOutP_def [Finite V] (G : SimpleGraph V) (V_P : Set V)
    (y : potProp G V_P → ℤ) :
    SatisfiesJovOutP G V_P y =
      (∀ v ∈ V_P, ∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1.1 = v}).toFinset, y p ≤ 1) := rfl

@[grind =]
theorem satisfiesJovOutP_iff [Finite V] {G : SimpleGraph V} {V_P : Set V}
    {y : potProp G V_P → ℤ} :
    SatisfiesJovOutP G V_P y ↔
      ∀ v ∈ V_P, ∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1.1 = v}).toFinset, y p ≤ 1 := .rfl

/-- When `v ∈ V_P` has degree `2`, the pair `{(v, u) | u ∈ G.neighborSet v}` belongs to
`minFPS2 G V_P ⊆ minimalFPSFamily G V_P` and its FPS cut equals the `SatisfiesJovOutP` inequality
at `v`. -/
theorem outPropSet_mem_minFPS2_of_ncard_eq_two [Finite V] {G : SimpleGraph V} {V_P : Set V}
    {v : V} (hv : v ∈ V_P) (hdeg : (G.neighborSet v).ncard = 2) :
    let F : Set (V × V) := {(v, u) | u ∈ G.neighborSet v}
    F ∈ minFPS2 G V_P ∧ F ∈ minimalFPSFamily G V_P ∧
      ∀ y : potProp G V_P → ℤ,
        (∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1 ∈ F}).toFinset, y p ≤ (F.ncard : ℤ) - 1) ↔
          (∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1.1 = v}).toFinset, y p ≤ 1) := by
  classical
  intro F
  obtain ⟨u₁, u₂, hne, hset⟩ := Set.ncard_eq_two.mp hdeg
  have hu₁ : u₁ ∈ G.neighborSet v := hset ▸ Set.mem_insert u₁ {u₂}
  have hu₂ : u₂ ∈ G.neighborSet v := hset ▸ Set.mem_insert_of_mem u₁ rfl
  have hF_eq : F = {(v, u₁), (v, u₂)} := by
    ext ⟨a, b⟩
    simp only [F, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    refine ⟨?_, fun h ↦ h.elim (fun ⟨rfl, rfl⟩ ↦ ⟨b, hu₁, rfl, rfl⟩)
      (fun ⟨rfl, rfl⟩ ↦ ⟨b, hu₂, rfl, rfl⟩)⟩
    rintro ⟨w, hw, rfl, rfl⟩; rw [hset] at hw
    exact hw.imp (fun h ↦ ⟨rfl, h⟩) (fun h ↦ ⟨rfl, h⟩)
  have hF_min2 : F ∈ minFPS2 G V_P := hF_eq ▸ mem_minFPS2_case3 hv hu₁ hu₂ hne
  have hF_card : F.ncard = 2 := by rw [hF_eq, Set.ncard_pair fun h ↦ hne (Prod.mk.inj h).2]
  have hfin_eq : (Set.toFinite {p : potProp G V_P | p.1 ∈ F}).toFinset =
      (Set.toFinite {p : potProp G V_P | p.1.1 = v}).toFinset := by
    ext ⟨⟨a, b⟩, hab⟩
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, F]
    exact ⟨fun ⟨_, _, heq⟩ ↦ (Prod.mk.inj heq).1.symm, fun h ↦ ⟨b, h ▸ hab.2, h ▸ rfl⟩⟩
  refine ⟨hF_min2, hF_min2.1, fun y ↦ ?_⟩
  rw [hfin_eq, hF_card]; norm_num

/-- For any nonnegative `y` satisfying `SatisfiesJovOutP` at `v ∈ V_P`, `y` satisfies the FPS cut
for every pair `{(v, u), (v, w)}` of distinct outgoing propagations from `v` (`u, w ∈ N(v)`). -/
theorem satisfiesFPSCut_pair_of_satisfiesJovOutP [Finite V] {G : SimpleGraph V} {V_P : Set V}
    {v u w : V} (hv : v ∈ V_P) (hu : u ∈ G.neighborSet v) (hw : w ∈ G.neighborSet v)
    (hne : u ≠ w) {y : potProp G V_P → ℤ} (hy_nonneg : ∀ p, 0 ≤ y p)
    (hJov : SatisfiesJovOutP G V_P y) :
    let F : Set (V × V) := {(v, u), (v, w)}
    F ∈ minFPS2 G V_P ∧
      ∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1 ∈ F}).toFinset, y p ≤ (F.ncard : ℤ) - 1 := by
  classical
  intro F
  have hF_card : F.ncard = 2 := Set.ncard_pair fun h ↦ hne (Prod.mk.inj h).2
  have hsub : (Set.toFinite {p : potProp G V_P | p.1 ∈ F}).toFinset ⊆
      (Set.toFinite {p : potProp G V_P | p.1.1 = v}).toFinset := by
    intro ⟨⟨a, b⟩, hab⟩ hp; rw [Set.Finite.mem_toFinset] at hp ⊢
    rcases hp with h | h <;> exact (Prod.mk.inj h).1
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ hy_nonneg p
  have hJov_v := hJov v hv
  refine ⟨mem_minFPS2_case3 hv hu hw hne, ?_⟩
  rw [hF_card]; exact hle.trans (by omega)

/-- Strengthened outgoing propagation constraints `(OutP)` at zero-injection vertices `v ∈ V_P`,
forcing zero outgoing propagations whenever `δ(v) ≤ k` and `s v = 1`. -/
def SatisfiesOutP [Finite V] (G : SimpleGraph V) (V_P : Set V) (k : ℕ) (s : V → ℤ)
    (y : potProp G V_P → ℤ) : Prop :=
  (∀ v ∈ V_P, (G.neighborSet v).ncard ≤ k →
    ∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1.1 = v}).toFinset, y p ≤ 1 - s v) ∧
  (∀ v ∈ V_P, k < (G.neighborSet v).ncard →
    ∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1.1 = v}).toFinset, y p ≤ 1)

theorem satisfiesOutP_def [Finite V] (G : SimpleGraph V) (V_P : Set V) (k : ℕ) (s : V → ℤ)
    (y : potProp G V_P → ℤ) :
    SatisfiesOutP G V_P k s y =
      ((∀ v ∈ V_P, (G.neighborSet v).ncard ≤ k →
        ∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1.1 = v}).toFinset, y p ≤ 1 - s v) ∧
      (∀ v ∈ V_P, k < (G.neighborSet v).ncard →
        ∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1.1 = v}).toFinset, y p ≤ 1)) := rfl

@[grind =]
theorem satisfiesOutP_iff [Finite V] {G : SimpleGraph V} {V_P : Set V} {k : ℕ} {s : V → ℤ}
    {y : potProp G V_P → ℤ} :
    SatisfiesOutP G V_P k s y ↔
      (∀ v ∈ V_P, (G.neighborSet v).ncard ≤ k →
        ∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1.1 = v}).toFinset, y p ≤ 1 - s v) ∧
      (∀ v ∈ V_P, k < (G.neighborSet v).ncard →
        ∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1.1 = v}).toFinset, y p ≤ 1) := .rfl

/-- `SatisfiesOutP` dominates `SatisfiesJovOutP` whenever `s` is nonnegative (in particular for
binary `s`). -/
theorem SatisfiesOutP.satisfiesJovOutP [Finite V] {G : SimpleGraph V} {V_P : Set V} {k : ℕ}
    {s : V → ℤ} {y : potProp G V_P → ℤ} (hOut : SatisfiesOutP G V_P k s y)
    (hs_nonneg : ∀ v : V, 0 ≤ s v) : SatisfiesJovOutP G V_P y := by
  intro v hv
  by_cases hdeg : (G.neighborSet v).ncard ≤ k
  · have h1 := hOut.1 v hv hdeg; have hsv := hs_nonneg v; omega
  · exact hOut.2 v hv (lt_of_not_ge hdeg)

/-- Extended forbidden propagation set cuts indexed by a family `C_sub` of directed cycles. -/
def SatisfiesEFPSCuts [Finite V] (G : SimpleGraph V) (V_P : Set V)
    (C_sub : Set (Set (V × V))) (y : potProp G V_P → ℤ) : Prop :=
  ∀ C ∈ C_sub,
    ∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1 ∈ phiCycle G V_P C}).toFinset, y p ≤
      (C.ncard : ℤ) - 1

theorem satisfiesEFPSCuts_def [Finite V] (G : SimpleGraph V) (V_P : Set V)
    (C_sub : Set (Set (V × V))) (y : potProp G V_P → ℤ) :
    SatisfiesEFPSCuts G V_P C_sub y =
      (∀ C ∈ C_sub,
        ∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1 ∈ phiCycle G V_P C}).toFinset, y p ≤
          (C.ncard : ℤ) - 1) := rfl

@[grind =]
theorem satisfiesEFPSCuts_iff [Finite V] {G : SimpleGraph V} {V_P : Set V}
    {C_sub : Set (Set (V × V))} {y : potProp G V_P → ℤ} :
    SatisfiesEFPSCuts G V_P C_sub y ↔
      ∀ C ∈ C_sub,
        ∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1 ∈ phiCycle G V_P C}).toFinset, y p ≤
          (C.ncard : ℤ) - 1 := .rfl

theorem SatisfiesEFPSCuts.mono [Finite V] {G : SimpleGraph V} {V_P : Set V}
    {C₁ C₂ : Set (Set (V × V))} (hsub : C₁ ⊆ C₂) {y : potProp G V_P → ℤ}
    (hy : SatisfiesEFPSCuts G V_P C₂ y) : SatisfiesEFPSCuts G V_P C₁ y :=
  fun C hC ↦ hy C (hsub hC)

/-- Feasibility predicate for the partial EFPS formulation parameterized by a cycle subfamily
`C_sub`. -/
def IsEFPSIPSubFeasible [Finite V] (G : SimpleGraph V) (V_P : Set V) (k : ℕ)
    (C_sub : Set (Set (V × V))) (s : V → ℤ) (w : domArcSet G k → ℤ)
    (y : potProp G V_P → ℤ) : Prop :=
  IsBinaryVec s ∧ IsBinaryVec w ∧ IsBinaryVec y ∧
    SatisfiesCoverR1 G V_P k s w y ∧ SatisfiesCapR2 G k s w ∧ SatisfiesEFPSCuts G V_P C_sub y

theorem isEFPSIPSubFeasible_def [Finite V] (G : SimpleGraph V) (V_P : Set V) (k : ℕ)
    (C_sub : Set (Set (V × V))) (s : V → ℤ) (w : domArcSet G k → ℤ)
    (y : potProp G V_P → ℤ) :
    IsEFPSIPSubFeasible G V_P k C_sub s w y =
      (IsBinaryVec s ∧ IsBinaryVec w ∧ IsBinaryVec y ∧
        SatisfiesCoverR1 G V_P k s w y ∧ SatisfiesCapR2 G k s w ∧
        SatisfiesEFPSCuts G V_P C_sub y) := rfl

@[grind =]
theorem isEFPSIPSubFeasible_iff [Finite V] {G : SimpleGraph V} {V_P : Set V} {k : ℕ}
    {C_sub : Set (Set (V × V))} {s : V → ℤ} {w : domArcSet G k → ℤ} {y : potProp G V_P → ℤ} :
    IsEFPSIPSubFeasible G V_P k C_sub s w y ↔
      IsBinaryVec s ∧ IsBinaryVec w ∧ IsBinaryVec y ∧
        SatisfiesCoverR1 G V_P k s w y ∧ SatisfiesCapR2 G k s w ∧
        SatisfiesEFPSCuts G V_P C_sub y := .rfl

/-- Feasibility predicate for the full extended forbidden propagation set formulation `EFPS-IP`. -/
def IsEFPSIPFeasible [Finite V] (G : SimpleGraph V) (V_P : Set V) (k : ℕ)
    (s : V → ℤ) (w : domArcSet G k → ℤ) (y : potProp G V_P → ℤ) : Prop :=
  IsEFPSIPSubFeasible G V_P k (cycles (fullPrecDigraph G V_P)) s w y

theorem isEFPSIPFeasible_def [Finite V] (G : SimpleGraph V) (V_P : Set V) (k : ℕ)
    (s : V → ℤ) (w : domArcSet G k → ℤ) (y : potProp G V_P → ℤ) :
    IsEFPSIPFeasible G V_P k s w y =
      IsEFPSIPSubFeasible G V_P k (cycles (fullPrecDigraph G V_P)) s w y := rfl

@[grind =]
theorem isEFPSIPFeasible_iff [Finite V] {G : SimpleGraph V} {V_P : Set V} {k : ℕ}
    {s : V → ℤ} {w : domArcSet G k → ℤ} {y : potProp G V_P → ℤ} :
    IsEFPSIPFeasible G V_P k s w y ↔
      IsEFPSIPSubFeasible G V_P k (cycles (fullPrecDigraph G V_P)) s w y := .rfl

theorem IsEFPSIPFeasible.subFeasible [Finite V] {G : SimpleGraph V} {V_P : Set V} {k : ℕ}
    {C_sub : Set (Set (V × V))} (hsub : C_sub ⊆ cycles (fullPrecDigraph G V_P)) {s : V → ℤ}
    {w : domArcSet G k → ℤ} {y : potProp G V_P → ℤ} (h : IsEFPSIPFeasible G V_P k s w y) :
    IsEFPSIPSubFeasible G V_P k C_sub s w y :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.mono hsub⟩

/-- Polyhedral dominance of EFPS cuts over minimal FPS cuts on arbitrary nonnegative real vectors
`y : potProp G V_P → ℝ`: every EFPS cut dominates the FPS cut of every minimal FPS contained in
`phiCycle G V_P C`. -/
theorem satisfiesEFPSCuts_imp_satisfiesFPSCuts_real [Finite V] {G : SimpleGraph V} {V_P : Set V}
    {y : potProp G V_P → ℝ} (hy_nonneg : ∀ p, 0 ≤ y p)
    (hEFPS : ∀ C ∈ cycles (fullPrecDigraph G V_P),
      ∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1 ∈ phiCycle G V_P C}).toFinset, y p ≤
        (C.ncard : ℝ) - 1) :
    ∀ F ∈ minimalFPSFamily G V_P,
      ∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1 ∈ F}).toFinset, y p ≤ (F.ncard : ℝ) - 1 := by
  intro F hF
  obtain ⟨hCfull, -, hsub_phi, hcard_eq⟩ := hF.subset_phiCycle_uniqueCycle
  have hle_sum :
      ∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1 ∈ F}).toFinset, y p ≤
        ∑ p ∈ (Set.toFinite
          {p : potProp G V_P | p.1 ∈ phiCycle G V_P (uniqueCycleOfMinimalFPS G V_P F)}).toFinset,
          y p := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ ↦ hy_nonneg p)
    intro p hp; rw [Set.Finite.mem_toFinset] at hp ⊢; exact hsub_phi hp
  rw [hcard_eq]; exact hle_sum.trans (hEFPS _ hCfull)

/-- Every `EFPS-IP`-feasible solution is `FPS-IP`-feasible (and hence decodes to a `k`-CPDF). -/
theorem IsEFPSIPFeasible.isFPSIPFeasible [Finite V] {G : SimpleGraph V} {V_P : Set V} {k : ℕ}
    {s : V → ℤ} {w : domArcSet G k → ℤ} {y : potProp G V_P → ℤ}
    (h : IsEFPSIPFeasible G V_P k s w y) :
    IsFPSIPFeasible G V_P k s w y := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun F hF ↦ ?_⟩
  let yR : potProp G V_P → ℝ := fun p ↦ (y p : ℝ)
  have hnonneg_R : ∀ p, 0 ≤ yR p := fun p ↦ by
    change (0 : ℝ) ≤ (y p : ℝ); exact_mod_cast nonneg_of_isBinaryVec h.2.2.1 p
  have hEFPS_R : ∀ C ∈ cycles (fullPrecDigraph G V_P),
      ∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1 ∈ phiCycle G V_P C}).toFinset, yR p ≤
        (C.ncard : ℝ) - 1 := fun C hC ↦ by
    have hC_int := h.2.2.2.2.2 C hC
    have hcast :
        ∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1 ∈ phiCycle G V_P C}).toFinset, yR p =
          ((∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1 ∈ phiCycle G V_P C}).toFinset, y p : ℤ) :
            ℝ) := by push_cast; rfl
    rw [hcast]; exact le_trans (Int.cast_le.mpr hC_int) (by push_cast; rfl)
  have hle_R := satisfiesEFPSCuts_imp_satisfiesFPSCuts_real hnonneg_R hEFPS_R F hF
  have hcastF :
      ((∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1 ∈ F}).toFinset, y p : ℤ) : ℝ) =
        ∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1 ∈ F}).toFinset, yR p := by push_cast; rfl
  exact Int.cast_le.mp (by rw [hcastF]; exact le_trans hle_R (by push_cast; rfl))

/-- Strong encoding theorem: every `k`-CPDF `ρ` admits a feasible `(s, w, y)` of `EFPS-IP` (and
hence `FPS-IP`) simultaneously satisfying both `InP` and `OutP`, with identical domain
`(decodeDomAssignment G k s w).dom = ρ.dom` and objective `ipObjective s = (ρ.dom.ncard : ℤ)`. -/
theorem exists_domFirst_encoding_of_isKCapPowerDom [Finite V] {G : SimpleGraph V} {V_P : Set V}
    {k : ℕ} {ρ : DomAssignment G} (hρ : ρ.IsKCapPowerDom V_P k) :
    ∃ (s : V → ℤ) (w : domArcSet G k → ℤ) (y : potProp G V_P → ℤ),
      IsEFPSIPFeasible G V_P k s w y ∧
      IsFPSIPFeasible G V_P k s w y ∧
      SatisfiesInP G V_P y ∧
      SatisfiesOutP G V_P k s y ∧
      (decodeDomAssignment G k s w).dom = ρ.dom ∧
      ipObjective s = (ρ.dom.ncard : ℤ) := by
  classical
  let ρ' := ρ.upgradeLowDegree k
  have hρ' : ρ'.IsKCapPowerDom V_P k :=
    ⟨hρ.1.upgradeLowDegree,
      Set.eq_univ_of_univ_subset (hρ.2 ▸ ρ.monitoredSet_upgradeLowDegree V_P k)⟩
  obtain ⟨domSteps, propSteps, hprop, hdom_only, hdom_eval, hprop_only⟩ :=
    exists_domFirst_isProperCalculation G V_P ρ'
  obtain ⟨s, w, y, hdom_eq, hobj, hs, hw, hy, hR1, hR2, hEFPS, hy_iff⟩ :=
    exists_encoding_of_properCalc hρ' hprop
  have hEFPS_feas : IsEFPSIPFeasible G V_P k s w y := ⟨hs, hw, hy, hR1, hR2, hEFPS⟩
  have hFPS_feas : IsFPSIPFeasible G V_P k s w y := hEFPS_feas.isFPSIPFeasible
  have hInP : SatisfiesInP G V_P y := by
    intro v
    let S : Set (potProp G V_P) := {p : potProp G V_P | p.1.2 = v}
    rw [sum_binary_eq_ncard_filter (Set.toFinite S) hy]
    have hsub : {p ∈ S | y p = 1}.ncard ≤ 1 := by
      refine (Set.ncard_le_one (Set.toFinite _)).mpr ?_
      rintro ⟨p₁, hp₁⟩ ⟨hp₁_v, hy₁⟩ ⟨p₂, hp₂⟩ ⟨hp₂_v, hy₂⟩
      exact Subtype.ext (noRedundantIncoming_appliedPropagations hprop
        ((hy_iff ⟨p₁, hp₁⟩).mp hy₁) ((hy_iff ⟨p₂, hp₂⟩).mp hy₂) (hp₁_v.trans hp₂_v.symm))
    exact_mod_cast hsub
  have himg_snd : Prod.snd '' appliedPropagations (domSteps ++ propSteps) =
      ρ'.monitoredSet V_P \ (ρ'.dom ∪ ⋃ z ∈ ρ'.dom, ρ' z) :=
    image_snd_appliedPropagations_domFirst hprop hdom_only hdom_eval hprop_only
  have hout_le_one : ∀ v ∈ V_P,
      ∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1.1 = v}).toFinset, y p ≤ 1 := by
    intro v hvP
    let S : Set (potProp G V_P) := {p : potProp G V_P | p.1.1 = v}
    rw [sum_binary_eq_ncard_filter (Set.toFinite S) hy]
    have hle_one : {p ∈ S | y p = 1}.ncard ≤ 1 := by
      refine (Set.ncard_le_one (Set.toFinite _)).mpr ?_
      rintro ⟨⟨a₁, u₁⟩, hp₁⟩ ⟨ha₁, hy₁⟩ ⟨⟨a₂, u₂⟩, hp₂⟩ ⟨ha₂, hy₂⟩
      change a₁ = v at ha₁; change a₂ = v at ha₂
      by_contra hne
      have hu_ne : u₁ ≠ u₂ := fun hu ↦ hne (Subtype.ext (Prod.ext (ha₁.trans ha₂.symm) hu))
      have hp₁' : (v, u₁) ∈ potProp G V_P := ha₁ ▸ hp₁
      have hp₂' : (v, u₂) ∈ potProp G V_P := ha₂ ▸ hp₂
      have hy₁' : y ⟨(v, u₁), hp₁'⟩ = 1 := by simpa [ha₁] using hy₁
      have hy₂' : y ⟨(v, u₂), hp₂'⟩ = 1 := by simpa [ha₂] using hy₂
      let Fpair : Set (V × V) := {(v, u₁), (v, u₂)}
      have hmin2 := mem_minFPS2_case3 hvP hp₁'.2 hp₂'.2 hu_ne
      have hcut := hFPS_feas.2.2.2.2.2 Fpair hmin2.1
      have hpair : ({⟨(v, u₁), hp₁'⟩, ⟨(v, u₂), hp₂'⟩} : Finset (potProp G V_P)) ⊆
          (Set.toFinite {p : potProp G V_P | p.1 ∈ Fpair}).toFinset := by
        intro x hx; rw [Set.Finite.mem_toFinset]
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Set.mem_insert _ _
        · rw [Finset.mem_singleton.mp hx']; exact Set.mem_insert_of_mem _ rfl
      have hp_ne : (⟨(v, u₁), hp₁'⟩ : potProp G V_P) ≠ ⟨(v, u₂), hp₂'⟩ := fun h ↦
        hu_ne (congrArg (fun x ↦ x.1.2) h)
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair
        (fun p _ _ ↦ nonneg_of_isBinaryVec hy p)
      rw [Finset.sum_pair hp_ne, hy₁', hy₂'] at hle
      have hcard2 : Fpair.ncard = 2 := Set.ncard_pair fun h ↦ hu_ne (Prod.mk.inj h).2
      omega
    exact_mod_cast hle_one
  have hOutP : SatisfiesOutP G V_P k s y := by
    refine ⟨fun v hvP hdeg ↦ ?_, fun v hvP _ ↦ hout_le_one v hvP⟩
    by_cases hsv1 : s v = 1
    · have hv_dom : v ∈ ρ'.dom := hdom_eq ▸ hsv1
      have hsum0 : ∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1.1 = v}).toFinset, y p = 0 := by
        refine Finset.sum_eq_zero fun ⟨⟨a, u⟩, hp⟩ ha ↦ ?_
        rw [Set.Finite.mem_toFinset] at ha
        change a = v at ha
        have hp' : (v, u) ∈ potProp G V_P := ha ▸ hp
        rcases hy ⟨(a, u), hp⟩ with h0 | h1
        · exact h0
        · exfalso
          have h1' : y ⟨(v, u), hp'⟩ = 1 := by simpa [ha] using h1
          have hu_sdiff : u ∈ ρ'.monitoredSet V_P \ (ρ'.dom ∪ ⋃ z ∈ ρ'.dom, ρ' z) :=
            himg_snd ▸ ⟨(v, u), (hy_iff ⟨(v, u), hp'⟩).mp h1', rfl⟩
          have hu_nb : u ∈ ρ' v := by
            have hsub : G.neighborSet v ⊆ ρ' v := by
              change G.neighborSet v ⊆
                @ite (Set V) (v ∈ ρ.dom ∧ (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard ≤ k)
                  (Classical.propDecidable _) (G.neighborSet v) (ρ v)
              split_ifs with hcond
              · exact Set.Subset.rfl
              · exact absurd ⟨hv_dom, Set.toFinite _, hdeg⟩ hcond
            exact hsub hp'.2
          exact hu_sdiff.2 (Or.inr (Set.mem_biUnion hv_dom hu_nb))
      rw [hsv1, hsum0]; norm_num
    · have hsv0 : s v = 0 := (hs v).resolve_right hsv1
      rw [hsv0, sub_zero]; exact hout_le_one v hvP
  exact ⟨s, w, y, hEFPS_feas, hFPS_feas, hInP, hOutP,
    by simpa [ρ'] using hdom_eq, by simpa [ρ'] using hobj⟩

private theorem isLeast_cpds_of_sub_fpsip [Finite V] {G : SimpleGraph V} {V_P : Set V} {k : ℕ}
    {P : (V → ℤ) → (domArcSet G k → ℤ) → (potProp G V_P → ℤ) → Prop}
    (h_to_fps : ∀ s w y, P s w y → IsFPSIPFeasible G V_P k s w y)
    (h_from_cpds : ∀ ρ : DomAssignment G, ρ.IsKCapPowerDom V_P k →
      ∃ s w y, P s w y ∧ ipObjective s = (ρ.dom.ncard : ℤ)) :
    IsLeast {z : ℤ | ∃ s w y, P s w y ∧ ipObjective s = z} (cpdsNumber G V_P k : ℤ) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨ρ, hρ, hcard⟩ := exists_isKCapPowerDom_ncard_eq_cpdsNumber G V_P k
    obtain ⟨s, w, y, hP, hobj⟩ := h_from_cpds ρ hρ
    exact ⟨s, w, y, hP, hobj.trans (congrArg Nat.cast hcard)⟩
  · rintro z ⟨s, w, y, hP, rfl⟩
    obtain ⟨hρ, hcard⟩ := isKCapPowerDom_decodeDomAssignment_of_isFPSIPFeasible (h_to_fps s w y hP)
    rw [← hcard]; exact_mod_cast cpdsNumber_le_of_isKCapPowerDom hρ

/-- Exact optimal-value equality for `EFPS-IP`. -/
theorem isLeast_efpsip_ipObjective [Finite V] (G : SimpleGraph V) (V_P : Set V) (k : ℕ) :
    IsLeast {z : ℤ | ∃ s w y, IsEFPSIPFeasible G V_P k s w y ∧ ipObjective s = z}
      (cpdsNumber G V_P k : ℤ) :=
  isLeast_cpds_of_sub_fpsip (fun _ _ _ h ↦ h.isFPSIPFeasible) fun _ hρ ↦ by
    obtain ⟨s, w, y, hEFPS, -, -, -, -, hobj⟩ := exists_domFirst_encoding_of_isKCapPowerDom hρ
    exact ⟨s, w, y, hEFPS, hobj⟩

/-- Exact optimal-value equality for `FPS-IP + InP`. -/
theorem isLeast_fpsip_inP_ipObjective [Finite V] (G : SimpleGraph V) (V_P : Set V) (k : ℕ) :
    IsLeast {z : ℤ | ∃ s w y, IsFPSIPFeasible G V_P k s w y ∧ SatisfiesInP G V_P y ∧
      ipObjective s = z} (cpdsNumber G V_P k : ℤ) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨ρ, hρ, hcard⟩ := exists_isKCapPowerDom_ncard_eq_cpdsNumber G V_P k
    obtain ⟨s, w, y, -, hFPS, hInP, -, -, hobj⟩ := exists_domFirst_encoding_of_isKCapPowerDom hρ
    exact ⟨s, w, y, ⟨hFPS, hInP, hobj.trans (congrArg Nat.cast hcard)⟩⟩
  · rintro z ⟨s, w, y, hFPS, -, rfl⟩
    obtain ⟨hρ, hcard⟩ := isKCapPowerDom_decodeDomAssignment_of_isFPSIPFeasible hFPS
    rw [← hcard]; exact_mod_cast cpdsNumber_le_of_isKCapPowerDom hρ

/-- Exact optimal-value equality for `FPS-IP + OutP`. -/
theorem isLeast_fpsip_outP_ipObjective [Finite V] (G : SimpleGraph V) (V_P : Set V) (k : ℕ) :
    IsLeast {z : ℤ | ∃ s w y, IsFPSIPFeasible G V_P k s w y ∧ SatisfiesOutP G V_P k s y ∧
      ipObjective s = z} (cpdsNumber G V_P k : ℤ) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨ρ, hρ, hcard⟩ := exists_isKCapPowerDom_ncard_eq_cpdsNumber G V_P k
    obtain ⟨s, w, y, -, hFPS, -, hOutP, -, hobj⟩ := exists_domFirst_encoding_of_isKCapPowerDom hρ
    exact ⟨s, w, y, ⟨hFPS, hOutP, hobj.trans (congrArg Nat.cast hcard)⟩⟩
  · rintro z ⟨s, w, y, hFPS, -, rfl⟩
    obtain ⟨hρ, hcard⟩ := isKCapPowerDom_decodeDomAssignment_of_isFPSIPFeasible hFPS
    rw [← hcard]; exact_mod_cast cpdsNumber_le_of_isKCapPowerDom hρ

/-- Exact optimal-value equality for `FPS-IP + InP + OutP`. -/
theorem isLeast_fpsip_inP_outP_ipObjective [Finite V] (G : SimpleGraph V) (V_P : Set V)
    (k : ℕ) :
    IsLeast {z : ℤ | ∃ s w y, IsFPSIPFeasible G V_P k s w y ∧ SatisfiesInP G V_P y ∧
      SatisfiesOutP G V_P k s y ∧ ipObjective s = z} (cpdsNumber G V_P k : ℤ) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨ρ, hρ, hcard⟩ := exists_isKCapPowerDom_ncard_eq_cpdsNumber G V_P k
    obtain ⟨s, w, y, -, hFPS, hInP, hOutP, -, hobj⟩ := exists_domFirst_encoding_of_isKCapPowerDom hρ
    exact ⟨s, w, y, ⟨hFPS, hInP, hOutP, hobj.trans (congrArg Nat.cast hcard)⟩⟩
  · rintro z ⟨s, w, y, hFPS, -, -, rfl⟩
    obtain ⟨hρ, hcard⟩ := isKCapPowerDom_decodeDomAssignment_of_isFPSIPFeasible hFPS
    rw [← hcard]; exact_mod_cast cpdsNumber_le_of_isKCapPowerDom hρ

/-- Exact optimal-value equality for `EFPS-IP + InP`. -/
theorem isLeast_efpsip_inP_ipObjective [Finite V] (G : SimpleGraph V) (V_P : Set V) (k : ℕ) :
    IsLeast {z : ℤ | ∃ s w y, IsEFPSIPFeasible G V_P k s w y ∧ SatisfiesInP G V_P y ∧
      ipObjective s = z} (cpdsNumber G V_P k : ℤ) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨ρ, hρ, hcard⟩ := exists_isKCapPowerDom_ncard_eq_cpdsNumber G V_P k
    obtain ⟨s, w, y, hEFPS, -, hInP, -, -, hobj⟩ := exists_domFirst_encoding_of_isKCapPowerDom hρ
    exact ⟨s, w, y, ⟨hEFPS, hInP, hobj.trans (congrArg Nat.cast hcard)⟩⟩
  · rintro z ⟨s, w, y, hEFPS, -, rfl⟩
    obtain ⟨hρ, hcard⟩ :=
      isKCapPowerDom_decodeDomAssignment_of_isFPSIPFeasible hEFPS.isFPSIPFeasible
    rw [← hcard]; exact_mod_cast cpdsNumber_le_of_isKCapPowerDom hρ

/-- Exact optimal-value equality for `EFPS-IP + OutP`. -/
theorem isLeast_efpsip_outP_ipObjective [Finite V] (G : SimpleGraph V) (V_P : Set V) (k : ℕ) :
    IsLeast {z : ℤ | ∃ s w y, IsEFPSIPFeasible G V_P k s w y ∧ SatisfiesOutP G V_P k s y ∧
      ipObjective s = z} (cpdsNumber G V_P k : ℤ) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨ρ, hρ, hcard⟩ := exists_isKCapPowerDom_ncard_eq_cpdsNumber G V_P k
    obtain ⟨s, w, y, hEFPS, -, -, hOutP, -, hobj⟩ := exists_domFirst_encoding_of_isKCapPowerDom hρ
    exact ⟨s, w, y, ⟨hEFPS, hOutP, hobj.trans (congrArg Nat.cast hcard)⟩⟩
  · rintro z ⟨s, w, y, hEFPS, -, rfl⟩
    obtain ⟨hρ, hcard⟩ :=
      isKCapPowerDom_decodeDomAssignment_of_isFPSIPFeasible hEFPS.isFPSIPFeasible
    rw [← hcard]; exact_mod_cast cpdsNumber_le_of_isKCapPowerDom hρ

/-- Exact optimal-value equality for `EFPS-IP + InP + OutP`. -/
theorem isLeast_efpsip_inP_outP_ipObjective [Finite V] (G : SimpleGraph V) (V_P : Set V)
    (k : ℕ) :
    IsLeast {z : ℤ | ∃ s w y, IsEFPSIPFeasible G V_P k s w y ∧ SatisfiesInP G V_P y ∧
      SatisfiesOutP G V_P k s y ∧ ipObjective s = z} (cpdsNumber G V_P k : ℤ) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨ρ, hρ, hcard⟩ := exists_isKCapPowerDom_ncard_eq_cpdsNumber G V_P k
    obtain ⟨s, w, y, hEFPS, -, hInP, hOutP, -, hobj⟩ :=
      exists_domFirst_encoding_of_isKCapPowerDom hρ
    exact ⟨s, w, y, ⟨hEFPS, hInP, hOutP, hobj.trans (congrArg Nat.cast hcard)⟩⟩
  · rintro z ⟨s, w, y, hEFPS, -, -, rfl⟩
    obtain ⟨hρ, hcard⟩ :=
      isKCapPowerDom_decodeDomAssignment_of_isFPSIPFeasible hEFPS.isFPSIPFeasible
    rw [← hcard]; exact_mod_cast cpdsNumber_le_of_isKCapPowerDom hρ

/-- Witness on the 7-vertex running example (`k = 2`): `exampleRho` encodes to a feasible
`EFPS-IP + InP + OutP` solution of objective value `1`. -/
theorem exists_efpsip_inP_outP_exampleGraph :
    ∃ (s : Fin 7 → ℤ) (w : domArcSet exampleGraph 2 → ℤ) (y : potProp exampleGraph exampleVP → ℤ),
      IsEFPSIPFeasible exampleGraph exampleVP 2 s w y ∧
      IsFPSIPFeasible exampleGraph exampleVP 2 s w y ∧
      SatisfiesInP exampleGraph exampleVP y ∧
      SatisfiesOutP exampleGraph exampleVP 2 s y ∧
      (decodeDomAssignment exampleGraph 2 s w).dom = exampleRho.dom ∧
      ipObjective s = 1 := by
  obtain ⟨s, w, y, hE, hF, hI, hO, hdom, hobj⟩ :=
    exists_domFirst_encoding_of_isKCapPowerDom isKCapPowerDom_exampleRho
  have hdom_card : exampleRho.dom.ncard = 1 := Set.ncard_singleton (0 : Fin 7)
  rw [hdom_card] at hobj
  exact ⟨s, w, y, hE, hF, hI, hO, hdom, hobj⟩

end TighteningAndEFPS

end Papers.arxiv_2605_18533
