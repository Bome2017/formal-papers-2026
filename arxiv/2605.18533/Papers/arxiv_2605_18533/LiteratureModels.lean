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

public import Papers.arxiv_2605_18533.Formulations
public import Papers.arxiv_2605_18533.Forts

/-!
# Adapted Integer Linear Programming Formulations from the Literature for CPDS

Formalization under standard Lean axioms of the integer linear programming formulations adapted
from the power dominating set literature to the capacitated power dominating set problem (CPDS),
their soundness, completeness, and exact optimality, the integer-programming manifestation of the
fort boundary discrepancy on $P_3$, and the unified equivalence of all formulations:

1. **Brimkov-style temporal-precedence formulation (`BRI-IP`)**: `SatisfiesBRIPrecR3`,
   `IsBRIIPFeasible`, unconditional soundness
   `isKCapPowerDom_decodeDomAssignment_of_isBRIIPFeasible` for every time horizon `T : ℕ`,
   completeness `exists_isBRIIPFeasible_of_isKCapPowerDom` whenever `Nat.card V ≤ T + 1`
   (simultaneously satisfying `SatisfiesOutP`), and exact `IsLeast`/`sInf` optimality
   (`isLeast_briip_ipObjective`, `isLeast_briip_outP_ipObjective`,
   `sInf_briip_ipObjective_eq_cpdsNumber`).
2. **Jovanović-style big-$M$ formulation (`JOV-IP`)**: `IsJOVIPFeasible` encoding all nine
   constraint families verbatim, unconditional soundness
   `isKCapPowerDom_decodeDomAssignment_of_isJOVIPFeasible` for every parameter `M : ℕ`,
   completeness `exists_isJOVIPFeasible_of_isKCapPowerDom` at `M = Nat.card V` via domination-first
   proper calculations, and exact `IsLeast`/`sInf` optimality (`isLeast_jovip_ipObjective`,
   `sInf_jovip_ipObjective_eq_cpdsNumber`).
3. **Bozeman/Bläsius-style fort formulation (`FORT-IP`)**: `SatisfiesFortCuts`, nested-sum
   reformulation `sum_domArcSet_openSetNeighborhood_eq_nested_sum`, `IsFORTIPFamilyFeasible`,
   `IsLiteralFORTIPFeasible`, `IsZIFORTIPFeasible`, the connected-$P_3$ strict-underestimation
   witness `exists_isLiteralFORTIPFeasible_lt_cpdsNumber_pathGraph_three`, unconditional soundness,
   completeness, and exact optimality of `IsZIFORTIPFeasible` across all `(G, V_P, k)`, and
   exactness of `IsLiteralFORTIPFeasible` when `V_P = Set.univ`.
4. **Unified optimality and intended-domain benchmark inhabitation**:
   `cpds_all_formulations_optimal_eq` and `exampleGraph_all_formulations_inhabited_at_optimum`.

## Source correspondence
- `main.tex` (`\label{sec.formulations.from.literature}`,
  lines 1405–1540, and line 1768):
  - Lines 1411–1431 and line 1768: `SatisfiesBRIPrecR3`, `IsBRIIPFeasible`,
    `isKCapPowerDom_decodeDomAssignment_of_isBRIIPFeasible`,
    `exists_isBRIIPFeasible_of_isKCapPowerDom`, `isLeast_briip_ipObjective`,
    `isLeast_briip_outP_ipObjective`, `sInf_briip_ipObjective_eq_cpdsNumber`.
  - Lines 1432–1459 (`\label{JOVIP.ObjFun}`, `\label{JOVIP.R1}`–`\label{JOVIP.R9}`):
    `IsJOVIPFeasible`, `isKCapPowerDom_decodeDomAssignment_of_isJOVIPFeasible`,
    `exists_isJOVIPFeasible_of_isKCapPowerDom`, `isLeast_jovip_ipObjective`,
    `sInf_jovip_ipObjective_eq_cpdsNumber`.
  - Lines 1515–1523:
    `SatisfiesFortCuts`, `sum_domArcSet_openSetNeighborhood_eq_nested_sum`,
    `IsFORTIPFamilyFeasible`, `IsLiteralFORTIPFeasible`, `IsZIFORTIPFeasible`,
    `exists_isLiteralFORTIPFeasible_lt_cpdsNumber_pathGraph_three`,
    `isKCapPowerDom_decodeDomAssignment_of_isZIFORTIPFeasible`,
    `exists_isZIFORTIPFeasible_of_isKCapPowerDom`, `isLeast_ziFortip_ipObjective`,
    `sInf_ziFortip_ipObjective_eq_cpdsNumber`, `isKCapPowerDom_univ_of_isLiteralFORTIPFeasible`,
    `isLeast_literalFortip_univ_ipObjective`.

## Formalization Notes
- **Statement discrepancy in `FORT-IP` (`\label{FORTIP.R1}`, `main.tex` line 1519)**:
  inheriting the classical-fort indexing $\mathscr{F}(G)$ from Proposition 6, the literal
  formulation `IsLiteralFORTIPFeasible` omits cuts for
  zero-injection forts that are not classical forts when $V_P \subsetneq V$.
  - On the connected graph `SimpleGraph.pathGraph 3` with nonempty `p3VP = {0, 2}` and capacity
    `k = 1`, `IsLiteralFORTIPFeasible` admits a feasible integer solution `(s, w)` of objective
    value `1 < 2 = cpdsNumber (SimpleGraph.pathGraph 3) p3VP 1` whose decoded assignment is not a
    `1`-capacitated power dominating function
    (`exists_isLiteralFORTIPFeasible_lt_cpdsNumber_pathGraph_three`).
  - Replacing $\mathscr{F}(G)$ by $\mathscr{F}(G, V_P)$ (`IsZIFORTIPFeasible`) restores exactness
    for all `(G, V_P, k)` (`isLeast_ziFortip_ipObjective`), while `IsLiteralFORTIPFeasible` is
    exact whenever `V_P = Set.univ` (`isLeast_literalFortip_univ_ipObjective`).
-/

@[expose] public section

namespace Papers.arxiv_2605_18533

/-! ### 1. Brimkov-Style Temporal-Precedence Formulation (`BRI-IP`) -/

section BRIIP

variable {V : Type*}

/-- No integer vertex labeling can strictly increase along every arc of a simple directed cycle. -/
private lemma not_forall_lt_of_mem_cycles {D : Digraph V} {C : Set (V × V)} (hC : C ∈ cycles D)
    (x : V → ℤ) (hlt : ∀ e ∈ C, x e.1 < x e.2) : False := by
  classical
  let S : Finset V := (finite_cycleVerts_of_mem_cycles hC).toFinset
  have hC_ne : C.Nonempty :=
    (Set.ncard_pos (finite_of_mem_cycles hC)).mp (pos_ncard_of_mem_cycles hC)
  obtain ⟨⟨u₀, v₀⟩, he₀⟩ := hC_ne
  have hS_ne : S.Nonempty :=
    ⟨u₀, (Set.Finite.mem_toFinset _).mpr (mem_cycleVerts_iff.mpr ⟨v₀, he₀⟩)⟩
  obtain ⟨v, hvS, hvmin⟩ := Finset.exists_min_image S x hS_ne
  have hvV : v ∈ cycleVerts C := (Set.Finite.mem_toFinset _).mp hvS
  obtain ⟨u, huv⟩ := (mem_cycleVerts_iff_exists_in hC).mp hvV
  have huS : u ∈ S := (Set.Finite.mem_toFinset _).mpr (mem_cycleVerts_iff.mpr ⟨v, huv⟩)
  have hle : x v ≤ x u := hvmin u huS
  have hlt_uv : x u < x v := hlt (u, v) huv
  omega

/-- Temporal-precedence big-$M$ constraint family for propagation arcs in `BRI-IP`:
for every `(u, v) ∈ A_P` and `wv ∈ N[u] \ {v}`, `x wv - x v + (T + 1) * y (u, v) ≤ T`. -/
def SatisfiesBRIPrecR3 (G : SimpleGraph V) (V_P : Set V) (T : ℕ) (y : potProp G V_P → ℤ)
    (x : V → ℤ) : Prop :=
  ∀ (p : potProp G V_P), ∀ wv ∈ G.closedNeighborSet p.1.1 \ {p.1.2},
    x wv - x p.1.2 + ((T : ℤ) + 1) * y p ≤ T
theorem satisfiesBRIPrecR3_def (G : SimpleGraph V) (V_P : Set V) (T : ℕ) (y : potProp G V_P → ℤ)
    (x : V → ℤ) :
    SatisfiesBRIPrecR3 G V_P T y x =
      (∀ (p : potProp G V_P), ∀ wv ∈ G.closedNeighborSet p.1.1 \ {p.1.2},
        x wv - x p.1.2 + ((T : ℤ) + 1) * y p ≤ T) := rfl
@[grind =] theorem satisfiesBRIPrecR3_iff {G : SimpleGraph V} {V_P : Set V} {T : ℕ}
    {y : potProp G V_P → ℤ} {x : V → ℤ} :
    SatisfiesBRIPrecR3 G V_P T y x ↔
      ∀ (p : potProp G V_P), ∀ wv ∈ G.closedNeighborSet p.1.1 \ {p.1.2},
        x wv - x p.1.2 + ((T : ℤ) + 1) * y p ≤ T := .rfl

/-- Feasibility predicate for the Brimkov-style capacitated power domination formulation `BRI-IP`
with timestep bound `T`. -/
def IsBRIIPFeasible [Finite V] (G : SimpleGraph V) (V_P : Set V) (k T : ℕ) (s : V → ℤ)
    (w : domArcSet G k → ℤ) (y : potProp G V_P → ℤ) (x : V → ℤ) : Prop :=
  IsBinaryVec s ∧ IsBinaryVec w ∧ IsBinaryVec y ∧ (∀ v : V, 0 ≤ x v ∧ x v ≤ T) ∧
    SatisfiesCoverR1 G V_P k s w y ∧ SatisfiesCapR2 G k s w ∧ SatisfiesBRIPrecR3 G V_P T y x
theorem isBRIIPFeasible_def [Finite V] (G : SimpleGraph V) (V_P : Set V) (k T : ℕ) (s : V → ℤ)
    (w : domArcSet G k → ℤ) (y : potProp G V_P → ℤ) (x : V → ℤ) :
    IsBRIIPFeasible G V_P k T s w y x =
      (IsBinaryVec s ∧ IsBinaryVec w ∧ IsBinaryVec y ∧ (∀ v : V, 0 ≤ x v ∧ x v ≤ T) ∧
        SatisfiesCoverR1 G V_P k s w y ∧ SatisfiesCapR2 G k s w ∧
        SatisfiesBRIPrecR3 G V_P T y x) := rfl
@[grind =] theorem isBRIIPFeasible_iff [Finite V] {G : SimpleGraph V} {V_P : Set V} {k T : ℕ}
    {s : V → ℤ} {w : domArcSet G k → ℤ} {y : potProp G V_P → ℤ} {x : V → ℤ} :
    IsBRIIPFeasible G V_P k T s w y x ↔
      IsBinaryVec s ∧ IsBinaryVec w ∧ IsBinaryVec y ∧ (∀ v : V, 0 ≤ x v ∧ x v ≤ T) ∧
        SatisfiesCoverR1 G V_P k s w y ∧ SatisfiesCapR2 G k s w ∧
        SatisfiesBRIPrecR3 G V_P T y x := .rfl

/-- Soundness of `BRI-IP` for arbitrary `T : ℕ`: every feasible `(s, w, y, x)` decodes via
`decodeDomAssignment G k s w` to a `k`-capacitated power dominating function whose domain size
equals `ipObjective s`. -/
theorem isKCapPowerDom_decodeDomAssignment_of_isBRIIPFeasible [Finite V] {G : SimpleGraph V}
    {V_P : Set V} {k T : ℕ} {s : V → ℤ} {w : domArcSet G k → ℤ} {y : potProp G V_P → ℤ}
    {x : V → ℤ} (hfeas : IsBRIIPFeasible G V_P k T s w y x) :
    (decodeDomAssignment G k s w).IsKCapPowerDom V_P k ∧
      ((decodeDomAssignment G k s w).dom.ncard : ℤ) = ipObjective s := by
  rcases hfeas with ⟨hs, hw, hy, _, hR1, hR2, hR3⟩
  refine ⟨?_, (ipObjective_eq_ncard_dom_decodeDomAssignment w hs).symm⟩
  by_contra hnot
  obtain ⟨_, C, hC, _⟩ := fps_and_unmonitored_cycle_of_cover_and_cap hs hw hy hR1 hR2 hnot
  refine not_forall_lt_of_mem_cycles hC x fun e he ↦ ?_
  have hadj : (precDigraph G (activePropSet y)).Adj e.1 e.2 := adj_of_mem_cycles hC he
  obtain ⟨p, ⟨hp_pot, hyp1⟩, he_psi⟩ := mem_psi.mp hadj
  have he2 : e.2 = p.2 := he_psi.1
  have hineq := hR3 ⟨p, hp_pot⟩ e.1 he_psi.2
  rw [hyp1, mul_one, ← he2] at hineq
  omega

/-- Encodes any `k`-capacitated assignment `ρ` whose low-degree PMUs saturate their neighborhoods
into binary `(s, w)` satisfying `SatisfiesCapR2` with `decodeDomAssignment G k s w = ρ`. -/
private lemma exists_encode_dom_arc [Finite V] {G : SimpleGraph V} {k : ℕ} {ρ : DomAssignment G}
    (hcap : ρ.IsKCapacitated k)
    (hlow : ∀ u ∈ ρ.dom, (G.neighborSet u).ncard ≤ k → G.neighborSet u ⊆ ρ u) :
    ∃ (s : V → ℤ) (w : domArcSet G k → ℤ),
      IsBinaryVec s ∧ IsBinaryVec w ∧ SatisfiesCapR2 G k s w ∧
      (∀ v : V, s v = 1 ↔ v ∈ ρ.dom) ∧
      (∀ e : domArcSet G k, w e = 1 ↔ e.1.2 ∈ ρ e.1.1) ∧
      decodeDomAssignment G k s w = ρ ∧ ipObjective s = (ρ.dom.ncard : ℤ) := by
  classical
  let s : V → ℤ := fun v ↦ if v ∈ ρ.dom then 1 else 0
  let w : domArcSet G k → ℤ := fun e ↦ if e.1.2 ∈ ρ e.1.1 then 1 else 0
  have hs : IsBinaryVec s := fun v ↦ by dsimp only [s]; split_ifs <;> simp
  have hw : IsBinaryVec w := fun e ↦ by dsimp only [w]; split_ifs <;> simp
  have hs_iff : ∀ v : V, s v = 1 ↔ v ∈ ρ.dom := fun v ↦ by
    dsimp only [s]; split_ifs with h <;> simp [h]
  have hw_iff : ∀ e : domArcSet G k, w e = 1 ↔ e.1.2 ∈ ρ e.1.1 := fun e ↦ by
    dsimp only [w]; split_ifs with h <;> simp [h]
  have hR2 : SatisfiesCapR2 G k s w := by
    intro v hdeg
    by_cases hv_dom : v ∈ ρ.dom
    · have hsv1 : s v = 1 := (hs_iff v).mpr hv_dom
      let S : Set (domArcSet G k) := {e : domArcSet G k | e.1.1 = v}
      let f : domArcSet G k → V := fun e ↦ e.1.2
      have himg : f '' {e ∈ S | w e = 1} ⊆ ρ v := by
        rintro _ ⟨⟨⟨a, b⟩, _⟩, ⟨ha, hwe1⟩, rfl⟩
        change a = v at ha; subst ha; exact (hw_iff _).mp hwe1
      have hinj : Set.InjOn f {e ∈ S | w e = 1} := by
        rintro ⟨⟨a₁, b₁⟩, _⟩ ⟨ha₁, _⟩ ⟨⟨a₂, b₂⟩, _⟩ ⟨ha₂, _⟩ hfeq
        change a₁ = v at ha₁; change a₂ = v at ha₂; change b₁ = b₂ at hfeq
        subst ha₁ ha₂ hfeq; rfl
      have hcoe : f '' {e ∈ S | w e = 1} =
          (((Set.toFinite {e ∈ S | w e = 1}).toFinset.image f : Finset V) : Set V) := by
        ext; simp
      have hcard_le : {e ∈ S | w e = 1}.ncard ≤ (ρ v).ncard := by
        have hcard_img : (f '' {e ∈ S | w e = 1}).ncard = {e ∈ S | w e = 1}.ncard := by
          rw [hcoe, Set.ncard_coe_finset, Finset.card_image_of_injOn (by simp [hinj]),
            ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
        rw [← hcard_img]; exact Set.ncard_le_ncard himg (Set.toFinite _)
      rw [hsv1, mul_one, sum_binary_eq_ncard_filter (Set.toFinite S) hw]
      exact_mod_cast hcard_le.trans (hcap v hv_dom).2
    · have hsv0 : s v = 0 := (hs v).resolve_right fun h1 ↦ hv_dom ((hs_iff v).mp h1)
      have hsum0 : ∑ e ∈ (Set.toFinite {e : domArcSet G k | e.1.1 = v}).toFinset, w e = 0 := by
        refine Finset.sum_eq_zero fun ⟨⟨a, b⟩, _⟩ he ↦ ?_
        rw [Set.Finite.mem_toFinset] at he; change a = v at he; subst he
        have hnot : b ∉ ρ a := fun hb ↦ hv_dom (ρ.mem_dom_and_adj_of_mem_apply hb).1
        exact (hw _).resolve_right fun h1 ↦ hnot ((hw_iff _).mp h1)
      rw [hsv0, mul_zero, hsum0]
  have hdec : decodeDomAssignment G k s w = ρ := by
    refine DomAssignment.ext_dom_apply.mpr ⟨?_, fun u hu ↦ ?_⟩
    · ext v; exact hs_iff v
    · have hsu1 : s u = 1 := hu
      have hu_dom : u ∈ ρ.dom := (hs_iff u).mp hsu1
      by_cases hdeg : (G.neighborSet u).ncard ≤ k
      · rw [decodeDomAssignment_apply_le hsu1 hdeg]
        exact Set.Subset.antisymm (hlow u hu_dom hdeg) (ρ.apply_subset_neighborSet u)
      · have hgt : k < (G.neighborSet u).ncard := lt_of_not_ge hdeg
        rw [decodeDomAssignment_apply_gt hsu1 hgt]
        ext v
        exact ⟨fun ⟨_, hw1⟩ ↦ (hw_iff _).mp hw1, fun hvρ ↦
          ⟨mem_domArcSet_finite.mpr ⟨hgt, ρ.apply_subset_neighborSet u hvρ⟩, (hw_iff _).mpr hvρ⟩⟩
  have hobj : ipObjective s = (ρ.dom.ncard : ℤ) := by
    rw [ipObjective_eq_ncard_dom_decodeDomAssignment w hs, hdec]
  exact ⟨s, w, hs, hw, hR2, hs_iff, hw_iff, hdec, hobj⟩

private lemma upgradeLowDegree_low_subset [Finite V] {G : SimpleGraph V} {k : ℕ}
    (ρ : DomAssignment G) :
    ∀ u ∈ (ρ.upgradeLowDegree k).dom, (G.neighborSet u).ncard ≤ k →
      G.neighborSet u ⊆ ρ.upgradeLowDegree k u := by
  intro u hu hdeg
  change G.neighborSet u ⊆
    @ite (Set V) (u ∈ ρ.dom ∧ (G.neighborSet u).Finite ∧ (G.neighborSet u).ncard ≤ k)
      (Classical.propDecidable _) (G.neighborSet u) (ρ u)
  split_ifs with hc
  · exact Set.Subset.rfl
  · exact absurd ⟨hu, Set.toFinite _, hdeg⟩ hc

/-- Domination-first witness packaging binary `(s, w, y)` together with a proper calculation
`domSteps ++ propSteps` of `Set.univ` for an upgraded `k`-CPDF `ρ.upgradeLowDegree k`. -/
private theorem exists_domFirst_witness_of_isKCapPowerDom [Finite V] {G : SimpleGraph V}
    {V_P : Set V} {k : ℕ} {ρ : DomAssignment G} (hρ : ρ.IsKCapPowerDom V_P k) :
    let ρ' := ρ.upgradeLowDegree k
    ∃ (domSteps propSteps : List (RuleStep V))
      (s : V → ℤ) (w : domArcSet G k → ℤ) (y : potProp G V_P → ℤ),
      IsProperCalculation G V_P ρ' (domSteps ++ propSteps) ∧
      (∀ st ∈ domSteps, ∃ u v : V, st = .dom u v) ∧
      evalSteps domSteps = (ρ'.dom ∪ ⋃ u ∈ ρ'.dom, ρ' u) ∧
      (∀ st ∈ propSteps, ∃ u v : V, st = .prop u v) ∧
      IsBinaryVec s ∧ IsBinaryVec w ∧ IsBinaryVec y ∧
      SatisfiesCoverR1 G V_P k s w y ∧ SatisfiesCapR2 G k s w ∧
      SatisfiesInP G V_P y ∧ SatisfiesOutP G V_P k s y ∧
      (∀ v : V, s v = 1 ↔ v ∈ ρ'.dom) ∧
      (∀ e : domArcSet G k, w e = 1 ↔ e.1.2 ∈ ρ' e.1.1) ∧
      (∀ p : potProp G V_P, y p = 1 ↔ p.1 ∈ appliedPropagations (domSteps ++ propSteps)) ∧
      (decodeDomAssignment G k s w).dom = ρ.dom ∧
      ipObjective s = (ρ.dom.ncard : ℤ) := by
  classical
  intro ρ'
  have hρ' : ρ'.IsKCapPowerDom V_P k :=
    ⟨hρ.1.upgradeLowDegree,
      Set.eq_univ_of_univ_subset (hρ.2 ▸ ρ.monitoredSet_upgradeLowDegree V_P k)⟩
  obtain ⟨domSteps, propSteps, hprop, hdom_only, hdom_eval, hprop_only⟩ :=
    exists_domFirst_isProperCalculation G V_P ρ'
  obtain ⟨s, w, hs_bin, hw_bin, hR2, hs_iff, hw_iff, hdec, hobj⟩ :=
    exists_encode_dom_arc hρ'.1 (upgradeLowDegree_low_subset ρ)
  let steps := domSteps ++ propSteps
  let y : potProp G V_P → ℤ := fun p ↦ if p.1 ∈ appliedPropagations steps then 1 else 0
  have hy_bin : IsBinaryVec y := fun p ↦ by dsimp only [y]; split_ifs <;> simp
  have hy_iff : ∀ p : potProp G V_P, y p = 1 ↔ p.1 ∈ appliedPropagations steps := fun p ↦ by
    dsimp only [y]; split_ifs with h <;> simp [h]
  have hR1 : SatisfiesCoverR1 G V_P k s w y := by
    intro v
    have hv_eval : v ∈ evalSteps steps := by
      rw [(isCalculation_iff_evalSteps_eq_monitoredSet.mp hprop.1).2, hρ'.2]; trivial
    obtain ⟨st, hst_mem, hst_target⟩ := List.mem_map.mp hv_eval
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hst_mem
    have hval := hprop.1.1 ⟨i, hi⟩; rw [Fin.getElem_fin, hget] at hval
    have hn_u : ∀ a ∈ (Set.toFinite
        {u ∈ G.neighborSet v | (G.neighborSet u).ncard ≤ k}).toFinset, 0 ≤ s a :=
      fun a _ ↦ nonneg_of_isBinaryVec hs_bin a
    have hn_w : ∀ e ∈ (Set.toFinite {e : domArcSet G k | e.1.2 = v}).toFinset, 0 ≤ w e :=
      fun e _ ↦ nonneg_of_isBinaryVec hw_bin e
    have hn_y : ∀ p ∈ (Set.toFinite {p : potProp G V_P | p.1.2 = v}).toFinset, 0 ≤ y p :=
      fun p _ ↦ nonneg_of_isBinaryVec hy_bin p
    have h0_u := Finset.sum_nonneg hn_u; have h0_w := Finset.sum_nonneg hn_w
    have h0_y := Finset.sum_nonneg hn_y; have h0_s := nonneg_of_isBinaryVec hs_bin v
    cases hst : st with
    | dom u t =>
      rw [hst] at hval hst_target; dsimp only [RuleStep.target_dom] at hst_target
      subst hst_target
      rcases hval with ⟨hu_dom, hvρ' | rfl⟩
      · have huv : G.Adj u t := ρ'.apply_subset_neighborSet u hvρ'
        by_cases hdeg : (G.neighborSet u).ncard ≤ k
        · have hle := Finset.single_le_sum hn_u
            ((Set.Finite.mem_toFinset _).mpr ⟨huv.symm, hdeg⟩)
          have hsu1 := (hs_iff u).mpr hu_dom; omega
        · have he_dom : (u, t) ∈ domArcSet G k :=
            mem_domArcSet_finite.mpr ⟨lt_of_not_ge hdeg, huv⟩
          have hle := Finset.single_le_sum hn_w (a := ⟨(u, t), he_dom⟩)
            ((Set.Finite.mem_toFinset _).mpr rfl)
          have hwe1 := (hw_iff ⟨(u, t), he_dom⟩).mpr hvρ'; omega
      · have hst1 := (hs_iff t).mpr hu_dom; omega
    | prop u t =>
      rw [hst] at hval hst_target; dsimp only [RuleStep.target_prop] at hst_target
      subst hst_target
      have hp_pot : (u, t) ∈ potProp G V_P := ⟨hval.1.1, hval.2.1⟩
      have hle := Finset.single_le_sum hn_y (a := ⟨(u, t), hp_pot⟩)
        ((Set.Finite.mem_toFinset _).mpr rfl)
      have hst_in : (u, t) ∈ appliedPropagations steps := by
        rw [mem_appliedPropagations, ← hst, ← hget]; exact List.getElem_mem hi
      have hyp1 : y ⟨(u, t), hp_pot⟩ = 1 := (hy_iff _).mpr hst_in; omega
  have hInP : SatisfiesInP G V_P y := fun v ↦ by
    rw [sum_binary_eq_ncard_filter (Set.toFinite _) hy_bin]
    refine Nat.cast_le.mpr ((Set.ncard_le_one (Set.toFinite _)).mpr ?_)
    rintro ⟨p₁, hp₁⟩ ⟨hv₁, hy₁⟩ ⟨p₂, hp₂⟩ ⟨hv₂, hy₂⟩
    exact Subtype.ext (noRedundantIncoming_appliedPropagations hprop
      ((hy_iff ⟨p₁, hp₁⟩).mp hy₁) ((hy_iff ⟨p₂, hp₂⟩).mp hy₂) (hv₁.trans hv₂.symm))
  have himg_snd : Prod.snd '' appliedPropagations steps =
      ρ'.monitoredSet V_P \ (ρ'.dom ∪ ⋃ z ∈ ρ'.dom, ρ' z) :=
    image_snd_appliedPropagations_domFirst hprop hdom_only hdom_eval hprop_only
  have hout_le_one : ∀ v ∈ V_P,
      ∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1.1 = v}).toFinset, y p ≤ 1 := fun v _ ↦ by
    rw [sum_binary_eq_ncard_filter (Set.toFinite _) hy_bin]
    refine Nat.cast_le.mpr ((Set.ncard_le_one (Set.toFinite _)).mpr ?_)
    rintro ⟨⟨a₁, u₁⟩, hp₁⟩ ⟨ha₁, hy₁⟩ ⟨⟨a₂, u₂⟩, hp₂⟩ ⟨ha₂, hy₂⟩
    obtain ⟨rfl, rfl⟩ : v = a₁ ∧ v = a₂ := ⟨Eq.symm ha₁, Eq.symm ha₂⟩
    by_contra hne
    have hu_ne : u₁ ≠ u₂ := fun hu ↦ hne (Subtype.ext (Prod.ext rfl hu))
    have h₁ : (v, u₁) ∈ appliedPropagations steps := (hy_iff _).mp hy₁
    have h₂ : (v, u₂) ∈ appliedPropagations steps := (hy_iff _).mp hy₂
    obtain ⟨i₁, j₁, hij₁, hi₁, hj₁⟩ :=
      exists_step_lt_of_mem_appliedPropagations_of_mem_psiSingle (e := (u₂, u₁))
        hprop h₁ (mem_psiSingle.mpr ⟨rfl, Or.inr hp₂.2, hu_ne.symm⟩)
    obtain ⟨i₂, j₂, hij₂, hi₂, hj₂⟩ :=
      exists_step_lt_of_mem_appliedPropagations_of_mem_psiSingle (e := (u₁, u₂))
        hprop h₂ (mem_psiSingle.mpr ⟨rfl, Or.inr hp₁.2, hu_ne⟩)
    have heq₁ := hprop.eq_of_target_eq (hi₁.trans hj₂.symm)
    have heq₂ := hprop.eq_of_target_eq (hj₁.trans hi₂.symm)
    exact lt_asymm hij₁ (heq₁ ▸ heq₂ ▸ hij₂)
  have hOutP : SatisfiesOutP G V_P k s y := by
    refine ⟨fun v hvP hdeg ↦ ?_, fun v hvP _ ↦ hout_le_one v hvP⟩
    rcases hs_bin v with hsv0 | hsv1
    · rw [hsv0, sub_zero]; exact hout_le_one v hvP
    · have hv_dom : v ∈ ρ'.dom := (hs_iff v).mp hsv1
      have hsum0 : ∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1.1 = v}).toFinset, y p = 0 := by
        refine Finset.sum_eq_zero fun ⟨⟨a, u⟩, hp⟩ ha ↦ ?_
        rw [Set.Finite.mem_toFinset] at ha; change a = v at ha
        rcases hy_bin ⟨(a, u), hp⟩ with h0 | h1
        · exact h0
        · exfalso
          have hu_sdiff : u ∈ ρ'.monitoredSet V_P \ (ρ'.dom ∪ ⋃ z ∈ ρ'.dom, ρ' z) :=
            himg_snd ▸ ⟨(a, u), (hy_iff _).mp h1, rfl⟩
          exact hu_sdiff.2 (Or.inr (Set.mem_biUnion hv_dom
            (upgradeLowDegree_low_subset ρ v hv_dom hdeg (ha ▸ hp.2))))
      rw [hsv1, hsum0]; norm_num
  exact ⟨domSteps, propSteps, s, w, y, hprop, hdom_only, hdom_eval, hprop_only, hs_bin, hw_bin,
    hy_bin, hR1, hR2, hInP, hOutP, hs_iff, hw_iff, hy_iff,
    by simpa [ρ'] using congrArg DomAssignment.dom hdec, by simpa [ρ'] using hobj⟩

private lemma length_eq_natCard_of_properCalc_univ {G : SimpleGraph V} {V_P : Set V}
    {ρ : DomAssignment G} {steps : List (RuleStep V)} (hprop : IsProperCalculation G V_P ρ steps)
    (hmon : ρ.monitoredSet V_P = Set.univ) : steps.length = Nat.card V := by
  classical
  have hnd : (steps.map RuleStep.target).Nodup :=
    (isProperCalculation_iff_nodup_targets.mp hprop).2
  have heval : evalSteps steps = Set.univ :=
    (isCalculation_iff_evalSteps_eq_monitoredSet.mp hprop.1).2.trans hmon
  have hcoe : (Set.univ : Set V) = (((steps.map RuleStep.target).toFinset : Finset V) : Set V) := by
    rw [← heval]; ext v; simp
  have hcard : (Set.univ : Set V).ncard = steps.length := by
    rw [hcoe, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd, List.length_map]
  simpa [Set.ncard_univ] using hcard.symm

/-- Completeness of `BRI-IP`: on a finite vertex set `V`, whenever `Nat.card V ≤ T + 1` (in
particular at `T = Nat.card V`), every `k`-capacitated power dominating function `ρ` admits a
feasible `(s, w, y, x)` of `BRI-IP` that also satisfies `SatisfiesOutP G V_P k s y` and
`SatisfiesInP G V_P y`, with `(decodeDomAssignment G k s w).dom = ρ.dom` and
`ipObjective s = (ρ.dom.ncard : ℤ)`. -/
theorem exists_isBRIIPFeasible_of_isKCapPowerDom [Finite V] {G : SimpleGraph V} {V_P : Set V}
    {k T : ℕ} (hT : Nat.card V ≤ T + 1) {ρ : DomAssignment G} (hρ : ρ.IsKCapPowerDom V_P k) :
    ∃ (s : V → ℤ) (w : domArcSet G k → ℤ) (y : potProp G V_P → ℤ) (x : V → ℤ),
      IsBRIIPFeasible G V_P k T s w y x ∧ SatisfiesOutP G V_P k s y ∧ SatisfiesInP G V_P y ∧
      (decodeDomAssignment G k s w).dom = ρ.dom ∧ ipObjective s = (ρ.dom.ncard : ℤ) := by
  classical
  obtain ⟨domSteps, propSteps, s, w, y, hprop, -, -, -, hs, hw, hy, hR1, hR2, hInP, hOutP, -, -,
    hy_iff, hdom, hobj⟩ := exists_domFirst_witness_of_isKCapPowerDom hρ
  let steps := domSteps ++ propSteps
  have hmon' : (ρ.upgradeLowDegree k).monitoredSet V_P = Set.univ :=
    Set.eq_univ_of_univ_subset (hρ.2 ▸ ρ.monitoredSet_upgradeLowDegree V_P k)
  have hlen : steps.length = Nat.card V := length_eq_natCard_of_properCalc_univ hprop hmon'
  have hex_idx : ∀ v : V, ∃ i : Fin steps.length, steps[i].target = v := fun v ↦ by
    have hv : v ∈ evalSteps steps := by
      rw [(isCalculation_iff_evalSteps_eq_monitoredSet.mp hprop.1).2, hmon']; trivial
    obtain ⟨st, hst, htar⟩ := List.mem_map.mp hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hst; exact ⟨⟨i, hi⟩, htar⟩
  let idxOf : V → Fin steps.length := fun v ↦ Classical.choose (hex_idx v)
  have hidx_spec : ∀ v : V, steps[idxOf v].target = v := fun v ↦ Classical.choose_spec (hex_idx v)
  let x : V → ℤ := fun v ↦ ((idxOf v).1 : ℤ)
  have hx_bounds : ∀ v : V, 0 ≤ x v ∧ x v ≤ T := fun v ↦ by
    have hlt : (idxOf v).1 < T + 1 := lt_of_lt_of_le (hlen ▸ (idxOf v).2) hT
    dsimp only [x]; exact ⟨Nat.cast_nonneg _, by omega⟩
  have hR3 : SatisfiesBRIPrecR3 G V_P T y x := by
    intro p wv hwv
    rcases hy p with hy0 | hy1
    · have h1 := (hx_bounds wv).2; have h2 := (hx_bounds p.1.2).1
      rw [hy0, mul_zero, add_zero]; omega
    · have hp_app : p.1 ∈ appliedPropagations steps := (hy_iff p).mp hy1
      obtain ⟨i, j, hij, hi_t, hj_t⟩ :=
        exists_step_lt_of_mem_appliedPropagations_of_mem_psiSingle (e := (wv, p.1.2)) hprop
          hp_app ⟨rfl, hwv⟩
      have hi_eq : i = idxOf wv := hprop.eq_of_target_eq (hi_t.trans (hidx_spec wv).symm)
      have hj_eq : j = idxOf p.1.2 := hprop.eq_of_target_eq (hj_t.trans (hidx_spec p.1.2).symm)
      have hij_val : (idxOf wv).1 < (idxOf p.1.2).1 := by simpa [← hi_eq, ← hj_eq] using hij
      change ((idxOf wv).1 : ℤ) - ((idxOf p.1.2).1 : ℤ) + ((T : ℤ) + 1) * y p ≤ T
      rw [hy1, mul_one]; omega
  exact ⟨s, w, y, x, ⟨hs, hw, hy, hx_bounds, hR1, hR2, hR3⟩, hOutP, hInP, hdom, hobj⟩

/-- Exact optimal-value characterization for `BRI-IP` whenever `Nat.card V ≤ T + 1` (in particular
for `T = Nat.card V`). -/
theorem isLeast_briip_ipObjective_of_le [Finite V] (G : SimpleGraph V) (V_P : Set V) (k : ℕ)
    {T : ℕ} (hT : Nat.card V ≤ T + 1) :
    IsLeast {z : ℤ | ∃ s w y x, IsBRIIPFeasible G V_P k T s w y x ∧ ipObjective s = z}
      (cpdsNumber G V_P k : ℤ) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨ρ, hρ, hcard⟩ := exists_isKCapPowerDom_ncard_eq_cpdsNumber G V_P k
    obtain ⟨s, w, y, x, hfeas, -, -, -, hobj⟩ := exists_isBRIIPFeasible_of_isKCapPowerDom hT hρ
    exact ⟨s, w, y, x, hfeas, hobj.trans (congrArg Nat.cast hcard)⟩
  · rintro z ⟨s, w, y, x, hfeas, rfl⟩
    obtain ⟨hρ, hcard⟩ := isKCapPowerDom_decodeDomAssignment_of_isBRIIPFeasible hfeas
    rw [← hcard]; exact_mod_cast cpdsNumber_le_of_isKCapPowerDom hρ

/-- Exact optimal-value characterization for `BRI-IP` at the canonical horizon `T = Nat.card V`. -/
theorem isLeast_briip_ipObjective [Finite V] (G : SimpleGraph V) (V_P : Set V) (k : ℕ) :
    IsLeast {z : ℤ | ∃ s w y x, IsBRIIPFeasible G V_P k (Nat.card V) s w y x ∧ ipObjective s = z}
      (cpdsNumber G V_P k : ℤ) :=
  isLeast_briip_ipObjective_of_le G V_P k (Nat.le_succ _)

/-- Exact optimal-value characterization for `BRI-IP` augmented with `SatisfiesOutP` at
`T = Nat.card V`. -/
theorem isLeast_briip_outP_ipObjective [Finite V] (G : SimpleGraph V) (V_P : Set V) (k : ℕ) :
    IsLeast {z : ℤ | ∃ s w y x, IsBRIIPFeasible G V_P k (Nat.card V) s w y x ∧
      SatisfiesOutP G V_P k s y ∧ ipObjective s = z} (cpdsNumber G V_P k : ℤ) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨ρ, hρ, hcard⟩ := exists_isKCapPowerDom_ncard_eq_cpdsNumber G V_P k
    obtain ⟨s, w, y, x, hfeas, hOutP, -, -, hobj⟩ :=
      exists_isBRIIPFeasible_of_isKCapPowerDom (Nat.le_succ _) hρ
    exact ⟨s, w, y, x, hfeas, hOutP, hobj.trans (congrArg Nat.cast hcard)⟩
  · rintro z ⟨s, w, y, x, hfeas, -, rfl⟩
    obtain ⟨hρ, hcard⟩ := isKCapPowerDom_decodeDomAssignment_of_isBRIIPFeasible hfeas
    rw [← hcard]; exact_mod_cast cpdsNumber_le_of_isKCapPowerDom hρ

/-- Conditional-infimum formulation of exact `BRI-IP` optimality at `T = Nat.card V`. -/
theorem sInf_briip_ipObjective_eq_cpdsNumber [Finite V] (G : SimpleGraph V) (V_P : Set V)
    (k : ℕ) :
    sInf {z : ℤ | ∃ s w y x, IsBRIIPFeasible G V_P k (Nat.card V) s w y x ∧ ipObjective s = z} =
      (cpdsNumber G V_P k : ℤ) :=
  (isLeast_briip_ipObjective G V_P k).csInf_eq

end BRIIP

/-! ### 2. Jovanović-Style Big-$M$ Formulation (`JOV-IP`) -/

section JOVIP

variable {V : Type*}

/-- Feasibility predicate for the Jovanović-style capacitated power domination formulation `JOV-IP`
with big-$M$ parameter `M`, encoding all nine constraint families verbatim. -/
def IsJOVIPFeasible [Finite V] (G : SimpleGraph V) (V_P : Set V) (k M : ℕ) (s : V → ℤ)
    (w : domArcSet G k → ℤ) (y : potProp G V_P → ℤ) (x : V → ℤ) : Prop :=
  IsBinaryVec s ∧ IsBinaryVec w ∧ IsBinaryVec y ∧
  (∀ v : V, 1 ≤ x v ∧ x v ≤ Nat.card V) ∧ (∀ v : V, x v ≤ s v + (M : ℤ) * (1 - s v)) ∧
  (∀ v : V, ∀ u ∈ G.neighborSet v, (G.neighborSet u).ncard ≤ k →
    x v ≤ s u + (M : ℤ) * (1 - s u)) ∧
  SatisfiesJovOutP G V_P y ∧ SatisfiesInP G V_P y ∧
  (∀ p q : potProp G V_P, p.1.1 = q.1.2 → p.1.2 = q.1.1 → y p + y q ≤ 1) ∧
  (∀ (p : potProp G V_P), ∀ wv ∈ G.closedNeighborSet p.1.1 \ {p.1.2},
    x wv + 1 - (M : ℤ) * (1 - y p) ≤ x p.1.2) ∧
  (∀ e : domArcSet G k, x e.1.2 ≤ w e + (M : ℤ) * (1 - w e)) ∧
  (∀ v : V, x v ≤ (M : ℤ) * (s v +
    (∑ u ∈ (Set.toFinite {u ∈ G.neighborSet v | (G.neighborSet u).ncard ≤ k}).toFinset, s u) +
    (∑ e ∈ (Set.toFinite {e : domArcSet G k | e.1.2 = v}).toFinset, w e) +
    (∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1.2 = v}).toFinset, y p))) ∧
  SatisfiesCapR2 G k s w
theorem isJOVIPFeasible_def [Finite V] (G : SimpleGraph V) (V_P : Set V) (k M : ℕ) (s : V → ℤ)
    (w : domArcSet G k → ℤ) (y : potProp G V_P → ℤ) (x : V → ℤ) :
    IsJOVIPFeasible G V_P k M s w y x =
      (IsBinaryVec s ∧ IsBinaryVec w ∧ IsBinaryVec y ∧
      (∀ v : V, 1 ≤ x v ∧ x v ≤ Nat.card V) ∧ (∀ v : V, x v ≤ s v + (M : ℤ) * (1 - s v)) ∧
      (∀ v : V, ∀ u ∈ G.neighborSet v, (G.neighborSet u).ncard ≤ k →
        x v ≤ s u + (M : ℤ) * (1 - s u)) ∧
      SatisfiesJovOutP G V_P y ∧ SatisfiesInP G V_P y ∧
      (∀ p q : potProp G V_P, p.1.1 = q.1.2 → p.1.2 = q.1.1 → y p + y q ≤ 1) ∧
      (∀ (p : potProp G V_P), ∀ wv ∈ G.closedNeighborSet p.1.1 \ {p.1.2},
        x wv + 1 - (M : ℤ) * (1 - y p) ≤ x p.1.2) ∧
      (∀ e : domArcSet G k, x e.1.2 ≤ w e + (M : ℤ) * (1 - w e)) ∧
      (∀ v : V, x v ≤ (M : ℤ) * (s v +
        (∑ u ∈ (Set.toFinite {u ∈ G.neighborSet v | (G.neighborSet u).ncard ≤ k}).toFinset, s u) +
        (∑ e ∈ (Set.toFinite {e : domArcSet G k | e.1.2 = v}).toFinset, w e) +
        (∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1.2 = v}).toFinset, y p))) ∧
      SatisfiesCapR2 G k s w) := rfl
@[grind =] theorem isJOVIPFeasible_iff [Finite V] {G : SimpleGraph V} {V_P : Set V} {k M : ℕ}
    {s : V → ℤ} {w : domArcSet G k → ℤ} {y : potProp G V_P → ℤ} {x : V → ℤ} :
    IsJOVIPFeasible G V_P k M s w y x ↔
      IsBinaryVec s ∧ IsBinaryVec w ∧ IsBinaryVec y ∧
      (∀ v : V, 1 ≤ x v ∧ x v ≤ Nat.card V) ∧ (∀ v : V, x v ≤ s v + (M : ℤ) * (1 - s v)) ∧
      (∀ v : V, ∀ u ∈ G.neighborSet v, (G.neighborSet u).ncard ≤ k →
        x v ≤ s u + (M : ℤ) * (1 - s u)) ∧
      SatisfiesJovOutP G V_P y ∧ SatisfiesInP G V_P y ∧
      (∀ p q : potProp G V_P, p.1.1 = q.1.2 → p.1.2 = q.1.1 → y p + y q ≤ 1) ∧
      (∀ (p : potProp G V_P), ∀ wv ∈ G.closedNeighborSet p.1.1 \ {p.1.2},
        x wv + 1 - (M : ℤ) * (1 - y p) ≤ x p.1.2) ∧
      (∀ e : domArcSet G k, x e.1.2 ≤ w e + (M : ℤ) * (1 - w e)) ∧
      (∀ v : V, x v ≤ (M : ℤ) * (s v +
        (∑ u ∈ (Set.toFinite {u ∈ G.neighborSet v | (G.neighborSet u).ncard ≤ k}).toFinset, s u) +
        (∑ e ∈ (Set.toFinite {e : domArcSet G k | e.1.2 = v}).toFinset, w e) +
        (∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1.2 = v}).toFinset, y p))) ∧
      SatisfiesCapR2 G k s w := .rfl

/-- Soundness of `JOV-IP` for arbitrary `M : ℕ`: every feasible `(s, w, y, x)` decodes via
`decodeDomAssignment G k s w` to a `k`-capacitated power dominating function whose domain size
equals `ipObjective s`. -/
theorem isKCapPowerDom_decodeDomAssignment_of_isJOVIPFeasible [Finite V] {G : SimpleGraph V}
    {V_P : Set V} {k M : ℕ} {s : V → ℤ} {w : domArcSet G k → ℤ} {y : potProp G V_P → ℤ}
    {x : V → ℤ} (hfeas : IsJOVIPFeasible G V_P k M s w y x) :
    (decodeDomAssignment G k s w).IsKCapPowerDom V_P k ∧
      ((decodeDomAssignment G k s w).dom.ncard : ℤ) = ipObjective s := by
  rcases hfeas with ⟨hs, hw, hy, hx_bnd, _, _, _, _, _, hR6, _, hR8, hR9⟩
  refine ⟨?_, (ipObjective_eq_ncard_dom_decodeDomAssignment w hs).symm⟩
  have hR1 : SatisfiesCoverR1 G V_P k s w y := fun v ↦ by
    have hxv1 : 1 ≤ x v := (hx_bnd v).1
    have hR8v := hR8 v
    by_contra hlt
    have hprod := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg M) (by omega :
      s v +
        (∑ u ∈ (Set.toFinite {u ∈ G.neighborSet v | (G.neighborSet u).ncard ≤ k}).toFinset, s u) +
        (∑ e ∈ (Set.toFinite {e : domArcSet G k | e.1.2 = v}).toFinset, w e) +
        (∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1.2 = v}).toFinset, y p) ≤ 0)
    omega
  by_contra hnot
  obtain ⟨_, C, hC, _⟩ := fps_and_unmonitored_cycle_of_cover_and_cap hs hw hy hR1 hR9 hnot
  refine not_forall_lt_of_mem_cycles hC x fun e he ↦ ?_
  have hadj : (precDigraph G (activePropSet y)).Adj e.1 e.2 := adj_of_mem_cycles hC he
  obtain ⟨p, ⟨hp_pot, hyp1⟩, he_psi⟩ := mem_psi.mp hadj
  have he2 : e.2 = p.2 := he_psi.1
  have hineq := hR6 ⟨p, hp_pot⟩ e.1 he_psi.2
  rw [hyp1, sub_self, mul_zero, sub_zero, ← he2] at hineq
  omega

/-- Completeness of `JOV-IP` whenever `Nat.card V ≤ M` (in particular at `M = Nat.card V`): every
`k`-capacitated power dominating function `ρ` admits a feasible `(s, w, y, x)` of `JOV-IP` (also
satisfying `SatisfiesOutP G V_P k s y`) with `(decodeDomAssignment G k s w).dom = ρ.dom` and
`ipObjective s = (ρ.dom.ncard : ℤ)`. -/
theorem exists_isJOVIPFeasible_of_le [Finite V] {G : SimpleGraph V} {V_P : Set V} {k M : ℕ}
    (hM : Nat.card V ≤ M) {ρ : DomAssignment G} (hρ : ρ.IsKCapPowerDom V_P k) :
    ∃ (s : V → ℤ) (w : domArcSet G k → ℤ) (y : potProp G V_P → ℤ) (x : V → ℤ),
      IsJOVIPFeasible G V_P k M s w y x ∧
      SatisfiesOutP G V_P k s y ∧
      (decodeDomAssignment G k s w).dom = ρ.dom ∧
      ipObjective s = (ρ.dom.ncard : ℤ) := by
  classical
  let ρ' := ρ.upgradeLowDegree k
  obtain ⟨domSteps, propSteps, s, w, y, hprop, hdom_only, hdom_eval, hprop_only, hs, hw, hy, hR1,
    hR2, hInP, hOutP, hs_iff, hw_iff, hy_iff, hdom, hobj⟩ :=
    exists_domFirst_witness_of_isKCapPowerDom hρ
  let steps := domSteps ++ propSteps
  have hmon' : ρ'.monitoredSet V_P = Set.univ :=
    Set.eq_univ_of_univ_subset (hρ.2 ▸ ρ.monitoredSet_upgradeLowDegree V_P k)
  have hlen : steps.length = Nat.card V := length_eq_natCard_of_properCalc_univ hprop hmon'
  have hnd_all : (steps.map RuleStep.target).Nodup :=
    (isProperCalculation_iff_nodup_targets.mp hprop).2
  rw [List.map_append] at hnd_all
  have hdisj_dom_prop := (List.nodup_append.mp hnd_all).2.2
  have hnd_prop : (propSteps.map RuleStep.target).Nodup := (List.nodup_append.mp hnd_all).2.1
  have hex_prop : ∀ v : V, v ∉ evalSteps domSteps → ∃ j : Fin propSteps.length,
      propSteps[j].target = v := fun v hv_not ↦ by
    have hv_all : v ∈ evalSteps steps := by
      rw [(isCalculation_iff_evalSteps_eq_monitoredSet.mp hprop.1).2, hmon']; trivial
    rw [evalSteps_append] at hv_all
    rcases hv_all with hv_dom | hv_pr
    · exact (hv_not hv_dom).elim
    · obtain ⟨st, hst, htar⟩ := List.mem_map.mp hv_pr
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
      exact ⟨⟨j, hj⟩, htar⟩
  let propIdx : ∀ v : V, v ∉ evalSteps domSteps → Fin propSteps.length :=
    fun v hv ↦ Classical.choose (hex_prop v hv)
  have hpropIdx_spec : ∀ (v : V) (hv : v ∉ evalSteps domSteps),
      propSteps[propIdx v hv].target = v :=
    fun v hv ↦ Classical.choose_spec (hex_prop v hv)
  let x : V → ℤ := fun v ↦
    if hv : v ∈ evalSteps domSteps then 1 else ((propIdx v hv).1 : ℤ) + 2
  have hx_eq_one : ∀ {z : V}, z ∈ evalSteps domSteps → x z = 1 := fun hz ↦ by
    dsimp only [x]; split_ifs; rfl
  have hx_eq_of_prop : ∀ (j : Fin propSteps.length),
      x propSteps[j].target = (j.1 : ℤ) + 2 := fun j ↦ by
    have hnot : propSteps[j].target ∉ evalSteps domSteps := fun hmem ↦
      hdisj_dom_prop _ hmem _ (List.mem_map.mpr ⟨propSteps[j], List.getElem_mem j.2, rfl⟩) rfl
    simp only [x, hnot, ↓reduceDIte]
    have hspec := hpropIdx_spec propSteps[j].target hnot
    have hinj := List.nodup_iff_injective_getElem.mp hnd_prop
    have heq := hinj (a₁ := ⟨(propIdx _ hnot).1, by simp⟩)
      (a₂ := ⟨j.1, by simp [j.2]⟩) (by simpa [List.getElem_map, Fin.getElem_fin] using hspec)
    have hval : (propIdx propSteps[j].target hnot).1 = j.1 := Fin.mk.inj heq
    rw [hval]
  have hdom_len_pos : V → 1 ≤ domSteps.length := fun v₀ ↦ by
    have hne_mon : ρ'.monitoredSet V_P ≠ ∅ := by
      rw [hmon']; exact Set.nonempty_iff_ne_empty.mp ⟨v₀, trivial⟩
    have hne_dom : ρ'.dom.Nonempty :=
      Set.nonempty_iff_ne_empty.mpr (mt DomAssignment.monitoredSet_empty_iff.mpr hne_mon)
    obtain ⟨u₀, hu₀⟩ := hne_dom
    have hu₀_eval : u₀ ∈ evalSteps domSteps := by rw [hdom_eval]; exact Or.inl hu₀
    obtain ⟨st, hst, _⟩ := List.mem_map.mp hu₀_eval
    exact List.length_pos_of_mem hst
  have hx_bnd : ∀ v : V, 1 ≤ x v ∧ x v ≤ Nat.card V := fun v ↦ by
    have hd_pos : 1 ≤ domSteps.length := hdom_len_pos v
    have hsum_len : domSteps.length + propSteps.length = Nat.card V := by
      simpa [steps, List.length_append] using hlen
    dsimp only [x]
    split_ifs with hv
    · refine ⟨le_rfl, ?_⟩; omega
    · have hj := (propIdx v hv).2; omega
  have hx_le_M : ∀ v : V, x v ≤ M := fun v ↦ (hx_bnd v).2.trans (Nat.cast_le.mpr hM)
  have hR1_jov : ∀ v : V, x v ≤ s v + (M : ℤ) * (1 - s v) := fun v ↦ by
    rcases hs v with hs0 | hs1
    · rw [hs0, zero_add, sub_zero, mul_one]; exact hx_le_M v
    · have hv_dom : v ∈ evalSteps domSteps := by rw [hdom_eval]; exact Or.inl ((hs_iff v).mp hs1)
      rw [hs1, sub_self, mul_zero, add_zero, hx_eq_one hv_dom]
  have hR2_jov : ∀ v : V, ∀ u ∈ G.neighborSet v, (G.neighborSet u).ncard ≤ k →
      x v ≤ s u + (M : ℤ) * (1 - s u) := fun v u huv hdeg ↦ by
    rcases hs u with hs0 | hs1
    · rw [hs0, zero_add, sub_zero, mul_one]; exact hx_le_M v
    · have hu_dom : u ∈ ρ'.dom := (hs_iff u).mp hs1
      have hv_eval : v ∈ evalSteps domSteps := by
        rw [hdom_eval]
        exact Or.inr (Set.mem_biUnion hu_dom (upgradeLowDegree_low_subset ρ u hu_dom hdeg huv.symm))
      rw [hs1, sub_self, mul_zero, add_zero, hx_eq_one hv_eval]
  have hJovOut : SatisfiesJovOutP G V_P y :=
    hOutP.satisfiesJovOutP fun v ↦ nonneg_of_isBinaryVec hs v
  have hR5_jov : ∀ p q : potProp G V_P, p.1.1 = q.1.2 → p.1.2 = q.1.1 → y p + y q ≤ 1 := by
    intro ⟨⟨u, v⟩, hp⟩ ⟨⟨a, b⟩, hq⟩ huv hvu
    change u = b at huv; change v = a at hvu; subst huv hvu
    rcases hy ⟨(u, v), hp⟩ with hy0 | hy1
    · have := le_one_of_isBinaryVec hy ⟨(v, u), hq⟩; omega
    · rcases hy ⟨(v, u), hq⟩ with hq0 | hq1
      · omega
      · exfalso
        obtain ⟨i₁, j₁, hij₁, hi₁, hj₁⟩ :=
          exists_step_lt_of_mem_appliedPropagations_of_mem_psiSingle
            hprop ((hy_iff _).mp hy1) (self_mem_psiSingle_of_ne G hp.2.ne)
        obtain ⟨i₂, j₂, hij₂, hi₂, hj₂⟩ :=
          exists_step_lt_of_mem_appliedPropagations_of_mem_psiSingle
            hprop ((hy_iff _).mp hq1) (self_mem_psiSingle_of_ne G hq.2.ne)
        have heq₁ := hprop.eq_of_target_eq (hi₁.trans hj₂.symm)
        have heq₂ := hprop.eq_of_target_eq (hj₁.trans hi₂.symm)
        exact lt_asymm hij₁ (heq₁ ▸ heq₂ ▸ hij₂)
  have hR6_jov : ∀ (p : potProp G V_P), ∀ wv ∈ G.closedNeighborSet p.1.1 \ {p.1.2},
      x wv + 1 - (M : ℤ) * (1 - y p) ≤ x p.1.2 := by
    intro ⟨⟨u, v⟩, hp⟩ wv hwv
    change x wv + 1 - (M : ℤ) * (1 - y ⟨(u, v), hp⟩) ≤ x v
    rcases hy ⟨(u, v), hp⟩ with hy0 | hy1
    · have h1 := hx_le_M wv; have h2 := (hx_bnd v).1
      rw [hy0, sub_zero, mul_one]; omega
    · have hp_mem : RuleStep.prop u v ∈ domSteps ++ propSteps := (hy_iff ⟨(u, v), hp⟩).mp hy1
      have hp_in_prop : RuleStep.prop u v ∈ propSteps := by
        rcases List.mem_append.mp hp_mem with hd | hp'
        · obtain ⟨a, b, hab⟩ := hdom_only _ hd; cases hab
        · exact hp'
      obtain ⟨j, hj, hget_j⟩ := List.getElem_of_mem hp_in_prop
      have hxv : x v = (j : ℤ) + 2 := by
        have htar : propSteps[j].target = v := by simp [hget_j]
        simpa [Fin.getElem_fin, htar] using hx_eq_of_prop ⟨j, hj⟩
      let idx_full : Fin steps.length :=
        ⟨domSteps.length + j, by simp [steps, List.length_append, hj]⟩
      have hval_j := hprop.1.1 idx_full
      have hstep_eq : steps[idx_full.1] = RuleStep.prop u v := by
        simp [steps, idx_full, List.getElem_append_right, hget_j]
      simp only [Fin.getElem_fin] at hval_j
      rw [hstep_eq, RuleStep.validAt_prop] at hval_j
      have he_psi : (wv, v) ∈ psiSingle G (u, v) := ⟨rfl, hwv⟩
      have hwv_pref : wv ∈ evalSteps (steps.take (domSteps.length + j)) := by
        rcases (mem_psiSingle.mp he_psi).2.1 with rfl | hadj
        · exact hval_j.1.2
        · exact hval_j.2.2 ⟨hadj, hwv.2⟩
      have htake_eq : steps.take (domSteps.length + j) = domSteps ++ propSteps.take j := by
        simp [steps, List.take_append]
      rw [htake_eq, evalSteps_append] at hwv_pref
      rcases hwv_pref with hwv_dom | hwv_pr
      · rw [hy1, sub_self, mul_zero, sub_zero, hx_eq_one hwv_dom, hxv]; omega
      · obtain ⟨st, hst_take, htar_wv⟩ := List.mem_map.mp hwv_pr
        obtain ⟨i, hi_take, rfl⟩ := List.mem_take_iff_getElem.mp hst_take
        have hij : i < j := lt_of_lt_of_le hi_take (Nat.min_le_left _ _)
        have hi_len : i < propSteps.length := lt_trans hij hj
        have hxwv : x wv = (i : ℤ) + 2 := by
          simpa [Fin.getElem_fin, htar_wv] using hx_eq_of_prop ⟨i, hi_len⟩
        rw [hy1, sub_self, mul_zero, sub_zero, hxwv, hxv]; omega
  have hR7_jov : ∀ e : domArcSet G k, x e.1.2 ≤ w e + (M : ℤ) * (1 - w e) := fun e ↦ by
    rcases hw e with hw0 | hw1
    · rw [hw0, zero_add, sub_zero, mul_one]; exact hx_le_M e.1.2
    · have hv_nb : e.1.2 ∈ ρ' e.1.1 := (hw_iff e).mp hw1
      have hu_dom : e.1.1 ∈ ρ'.dom := (ρ'.mem_dom_and_adj_of_mem_apply hv_nb).1
      have hv_eval : e.1.2 ∈ evalSteps domSteps := by
        rw [hdom_eval]; exact Or.inr (Set.mem_biUnion hu_dom hv_nb)
      rw [hw1, sub_self, mul_zero, add_zero, hx_eq_one hv_eval]
  have hR8_jov : ∀ v : V, x v ≤ (M : ℤ) * (s v +
      (∑ u ∈ (Set.toFinite {u ∈ G.neighborSet v | (G.neighborSet u).ncard ≤ k}).toFinset, s u) +
      (∑ e ∈ (Set.toFinite {e : domArcSet G k | e.1.2 = v}).toFinset, w e) +
      (∑ p ∈ (Set.toFinite {p : potProp G V_P | p.1.2 = v}).toFinset, y p)) := fun v ↦ by
    have hleM := mul_le_mul_of_nonneg_left (hR1 v) (Nat.cast_nonneg M)
    have hxv := hx_le_M v
    omega
  exact ⟨s, w, y, x, ⟨hs, hw, hy, hx_bnd, hR1_jov, hR2_jov, hJovOut, hInP,
    hR5_jov, hR6_jov, hR7_jov, hR8_jov, hR2⟩, hOutP, hdom, hobj⟩

/-- Completeness of `JOV-IP` at the canonical big-$M$ setting `M = Nat.card V`. -/
theorem exists_isJOVIPFeasible_of_isKCapPowerDom [Finite V] {G : SimpleGraph V} {V_P : Set V}
    {k : ℕ} {ρ : DomAssignment G} (hρ : ρ.IsKCapPowerDom V_P k) :
    ∃ (s : V → ℤ) (w : domArcSet G k → ℤ) (y : potProp G V_P → ℤ) (x : V → ℤ),
      IsJOVIPFeasible G V_P k (Nat.card V) s w y x ∧
      SatisfiesOutP G V_P k s y ∧
      (decodeDomAssignment G k s w).dom = ρ.dom ∧
      ipObjective s = (ρ.dom.ncard : ℤ) :=
  exists_isJOVIPFeasible_of_le le_rfl hρ

/-- Exact optimal-value characterization for `JOV-IP` at `M = Nat.card V`. -/
theorem isLeast_jovip_ipObjective [Finite V] (G : SimpleGraph V) (V_P : Set V) (k : ℕ) :
    IsLeast {z : ℤ | ∃ s w y x, IsJOVIPFeasible G V_P k (Nat.card V) s w y x ∧ ipObjective s = z}
      (cpdsNumber G V_P k : ℤ) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨ρ, hρ, hcard⟩ := exists_isKCapPowerDom_ncard_eq_cpdsNumber G V_P k
    obtain ⟨s, w, y, x, hfeas, -, -, hobj⟩ := exists_isJOVIPFeasible_of_isKCapPowerDom hρ
    exact ⟨s, w, y, x, hfeas, hobj.trans (congrArg Nat.cast hcard)⟩
  · rintro z ⟨s, w, y, x, hfeas, rfl⟩
    obtain ⟨hρ, hcard⟩ := isKCapPowerDom_decodeDomAssignment_of_isJOVIPFeasible hfeas
    rw [← hcard]; exact_mod_cast cpdsNumber_le_of_isKCapPowerDom hρ

/-- Conditional-infimum formulation of exact `JOV-IP` optimality at `M = Nat.card V`. -/
theorem sInf_jovip_ipObjective_eq_cpdsNumber [Finite V] (G : SimpleGraph V) (V_P : Set V)
    (k : ℕ) :
    sInf {z : ℤ | ∃ s w y x, IsJOVIPFeasible G V_P k (Nat.card V) s w y x ∧ ipObjective s = z} =
      (cpdsNumber G V_P k : ℤ) :=
  (isLeast_jovip_ipObjective G V_P k).csInf_eq

end JOVIP

/-! ### 3. Bozeman/Bläsius-Style Fort Formulation (`FORT-IP`) -/

section FORTIP

variable {V : Type*}

/-- Fort-hitting linear cut constraints indexed by a family `fortFam` of vertex subsets. -/
def SatisfiesFortCuts [Finite V] (G : SimpleGraph V) (k : ℕ) (fortFam : Set (Set V))
    (s : V → ℤ) (w : domArcSet G k → ℤ) : Prop :=
  ∀ F ∈ fortFam, 1 ≤ (∑ v ∈ (Set.toFinite F).toFinset, s v) +
    (∑ v ∈ (Set.toFinite {v ∈ openSetNeighborhood G F |
      (G.neighborSet v).ncard ≤ k}).toFinset, s v) +
    (∑ e ∈ (Set.toFinite {e : domArcSet G k |
      e.1.1 ∈ openSetNeighborhood G F ∧ e.1.2 ∈ F}).toFinset, w e)
theorem satisfiesFortCuts_def [Finite V] (G : SimpleGraph V) (k : ℕ) (fortFam : Set (Set V))
    (s : V → ℤ) (w : domArcSet G k → ℤ) :
    SatisfiesFortCuts G k fortFam s w = (∀ F ∈ fortFam,
      1 ≤ (∑ v ∈ (Set.toFinite F).toFinset, s v) +
        (∑ v ∈ (Set.toFinite {v ∈ openSetNeighborhood G F |
          (G.neighborSet v).ncard ≤ k}).toFinset, s v) +
        (∑ e ∈ (Set.toFinite {e : domArcSet G k |
          e.1.1 ∈ openSetNeighborhood G F ∧ e.1.2 ∈ F}).toFinset, w e)) := rfl
@[grind =] theorem satisfiesFortCuts_iff [Finite V] {G : SimpleGraph V} {k : ℕ}
    {fortFam : Set (Set V)} {s : V → ℤ} {w : domArcSet G k → ℤ} :
    SatisfiesFortCuts G k fortFam s w ↔ ∀ F ∈ fortFam,
      1 ≤ (∑ v ∈ (Set.toFinite F).toFinset, s v) +
        (∑ v ∈ (Set.toFinite {v ∈ openSetNeighborhood G F |
          (G.neighborSet v).ncard ≤ k}).toFinset, s v) +
        (∑ e ∈ (Set.toFinite {e : domArcSet G k |
          e.1.1 ∈ openSetNeighborhood G F ∧ e.1.2 ∈ F}).toFinset, w e) := .rfl
theorem SatisfiesFortCuts.mono [Finite V] {G : SimpleGraph V} {k : ℕ}
    {fam₁ fam₂ : Set (Set V)} (hsub : fam₁ ⊆ fam₂) {s : V → ℤ} {w : domArcSet G k → ℤ}
    (h : SatisfiesFortCuts G k fam₂ s w) : SatisfiesFortCuts G k fam₁ s w :=
  fun F hF ↦ h F (hsub hF)

/-- Equivalence between the flat `domArcSet` boundary sum in `SatisfiesFortCuts` and the nested sum
over high-degree open-neighborhood vertices `v ∈ N(F)` (`δ(v) > k`) and `u ∈ N(v) ∩ F`. -/
theorem sum_domArcSet_openSetNeighborhood_eq_nested_sum [Finite V] (G : SimpleGraph V) (k : ℕ)
    (F : Set V) (w : domArcSet G k → ℤ) :
    (∑ e ∈ (Set.toFinite
        {e : domArcSet G k | e.1.1 ∈ openSetNeighborhood G F ∧ e.1.2 ∈ F}).toFinset, w e) =
      ∑ v ∈ (Set.toFinite
          {v ∈ openSetNeighborhood G F | k < (G.neighborSet v).ncard}).toFinset,
        ∑ u ∈ (Set.toFinite (G.neighborSet v ∩ F)).toFinset, Subtype.val.extend w 0 (v, u) := by
  classical
  let E := (Set.toFinite
    {e : domArcSet G k | e.1.1 ∈ openSetNeighborhood G F ∧ e.1.2 ∈ F}).toFinset
  let Vhi := (Set.toFinite
    {v ∈ openSetNeighborhood G F | k < (G.neighborSet v).ncard}).toFinset
  let U : V → Finset V := fun v ↦ (Set.toFinite (G.neighborSet v ∩ F)).toFinset
  let R : Finset (V × V) := E.image Subtype.val
  have h1 : (∑ e ∈ E, w e) = ∑ e ∈ E, Subtype.val.extend w 0 e.1 :=
    Finset.sum_congr rfl fun e _ ↦ (Subtype.val_injective.extend_apply w 0 e).symm
  have h2 : (∑ p ∈ R, Subtype.val.extend w 0 p) = ∑ e ∈ E, Subtype.val.extend w 0 e.1 :=
    Finset.sum_image (by simp [Subtype.val_injective.injOn])
  have hprod : ∀ p : V × V, p ∈ R ↔ p.1 ∈ Vhi ∧ p.2 ∈ U p.1 := by
    rintro ⟨v, u⟩
    simp only [R, E, Vhi, U, Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨a, b⟩, hab⟩, ⟨haN, hbF⟩, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      have hm := mem_domArcSet_finite.mp hab
      exact ⟨⟨haN, hm.1⟩, hm.2, hbF⟩
    · rintro ⟨⟨hvN, hdeg⟩, huv, huF⟩
      exact ⟨⟨(v, u), mem_domArcSet_finite.mpr ⟨hdeg, huv⟩⟩, ⟨hvN, huF⟩, rfl⟩
  exact h1.trans (h2.symm.trans (Finset.sum_finset_product R Vhi U hprod))

/-- Feasibility predicate for `FORT-IP` parameterized by an arbitrary family `fortFam` of forts. -/
def IsFORTIPFamilyFeasible [Finite V] (G : SimpleGraph V) (k : ℕ) (fortFam : Set (Set V))
    (s : V → ℤ) (w : domArcSet G k → ℤ) : Prop :=
  IsBinaryVec s ∧ IsBinaryVec w ∧ SatisfiesFortCuts G k fortFam s w ∧ SatisfiesCapR2 G k s w
theorem isFORTIPFamilyFeasible_def [Finite V] (G : SimpleGraph V) (k : ℕ) (fortFam : Set (Set V))
    (s : V → ℤ) (w : domArcSet G k → ℤ) :
    IsFORTIPFamilyFeasible G k fortFam s w =
      (IsBinaryVec s ∧ IsBinaryVec w ∧ SatisfiesFortCuts G k fortFam s w ∧
        SatisfiesCapR2 G k s w) := rfl
@[grind =] theorem isFORTIPFamilyFeasible_iff [Finite V] {G : SimpleGraph V} {k : ℕ}
    {fortFam : Set (Set V)} {s : V → ℤ} {w : domArcSet G k → ℤ} :
    IsFORTIPFamilyFeasible G k fortFam s w ↔
      IsBinaryVec s ∧ IsBinaryVec w ∧ SatisfiesFortCuts G k fortFam s w ∧
        SatisfiesCapR2 G k s w := .rfl

/-- Feasibility predicate for the literal `FORT-IP` formulation indexed over classical minimal forts
`minimalForts G`. -/
def IsLiteralFORTIPFeasible [Finite V] (G : SimpleGraph V) (k : ℕ) (s : V → ℤ)
    (w : domArcSet G k → ℤ) : Prop :=
  IsFORTIPFamilyFeasible G k (minimalForts G) s w
theorem isLiteralFORTIPFeasible_def [Finite V] (G : SimpleGraph V) (k : ℕ) (s : V → ℤ)
    (w : domArcSet G k → ℤ) :
    IsLiteralFORTIPFeasible G k s w = IsFORTIPFamilyFeasible G k (minimalForts G) s w := rfl
@[grind =] theorem isLiteralFORTIPFeasible_iff [Finite V] {G : SimpleGraph V} {k : ℕ} {s : V → ℤ}
    {w : domArcSet G k → ℤ} :
    IsLiteralFORTIPFeasible G k s w ↔ IsFORTIPFamilyFeasible G k (minimalForts G) s w := .rfl

/-- Feasibility predicate for the repaired zero-injection fort formulation indexed over
`minimalZIForts G V_P`. -/
def IsZIFORTIPFeasible [Finite V] (G : SimpleGraph V) (V_P : Set V) (k : ℕ) (s : V → ℤ)
    (w : domArcSet G k → ℤ) : Prop :=
  IsFORTIPFamilyFeasible G k (minimalZIForts G V_P) s w
theorem isZIFORTIPFeasible_def [Finite V] (G : SimpleGraph V) (V_P : Set V) (k : ℕ) (s : V → ℤ)
    (w : domArcSet G k → ℤ) :
    IsZIFORTIPFeasible G V_P k s w = IsFORTIPFamilyFeasible G k (minimalZIForts G V_P) s w := rfl
@[grind =] theorem isZIFORTIPFeasible_iff [Finite V] {G : SimpleGraph V} {V_P : Set V} {k : ℕ}
    {s : V → ℤ} {w : domArcSet G k → ℤ} :
    IsZIFORTIPFeasible G V_P k s w ↔ IsFORTIPFamilyFeasible G k (minimalZIForts G V_P) s w := .rfl
@[simp] theorem isZIFORTIPFeasible_univ_iff [Finite V] {G : SimpleGraph V} {k : ℕ} {s : V → ℤ}
    {w : domArcSet G k → ℤ} :
    IsZIFORTIPFeasible G Set.univ k s w ↔ IsLiteralFORTIPFeasible G k s w := by
  simp [IsZIFORTIPFeasible, IsLiteralFORTIPFeasible]

private lemma fortCut_iff_hitsFort_decodeDomAssignment [Finite V] {G : SimpleGraph V} {k : ℕ}
    {s : V → ℤ} {w : domArcSet G k → ℤ} (hs : IsBinaryVec s) (hw : IsBinaryVec w)
    (hR2 : SatisfiesCapR2 G k s w) (F : Set V) :
    (1 ≤ (∑ v ∈ (Set.toFinite F).toFinset, s v) +
        (∑ v ∈ (Set.toFinite
          {v ∈ openSetNeighborhood G F | (G.neighborSet v).ncard ≤ k}).toFinset, s v) +
        (∑ e ∈ (Set.toFinite
          {e : domArcSet G k | e.1.1 ∈ openSetNeighborhood G F ∧ e.1.2 ∈ F}).toFinset, w e)) ↔
      HitsFort (decodeDomAssignment G k s w) F := by
  classical
  set S₁ := (Set.toFinite F).toFinset
  set S₂ := (Set.toFinite
    {v ∈ openSetNeighborhood G F | (G.neighborSet v).ncard ≤ k}).toFinset
  set S₃ := (Set.toFinite
    {e : domArcSet G k | e.1.1 ∈ openSetNeighborhood G F ∧ e.1.2 ∈ F}).toFinset
  have hn₁ : ∀ v ∈ S₁, 0 ≤ s v := fun v _ ↦ nonneg_of_isBinaryVec hs v
  have hn₂ : ∀ v ∈ S₂, 0 ≤ s v := fun v _ ↦ nonneg_of_isBinaryVec hs v
  have hn₃ : ∀ e ∈ S₃, 0 ≤ w e := fun e _ ↦ nonneg_of_isBinaryVec hw e
  have h0₁ := Finset.sum_nonneg hn₁; have h0₂ := Finset.sum_nonneg hn₂
  have h0₃ := Finset.sum_nonneg hn₃
  refine ⟨fun hsum ↦ ?_, fun hhit ↦ ?_⟩
  · by_cases hpos₁ : 1 ≤ ∑ v ∈ S₁, s v
    · have hex : ∃ v ∈ S₁, 0 < s v := by
        by_contra hnone; push Not at hnone
        have := Finset.sum_nonpos fun v hv ↦ hnone v hv; omega
      obtain ⟨v, hvS₁, hpos⟩ := hex
      have hsv1 : s v = 1 := (hs v).resolve_left fun h0 ↦ by omega
      exact Or.inl ⟨v, hsv1, (Set.Finite.mem_toFinset _).mp hvS₁⟩
    · by_cases hpos₂ : 1 ≤ ∑ v ∈ S₂, s v
      · have hex : ∃ u ∈ S₂, 0 < s u := by
          by_contra hnone; push Not at hnone
          have := Finset.sum_nonpos fun u hu ↦ hnone u hu; omega
        obtain ⟨u, huS₂, hpos⟩ := hex
        have hsu1 : s u = 1 := (hs u).resolve_left fun h0 ↦ by omega
        obtain ⟨huN, hdeg⟩ := (Set.Finite.mem_toFinset _).mp huS₂
        obtain ⟨⟨v, hvF, huv⟩, _⟩ := mem_openSetNeighborhood.mp huN
        refine Or.inr ⟨u, ⟨huN, hsu1⟩, v, ?_, hvF⟩
        rw [decodeDomAssignment_apply_le hsu1 hdeg]; exact huv
      · have hpos₃ : 1 ≤ ∑ e ∈ S₃, w e := by omega
        have hex : ∃ e ∈ S₃, 0 < w e := by
          by_contra hnone; push Not at hnone
          have := Finset.sum_nonpos fun e he ↦ hnone e he; omega
        obtain ⟨⟨⟨u, v⟩, hmem⟩, heS₃, hpos⟩ := hex
        have hwe1 : w ⟨(u, v), hmem⟩ = 1 := (hw _).resolve_left fun h0 ↦ by omega
        obtain ⟨huN, hvF⟩ := (Set.Finite.mem_toFinset _).mp heS₃
        have hgt : k < (G.neighborSet u).ncard := (mem_domArcSet_finite.mp hmem).1
        have hsu1 : s u = 1 := by
          rcases hs u with hs0 | hs1
          · have hR2u := hR2 u hgt; rw [hs0, mul_zero] at hR2u
            have he_in : (⟨(u, v), hmem⟩ : domArcSet G k) ∈
                (Set.toFinite {e : domArcSet G k | e.1.1 = u}).toFinset :=
              (Set.Finite.mem_toFinset _).mpr rfl
            have hle_e := Finset.single_le_sum (fun e _ ↦ nonneg_of_isBinaryVec hw e) he_in
            omega
          · exact hs1
        refine Or.inr ⟨u, ⟨huN, hsu1⟩, v, ?_, hvF⟩
        rw [decodeDomAssignment_apply_gt hsu1 hgt]; exact ⟨hmem, hwe1⟩
  · rcases hhit with ⟨v, hsv1, hvF⟩ | ⟨u, ⟨huN, hsu1⟩, v, hvu, hvF⟩
    · have hle := Finset.single_le_sum hn₁ ((Set.Finite.mem_toFinset _).mpr hvF)
      change s v = 1 at hsv1; omega
    · change s u = 1 at hsu1
      by_cases hdeg : (G.neighborSet u).ncard ≤ k
      · have hle := Finset.single_le_sum hn₂ ((Set.Finite.mem_toFinset _).mpr ⟨huN, hdeg⟩); omega
      · have hgt : k < (G.neighborSet u).ncard := lt_of_not_ge hdeg
        rw [decodeDomAssignment_apply_gt hsu1 hgt] at hvu
        obtain ⟨hmem, hwe1⟩ := hvu
        have heS₃ : (⟨(u, v), hmem⟩ : domArcSet G k) ∈ S₃ :=
          (Set.Finite.mem_toFinset _).mpr ⟨huN, hvF⟩
        have hle := Finset.single_le_sum hn₃ heS₃; omega

/-- Disproof of exactness for literal `FORT-IP` on connected `SimpleGraph.pathGraph 3` with
`p3VP = {0, 2}` and `k = 1`: there exists a feasible `(s, w)` of `IsLiteralFORTIPFeasible` with
`ipObjective s = 1 < 2 = cpdsNumber (SimpleGraph.pathGraph 3) p3VP 1` whose decoded assignment is
not a `1`-capacitated power dominating function. -/
theorem exists_isLiteralFORTIPFeasible_lt_cpdsNumber_pathGraph_three :
    ∃ (s : Fin 3 → ℤ) (w : domArcSet (SimpleGraph.pathGraph 3) 1 → ℤ),
      IsLiteralFORTIPFeasible (SimpleGraph.pathGraph 3) 1 s w ∧ ipObjective s = 1 ∧
      ipObjective s < (cpdsNumber (SimpleGraph.pathGraph 3) p3VP 1 : ℤ) ∧
      ¬ (decodeDomAssignment (SimpleGraph.pathGraph 3) 1 s w).IsKCapPowerDom p3VP 1 := by
  have hdeg1 : ((SimpleGraph.pathGraph 3).neighborSet 1).ncard = 2 := by
    have hnb : (SimpleGraph.pathGraph 3).neighborSet 1 = ({0, 2} : Set (Fin 3)) := by
      ext v; fin_cases v <;> simp [SimpleGraph.pathGraph_adj]
    rw [hnb, Set.ncard_pair (by decide : (0 : Fin 3) ≠ 2)]
  have hlow : ∀ u ∈ p3CounterRho.dom,
      ((SimpleGraph.pathGraph 3).neighborSet u).ncard ≤ 1 →
      (SimpleGraph.pathGraph 3).neighborSet u ⊆ p3CounterRho u := by
    intro u hu hle; rw [p3CounterRho_dom, Set.mem_singleton_iff] at hu; subst hu; omega
  obtain ⟨s, w, hs, hw, hR2, -, -, hdec, hobj⟩ :=
    exists_encode_dom_arc isKCapacitated_p3CounterRho hlow
  have hcuts : SatisfiesFortCuts (SimpleGraph.pathGraph 3) 1
      (minimalForts (SimpleGraph.pathGraph 3)) s w := fun F hF ↦ by
    rw [fortCut_iff_hitsFort_decodeDomAssignment hs hw hR2 F, hdec]
    exact forall_minimalForts_hitsFort_p3CounterRho F hF
  have hobj1 : ipObjective s = 1 := by rw [hobj, p3CounterRho_dom, Set.ncard_singleton]; rfl
  refine ⟨s, w, ⟨hs, hw, hcuts, hR2⟩, hobj1, ?_, ?_⟩
  · rw [hobj1, cpdsNumber_pathGraph_three_p3VP_one]; decide
  · rw [hdec]; exact not_isKCapPowerDom_p3CounterRho

/-- Soundness of the repaired `IsZIFORTIPFeasible` formulation across all `(G, V_P, k)`. -/
theorem isKCapPowerDom_decodeDomAssignment_of_isZIFORTIPFeasible [Finite V] {G : SimpleGraph V}
    {V_P : Set V} {k : ℕ} {s : V → ℤ} {w : domArcSet G k → ℤ}
    (hfeas : IsZIFORTIPFeasible G V_P k s w) :
    (decodeDomAssignment G k s w).IsKCapPowerDom V_P k ∧
      ((decodeDomAssignment G k s w).dom.ncard : ℤ) = ipObjective s := by
  rcases hfeas with ⟨hs, hw, hcuts, hR2⟩
  have hcap := isKCapacitated_decodeDomAssignment hw hR2
  refine ⟨(isKCapPowerDom_iff_forall_minimalZIForts hcap).mpr fun F hF ↦
    (fortCut_iff_hitsFort_decodeDomAssignment hs hw hR2 F).mp (hcuts F hF),
    (ipObjective_eq_ncard_dom_decodeDomAssignment w hs).symm⟩

/-- Completeness of the repaired `IsZIFORTIPFeasible` formulation across all `(G, V_P, k)`. -/
theorem exists_isZIFORTIPFeasible_of_isKCapPowerDom [Finite V] {G : SimpleGraph V} {V_P : Set V}
    {k : ℕ} {ρ : DomAssignment G} (hρ : ρ.IsKCapPowerDom V_P k) :
    ∃ (s : V → ℤ) (w : domArcSet G k → ℤ),
      IsZIFORTIPFeasible G V_P k s w ∧ (decodeDomAssignment G k s w).dom = ρ.dom ∧
      ipObjective s = (ρ.dom.ncard : ℤ) := by
  let ρ' := ρ.upgradeLowDegree k
  have hρ' : ρ'.IsKCapPowerDom V_P k :=
    ⟨hρ.1.upgradeLowDegree,
      Set.eq_univ_of_univ_subset (hρ.2 ▸ ρ.monitoredSet_upgradeLowDegree V_P k)⟩
  obtain ⟨s, w, hs, hw, hR2, -, -, hdec, hobj⟩ :=
    exists_encode_dom_arc hρ'.1 (upgradeLowDegree_low_subset ρ)
  have hcuts : SatisfiesFortCuts G k (minimalZIForts G V_P) s w := fun F hF ↦ by
    rw [fortCut_iff_hitsFort_decodeDomAssignment hs hw hR2 F, hdec]
    exact isKCapPowerDom_imp_hitsFort_of_isZIFort hρ' hF.1
  exact ⟨s, w, ⟨hs, hw, hcuts, hR2⟩, by simpa [ρ'] using congrArg DomAssignment.dom hdec,
    by simpa [ρ'] using hobj⟩

/-- Exact optimal-value characterization for the repaired `IsZIFORTIPFeasible` formulation. -/
theorem isLeast_ziFortip_ipObjective [Finite V] (G : SimpleGraph V) (V_P : Set V) (k : ℕ) :
    IsLeast {z : ℤ | ∃ s w, IsZIFORTIPFeasible G V_P k s w ∧ ipObjective s = z}
      (cpdsNumber G V_P k : ℤ) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨ρ, hρ, hcard⟩ := exists_isKCapPowerDom_ncard_eq_cpdsNumber G V_P k
    obtain ⟨s, w, hfeas, -, hobj⟩ := exists_isZIFORTIPFeasible_of_isKCapPowerDom hρ
    exact ⟨s, w, hfeas, hobj.trans (congrArg Nat.cast hcard)⟩
  · rintro z ⟨s, w, hfeas, rfl⟩
    obtain ⟨hρ, hcard⟩ := isKCapPowerDom_decodeDomAssignment_of_isZIFORTIPFeasible hfeas
    rw [← hcard]; exact_mod_cast cpdsNumber_le_of_isKCapPowerDom hρ

/-- Conditional-infimum formulation of exact `IsZIFORTIPFeasible` optimality. -/
theorem sInf_ziFortip_ipObjective_eq_cpdsNumber [Finite V] (G : SimpleGraph V) (V_P : Set V)
    (k : ℕ) :
    sInf {z : ℤ | ∃ s w, IsZIFORTIPFeasible G V_P k s w ∧ ipObjective s = z} =
      (cpdsNumber G V_P k : ℤ) :=
  (isLeast_ziFortip_ipObjective G V_P k).csInf_eq

/-- Under all zero-injection vertices (`V_P = Set.univ`), literal `FORT-IP` is sound: every
feasible `(s, w)` decodes to a `k`-CPDF of `(G, Set.univ)`. -/
theorem isKCapPowerDom_univ_of_isLiteralFORTIPFeasible [Finite V] {G : SimpleGraph V} {k : ℕ}
    {s : V → ℤ} {w : domArcSet G k → ℤ} (hfeas : IsLiteralFORTIPFeasible G k s w) :
    (decodeDomAssignment G k s w).IsKCapPowerDom Set.univ k ∧
      ((decodeDomAssignment G k s w).dom.ncard : ℤ) = ipObjective s :=
  isKCapPowerDom_decodeDomAssignment_of_isZIFORTIPFeasible (isZIFORTIPFeasible_univ_iff.mpr hfeas)

/-- Under all zero-injection vertices (`V_P = Set.univ`), literal `FORT-IP` achieves exact
optimal value `(cpdsNumber G Set.univ k : ℤ)`. -/
theorem isLeast_literalFortip_univ_ipObjective [Finite V] (G : SimpleGraph V) (k : ℕ) :
    IsLeast {z : ℤ | ∃ s w, IsLiteralFORTIPFeasible G k s w ∧ ipObjective s = z}
      (cpdsNumber G Set.univ k : ℤ) := by
  simpa only [isZIFORTIPFeasible_univ_iff] using isLeast_ziFortip_ipObjective G Set.univ k

/-- Conditional-infimum formulation of literal `FORT-IP` exactness when `V_P = Set.univ`. -/
theorem sInf_literalFortip_univ_ipObjective_eq_cpdsNumber [Finite V] (G : SimpleGraph V) (k : ℕ) :
    sInf {z : ℤ | ∃ s w, IsLiteralFORTIPFeasible G k s w ∧ ipObjective s = z} =
      (cpdsNumber G Set.univ k : ℤ) :=
  (isLeast_literalFortip_univ_ipObjective G k).csInf_eq

end FORTIP

/-! ### 4. Grand Unification and Intended-Domain Benchmark Verification -/

section UnificationAndBenchmark

variable {V : Type*}

/-- Master optimal-value equivalence theorem packaging `IsLeast ... (cpdsNumber G V_P k : ℤ)`
simultaneously across `FPS-IP`, `FPS-IP + InP + OutP`, `EFPS-IP`, `EFPS-IP + InP + OutP`,
`BRI-IP` (`T = Nat.card V`), `JOV-IP` (`M = Nat.card V`), and repaired `FORT-IP`
(`IsZIFORTIPFeasible`). -/
theorem cpds_all_formulations_optimal_eq [Finite V] (G : SimpleGraph V) (V_P : Set V) (k : ℕ) :
    IsLeast {z : ℤ | ∃ s w y, IsFPSIPFeasible G V_P k s w y ∧ ipObjective s = z}
      (cpdsNumber G V_P k : ℤ) ∧
    IsLeast {z : ℤ | ∃ s w y, IsFPSIPFeasible G V_P k s w y ∧ SatisfiesInP G V_P y ∧
      SatisfiesOutP G V_P k s y ∧ ipObjective s = z} (cpdsNumber G V_P k : ℤ) ∧
    IsLeast {z : ℤ | ∃ s w y, IsEFPSIPFeasible G V_P k s w y ∧ ipObjective s = z}
      (cpdsNumber G V_P k : ℤ) ∧
    IsLeast {z : ℤ | ∃ s w y, IsEFPSIPFeasible G V_P k s w y ∧ SatisfiesInP G V_P y ∧
      SatisfiesOutP G V_P k s y ∧ ipObjective s = z} (cpdsNumber G V_P k : ℤ) ∧
    IsLeast {z : ℤ | ∃ s w y x, IsBRIIPFeasible G V_P k (Nat.card V) s w y x ∧
      ipObjective s = z} (cpdsNumber G V_P k : ℤ) ∧
    IsLeast {z : ℤ | ∃ s w y x, IsJOVIPFeasible G V_P k (Nat.card V) s w y x ∧
      ipObjective s = z} (cpdsNumber G V_P k : ℤ) ∧
    IsLeast {z : ℤ | ∃ s w, IsZIFORTIPFeasible G V_P k s w ∧ ipObjective s = z}
      (cpdsNumber G V_P k : ℤ) :=
  ⟨isLeast_fpsip_ipObjective G V_P k, isLeast_fpsip_inP_outP_ipObjective G V_P k,
   isLeast_efpsip_ipObjective G V_P k, isLeast_efpsip_inP_outP_ipObjective G V_P k,
   isLeast_briip_ipObjective G V_P k, isLeast_jovip_ipObjective G V_P k,
   isLeast_ziFortip_ipObjective G V_P k⟩

/-- Concrete non-degenerate intended-domain verification on the connected 7-vertex network
`(exampleGraph, exampleVP, 2)` (`exampleVP = {0, 1, 2, 3}`, `k = 2`), demonstrating that every
formulation is jointly inhabited at the optimum `ipObjective s = 1 = cpdsNumber`. -/
theorem exampleGraph_all_formulations_inhabited_at_optimum :
    exampleGraph.Connected ∧ exampleVP.Nonempty ∧ exampleVP ≠ Set.univ ∧
    (cpdsNumber exampleGraph exampleVP 2 : ℤ) = 1 ∧
    (∃ s w y, IsFPSIPFeasible exampleGraph exampleVP 2 s w y ∧
      IsEFPSIPFeasible exampleGraph exampleVP 2 s w y ∧ SatisfiesInP exampleGraph exampleVP y ∧
      SatisfiesOutP exampleGraph exampleVP 2 s y ∧
      (decodeDomAssignment exampleGraph 2 s w).dom = exampleRho.dom ∧ ipObjective s = 1) ∧
    (∃ s w y x, IsBRIIPFeasible exampleGraph exampleVP 2 7 s w y x ∧
      SatisfiesOutP exampleGraph exampleVP 2 s y ∧ SatisfiesInP exampleGraph exampleVP y ∧
      (decodeDomAssignment exampleGraph 2 s w).dom = exampleRho.dom ∧ ipObjective s = 1) ∧
    (∃ s w y x, IsJOVIPFeasible exampleGraph exampleVP 2 7 s w y x ∧
      SatisfiesOutP exampleGraph exampleVP 2 s y ∧
      (decodeDomAssignment exampleGraph 2 s w).dom = exampleRho.dom ∧ ipObjective s = 1) ∧
    (∃ s w, IsZIFORTIPFeasible exampleGraph exampleVP 2 s w ∧
      (decodeDomAssignment exampleGraph 2 s w).dom = exampleRho.dom ∧ ipObjective s = 1) := by
  have hcard7 : Nat.card (Fin 7) = 7 := by simp
  have hdom1 : exampleRho.dom.ncard = 1 := Set.ncard_singleton (0 : Fin 7)
  have hvp_ne : exampleVP ≠ Set.univ := fun h ↦ by
    have h4 : (4 : Fin 7) ∈ exampleVP := h ▸ Set.mem_univ 4
    rcases h4 with h0 | h1 | h2 | h3 <;> exact absurd (by assumption) (by decide)
  obtain ⟨s₁, w₁, y₁, hE, hF, hI, hO, hd₁, ho₁⟩ :=
    exists_domFirst_encoding_of_isKCapPowerDom isKCapPowerDom_exampleRho
  obtain ⟨s₂, w₂, y₂, x₂, hBRI, hO₂, hI₂, hd₂, ho₂⟩ :=
    exists_isBRIIPFeasible_of_isKCapPowerDom (T := 7) (by omega) isKCapPowerDom_exampleRho
  obtain ⟨s₃, w₃, y₃, x₃, hJOV, hO₃, hd₃, ho₃⟩ :=
    exists_isJOVIPFeasible_of_le (M := 7) (by omega) isKCapPowerDom_exampleRho
  obtain ⟨s₄, w₄, hFORT, hd₄, ho₄⟩ :=
    exists_isZIFORTIPFeasible_of_isKCapPowerDom isKCapPowerDom_exampleRho
  rw [hdom1] at ho₁ ho₂ ho₃ ho₄
  exact ⟨exampleGraph_connected, ⟨0, Or.inl rfl⟩, hvp_ne, by simp [cpdsNumber_exampleGraph],
    ⟨s₁, w₁, y₁, hF, hE, hI, hO, hd₁, ho₁⟩, ⟨s₂, w₂, y₂, x₂, hBRI, hO₂, hI₂, hd₂, ho₂⟩,
    ⟨s₃, w₃, y₃, x₃, hJOV, hO₃, hd₃, ho₃⟩, ⟨s₄, w₄, hFORT, hd₄, ho₄⟩⟩

end UnificationAndBenchmark

end Papers.arxiv_2605_18533
