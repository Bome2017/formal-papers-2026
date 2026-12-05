module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beth Bjorkman, Sean English, Johnathan
   Koch, "Cost-Benefit Analysis for PMU Placement in Power Grids", arXiv:2601.19775v1,
   https://arxiv.org/abs/2601.19775. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PowerDomination.MaxObservance
public import PaperLib.Combinatorics.PowerDomination.Forts
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power Domination Cost Function, Marginal Observance, and the Nordic32 Grid

Formalizes the power domination cost-benefit framework from Bjorkman–English–Koch
(`Cost-Benefit Analysis for PMU Placement in Power Grids`):

- **Cost function and optimal sensor sets**: `pmuCost`, `IsBetaBest`, `minC`, `pmuCostSize`,
  `IsUsefulSet`, `IsUsefulSize`, and the characterization of extreme cost regimes and strict
  monotonicity of `SimpleGraph.powerDomMaxObs`.
- **Marginal observance and slope characterizations**: `marginalObs`, `marginalCost`, telescopic
  summation identities, the marginal-cost threshold equivalences, the non-increasing marginal
  observance obstruction to usefulness, the slope characterization of useful sizes, and the
  strictly decreasing marginal observance sufficiency criterion.
- **Nordic32 60-node power grid**: `nordic32Graph` on `Fin 60`, exact verification of
  `nordic32Graph.powerDomNumber = 11` via an 11-element witness and 11 forts with pairwise
  disjoint fort closures via Smith–Hicks fort cover, observed counts for all 12 table sensor sets,
  and the lower-envelope optimal intervals over the tabulated placements.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2601_19775

open SimpleGraph

/-! ### 1. Cost Function, β-Best Sets, Minimum Cost, and Useful Sizes -/

section CostAndUseful

variable {V : Type*}

/-- The PMU placement cost function on a finite graph `G` for initial sensor set `S` and
observance cost ratio `β`:
`C(G; S, β) = |S| + β * (|V(G)| - |Obs(G; S)|)`. -/
noncomputable def pmuCost [Fintype V] (G : SimpleGraph V) (S : Finset V) (β : ℝ) : ℝ :=
  (S.card : ℝ) + β * ((Fintype.card V : ℝ) - ((G.powerDomClosure (S : Set V)).ncard : ℝ))

/-- Definitional expansion of `pmuCost`. -/
theorem pmuCost_def [Fintype V] (G : SimpleGraph V) :
    pmuCost G = fun (S : Finset V) (β : ℝ) ↦
      (S.card : ℝ) +
        β * ((Fintype.card V : ℝ) - ((G.powerDomClosure (S : Set V)).ncard : ℝ)) := by
  rfl

/-- Evaluation formula for `pmuCost`. -/
@[simp]
theorem pmuCost_apply [Fintype V] (G : SimpleGraph V) (S : Finset V) (β : ℝ) :
    pmuCost G S β =
      (S.card : ℝ) +
        β * ((Fintype.card V : ℝ) - ((G.powerDomClosure (S : Set V)).ncard : ℝ)) := by
  rfl

/-- The cost of placing no sensors is `β * |V(G)|`. -/
theorem pmuCost_empty [Fintype V] (G : SimpleGraph V) (β : ℝ) :
    pmuCost G ∅ β = β * (Fintype.card V : ℝ) := by
  simp

/-- Any power dominating set `S` has cost `|S|` independent of `β`. -/
theorem pmuCost_of_isPowerDominatingSet [Fintype V] {G : SimpleGraph V} {S : Finset V}
    (hS : G.IsPowerDominatingSet (S : Set V)) (β : ℝ) : pmuCost G S β = (S.card : ℝ) := by
  rw [pmuCost_apply, (G.isPowerDominatingSet_iff _).mp hS, Set.ncard_univ,
    Nat.card_eq_fintype_card, sub_self, mul_zero, add_zero]

/-- A sensor set `S` is `β`-best for `G` if it minimizes `pmuCost G · β` over all vertex
subsets. -/
def IsBetaBest [Fintype V] (G : SimpleGraph V) (β : ℝ) (S : Finset V) : Prop :=
  ∀ S' : Finset V, pmuCost G S β ≤ pmuCost G S' β

/-- Definitional expansion of `IsBetaBest`. -/
theorem isBetaBest_def [Fintype V] (G : SimpleGraph V) :
    IsBetaBest G = fun β S ↦ ∀ S' : Finset V, pmuCost G S β ≤ pmuCost G S' β := by
  rfl

/-- Logical characterization of `IsBetaBest`. -/
@[simp]
theorem isBetaBest_iff [Fintype V] (G : SimpleGraph V) (β : ℝ) (S : Finset V) :
    IsBetaBest G β S ↔ ∀ S' : Finset V, pmuCost G S β ≤ pmuCost G S' β := by
  rfl

/-- The minimum PMU cost `minC(G; β) = min_{S ⊆ V(G)} C(G; S, β)`. -/
noncomputable def minC [Fintype V] (G : SimpleGraph V) (β : ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty (α := Finset V)) fun S : Finset V ↦ pmuCost G S β

/-- Definitional expansion of `minC`. -/
theorem minC_def [Fintype V] (G : SimpleGraph V) :
    minC G = fun β ↦
      Finset.univ.inf' (Finset.univ_nonempty (α := Finset V)) fun S : Finset V ↦
        pmuCost G S β := by
  rfl

/-- Evaluation formula for `minC`. -/
theorem minC_apply [Fintype V] (G : SimpleGraph V) (β : ℝ) :
    minC G β =
      Finset.univ.inf' (Finset.univ_nonempty (α := Finset V)) fun S : Finset V ↦
        pmuCost G S β := by
  rfl

/-- `minC G β` lower-bounds the cost of every sensor set. -/
theorem minC_le [Fintype V] (G : SimpleGraph V) (β : ℝ) (S : Finset V) :
    minC G β ≤ pmuCost G S β :=
  Finset.inf'_le (fun T : Finset V ↦ pmuCost G T β) (Finset.mem_univ S)

/-- Characterization of lower bounds on `minC G β`. -/
theorem le_minC_iff [Fintype V] (G : SimpleGraph V) (β c : ℝ) :
    c ≤ minC G β ↔ ∀ S : Finset V, c ≤ pmuCost G S β := by
  rw [minC_apply, Finset.le_inf'_iff]
  simp

/-- A sensor set `S` is `β`-best iff its cost equals `minC G β`. -/
theorem isBetaBest_iff_pmuCost_eq_minC [Fintype V] (G : SimpleGraph V) (β : ℝ) (S : Finset V) :
    IsBetaBest G β S ↔ pmuCost G S β = minC G β := by
  refine ⟨fun h ↦ le_antisymm ?_ (minC_le G β S), fun heq S' ↦ heq ▸ minC_le G β S'⟩
  exact (le_minC_iff G β (pmuCost G S β)).mpr h

/-- For every `β`, there exists at least one `β`-best sensor set. -/
theorem exists_isBetaBest [Fintype V] (G : SimpleGraph V) (β : ℝ) :
    ∃ S : Finset V, IsBetaBest G β S := by
  obtain ⟨S, _, hS⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Finset V))
    (fun T : Finset V ↦ pmuCost G T β)
  exact ⟨S, (isBetaBest_iff_pmuCost_eq_minC G β S).mpr hS.symm⟩

/-- The minimum PMU cost achievable by a sensor set of cardinality `k`:
`C(G; k, β) = k + β * (|V(G)| - maxObs(G; k))`. -/
noncomputable def pmuCostSize (G : SimpleGraph V) (k : ℕ) (β : ℝ) : ℝ :=
  (k : ℝ) + β * ((Nat.card V : ℝ) - (G.powerDomMaxObs k : ℝ))

/-- Definitional expansion of `pmuCostSize`. -/
theorem pmuCostSize_def (G : SimpleGraph V) :
    pmuCostSize G = fun (k : ℕ) (β : ℝ) ↦
      (k : ℝ) + β * ((Nat.card V : ℝ) - (G.powerDomMaxObs k : ℝ)) := by
  rfl

/-- Evaluation formula for `pmuCostSize`. -/
@[simp]
theorem pmuCostSize_apply (G : SimpleGraph V) (k : ℕ) (β : ℝ) :
    pmuCostSize G k β = (k : ℝ) + β * ((Nat.card V : ℝ) - (G.powerDomMaxObs k : ℝ)) := by
  rfl

/-- The cost of using zero sensors is `β * |V(G)|`. -/
theorem pmuCostSize_zero (G : SimpleGraph V) (β : ℝ) :
    pmuCostSize G 0 β = β * (Nat.card V : ℝ) := by
  simp

/-- For `γ_P(G) ≤ k ≤ |V(G)|`, `pmuCostSize G k β = k`. -/
theorem pmuCostSize_of_powerDomNumber_le [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hk₁ : G.powerDomNumber ≤ k) (hk₂ : k ≤ Nat.card V) (β : ℝ) :
    pmuCostSize G k β = (k : ℝ) := by
  rw [pmuCostSize_apply,
    G.powerDomMaxObs_eq_natCard_of_powerDomNumber_le hk₁ hk₂, sub_self, mul_zero,
    add_zero]

private lemma ncard_powerDomClosure_le_fintype_card [Fintype V] (G : SimpleGraph V)
    (S : Finset V) : (G.powerDomClosure (S : Set V)).ncard ≤ Fintype.card V :=
  (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans_eq
    ((Set.ncard_univ V).trans Nat.card_eq_fintype_card)

/-- For `0 ≤ β`, every `β`-best set `S` attains `G.powerDomMaxObs S.card`. -/
theorem ncard_powerDomClosure_eq_powerDomMaxObs_of_isBetaBest [Fintype V]
    {G : SimpleGraph V} {β : ℝ} (hβ : 0 ≤ β) {S : Finset V} (hS : IsBetaBest G β S) :
    (G.powerDomClosure (S : Set V)).ncard = G.powerDomMaxObs S.card := by
  rcases eq_or_lt_of_le hβ with rfl | hβpos
  · have hle := hS ∅
    simp only [pmuCost_apply, zero_mul, add_zero, Finset.card_empty, Nat.cast_zero] at hle
    have hcard0 : S.card = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg _)
    simp [Finset.card_eq_zero.mp hcard0]
  · obtain ⟨S', hS'card, hS'obs⟩ := G.exists_finset_card_eq_powerDomMaxObs
      (Nat.card_eq_fintype_card (α := V) ▸ Finset.card_le_univ S)
    have hcost := hS S'
    rw [pmuCost_apply, pmuCost_apply, hS'card, hS'obs] at hcost
    have hsub := le_of_mul_le_mul_left (by linarith :
      β * ((Fintype.card V : ℝ) - ((G.powerDomClosure (S : Set V)).ncard : ℝ)) ≤
        β * ((Fintype.card V : ℝ) - (G.powerDomMaxObs S.card : ℝ))) hβpos
    exact le_antisymm (G.ncard_powerDomClosure_le_powerDomMaxObs S)
      (by exact_mod_cast (by linarith : (G.powerDomMaxObs S.card : ℝ) ≤
        ((G.powerDomClosure (S : Set V)).ncard : ℝ)))

/-- When `S` achieves maximum observance for its size, `pmuCost G S β = pmuCostSize G S.card β`. -/
theorem pmuCost_eq_pmuCostSize [Fintype V] {G : SimpleGraph V} {S : Finset V}
    (hmax : (G.powerDomClosure (S : Set V)).ncard = G.powerDomMaxObs S.card)
    (β : ℝ) : pmuCost G S β = pmuCostSize G S.card β := by
  rw [pmuCost_apply, pmuCostSize_apply, hmax, Nat.card_eq_fintype_card]

private lemma pmuCostSize_le_pmuCost [Fintype V] (G : SimpleGraph V) {β : ℝ} (hβ : 0 ≤ β)
    (S : Finset V) : pmuCostSize G S.card β ≤ pmuCost G S β := by
  rw [pmuCostSize_apply, pmuCost_apply, Nat.card_eq_fintype_card]
  have hle : ((G.powerDomClosure (S : Set V)).ncard : ℝ) ≤
      (G.powerDomMaxObs S.card : ℝ) := by
    exact_mod_cast G.ncard_powerDomClosure_le_powerDomMaxObs S
  nlinarith

/-- For `0 ≤ β`, a maximum-observing set `S` is `β`-best iff its size minimizes `pmuCostSize`
over all sizes `j ≤ |V(G)|`. -/
theorem isBetaBest_iff_pmuCostSize_le_natCard [Fintype V] {G : SimpleGraph V} {β : ℝ}
    (hβ : 0 ≤ β) {S : Finset V}
    (hmax : (G.powerDomClosure (S : Set V)).ncard = G.powerDomMaxObs S.card) :
    IsBetaBest G β S ↔ ∀ j ≤ Nat.card V, pmuCostSize G S.card β ≤ pmuCostSize G j β := by
  refine ⟨fun h j hj ↦ ?_, fun h S' ↦ ?_⟩
  · obtain ⟨S', hS'card, hS'obs⟩ := G.exists_finset_card_eq_powerDomMaxObs hj
    have h1 := h S'
    rw [pmuCost_eq_pmuCostSize hmax, pmuCost_eq_pmuCostSize (hS'card ▸ hS'obs), hS'card] at h1
    exact h1
  · rw [pmuCost_eq_pmuCostSize hmax]
    exact (h S'.card (Nat.card_eq_fintype_card (α := V) ▸ Finset.card_le_univ S')).trans
      (pmuCostSize_le_pmuCost G hβ S')

/-- For `0 ≤ β`, a maximum-observing set `S` is `β`-best iff its size minimizes `pmuCostSize`
over all sizes `j ≤ γ_P(G)`. -/
theorem isBetaBest_iff_pmuCostSize_le [Fintype V] {G : SimpleGraph V} {β : ℝ} (hβ : 0 ≤ β)
    {S : Finset V}
    (hmax : (G.powerDomClosure (S : Set V)).ncard = G.powerDomMaxObs S.card) :
    IsBetaBest G β S ↔
      ∀ j ≤ G.powerDomNumber, pmuCostSize G S.card β ≤ pmuCostSize G j β := by
  rw [isBetaBest_iff_pmuCostSize_le_natCard hβ hmax]
  refine ⟨fun h j hj ↦ h j (hj.trans G.powerDomNumber_le_natCard), fun h j hj ↦ ?_⟩
  rcases le_or_gt j G.powerDomNumber with hjle | hjgt
  · exact h j hjle
  · have hγ := h G.powerDomNumber le_rfl
    rw [pmuCostSize_of_powerDomNumber_le G le_rfl G.powerDomNumber_le_natCard] at hγ
    rw [pmuCostSize_of_powerDomNumber_le G hjgt.le hj]
    exact hγ.trans (by exact_mod_cast hjgt.le)

/-- A vertex set `S` is **useful** for `G` if there exists a non-degenerate closed interval
`[a, b]` with `0 ≤ a < b` such that `S` is `β`-best for every `β ∈ [a, b]`. -/
def IsUsefulSet [Fintype V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ ∀ β ∈ Set.Icc a b, IsBetaBest G β S

/-- Definitional expansion of `IsUsefulSet`. -/
theorem isUsefulSet_def [Fintype V] (G : SimpleGraph V) :
    IsUsefulSet G =
      fun S ↦ ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ ∀ β ∈ Set.Icc a b, IsBetaBest G β S := by
  rfl

/-- Characterization of `IsUsefulSet`. -/
theorem isUsefulSet_iff [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    IsUsefulSet G S ↔ ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ ∀ β ∈ Set.Icc a b, IsBetaBest G β S := by
  rfl

/-- A set `S` is useful iff it is `β`-best on some non-empty open interval `(a, b)` with
`0 ≤ a < b`. -/
theorem isUsefulSet_iff_Ioo [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    IsUsefulSet G S ↔ ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ ∀ β ∈ Set.Ioo a b, IsBetaBest G β S := by
  refine ⟨fun ⟨a, b, ha, hab, h⟩ ↦ ⟨a, b, ha, hab, fun β hβ ↦ h β (Set.Ioo_subset_Icc_self hβ)⟩,
    fun ⟨a, b, ha, hab, h⟩ ↦ ⟨(2 * a + b) / 3, (a + 2 * b) / 3, by linarith, by linarith,
      fun β ⟨h1, h2⟩ ↦ h β ⟨by linarith, by linarith⟩⟩⟩

/-- No set strictly larger than `γ_P(G)` is useful. -/
theorem not_isUsefulSet_of_powerDomNumber_lt [Fintype V] {G : SimpleGraph V}
    {S : Finset V} (hcard : G.powerDomNumber < S.card) : ¬ IsUsefulSet G S := by
  rintro ⟨a, b, ha, hab, h⟩
  obtain ⟨S₀, hS₀, hS₀card⟩ := G.exists_isPowerDominatingSet_finset_card_eq
  have hbpos : 0 ≤ b := le_trans ha hab.le
  have hbest := h b ⟨hab.le, le_rfl⟩ S₀
  rw [pmuCost_of_isPowerDominatingSet hS₀, hS₀card, pmuCost_apply] at hbest
  have hle_obs : ((G.powerDomClosure (S : Set V)).ncard : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast ncard_powerDomClosure_le_fintype_card G S
  have hnonneg : 0 ≤ b * ((Fintype.card V : ℝ) -
      ((G.powerDomClosure (S : Set V)).ncard : ℝ)) :=
    mul_nonneg hbpos (sub_nonneg.mpr hle_obs)
  have hlt : (G.powerDomNumber : ℝ) < (S.card : ℝ) := by exact_mod_cast hcard
  linarith

/-- A size `k` is **useful** for `G` if `k ≤ γ_P(G)` and some set of cardinality `k` is
useful for `G`. -/
def IsUsefulSize [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k ≤ G.powerDomNumber ∧ ∃ S : Finset V, S.card = k ∧ IsUsefulSet G S

/-- Definitional expansion of `IsUsefulSize`. -/
theorem isUsefulSize_def [Fintype V] (G : SimpleGraph V) :
    IsUsefulSize G =
      fun k ↦ k ≤ G.powerDomNumber ∧ ∃ S : Finset V, S.card = k ∧ IsUsefulSet G S := by
  rfl

/-- Characterization of `IsUsefulSize`. -/
theorem isUsefulSize_iff [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    IsUsefulSize G k ↔
      k ≤ G.powerDomNumber ∧ ∃ S : Finset V, S.card = k ∧ IsUsefulSet G S := by
  rfl

/-- A size `k` is useful iff `k ≤ γ_P(G)` and `pmuCostSize G k β` minimizes `pmuCostSize G · β`
over `0 ≤ j ≤ γ_P(G)` on some non-degenerate closed interval `[a, b]` with `0 ≤ a < b`. -/
theorem isUsefulSize_iff_exists_forall_pmuCostSize_le [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    IsUsefulSize G k ↔
      k ≤ G.powerDomNumber ∧
        ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧
          ∀ β ∈ Set.Icc a b, ∀ j ≤ G.powerDomNumber,
            pmuCostSize G k β ≤ pmuCostSize G j β := by
  refine ⟨fun ⟨hk, S, hSk, a, b, ha, hab, hbest⟩ ↦ ⟨hk, a, b, ha, hab, fun β hβ ↦ ?_⟩,
    fun ⟨hk, a, b, ha, hab, hcost⟩ ↦ ⟨hk, ?_⟩⟩
  · have hbpos : 0 ≤ b := le_trans ha hab.le
    have hmax := ncard_powerDomClosure_eq_powerDomMaxObs_of_isBetaBest
      hbpos (hbest b ⟨hab.le, le_rfl⟩)
    rw [← hSk]
    exact (isBetaBest_iff_pmuCostSize_le (le_trans ha hβ.1) hmax).mp (hbest β hβ)
  · obtain ⟨S, hSk, hSobs⟩ :=
      G.exists_finset_card_eq_powerDomMaxObs (hk.trans G.powerDomNumber_le_natCard)
    refine ⟨S, hSk, a, b, ha, hab, fun β hβ ↦ ?_⟩
    exact (isBetaBest_iff_pmuCostSize_le (le_trans ha hβ.1) (hSk.symm ▸ hSobs)).mpr
      (hSk.symm ▸ hcost β hβ)

/-- **Observation 1.1 (empty set)**: if `0 ≤ β ≤ 1 / |V(G)|`, then `∅` is `β`-best. -/
theorem observation_1_1_empty [Fintype V] [Nonempty V] (G : SimpleGraph V) {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1 / (Fintype.card V : ℝ)) : IsBetaBest G β ∅ := by
  intro S'
  rw [pmuCost_empty]
  by_cases hS' : S' = ∅
  · subst hS'; rw [pmuCost_empty]
  · have hpos_card : (1 : ℝ) ≤ (S'.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS')
    have hposV : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hmul : β * (Fintype.card V : ℝ) ≤ 1 := (le_div_iff₀ hposV).mp hβ₁ |>.trans_eq (by ring)
    have hobs : ((G.powerDomClosure (S' : Set V)).ncard : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast ncard_powerDomClosure_le_fintype_card G S'
    have hnonneg : 0 ≤ β * ((Fintype.card V : ℝ) -
        ((G.powerDomClosure (S' : Set V)).ncard : ℝ)) :=
      mul_nonneg hβ₀ (sub_nonneg.mpr hobs)
    rw [pmuCost_apply]
    linarith

/-- **Observation 1.1 (minimum power dominating set)**: if `1 ≤ β`, then any minimum power
dominating set is `β`-best. -/
theorem observation_1_1_minPDS [Fintype V] (G : SimpleGraph V) {β : ℝ} (hβ : 1 ≤ β)
    {S : Finset V} (hS : G.IsPowerDominatingSet (S : Set V))
    (hcard : S.card = G.powerDomNumber) : IsBetaBest G β S := by
  intro S'
  rw [pmuCost_of_isPowerDominatingSet hS, hcard, pmuCost_apply]
  let obs := G.powerDomClosure (S' : Set V)
  let T : Set V := (S' : Set V) ∪ obsᶜ
  have hTpds : G.IsPowerDominatingSet T := (G.isPowerDominatingSet_iff T).mpr <|
    Set.eq_univ_of_univ_subset fun v _ ↦ by
      by_cases hv : v ∈ obs
      · exact powerDomClosure_mono Set.subset_union_left hv
      · exact G.subset_powerDomClosure T (Or.inr hv)
  have hcompl : obsᶜ.ncard = Fintype.card V - obs.ncard := by
    have hsum := Set.ncard_union_eq disjoint_compl_right (Set.toFinite obs) (Set.toFinite obsᶜ)
    rw [Set.union_compl_self, Set.ncard_univ, Nat.card_eq_fintype_card] at hsum
    omega
  have hnat : G.powerDomNumber ≤ S'.card + (Fintype.card V - obs.ncard) :=
    (G.powerDomNumber_le_of_isPowerDominatingSet hTpds).trans
      ((Set.ncard_union_le _ _).trans_eq (by rw [Set.ncard_coe_finset, hcompl]))
  have hobs_le : obs.ncard ≤ Fintype.card V :=
    ncard_powerDomClosure_le_fintype_card G S'
  have hreal : (G.powerDomNumber : ℝ) ≤
      (S'.card : ℝ) + ((Fintype.card V : ℝ) - (obs.ncard : ℝ)) := by
    have hcast : ((Fintype.card V - obs.ncard : ℕ) : ℝ) =
        (Fintype.card V : ℝ) - (obs.ncard : ℝ) := Nat.cast_sub hobs_le
    have hreal0 : (G.powerDomNumber : ℝ) ≤
        (S'.card : ℝ) + ((Fintype.card V - obs.ncard : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hsub_nn : 0 ≤ (Fintype.card V : ℝ) - (obs.ncard : ℝ) :=
    sub_nonneg.mpr (by exact_mod_cast hobs_le)
  have hmul : 1 * ((Fintype.card V : ℝ) - (obs.ncard : ℝ)) ≤
      β * ((Fintype.card V : ℝ) - (obs.ncard : ℝ)) := mul_le_mul_of_nonneg_right hβ hsub_nn
  linarith

/-- For `β = 0`, the minimum cost is `0`. -/
theorem minC_zero [Fintype V] (G : SimpleGraph V) : minC G 0 = 0 := by
  by_cases hV : Nonempty V
  · have hbest := observation_1_1_empty G le_rfl (by positivity)
    rw [isBetaBest_iff_pmuCost_eq_minC, pmuCost_empty, zero_mul] at hbest
    exact hbest.symm
  · rw [not_nonempty_iff] at hV
    have hbest : IsBetaBest G 0 ∅ := fun S' ↦ by
      rw [Finset.eq_empty_of_isEmpty S']
    rw [isBetaBest_iff_pmuCost_eq_minC, pmuCost_empty, zero_mul] at hbest
    exact hbest.symm

/-- For `1 ≤ β`, the minimum cost equals `γ_P(G)`. -/
theorem minC_of_one_le [Fintype V] (G : SimpleGraph V) {β : ℝ} (hβ : 1 ≤ β) :
    minC G β = (G.powerDomNumber : ℝ) := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isPowerDominatingSet_finset_card_eq
  have hbest := observation_1_1_minPDS G hβ hS hcard
  rw [isBetaBest_iff_pmuCost_eq_minC, pmuCost_of_isPowerDominatingSet hS, hcard] at hbest
  exact hbest.symm

/-- Size `0` is always a useful size. -/
theorem isUsefulSize_zero [Fintype V] (G : SimpleGraph V) : IsUsefulSize G 0 := by
  refine ⟨Nat.zero_le _, ∅, Finset.card_empty, ?_⟩
  by_cases hV : Nonempty V
  · have hpos : (0 : ℝ) < 1 / (Fintype.card V : ℝ) := by
      have : 0 < Fintype.card V := Fintype.card_pos
      positivity
    exact ⟨0, 1 / (Fintype.card V : ℝ), le_rfl, hpos, fun β hβ ↦
      observation_1_1_empty G hβ.1 hβ.2⟩
  · rw [not_nonempty_iff] at hV
    exact ⟨0, 1, le_rfl, zero_lt_one, fun β _ S' ↦ by rw [Finset.eq_empty_of_isEmpty S']⟩

/-- Size `γ_P(G)` is always a useful size. -/
theorem isUsefulSize_powerDomNumber [Fintype V] (G : SimpleGraph V) :
    IsUsefulSize G G.powerDomNumber := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isPowerDominatingSet_finset_card_eq
  exact ⟨le_rfl, S, hcard, 1, 2, zero_le_one, one_lt_two, fun β hβ ↦
    observation_1_1_minPDS G hβ.1 hS hcard⟩

/-- **Observation 1.2**: `G.powerDomMaxObs` is strictly increasing on
`0 ≤ i < j ≤ γ_P(G)`. -/
theorem observation_1_2 [Finite V] (G : SimpleGraph V) {i j : ℕ} (hij : i < j)
    (hj : j ≤ G.powerDomNumber) :
    G.powerDomMaxObs i < G.powerDomMaxObs j :=
  G.powerDomMaxObs_strictMono hij hj

end CostAndUseful

/-! ### 2. Marginal Observance, Marginal Cost, Lemma 2.6, and Propositions 3.1–3.3 -/

section MarginalAndSlopes

variable {V : Type*}

/-- The **marginal observance** `MObs(G; k) = maxObs(G; k) - maxObs(G; k - 1)`. -/
noncomputable def marginalObs (G : SimpleGraph V) (k : ℕ) : ℕ :=
  G.powerDomMaxObs k - G.powerDomMaxObs (k - 1)

/-- Definitional expansion of `marginalObs`. -/
theorem marginalObs_def (G : SimpleGraph V) :
    marginalObs G = fun k ↦ G.powerDomMaxObs k - G.powerDomMaxObs (k - 1) := by
  rfl

/-- Evaluation formula for `marginalObs`. -/
@[simp]
theorem marginalObs_apply (G : SimpleGraph V) (k : ℕ) :
    marginalObs G k = G.powerDomMaxObs k - G.powerDomMaxObs (k - 1) := by
  rfl

/-- For `1 ≤ k ≤ γ_P(G)`, the marginal observance is positive (`1 ≤ MObs(G; k)`). -/
theorem one_le_marginalObs [Finite V] (G : SimpleGraph V) {k : ℕ} (hk₁ : 1 ≤ k)
    (hk₂ : k ≤ G.powerDomNumber) : 1 ≤ marginalObs G k := by
  have hlt := G.powerDomMaxObs_strictMono (Nat.sub_lt hk₁ zero_lt_one) hk₂
  rw [marginalObs_apply]
  omega

/-- The **marginal cost** `MC(G; k, β) = 1 - β * MObs(G; k)`. -/
noncomputable def marginalCost (G : SimpleGraph V) (k : ℕ) (β : ℝ) : ℝ :=
  1 - β * (marginalObs G k : ℝ)

/-- Definitional expansion of `marginalCost`. -/
theorem marginalCost_def (G : SimpleGraph V) :
    marginalCost G = fun k β ↦ 1 - β * (marginalObs G k : ℝ) := by
  rfl

/-- Evaluation formula for `marginalCost`. -/
@[simp]
theorem marginalCost_apply (G : SimpleGraph V) (k : ℕ) (β : ℝ) :
    marginalCost G k β = 1 - β * (marginalObs G k : ℝ) := by
  rfl

/-- Telescopic identity for marginal observance over any subinterval `[j + 1, k]`. -/
theorem sum_Icc_marginalObs_eq_sub [Finite V] (G : SimpleGraph V) {j k : ℕ} (hjk : j ≤ k)
    (hk : k ≤ Nat.card V) :
    ∑ i ∈ Finset.Icc (j + 1) k, marginalObs G i =
      G.powerDomMaxObs k - G.powerDomMaxObs j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  clear hjk
  induction d with
  | zero => simp
  | succ d ih =>
    have hd : j + d ≤ Nat.card V := by omega
    have hle1 : j + 1 ≤ j + d + 1 := by omega
    rw [← Nat.add_assoc j d 1, Finset.sum_Icc_succ_top hle1, ih hd]
    have hm₁ := G.powerDomMaxObs_mono (by omega : j ≤ j + d) hd
    have hm₂ := G.powerDomMaxObs_mono (by omega : j + d ≤ j + d + 1) hk
    rw [marginalObs_apply, Nat.add_sub_cancel]
    omega

/-- Telescopic identity `maxObs(G; k) = ∑_{i=1}^k MObs(G; i)` for `k ≤ |V(G)|`. -/
theorem sum_Icc_marginalObs_eq [Finite V] (G : SimpleGraph V) {k : ℕ} (hk : k ≤ Nat.card V) :
    ∑ i ∈ Finset.Icc 1 k, marginalObs G i = G.powerDomMaxObs k := by
  simpa using sum_Icc_marginalObs_eq_sub G (Nat.zero_le k) hk

/-- One-step difference of `pmuCostSize`: `C(G; i - 1, β) + MC(G; i, β) = C(G; i, β)`. -/
theorem pmuCostSize_succ_sub [Finite V] (G : SimpleGraph V) {i : ℕ} (hi₁ : 1 ≤ i)
    (hi₂ : i ≤ Nat.card V) (β : ℝ) :
    pmuCostSize G (i - 1) β + marginalCost G i β = pmuCostSize G i β := by
  have hm := G.powerDomMaxObs_mono (Nat.sub_le i 1) hi₂
  have hsub : (marginalObs G i : ℝ) =
      (G.powerDomMaxObs i : ℝ) - (G.powerDomMaxObs (i - 1) : ℝ) := by
    rw [marginalObs_apply, Nat.cast_sub hm]
  have hi_cast : ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by
    rw [Nat.cast_sub hi₁]; ring
  rw [pmuCostSize_apply, marginalCost_apply, pmuCostSize_apply, hsub]
  linarith

/-- Telescopic cost identity `C(G; k, β) = C(G; 0, β) + ∑_{i=1}^k MC(G; i, β)`. -/
theorem pmuCostSize_eq_zero_add_sum_Icc_marginalCost [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hk : k ≤ Nat.card V) (β : ℝ) :
    pmuCostSize G k β = pmuCostSize G 0 β + ∑ i ∈ Finset.Icc 1 k, marginalCost G i β := by
  have hsum : ∑ i ∈ Finset.Icc 1 k, marginalCost G i β =
      (k : ℝ) - β * (G.powerDomMaxObs k : ℝ) := by
    simp_rw [marginalCost_apply, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    have hobs : (∑ i ∈ Finset.Icc 1 k, (marginalObs G i : ℝ)) =
        (G.powerDomMaxObs k : ℝ) := by
      exact_mod_cast sum_Icc_marginalObs_eq G hk
    rw [hobs]
  rw [hsum, pmuCostSize_zero, pmuCostSize_apply]
  ring

private lemma pmuCostSize_sub_iff [Finite V] (G : SimpleGraph V) {i : ℕ} (hi₁ : 1 ≤ i)
    (hi₂ : i ≤ G.powerDomNumber) (β : ℝ) :
    pmuCostSize G i β - pmuCostSize G (i - 1) β = 1 - β * (marginalObs G i : ℝ) ∧
      (0 : ℝ) < (marginalObs G i : ℝ) := by
  have hstep := pmuCostSize_succ_sub G hi₁ (hi₂.trans G.powerDomNumber_le_natCard) β
  have hmpos : (0 : ℝ) < (marginalObs G i : ℝ) := by exact_mod_cast one_le_marginalObs G hi₁ hi₂
  exact ⟨by rw [← hstep, marginalCost_apply]; ring, hmpos⟩

/-- **Proposition 3.1 (`≤`)**: for `1 ≤ i ≤ γ_P(G)`,
`C(G; i - 1, β) ≤ C(G; i, β) ↔ β ≤ 1 / MObs(G; i)`. -/
theorem prop_3_1_le [Finite V] (G : SimpleGraph V) {i : ℕ} (hi₁ : 1 ≤ i)
    (hi₂ : i ≤ G.powerDomNumber) (β : ℝ) :
    pmuCostSize G (i - 1) β ≤ pmuCostSize G i β ↔ β ≤ 1 / (marginalObs G i : ℝ) := by
  obtain ⟨hdiff, hmpos⟩ := pmuCostSize_sub_iff G hi₁ hi₂ β
  rw [le_div_iff₀ hmpos]; constructor <;> intro h <;> linarith

/-- **Proposition 3.1 (`<`)**: for `1 ≤ i ≤ γ_P(G)`,
`C(G; i - 1, β) < C(G; i, β) ↔ β < 1 / MObs(G; i)`. -/
theorem prop_3_1_lt [Finite V] (G : SimpleGraph V) {i : ℕ} (hi₁ : 1 ≤ i)
    (hi₂ : i ≤ G.powerDomNumber) (β : ℝ) :
    pmuCostSize G (i - 1) β < pmuCostSize G i β ↔ β < 1 / (marginalObs G i : ℝ) := by
  obtain ⟨hdiff, hmpos⟩ := pmuCostSize_sub_iff G hi₁ hi₂ β
  rw [lt_div_iff₀ hmpos]; constructor <;> intro h <;> linarith

/-- **Proposition 3.1 (`≥`)**: for `1 ≤ i ≤ γ_P(G)`,
`C(G; i, β) ≤ C(G; i - 1, β) ↔ 1 / MObs(G; i) ≤ β`. -/
theorem prop_3_1_ge [Finite V] (G : SimpleGraph V) {i : ℕ} (hi₁ : 1 ≤ i)
    (hi₂ : i ≤ G.powerDomNumber) (β : ℝ) :
    pmuCostSize G i β ≤ pmuCostSize G (i - 1) β ↔ 1 / (marginalObs G i : ℝ) ≤ β := by
  obtain ⟨hdiff, hmpos⟩ := pmuCostSize_sub_iff G hi₁ hi₂ β
  rw [div_le_iff₀ hmpos]; constructor <;> intro h <;> linarith

/-- **Proposition 3.1 (`>`)**: for `1 ≤ i ≤ γ_P(G)`,
`C(G; i, β) < C(G; i - 1, β) ↔ 1 / MObs(G; i) < β`. -/
theorem prop_3_1_gt [Finite V] (G : SimpleGraph V) {i : ℕ} (hi₁ : 1 ≤ i)
    (hi₂ : i ≤ G.powerDomNumber) (β : ℝ) :
    pmuCostSize G i β < pmuCostSize G (i - 1) β ↔ 1 / (marginalObs G i : ℝ) < β := by
  obtain ⟨hdiff, hmpos⟩ := pmuCostSize_sub_iff G hi₁ hi₂ β
  rw [div_lt_iff₀ hmpos]; constructor <;> intro h <;> linarith

/-- **Proposition 3.2**: for `1 ≤ i < γ_P(G)`, if `MObs(G; i) ≤ MObs(G; i + 1)`, then `i` is not
a useful size for `G`. -/
theorem prop_3_2 [Fintype V] (G : SimpleGraph V) {i : ℕ} (hi₁ : 1 ≤ i)
    (hi₂ : i < G.powerDomNumber) (hm : marginalObs G i ≤ marginalObs G (i + 1)) :
    ¬ IsUsefulSize G i := by
  intro huse
  rw [isUsefulSize_iff_exists_forall_pmuCostSize_le] at huse
  obtain ⟨_, a, b, _, hab, hcost⟩ := huse
  have hmi : (0 : ℝ) < (marginalObs G i : ℝ) := by exact_mod_cast one_le_marginalObs G hi₁ hi₂.le
  have hinv : 1 / (marginalObs G (i + 1) : ℝ) ≤ 1 / (marginalObs G i : ℝ) :=
    one_div_le_one_div_of_le hmi (by exact_mod_cast hm)
  have ha_ge : 1 / (marginalObs G i : ℝ) ≤ a :=
    (prop_3_1_ge G hi₁ hi₂.le a).mp (hcost a ⟨le_rfl, hab.le⟩ (i - 1) (by omega))
  have hb_le : b ≤ 1 / (marginalObs G (i + 1) : ℝ) :=
    (prop_3_1_le G (by omega) hi₂ b).mp (by simpa using hcost b ⟨hab.le, le_rfl⟩ (i + 1) hi₂)
  linarith

private lemma pmuCostSize_le_left_iff [Finite V] (G : SimpleGraph V) {j i : ℕ} (hji : j < i)
    (hi : i ≤ G.powerDomNumber) (β : ℝ) :
    pmuCostSize G i β ≤ pmuCostSize G j β ↔
      ((i : ℝ) - (j : ℝ)) /
          ((G.powerDomMaxObs i : ℝ) - (G.powerDomMaxObs j : ℝ)) ≤ β := by
  have hobs : (0 : ℝ) < (G.powerDomMaxObs i : ℝ) - (G.powerDomMaxObs j : ℝ) := by
    have hcast : (G.powerDomMaxObs j : ℝ) < (G.powerDomMaxObs i : ℝ) := by
      exact_mod_cast G.powerDomMaxObs_strictMono hji hi
    linarith
  rw [pmuCostSize_apply, pmuCostSize_apply, div_le_iff₀ hobs]
  constructor <;> intro h <;> linarith

private lemma pmuCostSize_le_right_iff [Finite V] (G : SimpleGraph V) {i k : ℕ} (hik : i < k)
    (hk : k ≤ G.powerDomNumber) (β : ℝ) :
    pmuCostSize G i β ≤ pmuCostSize G k β ↔
      β ≤ ((k : ℝ) - (i : ℝ)) /
          ((G.powerDomMaxObs k : ℝ) - (G.powerDomMaxObs i : ℝ)) := by
  have hobs : (0 : ℝ) < (G.powerDomMaxObs k : ℝ) - (G.powerDomMaxObs i : ℝ) := by
    have hcast : (G.powerDomMaxObs i : ℝ) < (G.powerDomMaxObs k : ℝ) := by
      exact_mod_cast G.powerDomMaxObs_strictMono hik hk
    linarith
  rw [pmuCostSize_apply, pmuCostSize_apply, le_div_iff₀ hobs]
  constructor <;> intro h <;> linarith

/-- **Lemma 2.6**: for `1 ≤ i < γ_P(G)`, size `i` is useful iff the maximum slope from `j < i`
to `i` is strictly less than the minimum slope from `i` to `k > i` (`k ≤ γ_P(G)`). -/
theorem lemma_2_6 [Fintype V] (G : SimpleGraph V) {i : ℕ} (hi : 1 ≤ i)
    (hij : i < G.powerDomNumber) :
    IsUsefulSize G i ↔
      (Finset.range i).sup' ⟨0, Finset.mem_range.mpr hi⟩
          (fun j ↦ ((i : ℝ) - (j : ℝ)) /
            ((G.powerDomMaxObs i : ℝ) - (G.powerDomMaxObs j : ℝ))) <
        (Finset.Ioc i G.powerDomNumber).inf'
          ⟨G.powerDomNumber, Finset.mem_Ioc.mpr ⟨hij, le_rfl⟩⟩
          (fun k ↦ ((k : ℝ) - (i : ℝ)) /
            ((G.powerDomMaxObs k : ℝ) - (G.powerDomMaxObs i : ℝ))) := by
  set L : ℕ → ℝ := fun j ↦ ((i : ℝ) - (j : ℝ)) /
    ((G.powerDomMaxObs i : ℝ) - (G.powerDomMaxObs j : ℝ))
  set R : ℕ → ℝ := fun k ↦ ((k : ℝ) - (i : ℝ)) /
    ((G.powerDomMaxObs k : ℝ) - (G.powerDomMaxObs i : ℝ))
  have hneL : (Finset.range i).Nonempty := ⟨0, Finset.mem_range.mpr hi⟩
  have hneR : (Finset.Ioc i G.powerDomNumber).Nonempty :=
    ⟨G.powerDomNumber, Finset.mem_Ioc.mpr ⟨hij, le_rfl⟩⟩
  have hchar : ∀ β : ℝ,
      (∀ j ≤ G.powerDomNumber, pmuCostSize G i β ≤ pmuCostSize G j β) ↔
        (Finset.range i).sup' hneL L ≤ β ∧
          β ≤ (Finset.Ioc i G.powerDomNumber).inf' hneR R := by
    intro β
    rw [Finset.sup'_le_iff, Finset.le_inf'_iff]
    refine ⟨fun h ↦ ⟨fun j hj ↦ ?_, fun k hk ↦ ?_⟩, fun ⟨hl, hr⟩ j hj ↦ ?_⟩
    · have hji := Finset.mem_range.mp hj
      exact (pmuCostSize_le_left_iff G hji hij.le β).mp (h j (hji.le.trans hij.le))
    · obtain ⟨hik, hkγ⟩ := Finset.mem_Ioc.mp hk
      exact (pmuCostSize_le_right_iff G hik hkγ β).mp (h k hkγ)
    · rcases lt_trichotomy j i with hji | rfl | hij'
      · exact (pmuCostSize_le_left_iff G hji hij.le β).mpr (hl j (Finset.mem_range.mpr hji))
      · exact le_rfl
      · exact (pmuCostSize_le_right_iff G hij' hj β).mpr
          (hr j (Finset.mem_Ioc.mpr ⟨hij', hj⟩))
  rw [isUsefulSize_iff_exists_forall_pmuCostSize_le]
  constructor
  · rintro ⟨_, a, b, _, hab, hcost⟩
    exact lt_of_le_of_lt ((hchar a).mp (hcost a ⟨le_rfl, hab.le⟩)).1
      (lt_of_lt_of_le hab ((hchar b).mp (hcost b ⟨hab.le, le_rfl⟩)).2)
  · intro hlt
    refine ⟨hij.le, _, _, ?_, hlt, fun β hβ ↦ (hchar β).mpr hβ⟩
    have hobs : (0 : ℝ) < (G.powerDomMaxObs i : ℝ) - (G.powerDomMaxObs 0 : ℝ) := by
      have hlt0 : (G.powerDomMaxObs 0 : ℝ) < (G.powerDomMaxObs i : ℝ) := by
        exact_mod_cast G.powerDomMaxObs_strictMono hi hij.le
      exact sub_pos.mpr hlt0
    have h0pos : 0 ≤ L 0 := div_nonneg (by simp) hobs.le
    exact h0pos.trans (Finset.le_sup' L (Finset.mem_range.mpr hi))

/-- Pairwise universal slope characterization equivalent to Lemma 2.6. -/
theorem lemma_2_6_iff_forall [Fintype V] (G : SimpleGraph V) {i : ℕ} (hi : 1 ≤ i)
    (hij : i < G.powerDomNumber) :
    IsUsefulSize G i ↔
      ∀ j < i, ∀ k, i < k → k ≤ G.powerDomNumber →
        ((i : ℝ) - (j : ℝ)) /
            ((G.powerDomMaxObs i : ℝ) - (G.powerDomMaxObs j : ℝ)) <
          ((k : ℝ) - (i : ℝ)) /
            ((G.powerDomMaxObs k : ℝ) - (G.powerDomMaxObs i : ℝ)) := by
  have hneL : (Finset.range i).Nonempty := ⟨0, Finset.mem_range.mpr hi⟩
  have hneR : (Finset.Ioc i G.powerDomNumber).Nonempty :=
    ⟨G.powerDomNumber, Finset.mem_Ioc.mpr ⟨hij, le_rfl⟩⟩
  rw [lemma_2_6 G hi hij, Finset.sup'_lt_iff hneL]
  simp only [Finset.lt_inf'_iff hneR, Finset.mem_range, Finset.mem_Ioc, and_imp]

private lemma marginalObs_antitone (G : SimpleGraph V)
    (hdec : ∀ ℓ, 1 ≤ ℓ → ℓ < G.powerDomNumber →
      marginalObs G (ℓ + 1) < marginalObs G ℓ)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ G.powerDomNumber) :
    marginalObs G b ≤ marginalObs G a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    have hb1 : a + d ≤ G.powerDomNumber := by omega
    have hlt := hdec (a + d) (by omega) (by omega)
    rw [← Nat.add_assoc a d 1]
    exact hlt.le.trans (ih hb1)

/-- **Proposition 3.3**: if marginal observance is strictly decreasing on `1 ≤ ℓ < γ_P(G)`,
then every size `k ≤ γ_P(G)` is useful. -/
theorem prop_3_3 [Fintype V] (G : SimpleGraph V)
    (hdec : ∀ ℓ, 1 ≤ ℓ → ℓ < G.powerDomNumber →
      marginalObs G (ℓ + 1) < marginalObs G ℓ) :
    ∀ k ≤ G.powerDomNumber, IsUsefulSize G k := by
  intro k hk
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
  · exact isUsefulSize_zero G
  rcases eq_or_lt_of_le hk with rfl | hk_lt
  · exact isUsefulSize_powerDomNumber G
  rw [lemma_2_6_iff_forall G hk_pos hk_lt]
  intro j hjk m hkm hmγ
  have hmk : 1 ≤ marginalObs G k := one_le_marginalObs G hk_pos hk
  have hmk1 : 1 ≤ marginalObs G (k + 1) := one_le_marginalObs G (by omega) hk_lt
  have hstrict : marginalObs G (k + 1) < marginalObs G k := hdec k hk_pos hk_lt
  have hleft_lb : (k - j) * marginalObs G k ≤
      G.powerDomMaxObs k - G.powerDomMaxObs j := by
    rw [← sum_Icc_marginalObs_eq_sub G hjk.le (hk.trans G.powerDomNumber_le_natCard)]
    calc (k - j) * marginalObs G k
        = ∑ _ ∈ Finset.Icc (j + 1) k, marginalObs G k := by
          rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; congr 1; omega
      _ ≤ ∑ ℓ ∈ Finset.Icc (j + 1) k, marginalObs G ℓ :=
          Finset.sum_le_sum fun ℓ hℓ ↦ by
            have hℓ' := Finset.mem_Icc.mp hℓ
            exact marginalObs_antitone G hdec (by omega) hℓ'.2 hk
  have hright_ub : G.powerDomMaxObs m - G.powerDomMaxObs k ≤
      (m - k) * marginalObs G (k + 1) := by
    rw [← sum_Icc_marginalObs_eq_sub G hkm.le (hmγ.trans G.powerDomNumber_le_natCard)]
    calc ∑ ℓ ∈ Finset.Icc (k + 1) m, marginalObs G ℓ
        ≤ ∑ _ ∈ Finset.Icc (k + 1) m, marginalObs G (k + 1) :=
          Finset.sum_le_sum fun ℓ hℓ ↦ marginalObs_antitone G hdec (by omega)
            (Finset.mem_Icc.mp hℓ).1 ((Finset.mem_Icc.mp hℓ).2.trans hmγ)
      _ = (m - k) * marginalObs G (k + 1) := by
          rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; congr 1; omega
  have hobs_left := G.powerDomMaxObs_strictMono hjk hk
  have hobs_right := G.powerDomMaxObs_strictMono hkm hmγ
  have hslope_left : ((k : ℝ) - (j : ℝ)) /
      ((G.powerDomMaxObs k : ℝ) - (G.powerDomMaxObs j : ℝ)) ≤
      1 / (marginalObs G k : ℝ) := by
    have hden1 : (0 : ℝ) < (G.powerDomMaxObs k : ℝ) - (G.powerDomMaxObs j : ℝ) :=
      sub_pos.mpr (by exact_mod_cast hobs_left)
    rw [div_le_div_iff₀ hden1 (by exact_mod_cast hmk)]
    have hnat_r : (((k - j) * marginalObs G k : ℕ) : ℝ) ≤
        ((G.powerDomMaxObs k - G.powerDomMaxObs j : ℕ) : ℝ) := by
      exact_mod_cast hleft_lb
    rw [Nat.cast_mul, Nat.cast_sub hjk.le, Nat.cast_sub hobs_left.le] at hnat_r
    linarith
  have hslope_mid : 1 / (marginalObs G k : ℝ) < 1 / (marginalObs G (k + 1) : ℝ) :=
    one_div_lt_one_div_of_lt (by exact_mod_cast hmk1) (by exact_mod_cast hstrict)
  have hslope_right : 1 / (marginalObs G (k + 1) : ℝ) ≤
      ((m : ℝ) - (k : ℝ)) /
        ((G.powerDomMaxObs m : ℝ) - (G.powerDomMaxObs k : ℝ)) := by
    have hden2 : (0 : ℝ) < (G.powerDomMaxObs m : ℝ) - (G.powerDomMaxObs k : ℝ) :=
      sub_pos.mpr (by exact_mod_cast hobs_right)
    rw [div_le_div_iff₀ (by exact_mod_cast hmk1) hden2]
    have hnat_r : ((G.powerDomMaxObs m - G.powerDomMaxObs k : ℕ) : ℝ) ≤
        (((m - k) * marginalObs G (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast hright_ub
    rw [Nat.cast_mul, Nat.cast_sub hkm.le, Nat.cast_sub hobs_right.le] at hnat_r
    linarith
  exact lt_of_le_of_lt hslope_left (lt_of_lt_of_le hslope_mid hslope_right)

end MarginalAndSlopes

/-! ### 3. Section 1.2 Example: The 60-Node Nordic32 Test System -/

section Nordic32

/-- The exact 72 edges of the 60-vertex Nordic32 power grid graph. -/
@[expose] def nordic32Edges : List (ℕ × ℕ) :=
  [(0, 23), (1, 24), (2, 34), (3, 35), (4, 49), (5, 25), (6, 51), (7, 27), (8, 36), (9, 59),
   (10, 37), (11, 41), (12, 55), (13, 29), (14, 30), (15, 30), (16, 58), (17, 58), (18, 32),
   (19, 33), (20, 33), (21, 54), (22, 28), (23, 34), (23, 59), (24, 34), (24, 48), (25, 52),
   (25, 53), (26, 27), (26, 41), (28, 54), (29, 40), (29, 44), (29, 46), (29, 56), (30, 56),
   (30, 57), (31, 32), (31, 55), (32, 33), (32, 47), (35, 49), (36, 37), (36, 38), (36, 48),
   (36, 54), (36, 59), (37, 39), (37, 40), (38, 41), (38, 49), (38, 59), (39, 41), (39, 44),
   (39, 45), (41, 42), (41, 43), (42, 55), (43, 55), (45, 46), (46, 47), (46, 52), (46, 55),
   (46, 56), (47, 53), (47, 58), (50, 51), (50, 53), (51, 52), (54, 59), (56, 57)]

private def nordic32NbrBlocks : List (List (List (Fin 60))) :=
  [
    [[23], [24], [34], [35], [49], [25], [51], [27]],
    [[36], [59], [37], [41], [55], [29], [30], [30]],
    [[58], [58], [32], [33], [33], [54], [28], [0, 34, 59]],
    [[1, 34, 48], [5, 52, 53], [27, 41], [7, 26], [22, 54],
     [13, 40, 44, 46, 56], [14, 15, 56, 57], [32, 55]],
    [[18, 31, 33, 47], [19, 20, 32], [2, 23, 24], [3, 49],
     [8, 37, 38, 48, 54, 59], [10, 36, 39, 40], [36, 41, 49, 59], [37, 41, 44, 45]],
    [[29, 37], [11, 26, 38, 39, 42, 43], [41, 55], [41, 55],
     [29, 39], [39, 46], [29, 45, 47, 52, 55, 56], [32, 46, 53, 58]],
    [[24, 36], [4, 35, 38], [51, 53], [6, 50, 52],
     [25, 46, 51], [25, 47, 50], [21, 28, 36, 59], [12, 31, 42, 43, 46]],
    [[29, 30, 46, 57], [30, 56], [16, 17, 47], [9, 23, 36, 38, 54]]
  ]

private def nordic32Nbrs (u : Fin 60) : List (Fin 60) :=
  (nordic32NbrBlocks.getD (u.val / 8) []).getD (u.val % 8) []

private lemma nordic32Nbrs_symm :
    ∀ u : Fin 60, (nordic32Nbrs u).all (fun v ↦ decide (u ∈ nordic32Nbrs v)) = true := by
  decide

private lemma nordic32Nbrs_irrefl :
    ∀ u : Fin 60, decide (u ∉ nordic32Nbrs u) = true := by
  decide

/-- The 60-vertex Nordic32 power grid graph. -/
def nordic32Graph : SimpleGraph (Fin 60) where
  Adj u v := v ∈ nordic32Nbrs u
  symm := ⟨fun {u v} h ↦ of_decide_eq_true (List.all_eq_true.mp (nordic32Nbrs_symm u) v h)⟩
  loopless := ⟨fun u h ↦ of_decide_eq_true (nordic32Nbrs_irrefl u) h⟩

private lemma nordic32Edges_mem_nbrs :
    nordic32Edges.all (fun e ↦
      decide (e.1 < 60) &&
        decide (e.2 ∈ (nordic32Nbrs ⟨e.1 % 60, Nat.mod_lt _ (by decide)⟩).map Fin.val)) = true := by
  decide

private lemma nordic32Nbrs_mem_edges :
    (List.finRange 60).all (fun u ↦
      (nordic32Nbrs u).all (fun v ↦
        decide ((u.val, v.val) ∈ nordic32Edges ∨ (v.val, u.val) ∈ nordic32Edges))) = true := by
  decide

/-- Exact characterization of edges in `nordic32Graph` via `nordic32Edges`. -/
theorem nordic32Graph_adj_iff (u v : Fin 60) :
    nordic32Graph.Adj u v ↔
      (u.val, v.val) ∈ nordic32Edges ∨ (v.val, u.val) ∈ nordic32Edges := by
  have hmem : ∀ {x y : Fin 60}, (x.val, y.val) ∈ nordic32Edges → nordic32Graph.Adj x y := by
    intro x y hxy
    have ha := List.all_eq_true.mp nordic32Edges_mem_nbrs _ hxy
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at ha
    have heq : (⟨x.val % 60, Nat.mod_lt _ (by decide)⟩ : Fin 60) = x :=
      Fin.ext (Nat.mod_eq_of_lt x.isLt)
    rw [heq] at ha
    obtain ⟨w, hw, hwval⟩ := List.mem_map.mp ha.2
    rwa [show y = w from Fin.ext hwval.symm]
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim hmem fun h' ↦ (nordic32Graph.adj_comm _ _).mp (hmem h')⟩
  exact of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp nordic32Nbrs_mem_edges u (List.mem_finRange u)) v h)

/-- Decidability of adjacency in `nordic32Graph`. -/
instance instDecidableRelNordic32Adj : DecidableRel nordic32Graph.Adj :=
  fun u v ↦ decidable_of_iff' _ (nordic32Graph_adj_iff u v)

/-! #### Fast Literal-Mask Verification Helpers -/

private def bitAt (m i : ℕ) : Bool :=
  (m / 2 ^ i) % 2 == 1

private def maskToSet (m : ℕ) : Set (Fin 60) :=
  {x : Fin 60 | bitAt m x.val = true}

private def maskCard (m : ℕ) : ℕ :=
  (List.finRange 60).countP fun x : Fin 60 ↦ bitAt m x.val

private lemma ncard_maskToSet (m : ℕ) : (maskToSet m).ncard = maskCard m := by
  have heq : maskToSet m =
      (((List.finRange 60).filter fun x : Fin 60 ↦ bitAt m x.val).toFinset : Set (Fin 60)) := by
    ext x; simp [maskToSet]
  rw [heq, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup ((List.nodup_finRange 60).filter _),
    maskCard, List.countP_eq_length_filter]

private lemma maskToSet_eq_univ_of_maskCard {m : ℕ} (hm : maskCard m = 60) :
    maskToSet m = Set.univ := by
  have heq : maskToSet m =
      (((List.finRange 60).filter fun x : Fin 60 ↦ bitAt m x.val).toFinset : Set (Fin 60)) := by
    ext x; simp [maskToSet]
  rw [heq, Finset.coe_eq_univ]
  exact Finset.eq_univ_of_card _
    (by rw [List.toFinset_card_of_nodup ((List.nodup_finRange 60).filter _),
      ← List.countP_eq_length_filter, ← maskCard, hm, Fintype.card_fin])

private def isClosedNbrMask (S : List (Fin 60)) (m : ℕ) : Bool :=
  (List.finRange 60).all fun x ↦
    bitAt m x.val == (S.elem x || (nordic32Nbrs x).any fun y ↦ S.elem y)

private lemma maskToSet_of_isClosedNbrMask {S : List (Fin 60)} {m : ℕ}
    (h : isClosedNbrMask S m = true) :
    maskToSet m = nordic32Graph.setClosedNeighborSet (S.toFinset : Set (Fin 60)) := by
  ext x
  have hx := beq_iff_eq.mp (List.all_eq_true.mp h x (List.mem_finRange x))
  simp only [maskToSet, Set.mem_ofPred_eq, hx, Bool.or_eq_true, List.elem_eq_mem,
    decide_eq_true_eq, List.any_eq_true, mem_setClosedNeighborSet, Finset.mem_coe,
    List.mem_toFinset]
  exact or_congr Iff.rfl
    ⟨fun ⟨y, hyx, hyS⟩ ↦ ⟨y, hyS, (nordic32Graph.adj_comm _ _).mp hyx⟩,
     fun ⟨y, hyS, hyx⟩ ↦ ⟨y, (nordic32Graph.adj_comm _ _).mp hyx, hyS⟩⟩

private def isZFStepMask (m₁ m₂ : ℕ) : Bool :=
  (List.finRange 60).all fun v ↦
    (!bitAt m₁ v.val || bitAt m₂ v.val) &&
    (!bitAt m₂ v.val || bitAt m₁ v.val ||
      (nordic32Nbrs v).any fun u ↦
        bitAt m₁ u.val && (nordic32Nbrs u).all fun w ↦ bitAt m₁ w.val || decide (w = v))

private lemma subset_of_isZFStepMask {m₁ m₂ : ℕ} (h : isZFStepMask m₁ m₂ = true) :
    maskToSet m₁ ⊆ maskToSet m₂ := by
  intro v hv
  have hv' := List.all_eq_true.mp h v (List.mem_finRange v)
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hv'
  exact hv'.1.resolve_left (by simp_all [maskToSet])

private lemma subset_zeroForcingStep_of_isZFStepMask {m₁ m₂ : ℕ} (h : isZFStepMask m₁ m₂ = true) :
    maskToSet m₂ ⊆ nordic32Graph.zeroForcingStep (maskToSet m₁) := by
  intro v hv
  have hv' := List.all_eq_true.mp h v (List.mem_finRange v)
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true] at hv'
  rcases hv'.2 with (hv2 | hv1) | ⟨u, huv, hu⟩
  · exact absurd hv (by simp [maskToSet, hv2])
  · exact nordic32Graph.subset_zeroForcingStep _ hv1
  · by_cases hv1 : bitAt m₁ v.val = true
    · exact nordic32Graph.subset_zeroForcingStep _ hv1
    · refine (nordic32Graph.mem_zeroForcingStep _ _).mpr
        (Or.inr ⟨u, hu.1, hv1, (nordic32Graph.adj_comm _ _).mp huv, fun w hwu hwB ↦ ?_⟩)
      have hw := List.all_eq_true.mp hu.2 w hwu
      rw [Bool.or_eq_true, decide_eq_true_eq] at hw
      exact hw.resolve_left hwB

private def maskStalled (m : ℕ) : Bool :=
  (List.finRange 60).all fun u ↦ !(bitAt m u.val) ||
    (nordic32Nbrs u).all fun w ↦
      bitAt m w.val || (nordic32Nbrs u).any fun w' ↦ !(bitAt m w'.val) && decide (w' ≠ w)

private lemma zeroForcingStep_eq_of_maskStalled {m : ℕ} (hm : maskStalled m = true) :
    nordic32Graph.zeroForcingStep (maskToSet m) = maskToSet m := by
  refine Set.Subset.antisymm (fun v hv ↦ ?_) (nordic32Graph.subset_zeroForcingStep _)
  rcases (nordic32Graph.mem_zeroForcingStep _ _).mp hv with hvC | ⟨u, huC, hvC, huv, huniq⟩
  · exact hvC
  · exfalso
    have hu := List.all_eq_true.mp hm u (List.mem_finRange u)
    rw [Bool.or_eq_true] at hu
    rcases hu with hu0 | hall
    · simp only [Bool.not_eq_true'] at hu0
      exact Bool.false_ne_true (hu0 ▸ huC)
    · have hw := List.all_eq_true.mp hall v huv
      rw [Bool.or_eq_true, List.any_eq_true] at hw
      rcases hw with hv' | ⟨w', hw', hne⟩
      · exact hvC hv'
      · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hne
        exact hne.2 (huniq w' hw' (by simp [maskToSet, hne.1]))

private def isZFChain : ℕ → List ℕ → ℕ → Bool
  | m₀, [], mf => isZFStepMask m₀ mf && maskStalled mf
  | m₀, m₁ :: ms, mf => isZFStepMask m₀ m₁ && isZFChain m₁ ms mf

private lemma maskToSet_chain (m₀ : ℕ) (ms : List ℕ) (mf : ℕ) (h : isZFChain m₀ ms mf = true) :
    maskToSet m₀ ⊆ maskToSet mf ∧
      maskToSet mf ⊆ nordic32Graph.zeroForcingClosure (maskToSet m₀) ∧
      maskStalled mf = true := by
  induction ms generalizing m₀ with
  | nil =>
    rw [isZFChain, Bool.and_eq_true] at h
    exact ⟨subset_of_isZFStepMask h.1,
      (subset_zeroForcingStep_of_isZFStepMask h.1).trans
        (nordic32Graph.zeroForcingStep_subset_zeroForcingClosure _), h.2⟩
  | cons m₁ ms ih =>
    rw [isZFChain, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := ih m₁ h.2
    refine ⟨(subset_of_isZFStepMask h.1).trans h1, h2.trans ?_, h3⟩
    have hstep := (subset_zeroForcingStep_of_isZFStepMask h.1).trans
      (nordic32Graph.zeroForcingStep_subset_zeroForcingClosure _)
    exact (nordic32Graph.zeroForcingClosure_mono hstep).trans_eq
      (nordic32Graph.zeroForcingClosure_idem _)

private lemma powerDomClosure_eq_of_chain {S : List (Fin 60)} {m₀ : ℕ} {ms : List ℕ}
    {mf : ℕ} (hc : isClosedNbrMask S m₀ = true) (hch : isZFChain m₀ ms mf = true) :
    nordic32Graph.powerDomClosure (S.toFinset : Set (Fin 60)) = maskToSet mf := by
  obtain ⟨hsub, hcl, hst⟩ := maskToSet_chain m₀ ms mf hch
  have hcn := maskToSet_of_isClosedNbrMask hc
  refine Set.Subset.antisymm
    (nordic32Graph.powerDomClosure_subset_of_zeroForcingStep_eq
      (hcn ▸ hsub) (zeroForcingStep_eq_of_maskStalled hst)) ?_
  rw [powerDomClosure_def, ← hcn]
  exact hcl

private def isFortList (F : List (Fin 60)) : Bool :=
  !F.isEmpty &&
    F.all fun y ↦ (nordic32Nbrs y).all fun x ↦
      F.elem x || (nordic32Nbrs x).any fun z ↦ F.elem z && decide (z ≠ y)

private lemma isFort_of_isFortList {F : List (Fin 60)} (h : isFortList F = true) :
    nordic32Graph.IsFort (F.toFinset : Set (Fin 60)) := by
  rw [isFortList, Bool.and_eq_true, Bool.not_eq_true'] at h
  have hne : (F.toFinset : Set (Fin 60)).Nonempty := by
    cases F with
    | nil => simp at h
    | cons y ys => exact ⟨y, by simp⟩
  refine (nordic32Graph.isFort_iff _).mpr ⟨hne, fun x hx y hy hxy ↦ ?_⟩
  have hyF : y ∈ F := List.mem_toFinset.mp (Finset.mem_coe.mp hy)
  have hxF : x ∉ F := fun h' ↦ hx (Finset.mem_coe.mpr (List.mem_toFinset.mpr h'))
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h.2 y hyF) x
    ((nordic32Graph.adj_comm _ _).mp hxy)
  rw [Bool.or_eq_true, List.elem_eq_mem, decide_eq_true_eq, List.any_eq_true] at h1
  rcases h1 with hx' | ⟨z, hxz, hz⟩
  · exact absurd hx' hxF
  · simp only [Bool.and_eq_true, List.elem_eq_mem, decide_eq_true_eq] at hz
    exact ⟨z, Finset.mem_coe.mpr (List.mem_toFinset.mpr hz.1), hz.2, hxz⟩

private lemma fortClosure_of_isClosedNbrMask {F : List (Fin 60)} {m : ℕ}
    (h : isClosedNbrMask F m = true) :
    nordic32Graph.fortClosure (F.toFinset : Set (Fin 60)) = maskToSet m := by
  rw [maskToSet_of_isClosedNbrMask h]
  ext x
  simp only [mem_fortClosure, mem_setClosedNeighborSet]
  exact or_congr Iff.rfl
    ⟨fun ⟨y, hy, hxy⟩ ↦ ⟨y, hy, (nordic32Graph.adj_comm _ _).mp hxy⟩,
     fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, (nordic32Graph.adj_comm _ _).mp hyx⟩⟩

private def maskDisjoint (m₁ m₂ : ℕ) : Bool :=
  (List.finRange 60).all fun x ↦ !(bitAt m₁ x.val && bitAt m₂ x.val)

private lemma disjoint_fortClosure_of_maskDisjoint {F₁ F₂ : List (Fin 60)} {m₁ m₂ : ℕ}
    (h₁ : isClosedNbrMask F₁ m₁ = true) (h₂ : isClosedNbrMask F₂ m₂ = true)
    (hdisj : maskDisjoint m₁ m₂ = true) :
    Disjoint (nordic32Graph.fortClosure (F₁.toFinset : Set (Fin 60)))
      (nordic32Graph.fortClosure (F₂.toFinset : Set (Fin 60))) := by
  rw [fortClosure_of_isClosedNbrMask h₁, fortClosure_of_isClosedNbrMask h₂, Set.disjoint_left]
  intro x hx₁ hx₂
  have hx := List.all_eq_true.mp hdisj x (List.mem_finRange x)
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at hx
  exact hx.elim (fun h ↦ Bool.false_ne_true (h ▸ hx₁)) (fun h ↦ Bool.false_ne_true (h ▸ hx₂))

/-! #### Table 1 Representative Sets and Observed Cardinalities -/

private def nordic32TableList : ℕ → List (Fin 60)
  | 0 => []
  | 1 => [41]
  | 2 => [29, 41]
  | 3 => [25, 29, 41]
  | 4 => [30, 36, 51, 55]
  | 5 => [0, 30, 36, 51, 55]
  | 6 => [0, 25, 30, 32, 36, 41]
  | 7 => [0, 3, 25, 30, 32, 36, 41]
  | 8 => [0, 1, 5, 14, 29, 32, 41, 54]
  | 9 => [23, 25, 29, 30, 32, 36, 41, 49, 54]
  | 10 => [29, 30, 33, 34, 36, 41, 49, 51, 54, 55]
  | 11 => [29, 30, 33, 34, 36, 41, 49, 51, 54, 55, 58]
  | _ => []

/-- The representative sensor set of size `k` (`0 ≤ k ≤ 11`) from Table 1 for `nordic32Graph`. -/
def nordic32TableSet (k : ℕ) : Finset (Fin 60) :=
  (nordic32TableList k).toFinset

/-- The observed vertex count of the Table 1 representative set of size `k` (`0 ≤ k ≤ 11`). -/
@[expose] def nordic32TableObs : ℕ → ℕ
  | 0 => 0
  | 1 => 10
  | 2 => 18
  | 3 => 26
  | 4 => 35
  | 5 => 41
  | 6 => 47
  | 7 => 50
  | 8 => 53
  | 9 => 56
  | 10 => 58
  | 11 => 60
  | _ => 0

private def nordic32TableInitMask : ℕ → ℕ
  | 0 => 0
  | 1 => 16217863620608
  | 2 => 72162872880277504
  | 3 => 85673671795943456
  | 4 => 854923551411589440
  | 5 => 854923551419978049
  | 6 => 824597384444299553
  | 7 => 824597418804037929
  | 8 => 666778846336673827
  | 9 => 825249447186590001
  | 10 => 855508007167523156
  | 11 => 1143879120807786836
  | _ => 0

private def nordic32TableMidMasks : ℕ → List ℕ
  | 0 => []
  | 1 => [36045015016802304]
  | 2 => [108191807472412672]
  | 3 => [123954406201763872, 123989590573852832, 124130328062208160, 125256227969050784]
  | 4 => [863932954571755840, 864636642013532512, 1152902202537333088, 1152902752293146976]
  | 5 => [863932971760014145, 864636659201790823, 1152902219725591399, 1152902769481405287]
  | 6 => [862315048654392097, 864566848468077479, 864637217212255207, 1152867593900841959,
      1152902778272930791]
  | 7 => [862315083014130473, 864566882827815871, 864637251571993599, 1152867628260580351,
      1152902812632669183]
  | 8 => [847485936142150179, 847802595490987687, 852306195118358439, 863565194186784679,
      1152921470245339047]
  | 9 => [1152921504605073209]
  | 10 => [864550390966320991, 864691128454676479]
  | 11 => [1152921504606846815]
  | _ => []

private def nordic32TableFinalMask : ℕ → ℕ
  | 0 => 0
  | 1 => 36045015016802432
  | 2 => 108226991844501632
  | 3 => 125256227969050848
  | 4 => 1152920344479191392
  | 5 => 1152920361667449703
  | 6 => 1152920370458975207
  | 7 => 1152920404818713599
  | 8 => 1152921470245339111
  | 9 => 1152921504605077503
  | 10 => 1152921504606650367
  | 11 => 1152921504606846975
  | _ => 0

private lemma nordic32Table_all_check :
    (List.range 12).all (fun k ↦
      decide (nordic32TableList k).Nodup &&
        decide ((nordic32TableList k).length = k) &&
        isClosedNbrMask (nordic32TableList k) (nordic32TableInitMask k) &&
        isZFChain (nordic32TableInitMask k) (nordic32TableMidMasks k)
          (nordic32TableFinalMask k) &&
        decide (maskCard (nordic32TableFinalMask k) = nordic32TableObs k)) = true := by
  decide

/-- Every Table 1 representative set `nordic32TableSet k` (`k ≤ 11`) has cardinality `k`. -/
theorem nordic32TableSet_card {k : ℕ} (hk : k ≤ 11) : (nordic32TableSet k).card = k := by
  have h := List.all_eq_true.mp nordic32Table_all_check k (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [nordic32TableSet, List.toFinset_card_of_nodup h.1.1.1.1]
  exact h.1.1.1.2

/-- Every Table 1 representative set `nordic32TableSet k` (`k ≤ 11`) achieves the tabulated
observed vertex count `0, 10, 18, 26, 35, 41, 47, 50, 53, 56, 58, 60`. -/
theorem nordic32TableSet_ncard_observed {k : ℕ} (hk : k ≤ 11) :
    (nordic32Graph.powerDomClosure (nordic32TableSet k : Set (Fin 60))).ncard =
      nordic32TableObs k := by
  have h := List.all_eq_true.mp nordic32Table_all_check k (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [nordic32TableSet, powerDomClosure_eq_of_chain h.1.1.2 h.1.2, ncard_maskToSet]
  exact h.2

/-! #### Power Domination Number of `nordic32Graph` -/

private def nordic32Fort : Fin 11 → List (Fin 60)
  | 0 => [14, 15]
  | 1 => [16, 17]
  | 2 => [19, 20]
  | 3 => [10, 13, 40]
  | 4 => [3, 4, 35]
  | 5 => [21, 22, 28]
  | 6 => [5, 6, 25, 50, 51]
  | 7 => [1, 8, 48]
  | 8 => [7, 11, 26, 27]
  | 9 => [12, 18, 31]
  | 10 => [0, 2, 9, 23]

private def nordic32FortClosedMask : Fin 11 → ℕ
  | 0 => 1073790976
  | 1 => 288230376151908352
  | 2 => 8591507456
  | 3 => 1237487461376
  | 4 => 562984313159704
  | 5 => 18014398784208896
  | 6 => 16888498636193888
  | 7 => 281543712964866
  | 8 => 2199224584320
  | 9 => 36028803461681152
  | 10 => 576460769491681797

private lemma nordic32Fort_all_check :
    (List.finRange 11).all (fun i ↦
      isFortList (nordic32Fort i) &&
        isClosedNbrMask (nordic32Fort i) (nordic32FortClosedMask i)) = true := by
  decide

private lemma nordic32Fort_pairwise_disjoint :
    ∀ i j : Fin 11, i ≠ j →
      maskDisjoint (nordic32FortClosedMask i) (nordic32FortClosedMask j) = true := by
  decide

/-- An 11-element minimum power dominating set for `nordic32Graph`. -/
def nordic32MinPDS : Finset (Fin 60) :=
  nordic32TableSet 11

/-- The 11-vertex set `{29, 30, 33, 34, 36, 41, 49, 51, 54, 55, 58}` is a power dominating set
of `nordic32Graph`. -/
theorem nordic32_pds_eleven :
    nordic32Graph.IsPowerDominatingSet (nordic32MinPDS : Set (Fin 60)) := by
  have h := List.all_eq_true.mp nordic32Table_all_check 11 (List.mem_range.mpr (by decide))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [isPowerDominatingSet_iff, nordic32MinPDS, nordic32TableSet,
    powerDomClosure_eq_of_chain h.1.1.2 h.1.2]
  exact maskToSet_eq_univ_of_maskCard (by simpa [nordic32TableObs] using h.2)

/-- The exact power domination number of `nordic32Graph` is `11`. -/
theorem nordic32_powerDomNumber : nordic32Graph.powerDomNumber = 11 := by
  refine le_antisymm ?_ ?_
  · have hle := nordic32Graph.powerDomNumber_le_card_of_isPowerDominatingSet
      nordic32_pds_eleven
    rwa [nordic32MinPDS, nordic32TableSet_card (k := 11) (by omega)] at hle
  · rw [le_powerDomNumber_iff]
    intro S hS
    have hchk : ∀ i : Fin 11, isFortList (nordic32Fort i) = true ∧
        isClosedNbrMask (nordic32Fort i) (nordic32FortClosedMask i) = true := fun i ↦ by
      have h := List.all_eq_true.mp nordic32Fort_all_check i (List.mem_finRange i)
      rw [Bool.and_eq_true] at h
      exact h
    have hfor : ∀ i : Fin 11,
        ∃ x : Fin 60,
          x ∈ S ∧ x ∈ nordic32Graph.fortClosure ((nordic32Fort i).toFinset : Set (Fin 60)) :=
      fun i ↦ hS.inter_fortClosure_nonempty (isFort_of_isFortList (hchk i).1)
    choose f hfS hfc using hfor
    have hinj : Function.Injective f := by
      intro i j hij
      by_contra hne
      have hdisj := disjoint_fortClosure_of_maskDisjoint (hchk i).2 (hchk j).2
        (nordic32Fort_pairwise_disjoint i j hne)
      exact Set.disjoint_left.mp hdisj (hfc i) (hij ▸ hfc j)
    have hsub : (Finset.univ.image f : Set (Fin 60)) ⊆ S := by
      intro x hx
      simp only [Finset.mem_coe, Finset.mem_image] at hx
      rcases hx with ⟨i, _, rfl⟩
      exact hfS i
    have hcard_img : (Finset.univ.image f).card = 11 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    calc 11 = (Finset.univ.image f : Set (Fin 60)).ncard := by
          rw [Set.ncard_coe_finset, hcard_img]
      _ ≤ S.ncard := Set.ncard_le_ncard hsub (Set.toFinite S)

/-- Lower bound on `nordic32Graph.powerDomMaxObs k` from the Table 1 witness sets. -/
theorem nordic32TableObs_le_powerDomMaxObs {k : ℕ} (hk : k ≤ 11) :
    nordic32TableObs k ≤ nordic32Graph.powerDomMaxObs k := by
  have hle := nordic32Graph.ncard_powerDomClosure_le_powerDomMaxObs
    (nordic32TableSet k)
  rwa [nordic32TableSet_ncard_observed hk, nordic32TableSet_card hk] at hle

/-- Exact maximum observance of `nordic32Graph` at `k = 0`. -/
theorem nordic32_powerDomMaxObs_zero : nordic32Graph.powerDomMaxObs 0 = 0 :=
  nordic32Graph.powerDomMaxObs_zero

/-- Exact maximum observance of `nordic32Graph` at `k = 11`. -/
theorem nordic32_powerDomMaxObs_eleven : nordic32Graph.powerDomMaxObs 11 = 60 := by
  have h := nordic32Graph.powerDomMaxObs_eq_natCard_of_powerDomNumber_le
    (k := 11) (by rw [nordic32_powerDomNumber]) (by simp)
  simpa using h

/-- Explicit PMU cost formula for every Table 1 representative set `nordic32TableSet k`
(`k ≤ 11`). -/
theorem nordic32_table_cost_eq {k : ℕ} (hk : k ≤ 11) (β : ℝ) :
    pmuCost nordic32Graph (nordic32TableSet k) β =
      (k : ℝ) + β * (60 - (nordic32TableObs k : ℝ)) := by
  rw [pmuCost_apply, nordic32TableSet_card hk, nordic32TableSet_ncard_observed hk,
    Fintype.card_fin]
  norm_num

private lemma nordic32TableObs_le_60 :
    (List.range 12).all (fun j ↦ decide (nordic32TableObs j ≤ 60)) = true := by
  decide

private lemma affine_le_of_Icc {a b β c₁ d₁ c₂ d₂ : ℝ} (ha : a ≤ β) (hb : β ≤ b)
    (hfa : c₁ + a * d₁ ≤ c₂ + a * d₂) (hfb : c₁ + b * d₁ ≤ c₂ + b * d₂) :
    c₁ + β * d₁ ≤ c₂ + β * d₂ := by
  by_cases hd : d₁ ≤ d₂
  · have hmul : 0 ≤ (β - a) * (d₂ - d₁) := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hd)
    linarith
  · have hmul : 0 ≤ (b - β) * (d₁ - d₂) := mul_nonneg (sub_nonneg.mpr hb) (by linarith)
    linarith

private lemma nat_ratio_cost_le {k j p q : ℕ} (hk : k ≤ 11) (hj : j ≤ 11) (hq : 0 < q)
    (hle : k * q + p * (60 - nordic32TableObs k) ≤ j * q + p * (60 - nordic32TableObs j)) :
    (k : ℝ) + ((p : ℝ) / (q : ℝ)) * (60 - (nordic32TableObs k : ℝ)) ≤
      (j : ℝ) + ((p : ℝ) / (q : ℝ)) * (60 - (nordic32TableObs j : ℝ)) := by
  have hk60 : nordic32TableObs k ≤ 60 :=
    of_decide_eq_true (List.all_eq_true.mp nordic32TableObs_le_60 k (List.mem_range.mpr (by omega)))
  have hj60 : nordic32TableObs j ≤ 60 :=
    of_decide_eq_true (List.all_eq_true.mp nordic32TableObs_le_60 j (List.mem_range.mpr (by omega)))
  have hreal : (k : ℝ) * (q : ℝ) + (p : ℝ) * (60 - (nordic32TableObs k : ℝ)) ≤
      (j : ℝ) * (q : ℝ) + (p : ℝ) * (60 - (nordic32TableObs j : ℝ)) := by
    have h0 : ((k * q + p * (60 - nordic32TableObs k) : ℕ) : ℝ) ≤
        ((j * q + p * (60 - nordic32TableObs j) : ℕ) : ℝ) := by exact_mod_cast hle
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub hk60, Nat.cast_sub hj60] at h0
    simpa using h0
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [add_comm (k : ℝ), add_comm (j : ℝ)]
  have hmul : ((p : ℝ) / (q : ℝ)) * (60 - (nordic32TableObs k : ℝ)) + (k : ℝ) ≤
      ((p : ℝ) / (q : ℝ)) * (60 - (nordic32TableObs j : ℝ)) + (j : ℝ) ↔
      ((p : ℝ) * (60 - (nordic32TableObs k : ℝ)) + (k : ℝ) * (q : ℝ)) / (q : ℝ) ≤
        ((p : ℝ) * (60 - (nordic32TableObs j : ℝ)) + (j : ℝ) * (q : ℝ)) / (q : ℝ) := by
    field_simp [hqpos.ne']
  rw [hmul, div_le_div_iff_of_pos_right hqpos]
  linarith

private def nordic32IntervalCheck (k aNum aDen bNum bDen : ℕ) : Bool :=
  (List.range 12).all fun j ↦
    decide (k * aDen + aNum * (60 - nordic32TableObs k) ≤
        j * aDen + aNum * (60 - nordic32TableObs j) ∧
      k * bDen + bNum * (60 - nordic32TableObs k) ≤
        j * bDen + bNum * (60 - nordic32TableObs j))

private lemma nordic32_table_min_Icc {k aNum aDen bNum bDen : ℕ} (hk : k ≤ 11)
    (haDen : 0 < aDen) (hbDen : 0 < bDen)
    (hcheck : nordic32IntervalCheck k aNum aDen bNum bDen = true)
    {β : ℝ} (hβ : β ∈ Set.Icc ((aNum : ℝ) / (aDen : ℝ)) ((bNum : ℝ) / (bDen : ℝ))) :
    ∀ j : ℕ, j ≤ 11 →
      pmuCost nordic32Graph (nordic32TableSet k) β ≤
        pmuCost nordic32Graph (nordic32TableSet j) β := by
  intro j hj
  rw [nordic32_table_cost_eq hk β, nordic32_table_cost_eq hj β]
  have hq := of_decide_eq_true (List.all_eq_true.mp hcheck j (List.mem_range.mpr (by omega)))
  exact affine_le_of_Icc hβ.1 hβ.2
    (nat_ratio_cost_le hk hj haDen hq.1) (nat_ratio_cost_le hk hj hbDen hq.2)

/-- On `[0, 1/10]`, `nordic32TableSet 0 = ∅` minimizes cost among all 12 Table 1 sets. -/
theorem nordic32_table_interval_0 {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) (1 / 10)) :
    ∀ j : ℕ, j ≤ 11 → pmuCost nordic32Graph (nordic32TableSet 0) β ≤
      pmuCost nordic32Graph (nordic32TableSet j) β :=
  nordic32_table_min_Icc (by omega) (by decide) (by decide)
    (by decide : nordic32IntervalCheck 0 0 1 1 10 = true) (by simpa using hβ)

/-- On `[1/10, 3/25]`, `nordic32TableSet 1` minimizes cost among all 12 Table 1 sets. -/
theorem nordic32_table_interval_1 {β : ℝ} (hβ : β ∈ Set.Icc ((1 : ℝ) / 10) (3 / 25)) :
    ∀ j : ℕ, j ≤ 11 → pmuCost nordic32Graph (nordic32TableSet 1) β ≤
      pmuCost nordic32Graph (nordic32TableSet j) β :=
  nordic32_table_min_Icc (by omega) (by decide) (by decide)
    (by decide : nordic32IntervalCheck 1 1 10 3 25 = true) (by simpa using hβ)

/-- On `[3/25, 1/6]`, `nordic32TableSet 4` minimizes cost among all 12 Table 1 sets. -/
theorem nordic32_table_interval_4 {β : ℝ} (hβ : β ∈ Set.Icc ((3 : ℝ) / 25) (1 / 6)) :
    ∀ j : ℕ, j ≤ 11 → pmuCost nordic32Graph (nordic32TableSet 4) β ≤
      pmuCost nordic32Graph (nordic32TableSet j) β :=
  nordic32_table_min_Icc (by omega) (by decide) (by decide)
    (by decide : nordic32IntervalCheck 4 3 25 1 6 = true) (by simpa using hβ)

/-- On `[1/6, 1/3]`, `nordic32TableSet 6` minimizes cost among all 12 Table 1 sets. -/
theorem nordic32_table_interval_6 {β : ℝ} (hβ : β ∈ Set.Icc ((1 : ℝ) / 6) (1 / 3)) :
    ∀ j : ℕ, j ≤ 11 → pmuCost nordic32Graph (nordic32TableSet 6) β ≤
      pmuCost nordic32Graph (nordic32TableSet j) β :=
  nordic32_table_min_Icc (by omega) (by decide) (by decide)
    (by decide : nordic32IntervalCheck 6 1 6 1 3 = true) (by simpa using hβ)

/-- On `[1/3, 1/2]`, `nordic32TableSet 9` minimizes cost among all 12 Table 1 sets. -/
theorem nordic32_table_interval_9 {β : ℝ} (hβ : β ∈ Set.Icc ((1 : ℝ) / 3) (1 / 2)) :
    ∀ j : ℕ, j ≤ 11 → pmuCost nordic32Graph (nordic32TableSet 9) β ≤
      pmuCost nordic32Graph (nordic32TableSet j) β :=
  nordic32_table_min_Icc (by omega) (by decide) (by decide)
    (by decide : nordic32IntervalCheck 9 1 3 1 2 = true) (by simpa using hβ)

private lemma nordic32_interval_check_11 :
    (List.range 12).all (fun j ↦
      decide (11 * 2 + 1 * (60 - nordic32TableObs 11) ≤ j * 2 + 1 * (60 - nordic32TableObs j) ∧
        60 - nordic32TableObs 11 ≤ 60 - nordic32TableObs j)) = true := by
  decide

/-- On `[1/2, ∞)`, `nordic32TableSet 11` minimizes cost among all 12 Table 1 sets. -/
theorem nordic32_table_interval_11 {β : ℝ} (hβ : β ∈ Set.Ici ((1 : ℝ) / 2)) :
    ∀ j : ℕ, j ≤ 11 → pmuCost nordic32Graph (nordic32TableSet 11) β ≤
      pmuCost nordic32Graph (nordic32TableSet j) β := by
  intro j hj
  rw [nordic32_table_cost_eq (by omega) β, nordic32_table_cost_eq hj β]
  have hq := of_decide_eq_true
    (List.all_eq_true.mp nordic32_interval_check_11 j (List.mem_range.mpr (by omega)))
  have ha := nat_ratio_cost_le (by omega) hj (by decide : 0 < 2) hq.1
  have hj60 : nordic32TableObs j ≤ 60 :=
    of_decide_eq_true (List.all_eq_true.mp nordic32TableObs_le_60 j (List.mem_range.mpr (by omega)))
  have h11 : nordic32TableObs 11 ≤ 60 := by decide
  have hd : (60 : ℝ) - (nordic32TableObs 11 : ℝ) ≤ (60 : ℝ) - (nordic32TableObs j : ℝ) := by
    have h0 : ((60 - nordic32TableObs 11 : ℕ) : ℝ) ≤ ((60 - nordic32TableObs j : ℕ) : ℝ) := by
      exact_mod_cast hq.2
    rw [Nat.cast_sub h11, Nat.cast_sub hj60] at h0
    simpa using h0
  have hobs11 : nordic32TableObs 11 = 60 := rfl
  have h1 : (11 : ℝ) ≤ (j : ℝ) + ((1 : ℝ) / 2) * (60 - (nordic32TableObs j : ℝ)) := by
    simpa [hobs11] using ha
  have h2 : (0 : ℝ) ≤ 60 - (nordic32TableObs j : ℝ) := by
    simpa [hobs11] using hd
  have hmul : ((1 : ℝ) / 2) * (60 - (nordic32TableObs j : ℝ)) ≤
      β * (60 - (nordic32TableObs j : ℝ)) :=
    mul_le_mul_of_nonneg_right hβ h2
  simp only [hobs11, Nat.cast_ofNat, sub_self, mul_zero, add_zero]
  linarith

private lemma nordic32_table_non_useful_aux {k j₁ j₂ p q : ℕ} (hk : k ≤ 11) (hj₁ : j₁ ≤ 11)
    (hj₂ : j₂ ≤ 11) (hq : 0 < q) (hobs₁ : nordic32TableObs j₁ < nordic32TableObs k)
    (hobs₂ : nordic32TableObs k < nordic32TableObs j₂)
    (h₁ : j₁ * q + p * (60 - nordic32TableObs j₁) ≤ k * q + p * (60 - nordic32TableObs k))
    (h₂ : j₂ * q + p * (60 - nordic32TableObs j₂) ≤ k * q + p * (60 - nordic32TableObs k))
    {a b : ℝ} (hab : a < b) :
    ∃ β ∈ Set.Icc a b, ∃ j : ℕ, j ≤ 11 ∧
      pmuCost nordic32Graph (nordic32TableSet j) β <
        pmuCost nordic32Graph (nordic32TableSet k) β := by
  let t : ℝ := (p : ℝ) / (q : ℝ)
  let m : ℝ := (a + b) / 2
  have hc₁ := nat_ratio_cost_le hj₁ hk hq h₁
  have hc₂ := nat_ratio_cost_le hj₂ hk hq h₂
  have ho₁ : (nordic32TableObs j₁ : ℝ) < (nordic32TableObs k : ℝ) := by exact_mod_cast hobs₁
  have ho₂ : (nordic32TableObs k : ℝ) < (nordic32TableObs j₂ : ℝ) := by exact_mod_cast hobs₂
  by_cases hm : m = t
  · refine ⟨b, ⟨hab.le, le_rfl⟩, j₂, hj₂, ?_⟩
    rw [nordic32_table_cost_eq hj₂ b, nordic32_table_cost_eq hk b]
    have htb : t < b := by dsimp [m] at hm; linarith
    nlinarith
  · rcases lt_or_gt_of_ne hm with hlt | hgt
    · refine ⟨m, ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩, j₁, hj₁, ?_⟩
      rw [nordic32_table_cost_eq hj₁ m, nordic32_table_cost_eq hk m]
      nlinarith
    · refine ⟨m, ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩, j₂, hj₂, ?_⟩
      rw [nordic32_table_cost_eq hj₂ m, nordic32_table_cost_eq hk m]
      nlinarith

/-- None of the sizes `2, 3, 5, 7, 8, 10` minimizes the Table 1 cost functions over any
non-degenerate interval `[a, b]`. -/
theorem nordic32_table_non_useful {k : ℕ} (hk : k ∈ ({2, 3, 5, 7, 8, 10} : Finset ℕ))
    {a b : ℝ} (hab : a < b) :
    ∃ β ∈ Set.Icc a b, ∃ j : ℕ, j ≤ 11 ∧
      pmuCost nordic32Graph (nordic32TableSet j) β <
        pmuCost nordic32Graph (nordic32TableSet k) β := by
  fin_cases hk
  · exact nordic32_table_non_useful_aux (k := 2) (j₁ := 1) (j₂ := 4) (p := 1) (q := 8)
      (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
      (by decide) hab
  · exact nordic32_table_non_useful_aux (k := 3) (j₁ := 1) (j₂ := 4) (p := 1) (q := 8)
      (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
      (by decide) hab
  · exact nordic32_table_non_useful_aux (k := 5) (j₁ := 4) (j₂ := 6) (p := 1) (q := 6)
      (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
      (by decide) hab
  · exact nordic32_table_non_useful_aux (k := 7) (j₁ := 6) (j₂ := 9) (p := 1) (q := 3)
      (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
      (by decide) hab
  · exact nordic32_table_non_useful_aux (k := 8) (j₁ := 6) (j₂ := 9) (p := 1) (q := 3)
      (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
      (by decide) hab
  · exact nordic32_table_non_useful_aux (k := 10) (j₁ := 9) (j₂ := 11) (p := 1) (q := 2)
      (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
      (by decide) hab

/-- By Observation 1.1, `∅` is globally `β`-best for `nordic32Graph` when `0 ≤ β ≤ 1 / 60`. -/
theorem nordic32_empty_isBetaBest_of_le {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1 / 60) :
    IsBetaBest nordic32Graph β ∅ :=
  observation_1_1_empty nordic32Graph hβ₀ (by simpa using hβ₁)

/-- By Observation 1.1, `nordic32MinPDS` is globally `β`-best for `nordic32Graph` when
`1 ≤ β`. -/
theorem nordic32_eleven_isBetaBest_of_ge {β : ℝ} (hβ : 1 ≤ β) :
    IsBetaBest nordic32Graph β nordic32MinPDS :=
  observation_1_1_minPDS nordic32Graph hβ nordic32_pds_eleven
    (by rw [nordic32_powerDomNumber, nordic32MinPDS,
      nordic32TableSet_card (k := 11) (by omega)])

end Nordic32

end Papers.arxiv_2601_19775
