module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mauro Lucci, Graciela Nasini, Paola Tolomei,
and Luis Miguel Torres, "Double-Partition Coloring problem: a unified approach for conflict-free
coloring of hypergraphs and other coloring problems in graphs", arXiv:2610.09154 (v1),
https://arxiv.org/abs/2610.09154. Original paper copyright (c) 2026 Mauro Lucci, Graciela Nasini,
Paola Tolomei, Luis Miguel Torres, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2610_09154.Reductions
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Set-Covering ILP Formulation, LP Relaxation, Initialization, and Extended Formulations

This module formalizes the set-covering ILP `DPCP-SCF`, its singleton-reduced variant, its LP
relaxation `LR`, the auxiliary initialization linear programs `LR^M_ext` and `LR_ext`, and the
equivalence of `DPCP-SCF` with extended set-covering formulations for PCP (`ILP^E`) and LCP
(`WLCP-SC`) from `arXiv:2610.09154v1` under standard Lean axioms.

## Main declarations

- **Set-covering ILP `DPCP-SCF` & singleton reduction (`Papers.arxiv_2610_09154`)**:
  `indepFinsets`, `nonemptyIndepFinsets`, `IsDPCPSetCoveringFeasible`, `dpcpSetCoveringObj`,
  `IsDPCPSetCoveringReducedFeasible`, `IsDPCPSetCoveringFeasible.toReduced`,
  `IsDoublePartitionColorable.exists_setCoveringFeasible`,
  `IsDPCPSetCoveringReducedFeasible.isDoublePartitionColorable`,
  `IsDPCPSetCoveringReducedFeasible.exists_setCoveringFeasible_le`,
  `IsDPCPSetCoveringFeasible.isDoublePartitionColorable`,
  `exists_isDPCPSetCoveringFeasible_iff_reduced`,
  `exists_isDPCPSetCoveringFeasible_iff_isDoublePartitionColorable`,
  `exists_isDPCPSetCoveringReducedFeasible_iff_isDoublePartitionColorable`,
  `dpcpSetCoveringMinObj`, `dpcpSetCoveringReducedMinObj`,
  `dpcpSetCoveringMinObj_eq_doublePartitionChromaticNumber`,
  `dpcpSetCoveringReducedMinObj_eq_doublePartitionChromaticNumber`.
- **LP relaxation `LR` & initialization LPs `LR^M_ext`, `LR_ext` (`Papers.arxiv_2610_09154`)**:
  `IsDPCPLRFeasible`, `dpcpLRObj`, `IsDPCPSetCoveringFeasible.isDPCPLRFeasible`,
  `IsDPCPLRExtFeasible`, `dpcpLRExtObj`, `isDPCPLRExtFeasible_zero_one`,
  `isDPCPLRExtFeasible_zero_iff`, `exists_isDPCPLRFeasible_iff_ext_zero`,
  `exists_isDPCPLRFeasible_obj_le_min`, `isDPCPLROptimal_of_t_eq_zero`,
  `not_exists_isDPCPLRFeasible_of_extObj_gt_min`, `exists_isDPCPLRExtOptimal`,
  `exists_isDPCPLRExtMinT`, `exists_bigM_threshold_of_infeasible`.
- **Extended set-covering formulations `ILP^E` and `WLCP-SC` (`Papers.arxiv_2610_09154`)**:
  `IsPCPSetCoveringFeasible`, `isDPCPSetCoveringReducedFeasible_singletonPartition_iff`,
  `wlcpMultiplicity`, `wlcpMultiplicity_eq_one_of_injective`, `WLCPVar`,
  `IsWLCPSetCoveringFeasible`, `wlcpSetCoveringObj`, `wlcpVarImage`, `wlcpVarEquiv`,
  `lcpColorPartEquiv`, `wlcpToDPCPSetCovering`, `dpcpToWLCPSetCovering`,
  `isWLCPSetCoveringFeasible_iff_dpcpSetCoveringFeasible`,
  `IsDPCPSetCoveringFeasible.isWLCPSetCoveringFeasible_dpcpToWLCP`, `wlcpSetCoveringMinObj`,
  `wlcpSetCoveringMinObj_eq_dpcpSetCoveringMinObj`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.09154v1`):
- `\label{sec:branch-and-price-algo}`, `\label{SCFormulationB2}` (lines 1153–1176): set-covering ILP
  `DPCP-SCF`, singleton-reduced constraints (`|Q| ≥ 2`), and linear relaxation `LR`.
- `\label{sec:branch-and-price-algo-init}`,
  `\label{remark.M}` (lines 1320–1429): big-`M` auxiliary LP `LR^M_ext`, LP trimming bound
  `min(|P|, |Q|)`, Phase-I LP `LR_ext`, and big-`M` infeasibility threshold.
- `\label{Prop.Equiv.Formulations}`,
  `\label{prop:formulations:b}` (lines 2139–2186): equivalence of `DPCP-SCF` with `ILP^E` for PCP
  and unit-weight `WLCP-SC` for LCP without indistinguishable colors.

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2610_09154
open SimpleGraph

/-! ### 1. Set-Covering ILP Formulation `DPCP-SCF` and Singleton Reduction -/

section SetCoveringILP
variable {V : Type*} [Finite V] {G : SimpleGraph V} {P Q : Set (Set V)}
/-- The finite collection `\mathscr{S}(G)` of all independent (stable) finsets of `G`. -/
noncomputable def indepFinsets (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  let _ := Fintype.ofFinite V
  exact Finset.univ.filter fun S : Finset V ↦ G.IsIndepSet (S : Set V)
@[simp, grind =] theorem mem_indepFinsets_iff {S : Finset V} :
    S ∈ indepFinsets G ↔ G.IsIndepSet (S : Set V) := by classical simp [indepFinsets]
theorem empty_mem_indepFinsets : (∅ : Finset V) ∈ indepFinsets G := by simp
theorem subset_mem_indepFinsets {S T : Finset V} (hT : T ∈ indepFinsets G) (hST : S ⊆ T) :
    S ∈ indepFinsets G :=
  mem_indepFinsets_iff.mpr ((mem_indepFinsets_iff.mp hT).mono (Finset.coe_subset.mpr hST))
/-- The finite collection of nonempty independent finsets of `G`. -/
noncomputable def nonemptyIndepFinsets (G : SimpleGraph V) : Finset (Finset V) := by
  classical exact (indepFinsets G).filter Finset.Nonempty
@[simp, grind =] theorem mem_nonemptyIndepFinsets_iff {S : Finset V} :
    S ∈ nonemptyIndepFinsets G ↔ G.IsIndepSet (S : Set V) ∧ S.Nonempty := by
  classical simp [nonemptyIndepFinsets]
theorem nonemptyIndepFinsets_subset : nonemptyIndepFinsets G ⊆ indepFinsets G := by
  classical exact Finset.filter_subset _ _
/-- Feasibility predicate for `DPCP-SCF` on `0/1` decision variables over `indepFinsets G`. -/
def IsDPCPSetCoveringFeasible (G : SimpleGraph V) (P Q : Set (Set V))
    (x : Finset V → ℕ) : Prop := by
  classical exact (∀ S, S ∉ indepFinsets G → x S = 0) ∧ (∀ S ∈ indepFinsets G, x S ≤ 1) ∧
    (∀ p ∈ P,
      1 ≤ ∑ S ∈ (indepFinsets G).filter (fun S : Finset V ↦ (p ∩ (S : Set V)).Nonempty), x S) ∧
    (∀ q ∈ Q,
      ∑ S ∈ (indepFinsets G).filter (fun S : Finset V ↦ (q ∩ (S : Set V)).Nonempty), x S ≤ 1)
/-- Objective function `\sum_{S \in \mathscr{S}(G)} x_S` of `DPCP-SCF`. -/
noncomputable def dpcpSetCoveringObj (G : SimpleGraph V) (x : Finset V → ℕ) : ℕ :=
  ∑ S ∈ indepFinsets G, x S
/-- Feasibility predicate for singleton-reduced `DPCP-SCF` (`2 ≤ q.ncard`). -/
def IsDPCPSetCoveringReducedFeasible (G : SimpleGraph V) (P Q : Set (Set V))
    (x : Finset V → ℕ) : Prop := by
  classical exact (∀ S, S ∉ indepFinsets G → x S = 0) ∧ (∀ S ∈ indepFinsets G, x S ≤ 1) ∧
    (∀ p ∈ P,
      1 ≤ ∑ S ∈ (indepFinsets G).filter (fun S : Finset V ↦ (p ∩ (S : Set V)).Nonempty), x S) ∧
    (∀ q ∈ Q, 2 ≤ q.ncard →
      ∑ S ∈ (indepFinsets G).filter (fun S : Finset V ↦ (q ∩ (S : Set V)).Nonempty), x S ≤ 1)
/-- Every feasible solution of `DPCP-SCF` is feasible for singleton-reduced `DPCP-SCF`. -/
theorem IsDPCPSetCoveringFeasible.toReduced {x : Finset V → ℕ}
    (hx : IsDPCPSetCoveringFeasible G P Q x) : IsDPCPSetCoveringReducedFeasible G P Q x :=
  ⟨hx.1, hx.2.1, hx.2.2.1, fun q hq _ ↦ hx.2.2.2 q hq⟩
/-- Every `k`-double-partition coloring induces a feasible `DPCP-SCF` binary vector `≤ k`. -/
theorem IsDoublePartitionColorable.exists_setCoveringFeasible {k : ℕ}
    (hc : IsDoublePartitionColorable G P Q k) :
    ∃ x : Finset V → ℕ, IsDPCPSetCoveringFeasible G P Q x ∧
      (∀ S, S ∉ nonemptyIndepFinsets G → x S = 0) ∧ dpcpSetCoveringObj G x ≤ k := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨c, hc⟩ := hc
  let active : Finset (Fin k) := Finset.univ.filter fun a ↦ ∃ v : V, c v = some a
  let fiber : Fin k → Finset V := fun a ↦ Finset.univ.filter fun v ↦ c v = some a
  let classes : Finset (Finset V) := active.image fiber
  let x : Finset V → ℕ := fun S ↦ if S ∈ classes then 1 else 0
  have hcl_sub : classes ⊆ nonemptyIndepFinsets G := fun S hS ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hS; obtain ⟨v, hv⟩ := (Finset.mem_filter.mp ha).2
    refine mem_nonemptyIndepFinsets_iff.mpr ⟨?_, v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
    exact (show (fiber a : Set V) = {u : V | c u = some a} by ext u; simp [fiber]) ▸
      hc.isPartialProperColoring.isIndepSet_fiber a
  have hx_ne : ∀ S, S ∉ nonemptyIndepFinsets G → x S = 0 := fun S hS ↦
    ite_eq_right_iff.mpr fun hm ↦ False.elim (hS (hcl_sub hm))
  refine ⟨x, ⟨fun S hS ↦ hx_ne S fun hm ↦ hS (nonemptyIndepFinsets_subset hm),
    fun S _ ↦ by dsimp only [x]; split_ifs <;> omega, ?_, ?_⟩, hx_ne, ?_⟩
  · intro p hp; obtain ⟨v, ⟨hvp, hcv⟩, -⟩ := hc.existsUnique_part hp
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hcv
    have hcl : fiber a ∈ classes :=
      Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, v, ha⟩, rfl⟩
    exact (show 1 ≤ x (fiber a) by simp [x, hcl]).trans (Finset.single_le_sum
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨nonemptyIndepFinsets_subset (hcl_sub hcl),
        v, hvp, by simp [fiber, ha]⟩))
  · intro q hq
    let F := (indepFinsets G).filter fun S : Finset V ↦ (q ∩ (S : Set V)).Nonempty
    rw [show ∑ S ∈ F, x S = (F ∩ classes).card by simp [x], Finset.card_le_one]
    intro S₁ hS₁ S₂ hS₂
    rcases Finset.mem_inter.mp hS₁ with ⟨hF₁, hcl₁⟩; rcases Finset.mem_inter.mp hS₂ with ⟨hF₂, hcl₂⟩
    obtain ⟨u₁, hu₁q, hu₁S⟩ := (Finset.mem_filter.mp hF₁).2
    obtain ⟨u₂, hu₂q, hu₂S⟩ := (Finset.mem_filter.mp hF₂).2
    obtain ⟨a₁, -, rfl⟩ := Finset.mem_image.mp hcl₁; obtain ⟨a₂, -, rfl⟩ := Finset.mem_image.mp hcl₂
    have hc₁ : c u₁ = some a₁ := by simpa [fiber] using hu₁S
    have hc₂ : c u₂ = some a₂ := by simpa [fiber] using hu₂S
    rw [hc.eq_of_mem_part hq hu₁q hu₂q hc₁ hc₂]
  · have hsub : classes ⊆ indepFinsets G := hcl_sub.trans nonemptyIndepFinsets_subset
    have hsum : dpcpSetCoveringObj G x = classes.card := by
      simp [dpcpSetCoveringObj, x, Finset.inter_eq_right.mpr hsub]
    exact hsum ▸ Finset.card_image_le.trans
      ((Finset.card_le_univ active).trans_eq (Fintype.card_fin k))
/-- Every feasible solution `x` of singleton-reduced `DPCP-SCF` induces a `dpcpSetCoveringObj G x`
double-partition coloring. -/
theorem IsDPCPSetCoveringReducedFeasible.isDoublePartitionColorable (hP : Setoid.IsPartition P)
    {x : Finset V → ℕ} (hx : IsDPCPSetCoveringReducedFeasible G P Q x) :
    IsDoublePartitionColorable G P Q (dpcpSetCoveringObj G x) := by
  classical
  let active : Finset (Finset V) := (indepFinsets G).filter fun S ↦ x S = 1
  have hsum_act : ∀ F : Finset (Finset V), F ⊆ indepFinsets G →
      ∑ S ∈ F, x S = (F ∩ active).card := fun F hF ↦ by
    rw [show ∑ S ∈ F, x S = ∑ S ∈ F, if S ∈ active then 1 else 0 from
      Finset.sum_congr rfl fun S hSF ↦ by
        have := hx.2.1 S (hF hSF)
        by_cases h1 : x S = 1; · simp [active, hF hSF, h1]
        simp [active, h1]; omega]; simp
  have hcard : Fintype.card active = dpcpSetCoveringObj G x := by
    rw [Fintype.card_coe, dpcpSetCoveringObj, hsum_act (indepFinsets G) Finset.Subset.rfl,
      Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
  let e : active ≃ Fin (dpcpSetCoveringObj G x) := Fintype.equivFinOfCardEq hcard
  have hex : ∀ p : P, ∃ vs : V × active, vs.1 ∈ p.1 ∧ vs.1 ∈ vs.2.1 := fun p ↦ by
    let F := (indepFinsets G).filter fun S : Finset V ↦ (p.1 ∩ (S : Set V)).Nonempty
    have hpos : 0 < (F ∩ active).card := by
      have := hx.2.2.1 p.1 p.2; rw [hsum_act F (Finset.filter_subset _ _)] at this; omega
    obtain ⟨S, hS⟩ := Finset.card_pos.mp hpos; rcases Finset.mem_inter.mp hS with ⟨hSF, hSa⟩
    obtain ⟨v, hvp, hvS⟩ := (Finset.mem_filter.mp hSF).2; exact ⟨(v, ⟨S, hSa⟩), hvp, hvS⟩
  let ch : P → V × active := fun p ↦ (hex p).choose
  have hch_p : ∀ p : P, (ch p).1 ∈ p.1 := fun p ↦ (hex p).choose_spec.1
  have hch_S : ∀ p : P, (ch p).1 ∈ ((ch p).2.1 : Set V) := fun p ↦ (hex p).choose_spec.2
  let pSub : V → P := fun v ↦ ⟨partOf hP v, partOf_mem hP v⟩
  let c : V → Option (Fin (dpcpSetCoveringObj G x)) := fun v ↦
    if v = (ch (pSub v)).1 then some (e (ch (pSub v)).2) else none
  refine ⟨c, ?_, ?_, ?_⟩
  · intro u v hadj a hcu hcv
    dsimp only [c] at hcu hcv; split_ifs at hcu with hu; split_ifs at hcv with hv
    have hS_eq := e.injective ((Option.some.inj hcu).trans (Option.some.inj hcv).symm)
    have huS := hch_S (pSub u); rw [← hu] at huS
    have hvS := hch_S (pSub v); rw [← hv, ← hS_eq] at hvS
    exact (mem_indepFinsets_iff.mp (Finset.mem_filter.mp (ch (pSub u)).2.2).1)
      huS hvS (G.ne_of_adj hadj) hadj
  · intro p hp; let p' : P := ⟨p, hp⟩
    have hp_eq : ∀ w ∈ p, pSub w = p' := fun w hw ↦ Subtype.ext (partOf_eq_of_mem hP hp hw)
    refine ⟨(ch p').1, ⟨hch_p p', by simp [c, hp_eq (ch p').1 (hch_p p')]⟩, fun w ⟨hwp, hcw⟩ ↦ ?_⟩
    dsimp only [c] at hcw; rw [hp_eq w hwp] at hcw; split_ifs at hcw with hw; · exact hw
    simp at hcw
  · intro q hq u v huq hvq a b hcu hcv
    by_cases huv : u = v; · subst huv; exact Option.some.inj (hcu.symm.trans hcv)
    have hq2 : 2 ≤ q.ncard := (Set.ncard_pair huv).symm.trans_le (Set.ncard_le_ncard
      (fun w hw ↦ (Set.mem_insert_iff.mp hw).elim (fun h ↦ h ▸ huq)
        fun h ↦ Set.mem_singleton_iff.mp h ▸ hvq) (Set.toFinite q))
    dsimp only [c] at hcu hcv; split_ifs at hcu with hu; split_ifs at hcv with hv
    let F := (indepFinsets G).filter fun S : Finset V ↦ (q ∩ (S : Set V)).Nonempty
    have hle1 : (F ∩ active).card ≤ 1 :=
      (hsum_act F (Finset.filter_subset _ _)).symm.trans_le (hx.2.2.2 q hq hq2)
    have hmem : ∀ w ∈ q, w = (ch (pSub w)).1 → (ch (pSub w)).2.1 ∈ F ∩ active := fun w hwq hw ↦ by
      have hwS := hch_S (pSub w); rw [← hw] at hwS
      exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp (ch (pSub w)).2.2).1, w, hwq, hwS⟩, (ch (pSub w)).2.2⟩
    have hS_eq : (ch (pSub u)).2 = (ch (pSub v)).2 :=
      Subtype.ext (Finset.card_le_one.mp hle1 _ (hmem u huq hu) _ (hmem v hvq hv))
    exact (Option.some.inj hcu).symm.trans ((congrArg e hS_eq).trans (Option.some.inj hcv))
/-- Singleton-trimming from singleton-reduced `DPCP-SCF` to full `DPCP-SCF`. -/
theorem IsDPCPSetCoveringReducedFeasible.exists_setCoveringFeasible_le (hP : Setoid.IsPartition P)
    {x : Finset V → ℕ} (hx : IsDPCPSetCoveringReducedFeasible G P Q x) :
    ∃ x' : Finset V → ℕ, IsDPCPSetCoveringFeasible G P Q x' ∧
      (∀ S, S ∉ nonemptyIndepFinsets G → x' S = 0) ∧
      dpcpSetCoveringObj G x' ≤ dpcpSetCoveringObj G x :=
  (hx.isDoublePartitionColorable hP).exists_setCoveringFeasible
/-- Every feasible solution of `DPCP-SCF` induces a `dpcpSetCoveringObj G x`-coloring. -/
theorem IsDPCPSetCoveringFeasible.isDoublePartitionColorable (hP : Setoid.IsPartition P)
    {x : Finset V → ℕ} (hx : IsDPCPSetCoveringFeasible G P Q x) :
    IsDoublePartitionColorable G P Q (dpcpSetCoveringObj G x) :=
  hx.toReduced.isDoublePartitionColorable hP
/-- Full `DPCP-SCF` and singleton-reduced `DPCP-SCF` have identical `k`-bounded feasibility. -/
theorem exists_isDPCPSetCoveringFeasible_iff_reduced (hP : Setoid.IsPartition P) {k : ℕ} :
    (∃ x, IsDPCPSetCoveringFeasible G P Q x ∧ dpcpSetCoveringObj G x ≤ k) ↔
      (∃ x, IsDPCPSetCoveringReducedFeasible G P Q x ∧ dpcpSetCoveringObj G x ≤ k) :=
  ⟨fun ⟨x, hx, hle⟩ ↦ ⟨x, hx.toReduced, hle⟩, fun ⟨_, hx, hle⟩ ↦
    let ⟨x', hx', _, hle'⟩ := hx.exists_setCoveringFeasible_le hP; ⟨x', hx', hle'.trans hle⟩⟩
/-- `DPCP-SCF` has objective at most `k` iff `(G, P, Q)` is `k`-double-partition colorable. -/
theorem exists_isDPCPSetCoveringFeasible_iff_isDoublePartitionColorable
    (hP : Setoid.IsPartition P) {k : ℕ} :
    (∃ x, IsDPCPSetCoveringFeasible G P Q x ∧ dpcpSetCoveringObj G x ≤ k) ↔
      IsDoublePartitionColorable G P Q k :=
  ⟨fun ⟨_, hx, hle⟩ ↦ (hx.isDoublePartitionColorable hP).mono hle, fun hk ↦
    let ⟨x, hx, _, hle⟩ := hk.exists_setCoveringFeasible; ⟨x, hx, hle⟩⟩
/-- Singleton-reduced `DPCP-SCF` has objective `≤ k` iff `IsDoublePartitionColorable G P Q k`. -/
theorem exists_isDPCPSetCoveringReducedFeasible_iff_isDoublePartitionColorable
    (hP : Setoid.IsPartition P) {k : ℕ} :
    (∃ x, IsDPCPSetCoveringReducedFeasible G P Q x ∧ dpcpSetCoveringObj G x ≤ k) ↔
      IsDoublePartitionColorable G P Q k :=
  (exists_isDPCPSetCoveringFeasible_iff_reduced hP).symm.trans
    (exists_isDPCPSetCoveringFeasible_iff_isDoublePartitionColorable hP)
/-- Minimum `ℕ∞` objective value of `DPCP-SCF` (`⊤` when infeasible). -/
noncomputable def dpcpSetCoveringMinObj (G : SimpleGraph V) (P Q : Set (Set V)) : ℕ∞ :=
  ⨅ (x : Finset V → ℕ) (_ : IsDPCPSetCoveringFeasible G P Q x), (dpcpSetCoveringObj G x : ℕ∞)
/-- Minimum `ℕ∞` objective value of singleton-reduced `DPCP-SCF` (`⊤` when infeasible). -/
noncomputable def dpcpSetCoveringReducedMinObj (G : SimpleGraph V) (P Q : Set (Set V)) : ℕ∞ :=
  ⨅ (x : Finset V → ℕ) (_ : IsDPCPSetCoveringReducedFeasible G P Q x),
    (dpcpSetCoveringObj G x : ℕ∞)
/-- Optimal `ℕ∞` objective value of `DPCP-SCF` equals `doublePartitionChromaticNumber G P Q`. -/
theorem dpcpSetCoveringMinObj_eq_doublePartitionChromaticNumber (hP : Setoid.IsPartition P) :
    dpcpSetCoveringMinObj G P Q = doublePartitionChromaticNumber G P Q :=
  le_antisymm (by
    rw [doublePartitionChromaticNumber_def]; refine le_iInf₂ fun k hk ↦ ?_
    obtain ⟨x, hx, hle⟩ :=
      (exists_isDPCPSetCoveringFeasible_iff_isDoublePartitionColorable hP).mpr hk
    exact iInf₂_le_of_le x hx (Nat.cast_le.mpr hle))
    (le_iInf₂ fun _ hx ↦
      doublePartitionChromaticNumber_le_iff.mpr (hx.isDoublePartitionColorable hP))
/-- Optimal `ℕ∞` objective of singleton-reduced `DPCP-SCF` equals chromatic number. -/
theorem dpcpSetCoveringReducedMinObj_eq_doublePartitionChromaticNumber (hP : Setoid.IsPartition P) :
    dpcpSetCoveringReducedMinObj G P Q = doublePartitionChromaticNumber G P Q :=
  le_antisymm (by
    rw [doublePartitionChromaticNumber_def]; refine le_iInf₂ fun k hk ↦ ?_
    obtain ⟨x, hx, hle⟩ :=
      (exists_isDPCPSetCoveringReducedFeasible_iff_isDoublePartitionColorable hP).mpr hk
    exact iInf₂_le_of_le x hx (Nat.cast_le.mpr hle))
    (le_iInf₂ fun _ hx ↦
      doublePartitionChromaticNumber_le_iff.mpr (hx.isDoublePartitionColorable hP))
end SetCoveringILP

/-! ### 2. Linear Relaxation `LR`, Big-`M` Auxiliary LP `LR^M_ext`, and Phase-I `LR_ext` -/

section LinearRelaxation
variable {V : Type*} [Finite V] {G : SimpleGraph V} {P Q : Set (Set V)}
/-- Feasibility predicate for `LR`, the linear programming relaxation of `DPCP-SCF`. -/
def IsDPCPLRFeasible (G : SimpleGraph V) (P Q : Set (Set V)) (x : Finset V → ℝ) : Prop := by
  classical exact (∀ S, S ∉ indepFinsets G → x S = 0) ∧
    (∀ S ∈ indepFinsets G, 0 ≤ x S ∧ x S ≤ 1) ∧
    (∀ p ∈ P,
      1 ≤ ∑ S ∈ (indepFinsets G).filter (fun S : Finset V ↦ (p ∩ (S : Set V)).Nonempty), x S) ∧
    (∀ q ∈ Q,
      ∑ S ∈ (indepFinsets G).filter (fun S : Finset V ↦ (q ∩ (S : Set V)).Nonempty), x S ≤ 1)
/-- Objective function `\sum_{S \in \mathscr{S}(G)} x_S` of the linear relaxation `LR`. -/
noncomputable def dpcpLRObj (G : SimpleGraph V) (x : Finset V → ℝ) : ℝ := ∑ S ∈ indepFinsets G, x S
/-- Every integral feasible solution of `DPCP-SCF` casts to a feasible solution of `LR`. -/
theorem IsDPCPSetCoveringFeasible.isDPCPLRFeasible {x : Finset V → ℕ}
    (hx : IsDPCPSetCoveringFeasible G P Q x) : IsDPCPLRFeasible G P Q (fun S ↦ (x S : ℝ)) := by
  refine ⟨fun S hS ↦ by simp [hx.1 S hS], fun S hS ↦ ⟨Nat.cast_nonneg _, ?_⟩,
    fun p hp ↦ ?_, fun q hq ↦ ?_⟩
  · simpa using (Nat.cast_le (α := ℝ)).mpr (hx.2.1 S hS)
  · rw [← Nat.cast_sum (R := ℝ)]; exact Nat.one_le_cast.mpr (hx.2.2.1 p hp)
  · rw [← Nat.cast_sum (R := ℝ)]; simpa using (Nat.cast_le (α := ℝ)).mpr (hx.2.2.2 q hq)
/-- Feasibility predicate for the auxiliary linear program `LR^M_ext` (and `LR_ext`). -/
def IsDPCPLRExtFeasible (G : SimpleGraph V) (P Q : Set (Set V))
    (x : Finset V → ℝ) (t : ℝ) : Prop := by
  classical exact (∀ S, S ∉ indepFinsets G → x S = 0) ∧
    (∀ S ∈ indepFinsets G, 0 ≤ x S ∧ x S ≤ 1) ∧ (0 ≤ t ∧ t ≤ 1) ∧
    (∀ p ∈ P, 1 ≤ (∑ S ∈ (indepFinsets G).filter
      (fun S : Finset V ↦ (p ∩ (S : Set V)).Nonempty), x S) + t) ∧
    (∀ q ∈ Q,
      ∑ S ∈ (indepFinsets G).filter (fun S : Finset V ↦ (q ∩ (S : Set V)).Nonempty), x S ≤ 1)
/-- Objective function `\sum_{S \in \mathscr{S}(G)} x_S + M t` of `LR^M_ext`. -/
noncomputable def dpcpLRExtObj (G : SimpleGraph V) (M : ℝ) (x : Finset V → ℝ) (t : ℝ) : ℝ :=
  dpcpLRObj G x + M * t
/-- The trivial assignment `(0, 1)` is always feasible for `LR^M_ext` and `LR_ext`. -/
theorem isDPCPLRExtFeasible_zero_one : IsDPCPLRExtFeasible G P Q (fun _ ↦ 0) 1 :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
/-- Setting `t = 0` in `IsDPCPLRExtFeasible` recovers `IsDPCPLRFeasible`. -/
@[simp, grind =] theorem isDPCPLRExtFeasible_zero_iff {x : Finset V → ℝ} :
    IsDPCPLRExtFeasible G P Q x 0 ↔ IsDPCPLRFeasible G P Q x := by
  simp [IsDPCPLRExtFeasible, IsDPCPLRFeasible, zero_le_one]
/-- `LR` is feasible if and only if `LR_ext` admits a feasible solution with `t = 0`. -/
theorem exists_isDPCPLRFeasible_iff_ext_zero :
    (∃ x, IsDPCPLRFeasible G P Q x) ↔ ∃ x, IsDPCPLRExtFeasible G P Q x 0 :=
  exists_congr fun _ ↦ isDPCPLRExtFeasible_zero_iff.symm
private noncomputable def stabMeeting (G : SimpleGraph V) (s : Set V) : Finset (Finset V) := by
  classical exact (indepFinsets G).filter fun S : Finset V ↦ (s ∩ (S : Set V)).Nonempty
private lemma mem_stabMeeting_iff {s : Set V} {S : Finset V} :
    S ∈ stabMeeting G s ↔ S ∈ indepFinsets G ∧ (s ∩ (S : Set V)).Nonempty := by
  classical simp [stabMeeting]
private lemma dpcpLRObj_eq_sum_nonempty {x : Finset V → ℝ} (hx0 : x ∅ = 0) :
    dpcpLRObj G x = ∑ S ∈ nonemptyIndepFinsets G, x S := by
  classical
  change ∑ S ∈ indepFinsets G, x S = ∑ S ∈ (indepFinsets G).filter Finset.Nonempty, x S
  rw [← Finset.sum_filter_add_sum_filter_not (indepFinsets G) Finset.Nonempty x]
  have hzero : ∑ S ∈ (indepFinsets G).filter (fun S ↦ ¬ S.Nonempty), x S = 0 :=
    Finset.sum_eq_zero fun S hS ↦ by
      rw [Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hS).2, hx0]
  linarith
private lemma dpcpLRObj_le_ncard_of_forall_sum_le_one {R : Set (Set V)} (hR : Setoid.IsPartition R)
    {x : Finset V → ℝ} (hnn : ∀ S ∈ indepFinsets G, 0 ≤ x S) (hx0 : x ∅ = 0)
    (hbound : ∀ r ∈ R, ∑ S ∈ stabMeeting G r, x S ≤ 1) : dpcpLRObj G x ≤ (R.ncard : ℝ) := by
  classical
  let Rfin : Finset (Set V) := (finite_of_isPartition hR).toFinset
  rw [dpcpLRObj_eq_sum_nonempty hx0,
    show (R.ncard : ℝ) = Rfin.card by rw [← Set.ncard_coe_finset Rfin, Set.Finite.coe_toFinset]]
  have hpt : ∀ S ∈ nonemptyIndepFinsets G,
      x S ≤ ∑ r ∈ Rfin, if (r ∩ (S : Set V)).Nonempty then x S else 0 := fun S hS ↦ by
    obtain ⟨v, hvS⟩ := (mem_nonemptyIndepFinsets_iff.mp hS).2
    let g : Set V → ℝ := fun r ↦ if (r ∩ (S : Set V)).Nonempty then x S else 0
    have hr_mem : partOf hR v ∈ Rfin := (Set.Finite.mem_toFinset _).mpr (partOf_mem hR v)
    have hr_ne : (partOf hR v ∩ (S : Set V)).Nonempty := ⟨v, mem_partOf hR v, hvS⟩
    refine (show x S ≤ g (partOf hR v) by simp [g, hr_ne]).trans
      (Finset.single_le_sum (f := g) (fun r _ ↦ ?_) hr_mem)
    dsimp only [g]; split_ifs; · exact hnn S (nonemptyIndepFinsets_subset hS)
    exact le_rfl
  calc
    ∑ S ∈ nonemptyIndepFinsets G, x S
      ≤ ∑ S ∈ nonemptyIndepFinsets G,
          ∑ r ∈ Rfin, if (r ∩ (S : Set V)).Nonempty then x S else 0 := Finset.sum_le_sum hpt
    _ = ∑ r ∈ Rfin, ∑ S ∈ stabMeeting G r, x S := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.sum_filter]; congr 1; ext S
      simp only [Finset.mem_filter, mem_nonemptyIndepFinsets_iff, mem_stabMeeting_iff,
        mem_indepFinsets_iff]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, w, hw1, hw2⟩ ↦ ⟨⟨h1, w, hw2⟩, w, hw1, hw2⟩⟩
    _ ≤ ∑ _ ∈ Rfin, (1 : ℝ) :=
      Finset.sum_le_sum fun r hr ↦ hbound r ((Set.Finite.mem_toFinset _).mp hr)
    _ = (Rfin.card : ℝ) := by simp
private noncomputable def dropPart (p : Set V) (U : Finset V) : Finset V := by
  classical exact U.filter (· ∉ p)
omit [Finite V] in
private lemma coe_dropPart (p : Set V) (U : Finset V) :
    ((dropPart p U : Finset V) : Set V) = (U : Set V) \ p := by classical ext v; simp [dropPart]
private noncomputable def trimPart (G : SimpleGraph V) (p : Set V) (y : Finset V → ℝ)
    (T : Finset V) : ℝ := by
  classical exact let C : ℝ := ∑ S ∈ stabMeeting G p, y S
    if T ∈ nonemptyIndepFinsets G then
      if (p ∩ (T : Set V)).Nonempty then (1 / C) * y T
      else y T + (1 - 1 / C) * ∑ U ∈ (stabMeeting G p).filter (fun U ↦ dropPart p U = T), y U
    else 0
private lemma sum_stabMeeting_trimPart (p s : Set V) {y : Finset V → ℝ} : by
    classical exact let C := ∑ S ∈ stabMeeting G p, y S
      ∑ T ∈ stabMeeting G s, trimPart G p y T = (∑ U ∈ stabMeeting G s, y U) - (1 - 1 / C) *
        ((∑ U ∈ (stabMeeting G s).filter (fun U : Finset V ↦ (p ∩ (U : Set V)).Nonempty), y U) -
          ∑ U ∈ (stabMeeting G p).filter (fun U : Finset V ↦ ((s \ p) ∩ (U : Set V)).Nonempty),
            y U) := by
  classical
  intro C
  let A₁ := (stabMeeting G s).filter fun T : Finset V ↦ (p ∩ (T : Set V)).Nonempty
  let A₂ := (stabMeeting G s).filter fun T : Finset V ↦ ¬ (p ∩ (T : Set V)).Nonempty
  have hne : ∀ T ∈ stabMeeting G s, T ∈ nonemptyIndepFinsets G := fun T hT ↦ by
    rcases mem_stabMeeting_iff.mp hT with ⟨hind, w, _, hwT⟩
    exact mem_nonemptyIndepFinsets_iff.mpr ⟨mem_indepFinsets_iff.mp hind, w, hwT⟩
  rw [← Finset.sum_filter_add_sum_filter_not (stabMeeting G s)
    (fun T : Finset V ↦ (p ∩ (T : Set V)).Nonempty) (trimPart G p y)]
  have hsum₁ : ∑ T ∈ A₁, trimPart G p y T = (1 / C) * ∑ U ∈ A₁, y U := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T hT ↦ ?_
    rcases Finset.mem_filter.mp hT with ⟨hTs, hTp⟩; simp [trimPart, C, hne T hTs, hTp]
  have hsum₂ : ∑ T ∈ A₂, trimPart G p y T = (∑ U ∈ A₂, y U) + (1 - 1 / C) *
      ∑ U ∈ (stabMeeting G p).filter (fun U : Finset V ↦ ((s \ p) ∩ (U : Set V)).Nonempty),
        y U := by
    have hpt : ∀ T ∈ A₂, trimPart G p y T =
        y T + (1 - 1 / C) * ∑ U ∈ (stabMeeting G p).filter (fun U ↦ dropPart p U = T), y U := by
      intro T hT; rcases Finset.mem_filter.mp hT with ⟨hTs, hTp⟩
      simp [trimPart, C, hne T hTs, hTp]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum]; congr 2
    let src := (stabMeeting G p).filter fun U : Finset V ↦ ((s \ p) ∩ (U : Set V)).Nonempty
    have hmaps : ∀ U ∈ src, dropPart p U ∈ A₂ := fun U hU ↦ by
      rcases Finset.mem_filter.mp hU with ⟨hUp, w, ⟨hws, hwnp⟩, hwU⟩
      refine Finset.mem_filter.mpr ⟨mem_stabMeeting_iff.mpr ⟨subset_mem_indepFinsets
        (mem_stabMeeting_iff.mp hUp).1 (Finset.filter_subset _ _), ?_⟩, ?_⟩
      · rw [coe_dropPart]; exact ⟨w, hws, hwU, hwnp⟩
      · rw [coe_dropPart]; rintro ⟨z, hzp, _, hzn⟩; exact hzn hzp
    rw [← Finset.sum_fiberwise_of_maps_to hmaps y]; refine Finset.sum_congr rfl fun T hT ↦ ?_
    congr 1; ext U; simp only [src, Finset.mem_filter]
    refine ⟨fun ⟨hUp, hUT⟩ ↦ ⟨⟨hUp, ?_⟩, hUT⟩, fun ⟨⟨hUp, _⟩, hUT⟩ ↦ ⟨hUp, hUT⟩⟩
    obtain ⟨w, hws, hwT⟩ := (mem_stabMeeting_iff.mp (Finset.mem_filter.mp hT).1).2
    have hwnp : w ∉ p := fun hwp ↦ (Finset.mem_filter.mp hT).2 ⟨w, hwp, hwT⟩
    rw [← hUT, coe_dropPart] at hwT; exact ⟨w, ⟨hws, hwnp⟩, hwT.1⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not (stabMeeting G s)
    (fun U : Finset V ↦ (p ∩ (U : Set V)).Nonempty) y
  dsimp only [A₁, A₂] at hsum₁ hsum₂; rw [hsum₁, hsum₂, ← hsplit]; ring
private lemma trimPart_preserves (hP : Setoid.IsPartition P) (hQ : Setoid.IsPartition Q)
    {p : Set V} (hp : p ∈ P) {y : Finset V → ℝ} (hy : IsDPCPLRFeasible G P Q y) (hy0 : y ∅ = 0) :
    IsDPCPLRFeasible G P Q (trimPart G p y) ∧ trimPart G p y ∅ = 0 ∧
      dpcpLRObj G (trimPart G p y) ≤ dpcpLRObj G y ∧ ∑ T ∈ stabMeeting G p, trimPart G p y T = 1 ∧
      ∀ p' ∈ P, p' ≠ p →
        ∑ T ∈ stabMeeting G p', trimPart G p y T = ∑ U ∈ stabMeeting G p', y U := by
  classical
  let C : ℝ := ∑ S ∈ stabMeeting G p, y S
  have hC1 : 1 ≤ C := hy.2.2.1 p hp
  have hC_pos : 0 < C := zero_lt_one.trans_le hC1
  have h1α_nn : 0 ≤ 1 - 1 / C := sub_nonneg.mpr (div_le_one_of_le₀ hC1 hC_pos.le)
  have htrim0 : trimPart G p y ∅ = 0 := by simp [trimPart]
  have htrim_out : ∀ T, T ∉ indepFinsets G → trimPart G p y T = 0 := fun T hT ↦ by
    have hne : T ∉ nonemptyIndepFinsets G := fun hm ↦ hT (nonemptyIndepFinsets_subset hm)
    simp [trimPart, hne]
  have htrim_nn : ∀ T ∈ indepFinsets G, 0 ≤ trimPart G p y T := fun T hT ↦ by
    dsimp only [trimPart]; split_ifs
    · exact mul_nonneg (by positivity) (hy.2.1 T hT).1
    · exact add_nonneg (hy.2.1 T hT).1 (mul_nonneg h1α_nn (Finset.sum_nonneg fun U hU ↦
        (hy.2.1 U (mem_stabMeeting_iff.mp (Finset.mem_filter.mp hU).1).1).1))
    · exact le_rfl
  have hsum_le : ∀ s : Set V,
      ∑ T ∈ stabMeeting G s, trimPart G p y T ≤ ∑ U ∈ stabMeeting G s, y U := fun s ↦ by
    rw [sum_stabMeeting_trimPart p s]
    have hsub : ((stabMeeting G p).filter fun U : Finset V ↦ ((s \ p) ∩ (U : Set V)).Nonempty) ⊆
        (stabMeeting G s).filter fun U : Finset V ↦ (p ∩ (U : Set V)).Nonempty := fun U hU ↦ by
      rcases Finset.mem_filter.mp hU with ⟨hUp, w, ⟨hws, _⟩, hwU⟩
      exact Finset.mem_filter.mpr ⟨mem_stabMeeting_iff.mpr
        ⟨(mem_stabMeeting_iff.mp hUp).1, w, hws, hwU⟩, (mem_stabMeeting_iff.mp hUp).2⟩
    have hprod_nn := mul_nonneg h1α_nn (sub_nonneg.mpr
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun U hU _ ↦
        (hy.2.1 U (mem_stabMeeting_iff.mp (Finset.mem_filter.mp hU).1).1).1))
    linarith
  have h4b : ∀ q ∈ Q, ∑ T ∈ stabMeeting G q, trimPart G p y T ≤ 1 :=
    fun q hq ↦ (hsum_le q).trans (hy.2.2.2 q hq)
  have htrim_le1 : ∀ T ∈ indepFinsets G, trimPart G p y T ≤ 1 := fun T hT ↦ by
    by_cases hne : T.Nonempty
    · obtain ⟨v, hvT⟩ := hne
      exact (Finset.single_le_sum (fun S hS ↦ htrim_nn S (mem_stabMeeting_iff.mp hS).1)
        (mem_stabMeeting_iff.mpr ⟨hT, v, mem_partOf hQ v, hvT⟩)).trans (h4b _ (partOf_mem hQ v))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, htrim0]; exact zero_le_one
  have hp_eq1 : ∑ T ∈ stabMeeting G p, trimPart G p y T = 1 := by
    rw [sum_stabMeeting_trimPart p p,
      show ((stabMeeting G p).filter fun U : Finset V ↦ (p ∩ (U : Set V)).Nonempty) =
        stabMeeting G p by ext U; simp [mem_stabMeeting_iff],
      show ((stabMeeting G p).filter fun U : Finset V ↦ ((p \ p) ∩ (U : Set V)).Nonempty) = ∅ by
        ext U; simp, Finset.sum_empty, sub_zero]
    change C - (1 - 1 / C) * C = 1
    have hmul : (1 / C) * C = 1 := one_div_mul_cancel hC_pos.ne'; linarith
  have hp_other : ∀ p' ∈ P, p' ≠ p →
      ∑ T ∈ stabMeeting G p', trimPart G p y T = ∑ U ∈ stabMeeting G p', y U := by
    intro p' hp' hne_p
    have hsdiff : p' \ p = p' := (hP.pairwiseDisjoint hp' hp hne_p).sdiff_eq_left
    rw [sum_stabMeeting_trimPart p p', hsdiff,
      show ((stabMeeting G p).filter fun U : Finset V ↦ (p' ∩ (U : Set V)).Nonempty) =
        ((stabMeeting G p').filter fun U : Finset V ↦ (p ∩ (U : Set V)).Nonempty) by
        ext U; simp only [Finset.mem_filter, mem_stabMeeting_iff]; tauto,
      sub_self, mul_zero, sub_zero]
  have h4a : ∀ p' ∈ P, 1 ≤ ∑ T ∈ stabMeeting G p', trimPart G p y T := fun p' hp' ↦ by
    by_cases heq : p' = p; · rw [heq, hp_eq1]
    rw [hp_other p' hp' heq]; exact hy.2.2.1 p' hp'
  have hobj_le : dpcpLRObj G (trimPart G p y) ≤ dpcpLRObj G y := by
    rw [dpcpLRObj_eq_sum_nonempty htrim0, dpcpLRObj_eq_sum_nonempty hy0,
      show nonemptyIndepFinsets G = stabMeeting G Set.univ by
        ext S; simp [mem_stabMeeting_iff, Finset.Nonempty]]
    exact hsum_le Set.univ
  exact ⟨⟨htrim_out, fun T hT ↦ ⟨htrim_nn T hT, htrim_le1 T hT⟩, h4a, h4b⟩,
    htrim0, hobj_le, hp_eq1, hp_other⟩
/-- LP trimming upper bound: every feasible solution `x` of `LR` can be trimmed to a feasible
solution `x'` of `LR` satisfying `dpcpLRObj G x' ≤ dpcpLRObj G x` and `≤ min P.ncard Q.ncard`. -/
theorem exists_isDPCPLRFeasible_obj_le_min (hP : Setoid.IsPartition P) (hQ : Setoid.IsPartition Q)
    {x : Finset V → ℝ} (hx : IsDPCPLRFeasible G P Q x) :
    ∃ x' : Finset V → ℝ, IsDPCPLRFeasible G P Q x' ∧
      dpcpLRObj G x' ≤ dpcpLRObj G x ∧ dpcpLRObj G x' ≤ (min P.ncard Q.ncard : ℝ) := by
  classical
  let x₀ : Finset V → ℝ := fun S ↦ if S = ∅ then 0 else x S
  have hsum_x₀ : ∀ s : Set V, ∑ S ∈ stabMeeting G s, x₀ S = ∑ S ∈ stabMeeting G s, x S :=
    fun s ↦ Finset.sum_congr rfl fun S hS ↦ by
      obtain ⟨w, _, hwS⟩ := (mem_stabMeeting_iff.mp hS).2
      simp [x₀, Finset.nonempty_iff_ne_empty.mp ⟨w, hwS⟩]
  have hx₀ : IsDPCPLRFeasible G P Q x₀ := by
    refine ⟨fun S hS ↦ by by_cases h : S = ∅ <;> simp [x₀, h, hx.1 S hS], fun S hS ↦ ?_,
      fun p hp ↦ (hsum_x₀ p).symm ▸ hx.2.2.1 p hp, fun q hq ↦ (hsum_x₀ q).symm ▸ hx.2.2.2 q hq⟩
    by_cases h : S = ∅; · simp [x₀, h, zero_le_one]
    simpa [x₀, h] using hx.2.1 S hS
  have hx₀_le : dpcpLRObj G x₀ ≤ dpcpLRObj G x := Finset.sum_le_sum fun S _ ↦ by
    by_cases h : S = ∅; · subst h; simp [x₀, (hx.2.1 ∅ empty_mem_indepFinsets).1]
    simp [x₀, h]
  let Pfin : Finset (Set V) := (finite_of_isPartition hP).toFinset
  have hind : ∀ B : Finset (Set V), (↑B : Set (Set V)) ⊆ P →
      ∃ y : Finset V → ℝ, IsDPCPLRFeasible G P Q y ∧ y ∅ = 0 ∧
        dpcpLRObj G y ≤ dpcpLRObj G x ∧ ∀ p ∈ B, ∑ S ∈ stabMeeting G p, y S = 1 := by
    intro B; induction B using Finset.induction_on with
    | empty =>
      exact fun _ ↦ ⟨x₀, hx₀, by simp [x₀], hx₀_le, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    | @insert p B hpB ih =>
      intro hsub
      have hBP : (↑B : Set (Set V)) ⊆ P :=
        (Finset.coe_subset.mpr (Finset.subset_insert p B)).trans hsub
      obtain ⟨y, hy, hy0, hyle, hyB⟩ := ih hBP
      obtain ⟨hy', hy'0, hobj, hp1, hp_other⟩ :=
        trimPart_preserves hP hQ (hsub (Finset.mem_insert_self p B)) hy hy0
      refine ⟨trimPart G p y, hy', hy'0, hobj.trans hyle, fun p' hp' ↦ ?_⟩
      rcases Finset.mem_insert.mp hp' with rfl | hp'B; · exact hp1
      rw [hp_other p' (hBP hp'B) (fun heq ↦ hpB (heq ▸ hp'B)), hyB p' hp'B]
  obtain ⟨x', hx', hx'0, hx'le, hx'P⟩ := hind Pfin (by simp [Pfin])
  exact ⟨x', hx', hx'le, le_min
    (dpcpLRObj_le_ncard_of_forall_sum_le_one hP (fun S hS ↦ (hx'.2.1 S hS).1) hx'0
      fun p hp ↦ (hx'P p ((Set.Finite.mem_toFinset _).mpr hp)).le)
    (dpcpLRObj_le_ncard_of_forall_sum_le_one hQ (fun S hS ↦ (hx'.2.1 S hS).1) hx'0 hx'.2.2.2)⟩
/-- An optimal solution `(xStar, 0)` of `LR^M_ext` with `tStar = 0` is optimal for `LR`. -/
theorem isDPCPLROptimal_of_t_eq_zero {M : ℝ} {xStar : Finset V → ℝ}
    (hfeas : IsDPCPLRExtFeasible G P Q xStar 0)
    (hopt : ∀ x t, IsDPCPLRExtFeasible G P Q x t →
      dpcpLRExtObj G M xStar 0 ≤ dpcpLRExtObj G M x t) :
    IsDPCPLRFeasible G P Q xStar ∧
      ∀ x, IsDPCPLRFeasible G P Q x → dpcpLRObj G xStar ≤ dpcpLRObj G x :=
  ⟨isDPCPLRExtFeasible_zero_iff.mp hfeas, fun x hx ↦ by
    simpa [dpcpLRExtObj] using hopt x 0 (isDPCPLRExtFeasible_zero_iff.mpr hx)⟩
/-- If the minimum objective of `LR^M_ext` exceeds `min P.ncard Q.ncard`, `LR` is infeasible. -/
theorem not_exists_isDPCPLRFeasible_of_extObj_gt_min (hP : Setoid.IsPartition P)
    (hQ : Setoid.IsPartition Q) {M : ℝ} {xStar : Finset V → ℝ} {tStar : ℝ}
    (hopt : ∀ x t, IsDPCPLRExtFeasible G P Q x t →
      dpcpLRExtObj G M xStar tStar ≤ dpcpLRExtObj G M x t)
    (hgt : (min P.ncard Q.ncard : ℝ) < dpcpLRExtObj G M xStar tStar) :
    ¬ ∃ x, IsDPCPLRFeasible G P Q x := by
  rintro ⟨x, hx⟩; obtain ⟨x', hx', -, hle_min⟩ := exists_isDPCPLRFeasible_obj_le_min hP hQ hx
  have hle_opt := hopt x' 0 (isDPCPLRExtFeasible_zero_iff.mpr hx')
  simp only [dpcpLRExtObj, mul_zero, add_zero] at hle_opt hgt; linarith
private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
omit [Finite V] in
private lemma continuous_eval (S : Finset V) :
    Continuous fun xt : (Finset V → ℝ) × ℝ ↦ xt.1 S :=
  (continuous_apply S).comp (continuous_fst : Continuous (Prod.fst : (Finset V → ℝ) × ℝ → _))
private lemma isCompact_lrExtFeasibleSet :
    IsCompact {xt : (Finset V → ℝ) × ℝ | IsDPCPLRExtFeasible G P Q xt.1 xt.2} := by
  classical
  refine ((isCompact_univ_pi fun _ : Finset V ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    isCompact_Icc).of_isClosed_subset ?_ fun xt hxt ↦ ⟨fun S _ ↦ ?_, hxt.2.2.1⟩
  · simp only [IsDPCPLRExtFeasible, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun S ↦ isClosed_iInter fun _ ↦
        isClosed_eq (continuous_eval S) continuous_const).inter <|
      (isClosed_iInter fun S ↦ isClosed_iInter fun _ ↦
        isClosed_Icc.preimage (continuous_eval S)).inter <|
      (isClosed_Icc.preimage continuous_snd).inter <|
      (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_le continuous_const
        ((continuous_sum_finset _ fun S _ ↦ continuous_eval S).add continuous_snd)).inter <|
      isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_le
        (continuous_sum_finset _ fun S _ ↦ continuous_eval S) continuous_const
  · by_cases hS : S ∈ indepFinsets G; · exact hxt.2.1 S hS
    rw [hxt.1 S hS]; exact ⟨le_rfl, zero_le_one⟩
/-- For every `M : ℝ`, `LR^M_ext` attains its minimum on its compact feasible region. -/
theorem exists_isDPCPLRExtOptimal (M : ℝ) :
    ∃ (xStar : Finset V → ℝ) (tStar : ℝ), IsDPCPLRExtFeasible G P Q xStar tStar ∧
      ∀ x t, IsDPCPLRExtFeasible G P Q x t →
        dpcpLRExtObj G M xStar tStar ≤ dpcpLRExtObj G M x t := by
  have hcont : Continuous fun xt : (Finset V → ℝ) × ℝ ↦ dpcpLRExtObj G M xt.1 xt.2 :=
    (continuous_sum_finset _ fun S _ ↦ continuous_eval S).add (continuous_const.mul continuous_snd)
  obtain ⟨⟨xStar, tStar⟩, hfeas, hmin⟩ :=
    (isCompact_lrExtFeasibleSet (G := G) (P := P) (Q := Q)).exists_isMinOn
      ⟨(fun _ ↦ 0, 1), isDPCPLRExtFeasible_zero_one⟩ hcont.continuousOn
  exact ⟨xStar, tStar, hfeas, fun x t hxt ↦ hmin (a := (x, t)) hxt⟩
/-- Phase-I LP `LR_ext`: attains minimum `tMin`, with `tMin = 0 ↔ ∃ x, IsDPCPLRFeasible G P Q x`. -/
theorem exists_isDPCPLRExtMinT :
    ∃ (xMin : Finset V → ℝ) (tMin : ℝ), IsDPCPLRExtFeasible G P Q xMin tMin ∧
      (∀ x t, IsDPCPLRExtFeasible G P Q x t → tMin ≤ t) ∧
      (tMin = 0 ↔ ∃ x, IsDPCPLRFeasible G P Q x) := by
  obtain ⟨⟨xMin, tMin⟩, hfeas, hmin⟩ :=
    (isCompact_lrExtFeasibleSet (G := G) (P := P) (Q := Q)).exists_isMinOn
      ⟨(fun _ ↦ 0, 1), isDPCPLRExtFeasible_zero_one⟩ continuous_snd.continuousOn
  have hle_t : ∀ x t, IsDPCPLRExtFeasible G P Q x t → tMin ≤ t :=
    fun x t hxt ↦ hmin (a := (x, t)) hxt
  exact ⟨xMin, tMin, hfeas, hle_t,
    ⟨fun ht0 ↦ ⟨xMin, isDPCPLRExtFeasible_zero_iff.mp (ht0 ▸ hfeas)⟩,
     fun ⟨x, hx⟩ ↦ le_antisymm (hle_t x 0 (isDPCPLRExtFeasible_zero_iff.mpr hx)) hfeas.2.2.1.1⟩⟩
/-- Big-`M` threshold `M₀` forcing `0 < t` and `min P.ncard Q.ncard < dpcpLRExtObj G M x t`
whenever `LR` is infeasible and `M ≥ M₀`. -/
theorem exists_bigM_threshold_of_infeasible (hinf : ¬ ∃ x, IsDPCPLRFeasible G P Q x) :
    ∃ M₀ : ℝ, ∀ M ≥ M₀, ∀ x t, IsDPCPLRExtFeasible G P Q x t →
      0 < t ∧ (min P.ncard Q.ncard : ℝ) < dpcpLRExtObj G M x t := by
  obtain ⟨_, tMin, hfeasMin, hleMin, ht0_iff⟩ := exists_isDPCPLRExtMinT (G := G) (P := P) (Q := Q)
  have htMin_pos : 0 < tMin :=
    lt_of_le_of_ne hfeasMin.2.2.1.1 (fun h0 ↦ hinf (ht0_iff.mp h0.symm))
  refine ⟨((min P.ncard Q.ncard : ℝ) + 1) / tMin, fun M hM x t hxt ↦ ?_⟩
  have ht_ge : tMin ≤ t := hleMin x t hxt
  have hx_nn : 0 ≤ dpcpLRObj G x := Finset.sum_nonneg fun S hS ↦ (hxt.2.1 S hS).1
  have hMt : (min P.ncard Q.ncard : ℝ) + 1 ≤ M * t :=
    (div_mul_cancel₀ ((min P.ncard Q.ncard : ℝ) + 1) htMin_pos.ne').symm.trans_le
      (mul_le_mul hM ht_ge htMin_pos.le ((by positivity :
        0 ≤ ((min P.ncard Q.ncard : ℝ) + 1) / tMin).trans hM))
  exact ⟨htMin_pos.trans_le ht_ge, by rw [dpcpLRExtObj]; linarith⟩
end LinearRelaxation

/-! ### 3. Equivalence with Extended Set-Covering Formulations for PCP and LCP -/

section ExtendedFormulations
/-- Set-covering ILP feasibility predicate `ILP^E` for an instance `(G, P)` of PCP. -/
def IsPCPSetCoveringFeasible {V : Type*} [Finite V] (G : SimpleGraph V) (P : Set (Set V))
    (x : Finset V → ℕ) : Prop := by
  classical exact (∀ S, S ∉ indepFinsets G → x S = 0) ∧ (∀ S ∈ indepFinsets G, x S ≤ 1) ∧
    (∀ p ∈ P,
      1 ≤ ∑ S ∈ (indepFinsets G).filter (fun S : Finset V ↦ (p ∩ (S : Set V)).Nonempty), x S)
/-- Singleton-reduced `DPCP-SCF` on `(G, P, singletonPartition V)` equals `ILP^E`. -/
@[simp, grind =] theorem isDPCPSetCoveringReducedFeasible_singletonPartition_iff
    {V : Type*} [Finite V] {G : SimpleGraph V} {P : Set (Set V)} {x : Finset V → ℕ} :
    IsDPCPSetCoveringReducedFeasible G P (singletonPartition V) x ↔
      IsPCPSetCoveringFeasible G P x := by
  refine ⟨fun ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3, ?_⟩⟩
  intro q hq hq2; obtain ⟨v, rfl⟩ := mem_singletonPartition_iff.mp hq
  rw [Set.ncard_singleton] at hq2; omega
/-- Indistinguishability multiplicity `m(k)` of color `k : C` in an LCP instance `(G, L)`. -/
noncomputable def wlcpMultiplicity {V C : Type*} (L : V → Set C) (k : C) : ℕ :=
  {k' : C | {v : V | k' ∈ L v} = {v : V | k ∈ L v}}.ncard
/-- When `(G, L)` has no indistinguishable colors, every color has multiplicity `m(k) = 1`. -/
theorem wlcpMultiplicity_eq_one_of_injective {V C : Type*} {L : V → Set C}
    (hinj : Function.Injective fun k : C ↦ {v : V | k ∈ L v}) (k : C) :
    wlcpMultiplicity L k = 1 := by
  rw [wlcpMultiplicity, show {k' : C | {v : V | k' ∈ L v} = {v : V | k ∈ L v}} = {k} from
    Set.ext fun _ ↦ ⟨fun h ↦ hinj h, fun h ↦ h ▸ rfl⟩, Set.ncard_singleton]
/-- Decision variable index type `X = {(S, k) : k ∈ C, S ≠ ∅, S ∈ \mathscr{S}(G[V^k])}`. -/
abbrev WLCPVar {V C : Type*} (G : SimpleGraph V) (L : V → Set C) : Type _ :=
  {sk : Finset V × C //
    sk.1.Nonempty ∧ (↑sk.1 : Set V) ⊆ {v : V | sk.2 ∈ L v} ∧ G.IsIndepSet (↑sk.1 : Set V)}
/-- Feasibility predicate of `WLCP-SC` on `WLCPVar G L` with multiplicity `wlcpMultiplicity`. -/
def IsWLCPSetCoveringFeasible {V C : Type*} [Finite V] [Finite C]
    (G : SimpleGraph V) (L : V → Set C) (y : WLCPVar G L → ℕ) : Prop := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite C
  exact (∀ sk : WLCPVar G L, y sk ≤ 1) ∧
    (∀ v : V, 1 ≤ ∑ sk ∈ Finset.univ.filter (fun sk : WLCPVar G L ↦ v ∈ sk.1.1), y sk) ∧
    (∀ k : C, ∑ sk ∈ Finset.univ.filter (fun sk : WLCPVar G L ↦ sk.1.2 = k), y sk ≤
      wlcpMultiplicity L k)
/-- Unit-weight objective function `\sum_{(S, k) \in X} y_{S, k}` of `WLCP-SC`. -/
noncomputable def wlcpSetCoveringObj {V C : Type*} [Finite V] [Finite C]
    (G : SimpleGraph V) (L : V → Set C) (y : WLCPVar G L → ℕ) : ℕ := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite C
  exact ∑ sk : WLCPVar G L, y sk
/-- Image of `(S, k) : WLCPVar G L` as a nonempty stable finset `{(v, k) | v ∈ S}`. -/
def wlcpVarImage {V C : Type*} (G : SimpleGraph V) (L : V → Set C) (sk : WLCPVar G L) :
    {S : Finset (LCPVert L) //
      S.Nonempty ∧ (lcpGraph G L).IsIndepSet (S : Set (LCPVert L))} :=
  ⟨sk.1.1.attach.map ⟨fun v ↦ ⟨(v.1, sk.1.2), sk.2.2.1 (Finset.mem_coe.mpr v.2)⟩,
    fun _ _ h ↦ Subtype.ext (Prod.mk.inj (Subtype.ext_iff.mp h)).1⟩,
   by obtain ⟨v, hv⟩ := sk.2.1; exact ⟨⟨(v, sk.1.2), sk.2.2.1 (Finset.mem_coe.mpr hv)⟩,
     Finset.mem_map.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩⟩,
   fun x hx y hy hne hadj ↦ by
     rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨u, -, rfl⟩
     rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨v, -, rfl⟩
     exact hadj.elim
       (fun hV ↦ sk.2.2.2 (Finset.mem_coe.mpr u.2) (Finset.mem_coe.mpr v.2)
         (fun huv ↦ hne (Subtype.ext (Prod.ext huv rfl))) hV)
       fun hC ↦ hC rfl⟩
private lemma mem_wlcpVarImage_iff {V C : Type*} {G : SimpleGraph V} {L : V → Set C}
    {sk : WLCPVar G L} {z : LCPVert L} :
    z ∈ (wlcpVarImage G L sk).1 ↔ z.1.1 ∈ sk.1.1 ∧ z.1.2 = sk.1.2 :=
  ⟨fun hz ↦ by rcases Finset.mem_map.mp hz with ⟨u, -, rfl⟩; exact ⟨u.2, rfl⟩,
   fun ⟨hv, hk⟩ ↦ Finset.mem_map.mpr ⟨⟨z.1.1, hv⟩, Finset.mem_attach _ _,
     Subtype.ext (Prod.ext rfl hk.symm)⟩⟩
/-- Bijection between `WLCPVar G L` and nonempty stable finsets of `lcpGraph G L`. -/
noncomputable def wlcpVarEquiv {V C : Type*} (G : SimpleGraph V) (L : V → Set C) :
    WLCPVar G L ≃
      {S : Finset (LCPVert L) // S.Nonempty ∧ (lcpGraph G L).IsIndepSet (S : Set (LCPVert L))} :=
  Equiv.ofBijective (wlcpVarImage G L) ⟨fun sk₁ sk₂ h ↦ by
    have hmem : ∀ z : LCPVert L, z ∈ (wlcpVarImage G L sk₁).1 ↔ z ∈ (wlcpVarImage G L sk₂).1 :=
      fun z ↦ by rw [h]
    obtain ⟨v₀, hv₀⟩ := sk₁.2.1
    have hk : sk₁.1.2 = sk₂.1.2 := (mem_wlcpVarImage_iff.mp ((hmem ⟨(v₀, sk₁.1.2),
      sk₁.2.2.1 (Finset.mem_coe.mpr hv₀)⟩).mp (mem_wlcpVarImage_iff.mpr ⟨hv₀, rfl⟩))).2
    refine Subtype.ext (Prod.ext (Finset.ext fun v ↦ ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩) hk)
    · exact (mem_wlcpVarImage_iff.mp ((hmem ⟨(v, sk₁.1.2),
        sk₁.2.2.1 (Finset.mem_coe.mpr hv)⟩).mp (mem_wlcpVarImage_iff.mpr ⟨hv, rfl⟩))).1
    · exact (mem_wlcpVarImage_iff.mp ((hmem ⟨(v, sk₂.1.2),
        sk₂.2.2.1 (Finset.mem_coe.mpr hv)⟩).mpr (mem_wlcpVarImage_iff.mpr ⟨hv, rfl⟩))).1,
  fun T ↦ by
    classical
    obtain ⟨z₀, hz₀⟩ := T.2.1
    have hk_eq : ∀ z ∈ T.1, z.1.2 = z₀.1.2 := fun z hz ↦ by
      by_contra hne
      exact T.2.2 hz hz₀ (fun h ↦ hne (congrArg (fun w : LCPVert L ↦ w.1.2) h)) (Or.inr hne)
    refine ⟨⟨(T.1.image (fun z ↦ z.1.1), z₀.1.2), ⟨z₀.1.1, Finset.mem_image.mpr ⟨z₀, hz₀, rfl⟩⟩,
      fun v hv ↦ by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv); exact hk_eq z hz ▸ z.2,
      fun u hu v hv hne hadj ↦ by
        obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
        obtain ⟨z₂, hz₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
        exact T.2.2 hz₁ hz₂ (fun h ↦ hne (congrArg (fun w : LCPVert L ↦ w.1.1) h)) (Or.inl hadj)⟩,
      Subtype.ext (Finset.ext fun z ↦ ?_)⟩
    rw [mem_wlcpVarImage_iff]; simp only [Finset.mem_image]
    refine ⟨fun ⟨⟨w, hw, hwz⟩, hk⟩ ↦ ?_, fun hz ↦ ⟨⟨z, hz, rfl⟩, hk_eq z hz⟩⟩
    exact Subtype.ext (Prod.ext hwz.symm (hk.trans (hk_eq w hw).symm)) ▸ hw⟩
@[simp] theorem mem_wlcpVarEquiv_iff {V C : Type*} {G : SimpleGraph V} {L : V → Set C}
    {sk : WLCPVar G L} {z : LCPVert L} :
    z ∈ (wlcpVarEquiv G L sk).1 ↔ z.1.1 ∈ sk.1.1 ∧ z.1.2 = sk.1.2 := mem_wlcpVarImage_iff
/-- Bijection `C ≃ lcpColorPartition L` when every color `k : C` appears in some list `L v`. -/
noncomputable def lcpColorPartEquiv {V C : Type*} {L : V → Set C}
    (hC : ∀ k : C, ∃ v : V, k ∈ L v) : C ≃ lcpColorPartition L :=
  Equiv.ofBijective
    (fun k ↦ ⟨lcpColorPart L k, let ⟨v, hv⟩ := hC k; ⟨⟨⟨(v, k), hv⟩, rfl⟩, k, rfl⟩⟩)
    ⟨fun k₁ k₂ h ↦ by
      obtain ⟨v, hv⟩ := hC k₁
      have heq : lcpColorPart L k₁ = lcpColorPart L k₂ := Subtype.ext_iff.mp h
      have hmem : (⟨(v, k₁), hv⟩ : LCPVert L) ∈ lcpColorPart L k₁ := rfl
      rw [heq] at hmem; exact hmem,
     by rintro ⟨_, _, k, rfl⟩; exact ⟨k, rfl⟩⟩
/-- Transport `y : WLCPVar G L → ℕ` to a `DPCP-SCF` assignment on `nonemptyIndepFinsets`. -/
noncomputable def wlcpToDPCPSetCovering {V C : Type*}
    (G : SimpleGraph V) (L : V → Set C) (y : WLCPVar G L → ℕ) (S : Finset (LCPVert L)) : ℕ := by
  classical
  exact if hS : S.Nonempty ∧ (lcpGraph G L).IsIndepSet (S : Set (LCPVert L)) then
    y ((wlcpVarEquiv G L).symm ⟨S, hS⟩) else 0
/-- Transport a `DPCP-SCF` assignment `x : Finset (LCPVert L) → ℕ` to `WLCPVar G L → ℕ`. -/
noncomputable def dpcpToWLCPSetCovering {V C : Type*}
    (G : SimpleGraph V) (L : V → Set C) (x : Finset (LCPVert L) → ℕ) (sk : WLCPVar G L) : ℕ :=
  x (wlcpVarEquiv G L sk).1
/-- Under no indistinguishable colors and active colors, `WLCP-SC` on `(G, L)` corresponds
bijectively in variables, constraints, and objective to `DPCP-SCF` on `lcpGraph G L`. -/
theorem isWLCPSetCoveringFeasible_iff_dpcpSetCoveringFeasible {V C : Type*}
    [Finite V] [Finite C] {G : SimpleGraph V} {L : V → Set C}
    (hinj : Function.Injective fun k : C ↦ {v : V | k ∈ L v})
    (hC : ∀ k : C, ∃ v : V, k ∈ L v) (y : WLCPVar G L → ℕ) :
    (IsWLCPSetCoveringFeasible G L y ↔
      IsDPCPSetCoveringFeasible (lcpGraph G L) (lcpVertPartition L) (lcpColorPartition L)
        (wlcpToDPCPSetCovering G L y)) ∧
      dpcpSetCoveringObj (lcpGraph G L) (wlcpToDPCPSetCovering G L y) =
        wlcpSetCoveringObj G L y ∧
      dpcpToWLCPSetCovering G L (wlcpToDPCPSetCovering G L y) = y := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite C
  let x := wlcpToDPCPSetCovering G L y; let e := wlcpVarEquiv G L
  have hx_ne : ∀ S, S ∉ nonemptyIndepFinsets (lcpGraph G L) → x S = 0 := fun S hS ↦ by
    rw [mem_nonemptyIndepFinsets_iff, and_comm] at hS; simp [x, wlcpToDPCPSetCovering, hS]
  have hx_apply : ∀ sk : WLCPVar G L, x (e sk).1 = y sk := fun sk ↦ by
    simp [x, wlcpToDPCPSetCovering, (e sk).2, e]
  have hobj : dpcpSetCoveringObj (lcpGraph G L) x = wlcpSetCoveringObj G L y := by
    rw [dpcpSetCoveringObj, ← Finset.sum_subset nonemptyIndepFinsets_subset
      (fun S _ hS ↦ hx_ne S hS)]
    change ∑ S ∈ nonemptyIndepFinsets (lcpGraph G L), x S = ∑ sk ∈ Finset.univ, y sk
    refine Finset.sum_bij (fun S hS ↦ e.symm ⟨S, (mem_nonemptyIndepFinsets_iff.mp hS).2,
      (mem_nonemptyIndepFinsets_iff.mp hS).1⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val (e.symm.injective h))
      (fun sk _ ↦ ⟨(e sk).1, mem_nonemptyIndepFinsets_iff.mpr ⟨(e sk).2.2, (e sk).2.1⟩, by simp⟩)
      fun S hS ↦ ?_
    have hp : S.Nonempty ∧ (lcpGraph G L).IsIndepSet (S : Set (LCPVert L)) :=
      ⟨(mem_nonemptyIndepFinsets_iff.mp hS).2, (mem_nonemptyIndepFinsets_iff.mp hS).1⟩
    simp [x, wlcpToDPCPSetCovering, hp, e]
  have hbij : ∀ (s : Set (LCPVert L)) (P_sk : WLCPVar G L → Prop) [DecidablePred P_sk]
      (hiff : ∀ sk : WLCPVar G L, (s ∩ ((e sk).1 : Set (LCPVert L))).Nonempty ↔ P_sk sk),
      ∑ S ∈ (indepFinsets (lcpGraph G L)).filter
          (fun S : Finset (LCPVert L) ↦ (s ∩ (S : Set (LCPVert L))).Nonempty), x S =
        ∑ sk ∈ Finset.univ.filter P_sk, y sk := fun s P_sk _ hiff ↦ by
    refine (Finset.sum_bij (fun sk _ ↦ (e sk).1) ?_ ?_ ?_ ?_).symm
    · intro sk hsk; exact Finset.mem_filter.mpr ⟨mem_indepFinsets_iff.mpr (e sk).2.2,
        (hiff sk).mpr (Finset.mem_filter.mp hsk).2⟩
    · intro _ _ _ _ h; exact e.injective (Subtype.ext h)
    · intro S hS; rcases Finset.mem_filter.mp hS with ⟨hind, z, hzs, hzS⟩
      let hp : S.Nonempty ∧ (lcpGraph G L).IsIndepSet (S : Set (LCPVert L)) :=
        ⟨⟨z, hzS⟩, mem_indepFinsets_iff.mp hind⟩
      refine ⟨e.symm ⟨S, hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        congrArg Subtype.val (e.apply_symm_apply ⟨S, hp⟩)⟩
      exact (hiff _).mp (by simpa [e.apply_symm_apply] using ⟨z, hzs, hzS⟩)
    · intro sk _; exact (hx_apply sk).symm
  have hsum_v : ∀ v : V, ∀ [DecidablePred fun sk : WLCPVar G L ↦ v ∈ sk.1.1],
      ∑ S ∈ (indepFinsets (lcpGraph G L)).filter
          (fun S : Finset (LCPVert L) ↦ (lcpVertPart L v ∩ (S : Set (LCPVert L))).Nonempty), x S =
        ∑ sk ∈ Finset.univ.filter (fun sk : WLCPVar G L ↦ v ∈ sk.1.1), y sk :=
    fun v _ ↦ hbij (lcpVertPart L v) (fun sk ↦ v ∈ sk.1.1) fun sk ↦
      ⟨fun ⟨z, hzv, hzS⟩ ↦ hzv ▸ (mem_wlcpVarEquiv_iff.mp hzS).1,
       fun hv ↦ ⟨⟨(v, sk.1.2), sk.2.2.1 (Finset.mem_coe.mpr hv)⟩, rfl,
         mem_wlcpVarEquiv_iff.mpr ⟨hv, rfl⟩⟩⟩
  have hsum_c : ∀ k : C, ∀ [DecidablePred fun sk : WLCPVar G L ↦ sk.1.2 = k],
      ∑ S ∈ (indepFinsets (lcpGraph G L)).filter
          (fun S : Finset (LCPVert L) ↦ (lcpColorPart L k ∩ (S : Set (LCPVert L))).Nonempty), x S =
        ∑ sk ∈ Finset.univ.filter (fun sk : WLCPVar G L ↦ sk.1.2 = k), y sk :=
    fun k _ ↦ hbij (lcpColorPart L k) (fun sk ↦ sk.1.2 = k) fun sk ↦
      ⟨fun ⟨z, hzk, hzS⟩ ↦ (mem_wlcpVarEquiv_iff.mp hzS).2.symm.trans hzk,
       fun hk ↦ let ⟨z, hz⟩ := (e sk).2.1; ⟨z, (mem_wlcpVarEquiv_iff.mp hz).2.trans hk, hz⟩⟩
  refine ⟨⟨fun ⟨hy1, hy2, hy3⟩ ↦ ⟨?_, ?_, ?_, ?_⟩, fun ⟨_, hx1, hx2, hx3⟩ ↦ ⟨?_, ?_, ?_⟩⟩,
    hobj, funext hx_apply⟩
  · exact fun S hS ↦ hx_ne S fun hm ↦ hS (nonemptyIndepFinsets_subset hm)
  · intro S _; dsimp only [x, wlcpToDPCPSetCovering]; split_ifs; · exact hy1 _
    exact Nat.zero_le _
  · intro p hp; obtain ⟨v, rfl⟩ := mem_lcpVertPartition_iff.mp hp; rw [hsum_v v]; exact hy2 v
  · intro q hq; obtain ⟨k, hk⟩ := (lcpColorPartEquiv hC).surjective ⟨q, hq⟩
    have hqk : q = lcpColorPart L k := (congrArg Subtype.val hk).symm
    rw [hqk, hsum_c k]; exact (hy3 k).trans_eq (wlcpMultiplicity_eq_one_of_injective hinj k)
  · intro sk; rw [← hx_apply sk]; exact hx1 (e sk).1 (mem_indepFinsets_iff.mpr (e sk).2.2)
  · intro v; rw [← hsum_v v]; exact hx2 (lcpVertPart L v) ⟨v, rfl⟩
  · intro k; rw [wlcpMultiplicity_eq_one_of_injective hinj k, ← hsum_c k]
    exact hx3 (lcpColorPart L k) (lcpColorPartEquiv hC k).2

/-- Converse of `isWLCPSetCoveringFeasible_iff_dpcpSetCoveringFeasible`: any feasible `DPCP-SCF`
assignment `x` on `lcpGraph G L` maps via `dpcpToWLCPSetCovering` to a feasible `WLCP-SC`
assignment agreeing with `x` on all nonempty sets and dropping only any slack `x ∅` at `∅`. -/
theorem IsDPCPSetCoveringFeasible.isWLCPSetCoveringFeasible_dpcpToWLCP {V C : Type*}
    [Finite V] [Finite C] {G : SimpleGraph V} {L : V → Set C}
    (hinj : Function.Injective fun k : C ↦ {v : V | k ∈ L v})
    (hC : ∀ k : C, ∃ v : V, k ∈ L v) {x : Finset (LCPVert L) → ℕ}
    (hx : IsDPCPSetCoveringFeasible (lcpGraph G L) (lcpVertPartition L) (lcpColorPartition L) x) :
    IsWLCPSetCoveringFeasible G L (dpcpToWLCPSetCovering G L x) ∧
      dpcpSetCoveringObj (lcpGraph G L) x =
        wlcpSetCoveringObj G L (dpcpToWLCPSetCovering G L x) + x ∅ ∧
      ∀ S ≠ ∅, wlcpToDPCPSetCovering G L (dpcpToWLCPSetCovering G L x) S = x S := by
  classical
  let y := dpcpToWLCPSetCovering G L x
  let x' := wlcpToDPCPSetCovering G L y
  have hx'_ne : ∀ S ≠ ∅, x' S = x S := fun S hSne ↦ by
    by_cases hSind : (lcpGraph G L).IsIndepSet (S : Set (LCPVert L))
    · have hp : S.Nonempty ∧ (lcpGraph G L).IsIndepSet (S : Set (LCPVert L)) :=
        ⟨Finset.nonempty_iff_ne_empty.mpr hSne, hSind⟩
      simp [x', y, wlcpToDPCPSetCovering, dpcpToWLCPSetCovering, hp]
    · have hp : ¬ (S.Nonempty ∧ (lcpGraph G L).IsIndepSet (S : Set (LCPVert L))) :=
        fun h ↦ hSind h.2
      simp [x', wlcpToDPCPSetCovering, hp, hx.1 S (mt mem_indepFinsets_iff.mp hSind)]
  have hx'_emp : x' ∅ = 0 := by simp [x', wlcpToDPCPSetCovering]
  have hflt_eq : ∀ s : Set (LCPVert L),
      ∑ S ∈ (indepFinsets (lcpGraph G L)).filter
          (fun S : Finset (LCPVert L) ↦ (s ∩ (S : Set (LCPVert L))).Nonempty), x' S =
        ∑ S ∈ (indepFinsets (lcpGraph G L)).filter
          (fun S : Finset (LCPVert L) ↦ (s ∩ (S : Set (LCPVert L))).Nonempty), x S :=
    fun s ↦ Finset.sum_congr rfl fun S hS ↦ hx'_ne S (by rintro rfl; simp at hS)
  have hx'_feas :
      IsDPCPSetCoveringFeasible (lcpGraph G L) (lcpVertPartition L) (lcpColorPartition L) x' := by
    refine ⟨fun S hS ↦
        hx'_ne S (by rintro rfl; exact hS (empty_mem_indepFinsets (G := lcpGraph G L))) ▸ hx.1 S hS,
      fun S hS ↦ ?_, fun p hp ↦ (hflt_eq p).symm ▸ hx.2.2.1 p hp,
      fun q hq ↦ (hflt_eq q).symm ▸ hx.2.2.2 q hq⟩
    rcases eq_or_ne S ∅ with rfl | hSne
    · simp [hx'_emp]
    · exact hx'_ne S hSne ▸ hx.2.1 S hS
  have hmain := isWLCPSetCoveringFeasible_iff_dpcpSetCoveringFeasible (G := G) hinj hC y
  refine ⟨hmain.1.mpr hx'_feas, ?_, hx'_ne⟩
  rw [← hmain.2.1, dpcpSetCoveringObj, dpcpSetCoveringObj,
    ← Finset.add_sum_erase _ _ (empty_mem_indepFinsets (G := lcpGraph G L)),
    ← Finset.add_sum_erase _ x' (empty_mem_indepFinsets (G := lcpGraph G L)), hx'_emp, zero_add,
    add_comm (x ∅)]
  exact congrArg (· + x ∅)
    (Finset.sum_congr rfl fun S hS ↦ (hx'_ne S (Finset.ne_of_mem_erase hS)).symm)

/-- Minimum `ℕ∞` objective value of the unit-weight `WLCP-SC` formulation (`⊤` when infeasible). -/
noncomputable def wlcpSetCoveringMinObj {V C : Type*} [Finite V] [Finite C]
    (G : SimpleGraph V) (L : V → Set C) : ℕ∞ :=
  ⨅ (y : WLCPVar G L → ℕ) (_ : IsWLCPSetCoveringFeasible G L y), (wlcpSetCoveringObj G L y : ℕ∞)

/-- Under no indistinguishable colors and active colors, the minimum `ℕ∞` objective of `WLCP-SC`
equals that of `DPCP-SCF` on `(lcpGraph G L, lcpVertPartition L, lcpColorPartition L)`. -/
theorem wlcpSetCoveringMinObj_eq_dpcpSetCoveringMinObj {V C : Type*}
    [Finite V] [Finite C] {G : SimpleGraph V} {L : V → Set C}
    (hinj : Function.Injective fun k : C ↦ {v : V | k ∈ L v})
    (hC : ∀ k : C, ∃ v : V, k ∈ L v) :
    wlcpSetCoveringMinObj G L =
      dpcpSetCoveringMinObj (lcpGraph G L) (lcpVertPartition L) (lcpColorPartition L) := by
  refine le_antisymm (le_iInf₂ fun x hx ↦ ?_) (le_iInf₂ fun y hy ↦ ?_)
  · obtain ⟨hy, hobj, -⟩ := hx.isWLCPSetCoveringFeasible_dpcpToWLCP hinj hC
    exact (iInf₂_le (dpcpToWLCPSetCovering G L x) hy).trans (Nat.cast_le.mpr (by omega))
  · have h := isWLCPSetCoveringFeasible_iff_dpcpSetCoveringFeasible (G := G) hinj hC y
    exact (iInf₂_le (wlcpToDPCPSetCovering G L y) (h.1.mp hy)).trans (by rw [h.2.1])

end ExtendedFormulations
end Papers.arxiv_2610_09154
