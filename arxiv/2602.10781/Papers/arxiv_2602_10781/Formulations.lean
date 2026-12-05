module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernestine Großmann, Christian Schulz,
   Darren Strash, Antonie Wagner, "Data Reductions for the Strong Maximum Independent Set
   Problem in Hypergraphs", arXiv:2602.10781, https://arxiv.org/abs/2602.10781. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10781.Defs
public import PaperLib.Combinatorics.Hypergraph.EdgeCoverNum

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Hitting Sets, ILP/Dual Formulations, Clique Expansion, and Perfect Hashing

This module formalizes the structural equivalences and exact formulations in Sections 1, 2, and 4.1
(`main.tex:442, 486-505, 559-591`) of *Data Reductions for the Strong Maximum Independent Set
Problem in Hypergraphs* (`arXiv:2602.10781`):

- **Hitting sets and weak vs. strong MIS** (`main.tex:486-505`): complement duality between
  minimum hitting sets and weak maximum independent sets, coincidence of weak and strong
  independent sets on `2`-uniform hypergraphs (graphs), and a bridge to
  `PaperLib.Combinatorics.Hypergraph.Transversal`.
- **Primal ILP, Dual ILP (Minimum Edge Cover), and Weak Duality** (`main.tex:566-588`,
  Eqs. `eq:objective`–`eq:dual_constraint2`): exact correspondence between strong independent
  sets and primal `0`-`1` ILP solutions, LP and ILP weak duality against the Minimum Edge Cover
  dual, and the upper bound `(strongIndepNum H : ℕ∞) ≤ (toHypergraph H).edgeCoverNum` via
  `PaperLib.Combinatorics.Hypergraph.EdgeCoverNum`.
- **Clique Expansion Equivalence** (`main.tex:481-483, 589-591`): exact correspondence between
  strong (maximum) independent sets of `H` and (maximum) independent sets of `cliqueExpansion H`,
  establishing `strongIndepNum H = (cliqueExpansion H).indepNum`.
- **Perfect Hash Function Modeling** (`main.tex:442`): construction of the bucket-collision
  hypergraph and proof that a strong independent set of size `k` yields a collision-free
  (injective) secondary hash assignment across all `k` buckets.
-/

public section

open scoped Finset

namespace Papers.arxiv_2602_10781

section HittingSetAndWeakMIS

variable {V E : Type*}

/-- A *hitting set* of `H` is a vertex subset `S ⊆ H.verts` intersecting every hyperedge of `H`
(`main.tex:497-498`). -/
def IsHittingSet (H : MultiHypergraph V E) (S : Finset V) : Prop :=
  S ⊆ H.verts ∧ ∀ e ∈ H.edges, ∃ v ∈ H.inc e, v ∈ S

/-- Characterization of `IsHittingSet H S`. -/
theorem isHittingSet_iff {H : MultiHypergraph V E} {S : Finset V} :
    IsHittingSet H S ↔ S ⊆ H.verts ∧ ∀ e ∈ H.edges, ∃ v ∈ H.inc e, v ∈ S := by rfl

/-- A *minimum hitting set* of `H` is a hitting set of minimum cardinality (`main.tex:501`). -/
def IsMinHittingSet (H : MultiHypergraph V E) (S : Finset V) : Prop :=
  IsHittingSet H S ∧ ∀ T : Finset V, IsHittingSet H T → #S ≤ #T

/-- Characterization of `IsMinHittingSet H S`. -/
theorem isMinHittingSet_iff {H : MultiHypergraph V E} {S : Finset V} :
    IsMinHittingSet H S ↔ IsHittingSet H S ∧ ∀ T : Finset V, IsHittingSet H T → #S ≤ #T := by rfl

/-- A *weak maximum independent set* of `H` is a weak independent set of maximum cardinality
(`main.tex:503`). -/
def IsWeakMIS (H : MultiHypergraph V E) (I : Finset V) : Prop :=
  IsWeakIndepSet H I ∧ ∀ J : Finset V, IsWeakIndepSet H J → #J ≤ #I

/-- `IsHittingSet H S` agrees with `Hypergraph.IsVertexCover` on `toHypergraph H`. -/
theorem isHittingSet_iff_toHypergraph {H : MultiHypergraph V E} {S : Finset V} :
    IsHittingSet H S ↔ S ⊆ H.verts ∧ (toHypergraph H).IsVertexCover (S : Set V) := by
  rw [IsHittingSet, Hypergraph.isVertexCover_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h s hs
    rcases mem_toHypergraph_edgeSet_iff.mp hs with ⟨e, he, rfl⟩
    obtain ⟨v, hve, hvS⟩ := h e he
    exact ⟨v, hve, hvS⟩
  · intro h e he
    obtain ⟨v, hve, hvS⟩ := h (H.inc e : Set V) (mem_toHypergraph_edgeSet_iff.mpr ⟨e, he, rfl⟩)
    exact ⟨v, hve, hvS⟩

/-- Complement duality between hitting sets and weak independent sets (`main.tex:502-503`). -/
theorem isHittingSet_iff_isWeakIndepSet_sdiff [DecidableEq V] {H : MultiHypergraph V E}
    {S : Finset V} (hS : S ⊆ H.verts) :
    IsHittingSet H S ↔ IsWeakIndepSet H (H.verts \ S) := by
  rw [IsHittingSet, isWeakIndepSet_iff]
  refine ⟨fun ⟨_, hhit⟩ ↦ ⟨Finset.sdiff_subset, fun e he hsub ↦ ?_⟩,
    fun ⟨_, hweak⟩ ↦ ⟨hS, fun e he ↦ ?_⟩⟩
  · obtain ⟨v, hve, hvS⟩ := hhit e he
    exact (Finset.mem_sdiff.mp (hsub hve)).2 hvS
  · by_contra hno
    push Not at hno
    refine hweak e he fun v hv ↦ Finset.mem_sdiff.mpr ⟨H.inc_subset_verts he hv, hno v hv⟩

/-- Symmetric complement duality: `I ⊆ H.verts` is a weak independent set iff `H.verts \ I` is a
hitting set. -/
theorem isWeakIndepSet_iff_isHittingSet_sdiff [DecidableEq V] {H : MultiHypergraph V E}
    {I : Finset V} (hI : I ⊆ H.verts) :
    IsWeakIndepSet H I ↔ IsHittingSet H (H.verts \ I) := by
  rw [isHittingSet_iff_isWeakIndepSet_sdiff Finset.sdiff_subset, Finset.sdiff_sdiff_eq_self hI]

/-- Given a minimum hitting set `S`, its complement `V \ S` forms a weak maximum independent set in
`H` (and conversely) (`main.tex:503`). -/
theorem isMinHittingSet_iff_isWeakMIS_sdiff [DecidableEq V] {H : MultiHypergraph V E}
    {S : Finset V} (hS : S ⊆ H.verts) :
    IsMinHittingSet H S ↔ IsWeakMIS H (H.verts \ S) := by
  constructor
  · rintro ⟨hS_hit, hS_min⟩
    refine ⟨(isHittingSet_iff_isWeakIndepSet_sdiff hS).mp hS_hit, fun J hJ ↦ ?_⟩
    have hT : IsHittingSet H (H.verts \ J) :=
      (isWeakIndepSet_iff_isHittingSet_sdiff hJ.subset_verts).mp hJ
    have hle : #S ≤ #(H.verts \ J) := hS_min (H.verts \ J) hT
    have hcardS : #(H.verts \ S) + #S = #H.verts := Finset.card_sdiff_add_card_eq_card hS
    have hcardJ : #(H.verts \ J) + #J = #H.verts :=
      Finset.card_sdiff_add_card_eq_card hJ.subset_verts
    omega
  · rintro ⟨hcomp_weak, hcomp_max⟩
    refine ⟨(isHittingSet_iff_isWeakIndepSet_sdiff hS).mpr hcomp_weak, fun T hT ↦ ?_⟩
    have hJ : IsWeakIndepSet H (H.verts \ T) :=
      (isHittingSet_iff_isWeakIndepSet_sdiff hT.1).mp hT
    have hle : #(H.verts \ T) ≤ #(H.verts \ S) := hcomp_max (H.verts \ T) hJ
    have hcardS : #(H.verts \ S) + #S = #H.verts := Finset.card_sdiff_add_card_eq_card hS
    have hcardT : #(H.verts \ T) + #T = #H.verts := Finset.card_sdiff_add_card_eq_card hT.1
    omega

/-- In a `2`-uniform hypergraph (an undirected graph), weak and strong independent sets coincide
(`main.tex:489`). -/
theorem isWeakIndepSet_iff_isStrongIndepSet_of_isUniform_two {H : MultiHypergraph V E}
    (hunif : H.IsUniform 2) {I : Finset V} :
    IsWeakIndepSet H I ↔ IsStrongIndepSet H I := by
  classical
  rw [isWeakIndepSet_iff, isStrongIndepSet_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun e he ↦ ?_
  have he2 : #(H.inc e) = 2 := hunif e he
  constructor
  · intro hnot u hu v hv hue hve
    by_contra hne
    have hpair : ({u, v} : Finset V) ⊆ H.inc e := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hue
      · rw [Finset.mem_singleton.mp hx']; exact hve
    have hcard : #({u, v} : Finset V) = 2 := Finset.card_pair hne
    have heq : ({u, v} : Finset V) = H.inc e :=
      Finset.eq_of_subset_of_card_le hpair (by omega)
    refine hnot (heq ▸ ?_)
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hu
    · rw [Finset.mem_singleton.mp hx']; exact hv
  · intro hstrong hsub
    obtain ⟨u, v, hne, heq⟩ := Finset.card_eq_two.mp he2
    have hu : u ∈ H.inc e := by rw [heq]; exact Finset.mem_insert_self u {v}
    have hv : v ∈ H.inc e := by
      rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    exact hne (hstrong u (hsub hu) v (hsub hv) hu hv)

end HittingSetAndWeakMIS

section ILPAndDual

variable {V E : Type*}

/-- Feasibility of a `0`-`1` vertex vector `x : V → ℕ` for the primal Strong MIS ILP formulation
(`main.tex:568-572`, Eqs. `eq:objective`, `eq:constraint1`, `eq:constraint2`). -/
def IsPrimalILPFeasible (H : MultiHypergraph V E) (x : V → ℕ) : Prop :=
  (∀ v ∈ H.verts, x v = 0 ∨ x v = 1) ∧ ∀ e ∈ H.edges, ∑ v ∈ H.inc e, x v ≤ 1

/-- Objective value `∑_{v ∈ V} x_v` of the primal Strong MIS ILP (`main.tex:569`). -/
def primalILPObjective (H : MultiHypergraph V E) (x : V → ℕ) : ℕ :=
  ∑ v ∈ H.verts, x v

/-- The `0`-`1` indicator function of any strong independent set is feasible for the primal ILP and
has objective equal to `#I` (`main.tex:573-575`). -/
theorem indicator_isPrimalILPFeasible [DecidableEq V] {H : MultiHypergraph V E} {I : Finset V}
    (hI : IsStrongIndepSet H I) :
    IsPrimalILPFeasible H (fun v ↦ if v ∈ I then 1 else 0) ∧
      primalILPObjective H (fun v ↦ if v ∈ I then 1 else 0) = #I := by
  refine ⟨⟨fun v _ ↦ by dsimp only; split_ifs <;> simp, fun e he ↦ ?_⟩, ?_⟩
  · have hsum : ∑ v ∈ H.inc e, (if v ∈ I then (1 : ℕ) else 0) = #(I ∩ H.inc e) := by
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext v
      simp [Finset.mem_inter, and_comm]
    rw [hsum]
    exact hI.card_inter_inc_le_one he
  · unfold primalILPObjective
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext v
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hv ↦ hI.subset_verts hv

/-- The support `{v ∈ V | x_v = 1}` of any primal-ILP feasible vector is a strong independent set
whose cardinality equals `primalILPObjective H x` (`main.tex:573-575`). -/
theorem support_isStrongIndepSet_of_isPrimalILPFeasible {H : MultiHypergraph V E} {x : V → ℕ}
    (hx : IsPrimalILPFeasible H x) :
    IsStrongIndepSet H (H.verts.filter fun v ↦ x v = 1) ∧
      #(H.verts.filter fun v ↦ x v = 1) = primalILPObjective H x := by
  classical
  have hsum_eq : ∀ S : Finset V, S ⊆ H.verts →
      ∑ v ∈ S, x v = #(S.filter fun v ↦ x v = 1) := by
    intro S hS
    rw [← Finset.sum_filter_add_sum_filter_not S (fun v ↦ x v = 1)]
    have hzero : ∑ v ∈ S.filter (fun v ↦ ¬ x v = 1), x v = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      rcases Finset.mem_filter.mp hv with ⟨hvS, hne⟩
      rcases hx.1 v (hS hvS) with h0 | h1
      · exact h0
      · exact absurd h1 hne
    have hone : ∑ v ∈ S.filter (fun v ↦ x v = 1), x v = #(S.filter fun v ↦ x v = 1) := by
      calc
        ∑ v ∈ S.filter (fun v ↦ x v = 1), x v
            = ∑ _v ∈ S.filter (fun v ↦ x v = 1), (1 : ℕ) :=
              Finset.sum_congr rfl fun _ hv ↦ (Finset.mem_filter.mp hv).2
        _ = #(S.filter fun v ↦ x v = 1) := by simp
    omega
  refine ⟨isStrongIndepSet_iff.mpr ⟨Finset.filter_subset _ _, fun e he u hu v hv hue hve ↦ ?_⟩,
    (hsum_eq H.verts Finset.Subset.rfl).symm⟩
  have hcard : #((H.inc e).filter fun w ↦ x w = 1) ≤ 1 := by
    rw [← hsum_eq (H.inc e) (H.inc_subset_verts he)]
    exact hx.2 e he
  exact Finset.card_le_one.mp hcard
    u (Finset.mem_filter.mpr ⟨hue, (Finset.mem_filter.mp hu).2⟩)
    v (Finset.mem_filter.mpr ⟨hve, (Finset.mem_filter.mp hv).2⟩)

/-- Every primal-ILP feasible solution has objective at most `strongIndepNum H`. -/
theorem primalILPObjective_le_strongIndepNum {H : MultiHypergraph V E} {x : V → ℕ}
    (hx : IsPrimalILPFeasible H x) : primalILPObjective H x ≤ strongIndepNum H := by
  obtain ⟨hsupp, hcard⟩ := support_isStrongIndepSet_of_isPrimalILPFeasible hx
  exact hcard ▸ hsupp.card_le_strongIndepNum

/-- The optimum of the primal ILP equals `strongIndepNum H` (`main.tex:575`). -/
theorem exists_isPrimalILPFeasible_eq_strongIndepNum (H : MultiHypergraph V E) :
    ∃ x : V → ℕ, IsPrimalILPFeasible H x ∧ primalILPObjective H x = strongIndepNum H := by
  classical
  obtain ⟨I, hImis, hIcard⟩ := exists_isMaximumStrongIndepSet H
  obtain ⟨hfeas, hobj⟩ := indicator_isPrimalILPFeasible hImis.isStrongIndepSet
  exact ⟨fun v ↦ if v ∈ I then 1 else 0, hfeas, hobj.trans hIcard⟩

/-- Feasibility of a `0`-`1` edge vector `y : E → ℕ` for the dual Minimum Edge Cover ILP
(`main.tex:580-584`, Eqs. `eq:dual_objective`, `eq:dual_constraint1`, `eq:dual_constraint2`). -/
def IsDualILPFeasible (H : MultiHypergraph V E) (y : E → ℕ) : Prop :=
  (∀ e ∈ H.edges, y e = 0 ∨ y e = 1) ∧ ∀ v ∈ H.verts, 1 ≤ ∑ e ∈ H.incEdges v, y e

/-- Objective value `∑_{e ∈ E} y_e` of the dual Minimum Edge Cover ILP (`main.tex:581`). -/
def dualILPObjective (H : MultiHypergraph V E) (y : E → ℕ) : ℕ :=
  ∑ e ∈ H.edges, y e

/-- A finite edge cover of `H`: a subfamily `K ⊆ H.edges` covering every vertex of `H`
(`main.tex:586`). -/
def IsEdgeCover (H : MultiHypergraph V E) (K : Finset E) : Prop :=
  K ⊆ H.edges ∧ ∀ v ∈ H.verts, ∃ e ∈ K, v ∈ H.inc e

/-- Characterization of `IsEdgeCover H K`. -/
theorem isEdgeCover_iff {H : MultiHypergraph V E} {K : Finset E} :
    IsEdgeCover H K ↔ K ⊆ H.edges ∧ ∀ v ∈ H.verts, ∃ e ∈ K, v ∈ H.inc e := by rfl

/-- Exact double-counting swap over hypergraph incidences for any additive monoid weight
function. -/
private lemma sum_verts_incEdges_eq_sum_edges_inc {M : Type*} [AddCommMonoid M]
    (H : MultiHypergraph V E) (f : V → E → M) :
    ∑ v ∈ H.verts, ∑ e ∈ H.incEdges v, f v e = ∑ e ∈ H.edges, ∑ v ∈ H.inc e, f v e := by
  classical
  have h1 : ∀ v ∈ H.verts, ∑ e ∈ H.incEdges v, f v e =
      ∑ e ∈ H.edges, if v ∈ H.inc e then f v e else 0 := by
    intro v _
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext e
    simp [MultiHypergraph.mem_incEdges_iff]
  have h2 : ∀ e ∈ H.edges, ∑ v ∈ H.inc e, f v e =
      ∑ v ∈ H.verts, if v ∈ H.inc e then f v e else 0 := by
    intro e he
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext v
    simp only [Finset.mem_filter]
    exact ⟨fun hv ↦ ⟨H.inc_subset_verts he hv, hv⟩, fun hv ↦ hv.2⟩
  calc
    ∑ v ∈ H.verts, ∑ e ∈ H.incEdges v, f v e
        = ∑ v ∈ H.verts, ∑ e ∈ H.edges, if v ∈ H.inc e then f v e else 0 :=
          Finset.sum_congr rfl h1
    _ = ∑ e ∈ H.edges, ∑ v ∈ H.verts, if v ∈ H.inc e then f v e else 0 :=
          Finset.sum_comm
    _ = ∑ e ∈ H.edges, ∑ v ∈ H.inc e, f v e :=
          Finset.sum_congr rfl fun e he ↦ (h2 e he).symm

/-- **LP Weak Duality** between the fractional Strong MIS LP and fractional Minimum Edge Cover LP
(`main.tex:578-587`). -/
theorem lp_weak_duality {H : MultiHypergraph V E} {x : V → ℝ} {y : E → ℝ}
    (hx0 : ∀ v ∈ H.verts, 0 ≤ x v) (hy0 : ∀ e ∈ H.edges, 0 ≤ y e)
    (hx : ∀ e ∈ H.edges, ∑ v ∈ H.inc e, x v ≤ 1)
    (hy : ∀ v ∈ H.verts, 1 ≤ ∑ e ∈ H.incEdges v, y e) :
    ∑ v ∈ H.verts, x v ≤ ∑ e ∈ H.edges, y e := by
  calc
    ∑ v ∈ H.verts, x v
        ≤ ∑ v ∈ H.verts, x v * (∑ e ∈ H.incEdges v, y e) := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (hy v hv) (hx0 v hv)
    _ = ∑ v ∈ H.verts, ∑ e ∈ H.incEdges v, x v * y e :=
          Finset.sum_congr rfl fun v _ ↦ Finset.mul_sum (H.incEdges v) y (x v)
    _ = ∑ e ∈ H.edges, ∑ v ∈ H.inc e, x v * y e :=
          sum_verts_incEdges_eq_sum_edges_inc H fun v e ↦ x v * y e
    _ = ∑ e ∈ H.edges, (∑ v ∈ H.inc e, x v) * y e :=
          Finset.sum_congr rfl fun e _ ↦ (Finset.sum_mul (H.inc e) x (y e)).symm
    _ ≤ ∑ e ∈ H.edges, y e := by
          refine Finset.sum_le_sum fun e he ↦ ?_
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (hx e he) (hy0 e he)

/-- **ILP Weak Duality**: every feasible dual edge-cover ILP solution upper-bounds every feasible
primal independent-set ILP solution (`main.tex:587`). -/
theorem ilp_weak_duality {H : MultiHypergraph V E} {x : V → ℕ} {y : E → ℕ}
    (hx : IsPrimalILPFeasible H x) (hy : IsDualILPFeasible H y) :
    primalILPObjective H x ≤ dualILPObjective H y := by
  have hreal : ∑ v ∈ H.verts, (x v : ℝ) ≤ ∑ e ∈ H.edges, (y e : ℝ) := by
    refine lp_weak_duality (fun _ _ ↦ Nat.cast_nonneg _) (fun _ _ ↦ Nat.cast_nonneg _)
      (fun e he ↦ ?_) (fun v hv ↦ ?_)
    · exact_mod_cast hx.2 e he
    · exact_mod_cast hy.2 v hv
  unfold primalILPObjective dualILPObjective
  exact_mod_cast hreal

/-- Every feasible dual Minimum Edge Cover ILP solution gives an upper bound on `α(H)`
(`main.tex:587`). -/
theorem strongIndepNum_le_dualILPObjective {H : MultiHypergraph V E} {y : E → ℕ}
    (hy : IsDualILPFeasible H y) : strongIndepNum H ≤ dualILPObjective H y := by
  obtain ⟨x, hx, hobj⟩ := exists_isPrimalILPFeasible_eq_strongIndepNum H
  exact hobj ▸ ilp_weak_duality hx hy

/-- Every finite edge cover `K` of `H` induces a dual-ILP feasible indicator vector with objective
`#K`. -/
theorem indicator_isDualILPFeasible [DecidableEq E] {H : MultiHypergraph V E} {K : Finset E}
    (hK : IsEdgeCover H K) :
    IsDualILPFeasible H (fun e ↦ if e ∈ K then 1 else 0) ∧
      dualILPObjective H (fun e ↦ if e ∈ K then 1 else 0) = #K := by
  refine ⟨⟨fun e _ ↦ by dsimp only; split_ifs <;> simp, fun v hv ↦ ?_⟩, ?_⟩
  · obtain ⟨e, heK, hve⟩ := hK.2 v hv
    have hmem : e ∈ H.incEdges v := MultiHypergraph.mem_incEdges_iff.mpr ⟨hK.1 heK, hve⟩
    have hle : (if e ∈ K then (1 : ℕ) else 0) ≤
        ∑ e' ∈ H.incEdges v, (if e' ∈ K then (1 : ℕ) else 0) :=
      Finset.single_le_sum (f := fun e' ↦ if e' ∈ K then (1 : ℕ) else 0)
        (fun _ _ ↦ Nat.zero_le _) hmem
    simpa [heK] using hle
  · unfold dualILPObjective
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext e
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun he ↦ hK.1 he

/-- **Edge Cover Upper Bound**: the cardinality of any edge cover `K` of `H` upper-bounds
`strongIndepNum H` (`main.tex:587, 673`). -/
theorem strongIndepNum_le_card_of_isEdgeCover {H : MultiHypergraph V E} {K : Finset E}
    (hK : IsEdgeCover H K) : strongIndepNum H ≤ #K := by
  classical
  obtain ⟨hfeas, hobj⟩ := indicator_isDualILPFeasible hK
  exact hobj ▸ strongIndepNum_le_dualILPObjective hfeas

/-- **Extended Edge-Cover-Number Upper Bound**: `(strongIndepNum H : ℕ∞)` is bounded above by
`(toHypergraph H).edgeCoverNum`, connecting weak duality directly to
`PaperLib.Combinatorics.Hypergraph.EdgeCoverNum`. -/
theorem strongIndepNum_le_edgeCoverNum (H : MultiHypergraph V E) :
    (strongIndepNum H : ℕ∞) ≤ (toHypergraph H).edgeCoverNum := by
  classical
  rcases eq_or_lt_of_le (le_top : (toHypergraph H).edgeCoverNum ≤ ⊤) with htop | hlt
  · rw [htop]; exact le_top
  · obtain ⟨M, hMcard, hM⟩ :=
      Hypergraph.exists_isEdgeCover_finset_card_eq_edgeCoverNum_of_lt_top hlt
    have hex : ∀ s : Set V, s ∈ M → ∃ e ∈ H.edges, (H.inc e : Set V) = s := fun s hs ↦
      mem_toHypergraph_edgeSet_iff.mp (hM.subset_edgeSet hs)
    let pick : M → E := fun s ↦ (hex s.1 s.2).choose
    let K : Finset E := Finset.univ.image pick
    have hKcov : IsEdgeCover H K := by
      refine ⟨?_, fun v hv ↦ ?_⟩
      · intro e he
        rcases Finset.mem_image.mp he with ⟨s, -, rfl⟩
        exact (hex s.1 s.2).choose_spec.1
      · have hv_to : v ∈ (toHypergraph H).vertexSet := by
          rw [toHypergraph_vertexSet]
          exact hv
        obtain ⟨s, hsM, hvs⟩ := hM.exists_mem hv_to
        refine ⟨pick ⟨s, hsM⟩, Finset.mem_image_of_mem pick (Finset.mem_univ _), ?_⟩
        have hspec := (hex s hsM).choose_spec.2
        have hv' : v ∈ (H.inc (pick ⟨s, hsM⟩) : Set V) := hspec.symm ▸ hvs
        exact hv'
    have hcardK : #K ≤ #M := by
      calc
        #K ≤ #(Finset.univ : Finset M) := Finset.card_image_le
        _ = #M := by simp
    calc
      (strongIndepNum H : ℕ∞) ≤ (#K : ℕ∞) :=
        Nat.cast_le.mpr (strongIndepNum_le_card_of_isEdgeCover hKcov)
      _ ≤ (#M : ℕ∞) := Nat.cast_le.mpr hcardK
      _ = (toHypergraph H).edgeCoverNum := hMcard

end ILPAndDual

section CliqueExpansionEquivalence

variable {V E : Type*}

/-- Lift of a subset `I ⊆ H.verts` into `Finset H.verts`. -/
private def liftToVerts {H : MultiHypergraph V E} (I : Finset V) (hI : I ⊆ H.verts) :
    Finset H.verts :=
  I.attach.map ⟨fun x ↦ ⟨x.1, hI x.2⟩, fun a b h ↦ by
    cases a; cases b; simp only [Subtype.mk.injEq] at h ⊢; exact h⟩

private lemma map_val_liftToVerts {H : MultiHypergraph V E} (I : Finset V) (hI : I ⊆ H.verts) :
    (liftToVerts I hI).map ⟨Subtype.val, Subtype.val_injective⟩ = I := by
  ext v
  simp only [liftToVerts, Finset.mem_map, Finset.mem_attach, Function.Embedding.coeFn_mk,
    true_and]
  constructor
  · rintro ⟨w, ⟨x, hxw⟩, rfl⟩
    rw [← hxw]
    exact x.2
  · intro hv
    exact ⟨⟨v, hI hv⟩, ⟨⟨v, hv⟩, rfl⟩, rfl⟩

/-- Independent sets of `cliqueExpansion H` correspond bijectively to strong independent sets of
`H` (`main.tex:590`). -/
theorem isIndepSet_cliqueExpansion_iff {H : MultiHypergraph V E} (S : Finset H.verts) :
    (cliqueExpansion H).IsIndepSet (S : Set H.verts) ↔
      IsStrongIndepSet H (S.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  rw [SimpleGraph.isIndepSet_iff, isStrongIndepSet_iff_pairwise_not_adj]
  constructor
  · intro hS
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨u, -, rfl⟩
      exact u.2
    · intro x hx y hy hne
      rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨v, hv, rfl⟩
      have hnot := hS hu hv (fun huv ↦ hne (congrArg Subtype.val huv))
      simpa only [cliqueExpansion_adj_iff, Function.Embedding.coeFn_mk] using hnot
  · rintro ⟨-, hpw⟩ u hu v hv hne
    have hnot := hpw (Finset.mem_map.mpr ⟨u, hu, rfl⟩) (Finset.mem_map.mpr ⟨v, hv, rfl⟩)
      (fun hval ↦ hne (Subtype.ext hval))
    simpa only [cliqueExpansion_adj_iff, Function.Embedding.coeFn_mk] using hnot

/-- Maximum independent sets of `cliqueExpansion H` correspond bijectively to maximum strong
independent sets of `H` (`main.tex:590`). -/
theorem isMaximumIndepSet_cliqueExpansion_iff {H : MultiHypergraph V E} (S : Finset H.verts) :
    (cliqueExpansion H).IsMaximumIndepSet S ↔
      IsMaximumStrongIndepSet H (S.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  rw [isMaximumStrongIndepSet_iff]
  constructor
  · intro hS
    refine ⟨(isIndepSet_cliqueExpansion_iff S).mp hS.isIndepSet, fun J hJ ↦ ?_⟩
    have hJ' : (cliqueExpansion H).IsIndepSet
        ((liftToVerts J hJ.subset_verts : Finset H.verts) : Set H.verts) :=
      (isIndepSet_cliqueExpansion_iff (liftToVerts J hJ.subset_verts)).mpr
        (by rw [map_val_liftToVerts]; exact hJ)
    have hle := hS.maximum (liftToVerts J hJ.subset_verts) hJ'
    have hcard : #(liftToVerts J hJ.subset_verts) = #J := by
      have := congrArg Finset.card (map_val_liftToVerts J hJ.subset_verts)
      simpa using this
    rw [Finset.card_map, ← hcard]
    exact hle
  · rintro ⟨hS_is, hS_max⟩
    refine ⟨(isIndepSet_cliqueExpansion_iff S).mpr hS_is, fun T hT ↦ ?_⟩
    have hT' : IsStrongIndepSet H (T.map ⟨Subtype.val, Subtype.val_injective⟩) :=
      (isIndepSet_cliqueExpansion_iff T).mp hT
    have hle := hS_max _ hT'
    simpa only [Finset.card_map] using hle

/-- **Clique Expansion Independence Number Equality**: the strong independence number of `H` equals
the graph independence number of its clique expansion `cliqueExpansion H` (`main.tex:590`). -/
theorem strongIndepNum_eq_cliqueExpansion_indepNum (H : MultiHypergraph V E) :
    strongIndepNum H = (cliqueExpansion H).indepNum := by
  obtain ⟨S, hS⟩ := (cliqueExpansion H).exists_isNIndepSet_indepNum
  have hS_is : IsStrongIndepSet H (S.map ⟨Subtype.val, Subtype.val_injective⟩) :=
    (isIndepSet_cliqueExpansion_iff S).mp hS.isIndepSet
  have hge : (cliqueExpansion H).indepNum ≤ strongIndepNum H := by
    calc
      (cliqueExpansion H).indepNum = #S := hS.card_eq.symm
      _ = #(S.map ⟨Subtype.val, Subtype.val_injective⟩) := (Finset.card_map _).symm
      _ ≤ strongIndepNum H := hS_is.card_le_strongIndepNum
  have hle : strongIndepNum H ≤ (cliqueExpansion H).indepNum := by
    obtain ⟨I, hImis, hIcard⟩ := exists_isMaximumStrongIndepSet H
    have hI' : (cliqueExpansion H).IsIndepSet
        ((liftToVerts I hImis.isStrongIndepSet.subset_verts : Finset H.verts) : Set H.verts) :=
      (isIndepSet_cliqueExpansion_iff (liftToVerts I hImis.isStrongIndepSet.subset_verts)).mpr
        (by rw [map_val_liftToVerts]; exact hImis.isStrongIndepSet)
    have hcard : #(liftToVerts I hImis.isStrongIndepSet.subset_verts) = #I := by
      have := congrArg Finset.card (map_val_liftToVerts I hImis.isStrongIndepSet.subset_verts)
      simpa using this
    calc
      strongIndepNum H = #I := hIcard.symm
      _ = #(liftToVerts I hImis.isStrongIndepSet.subset_verts) := hcard.symm
      _ ≤ (cliqueExpansion H).indepNum := hI'.card_le_indepNum
  exact le_antisymm hle hge

end CliqueExpansionEquivalence

section PerfectHashingApplication

variable {Key Slot Cand : Type*}

/-- Bucket-collision hypergraph modeling two-step perfect hash function construction
(`main.tex:442`): vertices are pairs `(b, c)` of a bucket `b : Fin k` and a candidate secondary
hash function `c ∈ cands b`; bucket hyperedges `Sum.inl b` connect all candidates for bucket `b`,
and collision hyperedges `Sum.inr s` connect all pairs `(b, c)` that map some key of bucket `b` to
output slot `s`. -/
def hashHypergraph [DecidableEq Slot] {k : ℕ}
    (bucket : Fin k → Finset Key) (cands : Fin k → Finset Cand)
    (eval : Cand → Key → Slot) (slots : Finset Slot) :
    MultiHypergraph (Fin k × Cand) (Fin k ⊕ Slot) where
  verts := Finset.univ.sigma cands |>.map
    ⟨fun p ↦ (p.1, p.2), fun a b h ↦ by
      cases a; cases b; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl⟩
  edges := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
    slots.map ⟨Sum.inr, Sum.inr_injective⟩
  inc e :=
    match e with
    | Sum.inl b => (cands b).map ⟨fun c ↦ (b, c), fun _ _ h ↦ (Prod.mk.inj h).2⟩
    | Sum.inr s =>
      if s ∈ slots then
        (Finset.univ.sigma cands |>.map
          ⟨fun p ↦ (p.1, p.2), fun a b h ↦ by
            cases a; cases b; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl⟩).filter
          fun p ↦ ∃ x ∈ bucket p.1, eval p.2 x = s
      else ∅
  inc_subset_verts e he := by
    cases e with
    | inl b =>
      intro p hp
      rcases Finset.mem_map.mp hp with ⟨c, hc, rfl⟩
      exact Finset.mem_map.mpr ⟨⟨b, c⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ b, hc⟩, rfl⟩
    | inr s =>
      have hs : s ∈ slots := by
        rcases Finset.mem_union.mp he with h | h
        · rcases Finset.mem_map.mp h with ⟨b, -, hb⟩; exact absurd hb (by simp)
        · rcases Finset.mem_map.mp h with ⟨s', hs', hss'⟩
          exact (Sum.inr.inj hss') ▸ hs'
      simp only [hs, ↓reduceIte]
      exact Finset.filter_subset _ _
  inc_eq_empty_of_notMem e he := by
    cases e with
    | inl b =>
      exfalso
      exact he (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩))
    | inr s =>
      have hs : s ∉ slots := fun h ↦
        he (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨s, h, rfl⟩))
      simp [hs]

/-- **Perfect Hash Function Theorem** (`main.tex:442`): if the bucket-collision hypergraph admits a
strong independent set `I` of size `k` (and each candidate secondary hash function is injective on
its bucket with outputs inside `slots`), then `I` selects one secondary hash function per bucket
whose combined map across all buckets is globally injective (a perfect hash function). -/
theorem perfectHash_of_strongIndepSet_card_eq [DecidableEq Slot] {k : ℕ}
    (bucket : Fin k → Finset Key) (cands : Fin k → Finset Cand)
    (eval : Cand → Key → Slot) (slots : Finset Slot)
    (hinj : ∀ b, ∀ c ∈ cands b, Set.InjOn (eval c) (bucket b : Set Key))
    (hslots : ∀ b, ∀ c ∈ cands b, ∀ x ∈ bucket b, eval c x ∈ slots)
    {I : Finset (Fin k × Cand)}
    (hI : IsStrongIndepSet (hashHypergraph bucket cands eval slots) I)
    (hcard : #I = k) :
    ∃ choice : Fin k → Cand,
      (∀ b, (b, choice b) ∈ I ∧ choice b ∈ cands b) ∧
      ∀ b₁ b₂ x₁ x₂, x₁ ∈ bucket b₁ → x₂ ∈ bucket b₂ →
        eval (choice b₁) x₁ = eval (choice b₂) x₂ → b₁ = b₂ ∧ x₁ = x₂ := by
  classical
  have hmem_cands : ∀ p ∈ I, p.2 ∈ cands p.1 := by
    intro p hp
    have hv := hI.subset_verts hp
    rcases Finset.mem_map.mp hv with ⟨⟨b, c⟩, hbc, hEq⟩
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    exact (Finset.mem_sigma.mp hbc).2
  have hproj_inj : Set.InjOn Prod.fst (I : Set (Fin k × Cand)) := by
    intro p hp q hq hfst
    have hb_edge : (Sum.inl p.1 : Fin k ⊕ Slot) ∈ (hashHypergraph bucket cands eval slots).edges :=
      Finset.mem_union_left _ (Finset.mem_map.mpr ⟨p.1, Finset.mem_univ p.1, rfl⟩)
    have hp_inc : p ∈ (hashHypergraph bucket cands eval slots).inc (Sum.inl p.1) :=
      Finset.mem_map.mpr ⟨p.2, hmem_cands p hp, rfl⟩
    have hq_inc : q ∈ (hashHypergraph bucket cands eval slots).inc (Sum.inl p.1) := by
      refine Finset.mem_map.mpr ⟨q.2, ?_, ?_⟩
      · rw [hfst]; exact hmem_cands q hq
      · exact Prod.ext hfst rfl
    exact hI.eq_of_mem_inc hb_edge hp hq hp_inc hq_inc
  have himg_eq : I.image Prod.fst = (Finset.univ : Finset (Fin k)) := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_image_of_injOn hproj_inj, hcard, Finset.card_univ, Fintype.card_fin]
  have hex_b : ∀ b : Fin k, ∃ c, (b, c) ∈ I := by
    intro b
    have hb : b ∈ I.image Prod.fst := himg_eq ▸ Finset.mem_univ b
    rcases Finset.mem_image.mp hb with ⟨⟨b', c⟩, hbc, hEq⟩
    dsimp only at hEq
    exact ⟨c, hEq ▸ hbc⟩
  let choice : Fin k → Cand := fun b ↦ (hex_b b).choose
  refine ⟨choice, fun b ↦ ⟨(hex_b b).choose_spec, hmem_cands _ (hex_b b).choose_spec⟩, ?_⟩
  intro b₁ b₂ x₁ x₂ hx₁ hx₂ heval
  set s : Slot := eval (choice b₁) x₁
  have hs : s ∈ slots := hslots b₁ (choice b₁) (hmem_cands _ (hex_b b₁).choose_spec) x₁ hx₁
  have hs_edge : (Sum.inr s : Fin k ⊕ Slot) ∈ (hashHypergraph bucket cands eval slots).edges :=
    Finset.mem_union_right _ (Finset.mem_map.mpr ⟨s, hs, rfl⟩)
  have h1_inc : (b₁, choice b₁) ∈ (hashHypergraph bucket cands eval slots).inc (Sum.inr s) := by
    change (b₁, choice b₁) ∈ if s ∈ slots then _ else ∅
    simp only [hs, ↓reduceIte, Finset.mem_filter]
    exact ⟨hI.subset_verts (hex_b b₁).choose_spec, x₁, hx₁, rfl⟩
  have h2_inc : (b₂, choice b₂) ∈ (hashHypergraph bucket cands eval slots).inc (Sum.inr s) := by
    change (b₂, choice b₂) ∈ if s ∈ slots then _ else ∅
    simp only [hs, ↓reduceIte, Finset.mem_filter]
    exact ⟨hI.subset_verts (hex_b b₂).choose_spec, x₂, hx₂, heval.symm⟩
  have hp_eq : (b₁, choice b₁) = (b₂, choice b₂) :=
    hI.eq_of_mem_inc hs_edge (hex_b b₁).choose_spec (hex_b b₂).choose_spec h1_inc h2_inc
  have hb_eq : b₁ = b₂ := (Prod.mk.inj hp_eq).1
  subst hb_eq
  refine ⟨rfl, hinj b₁ (choice b₁) (hmem_cands _ (hex_b b₁).choose_spec) hx₁ hx₂ heval⟩

end PerfectHashingApplication

end Papers.arxiv_2602_10781
