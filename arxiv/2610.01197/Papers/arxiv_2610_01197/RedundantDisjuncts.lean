module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kübra Tanınmış, Elisabeth Gaar, Jon
   Lee, Ivana Ljubić, Markus Sinnl, "On solving integer bilevel optimization problems with a
   non-convex quadratic follower objective function using disjunctive cuts", arXiv:2610.01197,
   https://arxiv.org/abs/2610.01197v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_01197.DisjunctiveCuts

/-!
# Redundant Disjunct Criteria, Reduced-CGLP Validity, and Binary Node Extreme Points

This module formalizes incumbent-relative redundant disjuncts, LP/IP/bilevel emptiness and
closed-form box-bound and optimality-based redundancy criteria, reduced-CGLP cut validity on
incumbent-improving bilevel-feasible solutions, CGLP-free pruning and single-disjunct special
cases, and the extreme-point property of integer solutions on binary node relaxations from
Sections 3.1, 4.2, and 4.3 of Tanınmış, Gaar, Lee, Ljubić, and Sinnl (`arXiv:2610.01197`), under
standard Lean axioms.

## Main declarations

- `NodeRelaxation.IsRedundantDisjunct`, `NodeRelaxation.isRedundantDisjunct_top_iff`,
  `NodeRelaxation.IsRedundantDisjunct.mono_ub`, `NodeRelaxation.lemma_generalRedundancy`:
  incumbent-relative disjunct redundancy and LP/IP/bilevel emptiness hierarchy.
- `ILPQILP.disjunct_follower_inter_slrRel_eq_empty`, `NodeRelaxation.lemma_Fischetti17redundant`:
  closed-form lower-level disjunct redundancy when `0 ≤ (B *ᵥ Δŷ) i`.
- `NodeRelaxation.HasBoxBounds`, `NodeRelaxation.lemma_unifiedRedundancy_gen`,
  `NodeRelaxation.lemma_unifiedRedundancy_lo`, `NodeRelaxation.lemma_unifiedRedundancy_hi`,
  `NodeRelaxation.lemma_unifiedRedundancy_linking`: local variable-box redundancy criteria.
- `NodeRelaxation.disjunctIPSet`, `NodeRelaxation.exists_min_disjunctIPSet`,
  `NodeRelaxation.lemma_RO`, `NodeRelaxation.lemma_RO_incumbent`: optimality-based redundancy via
  the integer subproblem over `P ∩ D_k(Δŷ) ∩ ℤ^n`.
- `NodeRelaxation.IsCGLPDualFeasibleOn.valid_on_improving_feasible`, `dummyPruneCut`,
  `NodeRelaxation.prune_of_all_redundant`, `ILPQILP.objDisjunctCut`,
  `NodeRelaxation.objDisjunctCut_valid_on_improving_feasible`,
  `ILPQILP.objDisjunctCut_eval_pos_of_mem_interior_tPlus`,
  `NodeRelaxation.mem_extremePoints_of_binary_intProd`: reduced-CGLP validity, CGLP-free special
  cases, and binary node extreme-point theorem (with a non-binary counterexample).

## Source correspondence

- `\label{section:redundantDisjunctions}` and `\label{lemma:generalRedundancy}` (`arxiv.tex`
  lines 587–603, Lemma 8): `NodeRelaxation.IsRedundantDisjunct`,
  `NodeRelaxation.isRedundantDisjunct_top_iff`, `NodeRelaxation.IsRedundantDisjunct.mono_ub`,
  `NodeRelaxation.lemma_generalRedundancy`.
- `\label{lemma:Fischetti17redundant}` (`arxiv.tex` lines 607–612, Lemma 9):
  `ILPQILP.disjunct_follower_inter_halfspace_eq_empty`,
  `ILPQILP.disjunct_follower_inter_slrRel_eq_empty`, `NodeRelaxation.lemma_Fischetti17redundant`.
- `\label{lemma:unifiedRedundancy}` and `\label{sec:redundancy_check}` (`arxiv.tex` lines 617–649
  and 797–804, Lemma 10): `NodeRelaxation.HasBoxBounds`,
  `NodeRelaxation.lemma_unifiedRedundancy_gen`, `NodeRelaxation.lemma_unifiedRedundancy_lo`,
  `NodeRelaxation.lemma_unifiedRedundancy_hi`, `NodeRelaxation.lemma_unifiedRedundancy_linking`.
- `\label{lemma:RO}` (`arxiv.tex` lines 653–668, Lemma 11): `NodeRelaxation.disjunctIPSet`,
  `NodeRelaxation.exists_min_disjunctIPSet`, `NodeRelaxation.lemma_RO`,
  `NodeRelaxation.lemma_RO_incumbent`.
- `\label{sec:implCGLP}` (`arxiv.tex` lines 666–668, 816–818, and 836–842):
  `NodeRelaxation.IsCGLPDualFeasibleOn.valid_on_improving_feasible`, `dummyPruneCut`,
  `NodeRelaxation.prune_of_all_redundant`, `ILPQILP.objDisjunctCut`,
  `NodeRelaxation.objDisjunctCut_valid_on_improving_feasible`,
  `ILPQILP.objDisjunctCut_eval_pos_of_mem_interior_tPlus`,
  `NodeRelaxation.mem_extremePoints_of_binary_intProd`,
  `nonbinary_intProd_not_extremePoints_counterexample`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_01197

open scoped Matrix
open Set

/-! ### Incumbent-relative redundant disjuncts and general emptiness hierarchy -/

section GeneralRedundancy

variable {n₁ n₂ m₁ m₂ mCut : ℕ} (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)

/-- A disjunct `D_k(Δŷ)` is redundant at node relaxation `P` with respect to incumbent upper bound
`UB : WithTop ℝ` if no bilevel-feasible point in `P ∩ D_k(Δŷ)` achieves a leader objective value
strictly smaller than `UB`. -/
def NodeRelaxation.IsRedundantDisjunct (UB : WithTop ℝ) (Δŷ : Fin n₂ → ℤ)
    (k : DisjunctIdx m₂ n₂) : Prop :=
  ∀ z ∈ Rnode.carrier ∩ Rnode.prob.disjunct Δŷ k ∩ Rnode.prob.feasibleSet,
    UB ≤ (Rnode.prob.leaderObj z : WithTop ℝ)

lemma NodeRelaxation.isRedundantDisjunct_def (UB : WithTop ℝ) (Δŷ : Fin n₂ → ℤ)
    (k : DisjunctIdx m₂ n₂) :
    Rnode.IsRedundantDisjunct UB Δŷ k =
      (∀ z ∈ Rnode.carrier ∩ Rnode.prob.disjunct Δŷ k ∩ Rnode.prob.feasibleSet,
        UB ≤ (Rnode.prob.leaderObj z : WithTop ℝ)) := by rfl

lemma NodeRelaxation.isRedundantDisjunct_iff {UB : WithTop ℝ} {Δŷ : Fin n₂ → ℤ}
    {k : DisjunctIdx m₂ n₂} :
    Rnode.IsRedundantDisjunct UB Δŷ k ↔
      ∀ z ∈ Rnode.carrier ∩ Rnode.prob.disjunct Δŷ k ∩ Rnode.prob.feasibleSet,
        UB ≤ (Rnode.prob.leaderObj z : WithTop ℝ) := by rfl

/-- Characterization of `IsRedundantDisjunct` for a finite incumbent bound `UB : ℝ`. -/
theorem NodeRelaxation.isRedundantDisjunct_coe_iff {UB : ℝ} {Δŷ : Fin n₂ → ℤ}
    {k : DisjunctIdx m₂ n₂} :
    Rnode.IsRedundantDisjunct (UB : WithTop ℝ) Δŷ k ↔
      ∀ z ∈ Rnode.carrier ∩ Rnode.prob.disjunct Δŷ k ∩ Rnode.prob.feasibleSet,
        UB ≤ Rnode.prob.leaderObj z := by
  simp only [isRedundantDisjunct_iff, WithTop.coe_le_coe]

/-- With no incumbent bound (`UB = ⊤`), `D_k(Δŷ)` is redundant if and only if
`P ∩ D_k(Δŷ) ∩ F = ∅`. -/
@[simp]
theorem NodeRelaxation.isRedundantDisjunct_top_iff {Δŷ : Fin n₂ → ℤ} {k : DisjunctIdx m₂ n₂} :
    Rnode.IsRedundantDisjunct ⊤ Δŷ k ↔
      Rnode.carrier ∩ Rnode.prob.disjunct Δŷ k ∩ Rnode.prob.feasibleSet = ∅ := by
  rw [Rnode.isRedundantDisjunct_iff]
  refine ⟨fun h ↦ eq_empty_iff_forall_notMem.mpr fun z hz ↦
    WithTop.coe_ne_top (top_le_iff.mp (h z hz)), fun hemp z hz ↦ ?_⟩
  rw [hemp] at hz
  exact False.elim (notMem_empty z hz)

/-- Tightening the incumbent upper bound from `UB₁` to `UB₂ ≤ UB₁` preserves disjunct
redundancy. -/
theorem NodeRelaxation.IsRedundantDisjunct.mono_ub {Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut}
    {UB₁ UB₂ : WithTop ℝ} {Δŷ : Fin n₂ → ℤ} {k : DisjunctIdx m₂ n₂}
    (hUB : UB₂ ≤ UB₁) (hred : Rnode.IsRedundantDisjunct UB₁ Δŷ k) :
    Rnode.IsRedundantDisjunct UB₂ Δŷ k :=
  Rnode.isRedundantDisjunct_iff.mpr fun z hz ↦
    hUB.trans (Rnode.isRedundantDisjunct_iff.mp hred z hz)

/-- LP-infeasibility `D_k(Δŷ) ∩ P = ∅` implies IP-infeasibility `D_k(Δŷ) ∩ P ∩ ℤ^n = ∅`. -/
theorem NodeRelaxation.disjunct_inter_intProd_eq_empty_of_lp {Δŷ : Fin n₂ → ℤ}
    {k : DisjunctIdx m₂ n₂} (hLP : Rnode.prob.disjunct Δŷ k ∩ Rnode.carrier = ∅) :
    Rnode.prob.disjunct Δŷ k ∩ Rnode.carrier ∩ intProd n₁ n₂ = ∅ := by
  rw [hLP, empty_inter]

/-- IP-infeasibility `D_k(Δŷ) ∩ P ∩ ℤ^n = ∅` implies bilevel-infeasibility
`D_k(Δŷ) ∩ P ∩ F = ∅` because `F ⊆ ℤ^n`. -/
theorem NodeRelaxation.disjunct_inter_feasibleSet_eq_empty_of_ip {Δŷ : Fin n₂ → ℤ}
    {k : DisjunctIdx m₂ n₂}
    (hIP : Rnode.prob.disjunct Δŷ k ∩ Rnode.carrier ∩ intProd n₁ n₂ = ∅) :
    Rnode.prob.disjunct Δŷ k ∩ Rnode.carrier ∩ Rnode.prob.feasibleSet = ∅ :=
  eq_empty_of_subset (inter_subset_inter_right _ Rnode.prob.feasibleSet_subset_intProd) hIP

/-- Bilevel-infeasibility `D_k(Δŷ) ∩ P ∩ F = ∅` implies `IsRedundantDisjunct UB Δŷ k` for every
`UB : WithTop ℝ`. -/
theorem NodeRelaxation.isRedundantDisjunct_of_bilevel_empty {UB : WithTop ℝ}
    {Δŷ : Fin n₂ → ℤ} {k : DisjunctIdx m₂ n₂}
    (hBF : Rnode.prob.disjunct Δŷ k ∩ Rnode.carrier ∩ Rnode.prob.feasibleSet = ∅) :
    Rnode.IsRedundantDisjunct UB Δŷ k := by
  rw [Rnode.isRedundantDisjunct_iff]
  rintro z ⟨⟨hzC, hzD⟩, hzF⟩
  have hz : z ∈ Rnode.prob.disjunct Δŷ k ∩ Rnode.carrier ∩ Rnode.prob.feasibleSet :=
    ⟨⟨hzD, hzC⟩, hzF⟩
  rw [hBF] at hz
  exact False.elim (notMem_empty z hz)

/-- Sufficient emptiness conditions for disjunct redundancy: if `D_k(Δŷ) ∩ P = ∅` (LP),
`D_k(Δŷ) ∩ P ∩ ℤ^n = ∅` (IP), or `D_k(Δŷ) ∩ P ∩ F = ∅` (bilevel), then `D_k(Δŷ)` is redundant
for every incumbent bound `UB`. -/
theorem NodeRelaxation.lemma_generalRedundancy {UB : WithTop ℝ} {Δŷ : Fin n₂ → ℤ}
    {k : DisjunctIdx m₂ n₂}
    (h : Rnode.prob.disjunct Δŷ k ∩ Rnode.carrier = ∅ ∨
      Rnode.prob.disjunct Δŷ k ∩ Rnode.carrier ∩ intProd n₁ n₂ = ∅ ∨
      Rnode.prob.disjunct Δŷ k ∩ Rnode.carrier ∩ Rnode.prob.feasibleSet = ∅) :
    Rnode.IsRedundantDisjunct UB Δŷ k := by
  rcases h with hLP | hIP | hBF
  · exact Rnode.isRedundantDisjunct_of_bilevel_empty
      (Rnode.disjunct_inter_feasibleSet_eq_empty_of_ip
        (Rnode.disjunct_inter_intProd_eq_empty_of_lp hLP))
  · exact Rnode.isRedundantDisjunct_of_bilevel_empty
      (Rnode.disjunct_inter_feasibleSet_eq_empty_of_ip hIP)
  · exact Rnode.isRedundantDisjunct_of_bilevel_empty hBF

end GeneralRedundancy

/-! ### Closed-form lower-level disjunct redundancy when `(B *ᵥ Δŷ) i ≥ 0` -/

section FischettiRedundancy

variable {n₁ n₂ m₁ m₂ mCut : ℕ}

/-- Whenever `0 ≤ (P.B *ᵥ Δŷ) i`, the lower-level disjunct `Dᵢ(Δŷ)` has empty intersection with
the single lower-level half-space `{(x, y) | Aᵢ x + Bᵢ y ≥ fᵢ}`. -/
theorem ILPQILP.disjunct_follower_inter_halfspace_eq_empty (P : ILPQILP n₁ n₂ m₁ m₂)
    {Δŷ : Fin n₂ → ℤ} {i : Fin m₂} (hB : 0 ≤ (P.B *ᵥ Δŷ) i) :
    P.disjunct Δŷ (.follower i) ∩
      {z | (P.f i : ℝ) ≤ (P.A.map Int.cast *ᵥ z.1) i + (P.B.map Int.cast *ᵥ z.2) i} = ∅ := by
  ext z
  simp only [mem_inter_iff, P.disjunct_follower_iff, mem_ofPred_eq, mem_empty_iff_false,
    iff_false, not_and]
  intro hD hH
  have hB_add : (P.B.map Int.cast *ᵥ (z.2 + Pi.intCastAddMonoidHom (Fin n₂) Δŷ)) i =
      (P.B.map Int.cast *ᵥ z.2) i + ((P.B *ᵥ Δŷ) i : ℝ) := by
    rw [Matrix.mulVec_add, Pi.add_apply]
    congr 1; simp [Matrix.mulVec, dotProduct, Pi.intCastAddMonoidHom_apply]
  have hB_real : (0 : ℝ) ≤ ((P.B *ᵥ Δŷ) i : ℝ) := by exact_mod_cast hB
  linarith

/-- Whenever `0 ≤ (P.B *ᵥ Δŷ) i`, the lower-level disjunct `Dᵢ(Δŷ)` is disjoint from `ccrSLR`. -/
theorem ILPQILP.disjunct_follower_inter_slrRel_eq_empty (P : ILPQILP n₁ n₂ m₁ m₂)
    {Δŷ : Fin n₂ → ℤ} {i : Fin m₂} (hB : 0 ≤ (P.B *ᵥ Δŷ) i) :
    P.disjunct Δŷ (.follower i) ∩ P.slrRel = ∅ :=
  eq_empty_of_subset
    (inter_subset_inter_right _ fun _ hz ↦
      (P.followerConstrReal_iff.mp (P.mem_slrRel_iff.mp hz).2).1 i)
    (P.disjunct_follower_inter_halfspace_eq_empty hB)

/-- Whenever `0 ≤ (Rnode.prob.B *ᵥ Δŷ) i`, the lower-level disjunct `Dᵢ(Δŷ)` has empty
intersection with `P` and is therefore redundant for every incumbent bound `UB`. -/
theorem NodeRelaxation.lemma_Fischetti17redundant (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    {Δŷ : Fin n₂ → ℤ} {i : Fin m₂} (UB : WithTop ℝ) (hB : 0 ≤ (Rnode.prob.B *ᵥ Δŷ) i) :
    Rnode.prob.disjunct Δŷ (.follower i) ∩ Rnode.carrier = ∅ ∧
      Rnode.IsRedundantDisjunct UB Δŷ (.follower i) := by
  have hLP : Rnode.prob.disjunct Δŷ (.follower i) ∩ Rnode.carrier = ∅ :=
    eq_empty_of_subset (inter_subset_inter_right _ Rnode.carrier_subset_slrRel)
      (Rnode.prob.disjunct_follower_inter_slrRel_eq_empty hB)
  exact ⟨hLP, Rnode.lemma_generalRedundancy (Or.inl hLP)⟩

end FischettiRedundancy

/-! ### Unified local variable-bound redundancy criteria -/

section UnifiedBoxRedundancy

variable {n₁ n₂ m₁ m₂ mCut : ℕ} (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)

/-- Local integer variable box `[xLo, xHi] × [yLo, yHi]` enclosing the node relaxation `P`. -/
def NodeRelaxation.HasBoxBounds (xLo xHi : Fin n₁ → ℤ) (yLo yHi : Fin n₂ → ℤ) : Prop :=
  ∀ z ∈ Rnode.carrier,
    (∀ j, (xLo j : ℝ) ≤ z.1 j ∧ z.1 j ≤ (xHi j : ℝ)) ∧
    (∀ j, (yLo j : ℝ) ≤ z.2 j ∧ z.2 j ≤ (yHi j : ℝ))

lemma NodeRelaxation.hasBoxBounds_def (xLo xHi : Fin n₁ → ℤ) (yLo yHi : Fin n₂ → ℤ) :
    Rnode.HasBoxBounds xLo xHi yLo yHi =
      (∀ z ∈ Rnode.carrier,
        (∀ j, (xLo j : ℝ) ≤ z.1 j ∧ z.1 j ≤ (xHi j : ℝ)) ∧
        (∀ j, (yLo j : ℝ) ≤ z.2 j ∧ z.2 j ≤ (yHi j : ℝ))) := by rfl

@[simp]
lemma NodeRelaxation.hasBoxBounds_iff {xLo xHi : Fin n₁ → ℤ} {yLo yHi : Fin n₂ → ℤ} :
    Rnode.HasBoxBounds xLo xHi yLo yHi ↔
      ∀ z ∈ Rnode.carrier,
        (∀ j, (xLo j : ℝ) ≤ z.1 j ∧ z.1 j ≤ (xHi j : ℝ)) ∧
        (∀ j, (yLo j : ℝ) ≤ z.2 j ∧ z.2 j ≤ (yHi j : ℝ)) := by rfl

/-- Any node relaxation inherits the global follower bounds `[ℓ, u]` from `ccrSLR` alongside any
valid leader bounds `[xLo, xHi]`. -/
theorem NodeRelaxation.hasBoxBounds_of_leader_bounds {xLo xHi : Fin n₁ → ℤ}
    (hx : ∀ z ∈ Rnode.carrier, ∀ j, (xLo j : ℝ) ≤ z.1 j ∧ z.1 j ≤ (xHi j : ℝ)) :
    Rnode.HasBoxBounds xLo xHi Rnode.prob.ℓ Rnode.prob.u :=
  Rnode.hasBoxBounds_iff.mpr fun z hz ↦
    ⟨hx z hz, (Rnode.prob.followerConstrReal_iff.mp
      (Rnode.prob.mem_slrRel_iff.mp (Rnode.carrier_subset_slrRel hz)).2).2⟩

/-- On the root node relaxation, leader bounds on `ccrSLR` combine with `[ℓ, u]` to satisfy
`HasBoxBounds`. -/
theorem ILPQILP.hasBoxBounds_rootNodeRelaxation (P : ILPQILP n₁ n₂ m₁ m₂) {xLo xHi : Fin n₁ → ℤ}
    (hx : ∀ z ∈ P.slrRel, ∀ j, (xLo j : ℝ) ≤ z.1 j ∧ z.1 j ≤ (xHi j : ℝ)) :
    P.rootNodeRelaxation.HasBoxBounds xLo xHi P.ℓ P.u := by
  simpa using P.rootNodeRelaxation.hasBoxBounds_of_leader_bounds (xLo := xLo) (xHi := xHi)
    fun z hz ↦ hx z (by simpa using hz)

/-- Under `IsBoundedSLR`, every node relaxation admits integer leader bounds `xLo ≤ xHi` such that
`HasBoxBounds xLo xHi ℓ u` holds. -/
theorem NodeRelaxation.exists_hasBoxBounds_of_isBoundedSLR (hbdd : Rnode.prob.IsBoundedSLR) :
    ∃ xLo xHi : Fin n₁ → ℤ, (∀ j, xLo j ≤ xHi j) ∧
      Rnode.HasBoxBounds xLo xHi Rnode.prob.ℓ Rnode.prob.u := by
  obtain ⟨xLo, xHi, hle, hbox⟩ := Rnode.prob.exists_intBox_slrRel hbdd
  exact ⟨xLo, xHi, hle, Rnode.hasBoxBounds_of_leader_bounds
    fun z hz ↦ hbox z (Rnode.carrier_subset_slrRel hz)⟩

private lemma mul_le_max_of_mem_Icc {c a b t : ℝ} (ht : a ≤ t ∧ t ≤ b) :
    c * t ≤ max (c * a) (c * b) := by
  rcases le_or_gt 0 c with hc | hc
  · exact (mul_le_mul_of_nonneg_left ht.2 hc).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_left ht.1 hc.le).trans (le_max_left _ _)

private lemma carrier_eq_empty_of_not_box_le {xLo xHi : Fin n₁ → ℤ} {yLo yHi : Fin n₂ → ℤ}
    (hbox : Rnode.HasBoxBounds xLo xHi yLo yHi)
    (hnot : ¬ ((∀ j, xLo j ≤ xHi j) ∧ (∀ j, yLo j ≤ yHi j))) :
    Rnode.carrier = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun z hz ↦ hnot ?_
  obtain ⟨hx, hy⟩ := Rnode.hasBoxBounds_iff.mp hbox z hz
  exact ⟨fun j ↦ Int.cast_le.mp ((hx j).1.trans (hx j).2),
    fun j ↦ Int.cast_le.mp ((hy j).1.trans (hy j).2)⟩

private lemma sum_max_single_mul {n : ℕ} (j : Fin n) (c : ℝ) (lo hi : Fin n → ℤ) :
    (∑ j' : Fin n, max ((Pi.single j c : Fin n → ℝ) j' * (lo j' : ℝ))
      ((Pi.single j c : Fin n → ℝ) j' * (hi j' : ℝ))) =
      max (c * (lo j : ℝ)) (c * (hi j : ℝ)) := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'; simp [Pi.single_eq_of_ne hj']
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

private lemma sum_max_neg_int_mul {n : ℕ} (w lo hi : Fin n → ℤ) :
    (∑ j : Fin n, max (-(w j : ℝ) * (lo j : ℝ)) (-(w j : ℝ) * (hi j : ℝ))) =
      -(((∑ j : Fin n, min (w j * lo j) (w j * hi j)) : ℤ) : ℝ) := by
  push_cast
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [neg_mul, neg_mul, max_neg_neg]

/-- General box-relaxation redundancy criterion: if the maximum of `G_k x + H_k y` over
`[xLo, xHi] × [yLo, yHi]` does not exceed `s_k - 1`, then `D_k(Δŷ) ∩ P = ∅` and `D_k(Δŷ)` is
redundant. -/
theorem NodeRelaxation.lemma_unifiedRedundancy_gen {xLo xHi : Fin n₁ → ℤ}
    {yLo yHi : Fin n₂ → ℤ} {Δŷ : Fin n₂ → ℤ} {k : DisjunctIdx m₂ n₂} (UB : WithTop ℝ)
    (hbox : Rnode.HasBoxBounds xLo xHi yLo yHi)
    (hsum :
      (∑ j : Fin n₁,
          max (Rnode.prob.disjunctRowG k j * (xLo j : ℝ))
            (Rnode.prob.disjunctRowG k j * (xHi j : ℝ))) +
        (∑ j : Fin n₂,
          max (Rnode.prob.disjunctRowH Δŷ k j * (yLo j : ℝ))
            (Rnode.prob.disjunctRowH Δŷ k j * (yHi j : ℝ))) ≤
        Rnode.prob.disjunctRhs Δŷ k - 1) :
    Rnode.prob.disjunct Δŷ k ∩ Rnode.carrier = ∅ ∧ Rnode.IsRedundantDisjunct UB Δŷ k := by
  have hLP : Rnode.prob.disjunct Δŷ k ∩ Rnode.carrier = ∅ := by
    ext z
    simp only [mem_inter_iff, Rnode.prob.mem_disjunct_iff, mem_empty_iff_false, iff_false,
      not_and]
    intro hD hzC
    obtain ⟨hx, hy⟩ := Rnode.hasBoxBounds_iff.mp hbox z hzC
    have hG := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      mul_le_max_of_mem_Icc (c := Rnode.prob.disjunctRowG k j) (hx j)
    have hH := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      mul_le_max_of_mem_Icc (c := Rnode.prob.disjunctRowH Δŷ k j) (hy j)
    simp only [dotProduct] at hD
    linarith
  exact ⟨hLP, Rnode.lemma_generalRedundancy (Or.inl hLP)⟩

/-- Local lower-bound disjunct redundancy: if `ℓ_j - yLo_j - 1 < Δŷ_j`, then `D_j^ℓ(Δŷ) ∩ P = ∅`
and `D_j^ℓ(Δŷ)` is redundant. -/
theorem NodeRelaxation.lemma_unifiedRedundancy_lo {xLo xHi : Fin n₁ → ℤ}
    {yLo yHi : Fin n₂ → ℤ} {Δŷ : Fin n₂ → ℤ} {j : Fin n₂} (UB : WithTop ℝ)
    (hbox : Rnode.HasBoxBounds xLo xHi yLo yHi) (hlo : Rnode.prob.ℓ j - yLo j - 1 < Δŷ j) :
    Rnode.prob.disjunct Δŷ (.lo j) ∩ Rnode.carrier = ∅ ∧
      Rnode.IsRedundantDisjunct UB Δŷ (.lo j) := by
  by_cases hle : (∀ j', xLo j' ≤ xHi j') ∧ (∀ j', yLo j' ≤ yHi j')
  · refine Rnode.lemma_unifiedRedundancy_gen UB hbox ?_
    rw [Rnode.prob.disjunctRowG_lo, Rnode.prob.disjunctRowH_lo, Rnode.prob.disjunctRhs_lo,
      sum_max_single_mul]
    simp only [Pi.zero_apply, zero_mul, max_self, Finset.sum_const_zero, zero_add, neg_one_mul]
    rw [max_eq_left (neg_le_neg (Int.cast_le.mpr (hle.2 j)))]
    have hlo_real : (Rnode.prob.ℓ j : ℝ) - (yLo j : ℝ) ≤ (Δŷ j : ℝ) := by
      exact_mod_cast (show Rnode.prob.ℓ j - yLo j ≤ Δŷ j by omega)
    linarith
  · have hemp : Rnode.prob.disjunct Δŷ (.lo j) ∩ Rnode.carrier = ∅ := by
      rw [carrier_eq_empty_of_not_box_le Rnode hbox hle, inter_empty]
    exact ⟨hemp, Rnode.lemma_generalRedundancy (Or.inl hemp)⟩

/-- Local upper-bound disjunct redundancy: if `Δŷ_j < u_j - yHi_j + 1`, then `D_j^u(Δŷ) ∩ P = ∅`
and `D_j^u(Δŷ)` is redundant. -/
theorem NodeRelaxation.lemma_unifiedRedundancy_hi {xLo xHi : Fin n₁ → ℤ}
    {yLo yHi : Fin n₂ → ℤ} {Δŷ : Fin n₂ → ℤ} {j : Fin n₂} (UB : WithTop ℝ)
    (hbox : Rnode.HasBoxBounds xLo xHi yLo yHi) (hhi : Δŷ j < Rnode.prob.u j - yHi j + 1) :
    Rnode.prob.disjunct Δŷ (.hi j) ∩ Rnode.carrier = ∅ ∧
      Rnode.IsRedundantDisjunct UB Δŷ (.hi j) := by
  by_cases hle : (∀ j', xLo j' ≤ xHi j') ∧ (∀ j', yLo j' ≤ yHi j')
  · refine Rnode.lemma_unifiedRedundancy_gen UB hbox ?_
    rw [Rnode.prob.disjunctRowG_hi, Rnode.prob.disjunctRowH_hi, Rnode.prob.disjunctRhs_hi,
      sum_max_single_mul]
    simp only [Pi.zero_apply, zero_mul, max_self, Finset.sum_const_zero, zero_add, one_mul]
    rw [max_eq_right (Int.cast_le.mpr (hle.2 j))]
    have hhi_real : (Δŷ j : ℝ) ≤ (Rnode.prob.u j : ℝ) - (yHi j : ℝ) := by
      exact_mod_cast (show Δŷ j ≤ Rnode.prob.u j - yHi j by omega)
    linarith
  · have hemp : Rnode.prob.disjunct Δŷ (.hi j) ∩ Rnode.carrier = ∅ := by
      rw [carrier_eq_empty_of_not_box_le Rnode hbox hle, inter_empty]
    exact ⟨hemp, Rnode.lemma_generalRedundancy (Or.inl hemp)⟩

/-- Equivalent non-strict integer bound form `ℓ_j - yLo_j ≤ Δŷ_j` for lower-bound disjunct
redundancy. -/
theorem NodeRelaxation.lemma_unifiedRedundancy_lo_of_le {xLo xHi : Fin n₁ → ℤ}
    {yLo yHi : Fin n₂ → ℤ} {Δŷ : Fin n₂ → ℤ} {j : Fin n₂} (UB : WithTop ℝ)
    (hbox : Rnode.HasBoxBounds xLo xHi yLo yHi) (hlo : Rnode.prob.ℓ j - yLo j ≤ Δŷ j) :
    Rnode.prob.disjunct Δŷ (.lo j) ∩ Rnode.carrier = ∅ ∧
      Rnode.IsRedundantDisjunct UB Δŷ (.lo j) :=
  Rnode.lemma_unifiedRedundancy_lo UB hbox (by omega)

/-- Equivalent non-strict integer bound form `Δŷ_j ≤ u_j - yHi_j` for upper-bound disjunct
redundancy. -/
theorem NodeRelaxation.lemma_unifiedRedundancy_hi_of_le {xLo xHi : Fin n₁ → ℤ}
    {yLo yHi : Fin n₂ → ℤ} {Δŷ : Fin n₂ → ℤ} {j : Fin n₂} (UB : WithTop ℝ)
    (hbox : Rnode.HasBoxBounds xLo xHi yLo yHi) (hhi : Δŷ j ≤ Rnode.prob.u j - yHi j) :
    Rnode.prob.disjunct Δŷ (.hi j) ∩ Rnode.carrier = ∅ ∧
      Rnode.IsRedundantDisjunct UB Δŷ (.hi j) :=
  Rnode.lemma_unifiedRedundancy_hi UB hbox (by omega)

/-- With root follower bounds `yLo = ℓ` and `yHi = u`, any nonnegative component `0 ≤ Δŷ_j` makes
the lower-bound disjunct `D_j^ℓ(Δŷ)` redundant. -/
theorem NodeRelaxation.isRedundantDisjunct_lo_of_root_bounds {xLo xHi : Fin n₁ → ℤ}
    {Δŷ : Fin n₂ → ℤ} {j : Fin n₂} (UB : WithTop ℝ)
    (hbox : Rnode.HasBoxBounds xLo xHi Rnode.prob.ℓ Rnode.prob.u) (hnn : 0 ≤ Δŷ j) :
    Rnode.IsRedundantDisjunct UB Δŷ (.lo j) :=
  (Rnode.lemma_unifiedRedundancy_lo UB hbox (by omega)).2

/-- With root follower bounds `yLo = ℓ` and `yHi = u`, any nonpositive component `Δŷ_j ≤ 0` makes
the upper-bound disjunct `D_j^u(Δŷ)` redundant. -/
theorem NodeRelaxation.isRedundantDisjunct_hi_of_root_bounds {xLo xHi : Fin n₁ → ℤ}
    {Δŷ : Fin n₂ → ℤ} {j : Fin n₂} (UB : WithTop ℝ)
    (hbox : Rnode.HasBoxBounds xLo xHi Rnode.prob.ℓ Rnode.prob.u) (hnp : Δŷ j ≤ 0) :
    Rnode.IsRedundantDisjunct UB Δŷ (.hi j) :=
  (Rnode.lemma_unifiedRedundancy_hi UB hbox (by omega)).2

/-- Local box-bound redundancy for lower-level disjunct `Dᵢ(Δŷ)` derived from the general box
criterion via `max (-a) (-b) = -min a b`. -/
theorem NodeRelaxation.lemma_unifiedRedundancy_linking {xLo xHi : Fin n₁ → ℤ}
    {yLo yHi : Fin n₂ → ℤ} {Δŷ : Fin n₂ → ℤ} {i : Fin m₂} (UB : WithTop ℝ)
    (hbox : Rnode.HasBoxBounds xLo xHi yLo yHi)
    (hlink :
      Rnode.prob.f i - (Rnode.prob.B *ᵥ Δŷ) i ≤
        (∑ j : Fin n₁, min (Rnode.prob.A i j * xLo j) (Rnode.prob.A i j * xHi j)) +
          (∑ j : Fin n₂, min (Rnode.prob.B i j * yLo j) (Rnode.prob.B i j * yHi j))) :
    Rnode.prob.disjunct Δŷ (.follower i) ∩ Rnode.carrier = ∅ ∧
      Rnode.IsRedundantDisjunct UB Δŷ (.follower i) := by
  refine Rnode.lemma_unifiedRedundancy_gen UB hbox ?_
  have hlink_real := Int.cast_le (R := ℝ).mpr hlink
  rw [Int.cast_add] at hlink_real
  rw [Rnode.prob.disjunctRowG_follower, Rnode.prob.disjunctRowH_follower,
    Rnode.prob.disjunctRhs_follower, sum_max_neg_int_mul, sum_max_neg_int_mul]
  have hB : (Rnode.prob.B.map Int.cast *ᵥ Pi.intCastAddMonoidHom (Fin n₂) Δŷ) i =
      ((Rnode.prob.B *ᵥ Δŷ) i : ℝ) := by
    simp [Matrix.mulVec, dotProduct, Pi.intCastAddMonoidHom_apply]
  rw [hB]; push_cast at hlink_real ⊢; linarith

end UnifiedBoxRedundancy

/-! ### Optimality-based disjunct redundancy via integer subproblems -/

section OptimalityRedundancy

variable {n₁ n₂ m₁ m₂ mCut : ℕ} (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)

/-- Integer feasible set `P ∩ D_k(Δŷ) ∩ ℤ^n` of the disjunct-specific ILP subproblem. -/
def NodeRelaxation.disjunctIPSet (Δŷ : Fin n₂ → ℤ) (k : DisjunctIdx m₂ n₂) :
    Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
  Rnode.carrier ∩ Rnode.prob.disjunct Δŷ k ∩ intProd n₁ n₂

lemma NodeRelaxation.disjunctIPSet_def (Δŷ : Fin n₂ → ℤ) (k : DisjunctIdx m₂ n₂) :
    Rnode.disjunctIPSet Δŷ k = Rnode.carrier ∩ Rnode.prob.disjunct Δŷ k ∩ intProd n₁ n₂ := by rfl

@[simp]
lemma NodeRelaxation.mem_disjunctIPSet_iff {Δŷ : Fin n₂ → ℤ} {k : DisjunctIdx m₂ n₂}
    {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} :
    z ∈ Rnode.disjunctIPSet Δŷ k ↔
      z ∈ Rnode.carrier ∩ Rnode.prob.disjunct Δŷ k ∧ z ∈ intProd n₁ n₂ := by rfl

/-- Under `IsBoundedSLR`, the disjunct integer set `P ∩ D_k(Δŷ) ∩ ℤ^n` is finite. -/
theorem NodeRelaxation.finite_disjunctIPSet (hbdd : Rnode.prob.IsBoundedSLR)
    (Δŷ : Fin n₂ → ℤ) (k : DisjunctIdx m₂ n₂) :
    (Rnode.disjunctIPSet Δŷ k).Finite :=
  (Rnode.finite_carrier_inter_intProd_of_isBoundedSLR hbdd).subset fun _ ⟨⟨hzC, _⟩, hzI⟩ ↦
    ⟨hzC, hzI⟩

/-- Under `IsBoundedSLR`, the image of `P ∩ D_k(Δŷ) ∩ ℤ^n` under `leaderObj` is bounded below. -/
theorem NodeRelaxation.bddBelow_image_leaderObj_disjunctIPSet (hbdd : Rnode.prob.IsBoundedSLR)
    (Δŷ : Fin n₂ → ℤ) (k : DisjunctIdx m₂ n₂) :
    BddBelow (Rnode.prob.leaderObj '' Rnode.disjunctIPSet Δŷ k) :=
  ((Rnode.finite_disjunctIPSet hbdd Δŷ k).image Rnode.prob.leaderObj).bddBelow

/-- Under `IsBoundedSLR`, whenever `P ∩ D_k(Δŷ) ∩ ℤ^n` is nonempty, the leader objective attains
its infimum on `P ∩ D_k(Δŷ) ∩ ℤ^n`. -/
theorem NodeRelaxation.exists_min_disjunctIPSet (hbdd : Rnode.prob.IsBoundedSLR)
    {Δŷ : Fin n₂ → ℤ} {k : DisjunctIdx m₂ n₂} (hne : (Rnode.disjunctIPSet Δŷ k).Nonempty) :
    ∃ zMin ∈ Rnode.disjunctIPSet Δŷ k,
      Rnode.prob.leaderObj zMin = sInf (Rnode.prob.leaderObj '' Rnode.disjunctIPSet Δŷ k) := by
  classical
  let s := (Rnode.finite_disjunctIPSet hbdd Δŷ k).toFinset
  obtain ⟨zMin, hzMem, hzMin⟩ :=
    s.exists_min_image Rnode.prob.leaderObj ((Set.Finite.toFinset_nonempty _).mpr hne)
  have hzIP : zMin ∈ Rnode.disjunctIPSet Δŷ k := (Set.Finite.mem_toFinset _).mp hzMem
  refine ⟨zMin, hzIP, le_antisymm (le_csInf (hne.image Rnode.prob.leaderObj) ?_)
    (csInf_le (Rnode.bddBelow_image_leaderObj_disjunctIPSet hbdd Δŷ k) ⟨zMin, hzIP, rfl⟩)⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hzMin z ((Set.Finite.mem_toFinset _).mpr hz)

/-- Optimality-based disjunct redundancy: under `IsBoundedSLR`, if `P ∩ D_k(Δŷ) ∩ ℤ^n` is nonempty
and its minimum leader objective value is at least `UB`, then `D_k(Δŷ)` is redundant with respect
to `UB`. -/
theorem NodeRelaxation.lemma_RO (hbdd : Rnode.prob.IsBoundedSLR) {UB : ℝ}
    {Δŷ : Fin n₂ → ℤ} {k : DisjunctIdx m₂ n₂} (hne : (Rnode.disjunctIPSet Δŷ k).Nonempty)
    (hUB : UB ≤ sInf (Rnode.prob.leaderObj '' Rnode.disjunctIPSet Δŷ k)) :
    Rnode.IsRedundantDisjunct (UB : WithTop ℝ) Δŷ k := by
  obtain ⟨zMin, _, hzEq⟩ := Rnode.exists_min_disjunctIPSet hbdd hne
  rw [Rnode.isRedundantDisjunct_coe_iff]
  rintro z ⟨⟨hzC, hzD⟩, hzF⟩
  have hzIP : z ∈ Rnode.disjunctIPSet Δŷ k :=
    Rnode.mem_disjunctIPSet_iff.mpr ⟨⟨hzC, hzD⟩, Rnode.prob.feasibleSet_subset_intProd hzF⟩
  have hle : Rnode.prob.leaderObj zMin ≤ Rnode.prob.leaderObj z :=
    hzEq ▸ csInf_le (Rnode.bddBelow_image_leaderObj_disjunctIPSet hbdd Δŷ k) ⟨z, hzIP, rfl⟩
  exact (hUB.trans hzEq.symm.le).trans hle

/-- Specialization of optimality-based redundancy to an incumbent solution `zInc ∈ F`:
`D_k(Δŷ)` is redundant at `UB = leaderObj zInc`, and if any global bilevel optimum lies in
`P ∩ D_k(Δŷ)`, then `zInc` itself is globally bilevel-optimal. -/
theorem NodeRelaxation.lemma_RO_incumbent (hbdd : Rnode.prob.IsBoundedSLR)
    {zInc : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} (hzInc : zInc ∈ Rnode.prob.feasibleSet)
    {Δŷ : Fin n₂ → ℤ} {k : DisjunctIdx m₂ n₂} (hne : (Rnode.disjunctIPSet Δŷ k).Nonempty)
    (hUB : Rnode.prob.leaderObj zInc ≤ sInf (Rnode.prob.leaderObj '' Rnode.disjunctIPSet Δŷ k)) :
    Rnode.IsRedundantDisjunct (Rnode.prob.leaderObj zInc : WithTop ℝ) Δŷ k ∧
      ∀ zOpt ∈ Rnode.carrier ∩ Rnode.prob.disjunct Δŷ k,
        Rnode.prob.IsBilevelOptimal zOpt → Rnode.prob.IsBilevelOptimal zInc := by
  have hred := Rnode.lemma_RO hbdd hne hUB
  refine ⟨hred, fun zOpt hzOpt_mem hzOpt ↦ ?_⟩
  obtain ⟨hzOptF, hzOptMin⟩ := Rnode.prob.isBilevelOptimal_iff.mp hzOpt
  have hle := Rnode.isRedundantDisjunct_coe_iff.mp hred zOpt ⟨hzOpt_mem, hzOptF⟩
  exact Rnode.prob.isBilevelOptimal_iff.mpr ⟨hzInc, fun w hw ↦ hle.trans (hzOptMin w hw)⟩

end OptimalityRedundancy

/-! ### Reduced-CGLP cut validity, CGLP-free special cases, and binary extreme points -/

section ReducedCGLPAndSpecialCases

variable {n₁ n₂ m₁ m₂ mCut : ℕ}

/-- Any dual-feasible cut `(cut, mult)` on an active disjunct subset `active` where all omitted
disjuncts `k ∉ active` are redundant for `UB` is valid on every incumbent-improving
bilevel-feasible solution in `P`. -/
theorem NodeRelaxation.IsCGLPDualFeasibleOn.valid_on_improving_feasible
    {Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut} {active : Finset (DisjunctIdx m₂ n₂)}
    {UB : WithTop ℝ} {Δŷ : Fin n₂ → ℤ} {cut : CGLPCut n₁ n₂} {mult : CGLPDualMult m₁ m₂ n₂ mCut}
    (hdual : Rnode.IsCGLPDualFeasibleOn active Δŷ cut mult)
    (hdir : Rnode.prob.R *ᵥ Δŷ ≠ 0 ∨ Rnode.prob.g ⬝ᵥ Δŷ < 0)
    (hred : ∀ k, k ∉ active → Rnode.IsRedundantDisjunct UB Δŷ k) :
    ∀ z ∈ Rnode.prob.feasibleSet ∩ Rnode.carrier,
      (Rnode.prob.leaderObj z : WithTop ℝ) < UB → cut.eval z ≤ 0 := by
  rintro z ⟨hzFeas, hzP⟩ hlt
  obtain ⟨k, hzD⟩ := mem_iUnion.mp (Rnode.prob.feasibleSet_subset_iUnion_disjunct hdir hzFeas)
  by_cases hk : k ∈ active
  · exact hdual.eval_le_zero_of_mem_inter_disjunct hk hzP hzD
  · exact False.elim (not_le_of_gt hlt
      (Rnode.isRedundantDisjunct_iff.mp (hred k hk) z ⟨⟨hzP, hzD⟩, hzFeas⟩))

/-- Contradictory pruning inequality `0ᵀ x + 0ᵀ y + 1 ≤ 0` (`0 x + 0 y ≤ -1`) inserted when all
disjuncts are redundant. -/
def dummyPruneCut {n₁ n₂ : ℕ} : CGLPCut n₁ n₂ := ⟨0, 0, 1⟩

lemma dummyPruneCut_def : (dummyPruneCut : CGLPCut n₁ n₂) = ⟨0, 0, 1⟩ := by rfl

@[simp] lemma dummyPruneCut_α : (dummyPruneCut : CGLPCut n₁ n₂).α = 0 := by rfl
@[simp] lemma dummyPruneCut_β : (dummyPruneCut : CGLPCut n₁ n₂).β = 0 := by rfl
@[simp] lemma dummyPruneCut_γ : (dummyPruneCut : CGLPCut n₁ n₂).γ = 1 := by rfl

lemma dummyPruneCut_eval (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    (dummyPruneCut : CGLPCut n₁ n₂).eval z = 1 := by simp

/-- Appending `dummyPruneCut` to any node relaxation yields the empty polyhedron. -/
theorem NodeRelaxation.addCut_dummyPruneCut_carrier (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut) :
    (Rnode.addCut dummyPruneCut).carrier = ∅ := by
  rw [Rnode.addCut_carrier]; ext z; simp

/-- When all disjuncts are redundant (`active = ∅`) for an improving direction `Δŷ`, adding
`dummyPruneCut` prunes the node to `∅` and no bilevel-feasible point in `P` improves upon `UB`. -/
theorem NodeRelaxation.prune_of_all_redundant (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    {UB : WithTop ℝ} {Δŷ : Fin n₂ → ℤ}
    (hdir : Rnode.prob.R *ᵥ Δŷ ≠ 0 ∨ Rnode.prob.g ⬝ᵥ Δŷ < 0)
    (hred : ∀ k, Rnode.IsRedundantDisjunct UB Δŷ k) :
    (Rnode.addCut dummyPruneCut).carrier = ∅ ∧
      ∀ z ∈ Rnode.prob.feasibleSet ∩ Rnode.carrier,
        UB ≤ (Rnode.prob.leaderObj z : WithTop ℝ) := by
  refine ⟨Rnode.addCut_dummyPruneCut_carrier, fun z hz ↦ not_lt.mp fun hlt ↦ ?_⟩
  have hdual : Rnode.IsCGLPDualFeasibleOn ∅ Δŷ dummyPruneCut ⟨0, 0, 0, 0, 0, 0⟩ :=
    Rnode.isCGLPDualFeasibleOn_def _ _ _ _ ▸ fun k hk ↦ False.elim (Finset.notMem_empty k hk)
  have hle := hdual.valid_on_improving_feasible hdir (fun k _ ↦ hred k) z hz hlt
  rw [dummyPruneCut_eval] at hle; norm_num at hle

/-- Direct objective-disjunct inequality `-H₀ y + s₀ ≤ 0` (`2 Δŷᵀ R y ≥ -Δŷᵀ R Δŷ - gᵀ Δŷ`) added
without solving the CGLP when all disjuncts except `.obj` are redundant. -/
def ILPQILP.objDisjunctCut (P : ILPQILP n₁ n₂ m₁ m₂) (Δŷ : Fin n₂ → ℤ) : CGLPCut n₁ n₂ :=
  ⟨0, -P.disjunctRowH Δŷ .obj, P.disjunctRhs Δŷ .obj⟩

lemma ILPQILP.objDisjunctCut_def (P : ILPQILP n₁ n₂ m₁ m₂) (Δŷ : Fin n₂ → ℤ) :
    P.objDisjunctCut Δŷ = ⟨0, -P.disjunctRowH Δŷ .obj, P.disjunctRhs Δŷ .obj⟩ := by rfl

@[simp]
lemma ILPQILP.objDisjunctCut_α (P : ILPQILP n₁ n₂ m₁ m₂) (Δŷ : Fin n₂ → ℤ) :
    (P.objDisjunctCut Δŷ).α = 0 := by rfl

@[simp]
lemma ILPQILP.objDisjunctCut_β (P : ILPQILP n₁ n₂ m₁ m₂) (Δŷ : Fin n₂ → ℤ) :
    (P.objDisjunctCut Δŷ).β = -P.disjunctRowH Δŷ .obj := by rfl

@[simp]
lemma ILPQILP.objDisjunctCut_γ (P : ILPQILP n₁ n₂ m₁ m₂) (Δŷ : Fin n₂ → ℤ) :
    (P.objDisjunctCut Δŷ).γ = P.disjunctRhs Δŷ .obj := by rfl

/-- Evaluating `P.objDisjunctCut Δŷ` is nonpositive at `z` if and only if `z ∈ D₀(Δŷ)`. -/
theorem ILPQILP.objDisjunctCut_eval_le_zero_iff (P : ILPQILP n₁ n₂ m₁ m₂)
    (Δŷ : Fin n₂ → ℤ) (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    (P.objDisjunctCut Δŷ).eval z ≤ 0 ↔ z ∈ P.disjunct Δŷ .obj := by
  rw [objDisjunctCut_def, CGLPCut.eval_apply, P.mem_disjunct_iff, P.disjunctRowG_obj]
  simp only [zero_dotProduct, zero_add, neg_dotProduct]
  constructor <;> intro h <;> linarith

/-- On `active = {.obj}`, `objDisjunctCut` is `L₁`-normalized dual CGLP feasible with unit
disjunct multiplier `θ = 1` and zero relaxation multipliers. -/
theorem NodeRelaxation.exists_isCGLPNormFeasibleOn_singleton_obj
    (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut) (Δŷ : Fin n₂ → ℤ) :
    ∃ mult : CGLPDualMult m₁ m₂ n₂ mCut,
      Rnode.IsCGLPNormFeasibleOn {.obj} Δŷ (Rnode.prob.objDisjunctCut Δŷ) mult := by
  refine ⟨⟨0, 0, 0, 0, 0, fun _ ↦ 1⟩, ?_⟩
  rw [Rnode.isCGLPNormFeasibleOn_iff, Rnode.isCGLPDualFeasibleOn_def, CGLPDualMult.l1NormOn_def]
  refine ⟨fun k hk ↦ ?_, by simp⟩
  rw [Finset.mem_singleton] at hk; subst hk; simp

/-- When every disjunct `k ≠ .obj` is redundant for `UB`, `objDisjunctCut` is valid on all
incumbent-improving bilevel-feasible solutions in `P`. -/
theorem NodeRelaxation.objDisjunctCut_valid_on_improving_feasible
    (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut) {UB : WithTop ℝ} {Δŷ : Fin n₂ → ℤ}
    (hdir : Rnode.prob.R *ᵥ Δŷ ≠ 0 ∨ Rnode.prob.g ⬝ᵥ Δŷ < 0)
    (hred : ∀ k, k ≠ .obj → Rnode.IsRedundantDisjunct UB Δŷ k) :
    ∀ z ∈ Rnode.prob.feasibleSet ∩ Rnode.carrier,
      (Rnode.prob.leaderObj z : WithTop ℝ) < UB →
        (Rnode.prob.objDisjunctCut Δŷ).eval z ≤ 0 := by
  obtain ⟨mult, hnorm⟩ := Rnode.exists_isCGLPNormFeasibleOn_singleton_obj Δŷ
  exact ((Rnode.isCGLPNormFeasibleOn_iff _ _ _ _).mp hnorm).1.valid_on_improving_feasible hdir
    fun k hk ↦ hred k (by simpa [Finset.mem_singleton] using hk)

/-- Every point `zStar ∈ int(T⁺(Δŷ)) ∩ ccrSLR` with `R Δŷ ≠ 0` or `gᵀ Δŷ < 0` strictly violates
`objDisjunctCut`. -/
theorem ILPQILP.objDisjunctCut_eval_pos_of_mem_interior_tPlus (P : ILPQILP n₁ n₂ m₁ m₂)
    {Δŷ : Fin n₂ → ℤ} {zStar : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)}
    (hdir : P.R *ᵥ Δŷ ≠ 0 ∨ P.g ⬝ᵥ Δŷ < 0)
    (hzStar : zStar ∈ interior (P.tPlus Δŷ) ∩ P.slrRel) :
    0 < (P.objDisjunctCut Δŷ).eval zStar :=
  not_le.mp (mt (P.objDisjunctCut_eval_le_zero_iff Δŷ zStar).mp
    (P.not_mem_disjunct_of_mem_interior_tPlus_of_mem_slrRel hdir hzStar.1 hzStar.2 .obj))

private lemma eq_of_binary_int_comb {p q z a b : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (hint : ∃ m : ℤ, (m : ℝ) = z) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hcomb : a * p + b * q = z) : p = z := by
  obtain ⟨m, rfl⟩ := hint
  have hm0 : 0 ≤ m := by
    exact_mod_cast (hcomb ▸ add_nonneg (mul_nonneg ha.le hp.1) (mul_nonneg hb.le hq.1) :
      (0 : ℝ) ≤ (m : ℝ))
  have hm1 : m ≤ 1 := by
    have hz1 : (m : ℝ) ≤ 1 := by
      calc (m : ℝ) = a * p + b * q := hcomb.symm
        _ ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hp.2 ha.le) (mul_le_mul_of_nonneg_left hq.2 hb.le)
        _ = 1 := by linarith
    exact_mod_cast hz1
  rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
  · simp only [Int.cast_zero] at hcomb ⊢
    by_contra hp_ne
    linarith [mul_pos ha (lt_of_le_of_ne hp.1 (Ne.symm hp_ne)), mul_nonneg hb.le hq.1]
  · simp only [Int.cast_one] at hcomb ⊢
    by_contra hp_ne
    have hdiff : a * (1 - p) + b * (1 - q) = 0 := by linarith
    linarith [mul_pos ha (sub_pos.mpr (lt_of_le_of_ne hp.2 hp_ne)),
      mul_nonneg hb.le (sub_nonneg.mpr hq.2)]

/-- On any binary node relaxation (`0 ≤ x_j ≤ 1` and `0 ≤ y_j ≤ 1` throughout `P`), every integer
solution `z ∈ P ∩ ℤ^n` is an extreme point of `P`. -/
theorem NodeRelaxation.mem_extremePoints_of_binary_intProd
    (Rnode : NodeRelaxation n₁ n₂ m₁ m₂ mCut)
    (hbin : ∀ z ∈ Rnode.carrier, (∀ j, 0 ≤ z.1 j ∧ z.1 j ≤ 1) ∧ (∀ j, 0 ≤ z.2 j ∧ z.2 j ≤ 1))
    {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} (hz : z ∈ Rnode.carrier ∩ intProd n₁ n₂) :
    z ∈ Set.extremePoints ℝ Rnode.carrier := by
  obtain ⟨hzC, hzI⟩ := hz
  obtain ⟨hzI1, hzI2⟩ := mem_intProd_iff.mp hzI
  rw [mem_extremePoints_iff_left]
  refine ⟨hzC, fun z₁ hz₁ z₂ hz₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
  obtain ⟨hbin1_1, hbin1_2⟩ := hbin z₁ hz₁
  obtain ⟨hbin2_1, hbin2_2⟩ := hbin z₂ hz₂
  refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
  · have hj := congr_fun (congrArg Prod.fst hcomb) j
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
    exact eq_of_binary_int_comb (hbin1_1 j) (hbin2_1 j) (mem_intPoints_iff.mp hzI1 j)
      ha hb hab hj
  · have hj := congr_fun (congrArg Prod.snd hcomb) j
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
    exact eq_of_binary_int_comb (hbin1_2 j) (hbin2_2 j) (mem_intPoints_iff.mp hzI2 j)
      ha hb hab hj

/-- For general integer variables (`y_0 ∈ [0, 2]`), there exists a bounded `ILPQILP` instance and
a bilevel-infeasible integer solution `zStar ∈ P.rootNodeRelaxation.carrier ∩ ℤ²` that is not an
extreme point of `P.rootNodeRelaxation.carrier`. -/
theorem nonbinary_intProd_not_extremePoints_counterexample :
    ∃ (P : ILPQILP 1 1 2 0) (zStar : (Fin 1 → ℝ) × (Fin 1 → ℝ)),
      P.IsBoundedSLR ∧ P.IsBilevelInfeasible zStar ∧
      zStar ∈ P.rootNodeRelaxation.carrier ∩ intProd 1 1 ∧
      zStar ∉ Set.extremePoints ℝ P.rootNodeRelaxation.carrier := by
  let P : ILPQILP 1 1 2 0 :=
    { c := 0, d := 0, M := Matrix.of fun i _ ↦ if i = 0 then 1 else -1, N := 0, h := 0,
      A := 0, B := 0, f := Fin.elim0, ℓ := fun _ ↦ 0, u := fun _ ↦ 2,
      R := Matrix.of fun _ _ ↦ -1, g := 0,
      R_symm := by ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; rfl }
  let yOne : Fin 1 → ℤ := fun _ ↦ 1
  let zStar : (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
    (Pi.intCastAddMonoidHom (Fin 1) 0, Pi.intCastAddMonoidHom (Fin 1) yOne)
  have hmem_slrRel : ∀ z : (Fin 1 → ℝ) × (Fin 1 → ℝ),
      z ∈ P.slrRel ↔ z.1 0 = 0 ∧ 0 ≤ z.2 0 ∧ z.2 0 ≤ 2 := by
    intro z; rw [P.mem_slrRel_iff, P.leaderConstr_iff, P.followerConstrReal_iff]
    refine ⟨fun ⟨hL, _, hB⟩ ↦ ?_, fun ⟨hx0, hy0, hy2⟩ ↦ ?_⟩
    · have hL0 := hL 0; have hL1 := hL 1; have hB0 := hB 0
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [P, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_one, ↓reduceIte,
        h10, one_mul, Matrix.zero_apply, zero_mul, add_zero, Pi.zero_apply] at hL0 hL1
      simp only [P, Int.cast_zero, Int.cast_ofNat] at hB0
      exact ⟨by linarith, hB0.1, hB0.2⟩
    · refine ⟨fun i ↦ by fin_cases i <;> simp [P, Matrix.mulVec, dotProduct, hx0],
        fun i ↦ Fin.elim0 i,
        fun j ↦ by rw [Subsingleton.elim j 0]; simpa [P] using And.intro hy0 hy2⟩
  refine ⟨P, zStar, ?_, ?_, ?_, ?_⟩
  · rw [P.isBoundedSLR_iff, Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨2, fun z hz ↦ ?_⟩
    obtain ⟨hx0, hy0, hy2⟩ := (hmem_slrRel z).mp hz
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    refine ⟨(pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_,
      (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j ↦ ?_⟩
    · rw [Subsingleton.elim i 0]; simp [hx0]
    · rw [Subsingleton.elim j 0, Real.norm_eq_abs, abs_le]; exact ⟨by linarith, hy2⟩
  · rw [P.isBilevelInfeasible_iff_exists]
    refine ⟨0, yOne, rfl, P.leaderConstr_iff.mpr fun i ↦ ?_,
      P.mem_followerFeasible_iff.mpr ⟨fun i ↦ Fin.elim0 i, fun _ ↦ by simp [P, yOne]⟩,
      fun _ ↦ 2, P.mem_followerFeasible_iff.mpr ⟨fun i ↦ Fin.elim0 i, fun _ ↦ by simp [P]⟩, ?_⟩
    · fin_cases i <;> simp [P, Matrix.mulVec, dotProduct]
    · simp [ILPQILP.qInt_def, P, yOne, Matrix.mulVec, dotProduct]
  · refine ⟨?_, mem_intProd_iff.mpr ⟨⟨0, rfl⟩, ⟨yOne, rfl⟩⟩⟩
    rw [P.rootNodeRelaxation_carrier, hmem_slrRel]; simp [zStar, yOne]
  · rw [P.rootNodeRelaxation_carrier, mem_extremePoints_iff_left]
    rintro ⟨_, hext⟩
    let z₁ : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (0, 0)
    let z₂ : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (0, fun _ ↦ 2)
    have hseg : zStar ∈ openSegment ℝ z₁ z₂ :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
        Prod.ext (funext fun _ ↦ by simp [z₁, z₂, zStar])
          (funext fun _ ↦ by simp [z₁, z₂, zStar, yOne])⟩
    have h0 := congr_fun (congrArg Prod.snd
      (hext z₁ ((hmem_slrRel z₁).mpr (by simp [z₁]))
        z₂ ((hmem_slrRel z₂).mpr (by simp [z₂])) hseg)) 0
    simp [z₁, zStar, yOne] at h0

end ReducedCGLPAndSpecialCases

end Papers.arxiv_2610_01197
