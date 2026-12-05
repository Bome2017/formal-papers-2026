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

public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Papers.arxiv_2602_10866.SAAObjective

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Column Generation, Diving Heuristic, and Restricted Master Heuristic

Formalizes Sections 4.1, 4.2, 4.4, and Appendix B (`main.tex:326–395, 590–607, 1033–1045`) of Baty
and Parmentier (`arXiv:2602.10866v1`) under standard Lean axioms: set-partitioning MIP equivalence
(eq. 17), canonical LP relaxation, dual formulation, reduced costs (eqs. 18–19), and strong LP
duality, repaired Algorithm 1 convergence and full-LP optimality with a genuine schedule witness for
the literal `+ μ_i` and `≥ 0` discrepancy, LP-based diving heuristic with schedule pruning,
largest-fractional branching, and taboo-bounded backtracking (§4.4), and Appendix B restricted
master heuristic soundness under `= 1` alongside a 2-aircraft counterexample for literal `≤ 1` in
eq. (41) (`README.md#formalization-notes`).
-/

public section
open Finset LinearProgramming
open scoped Matrix
namespace Papers.arxiv_2602_10866

/-! ### 1. Set-Partitioning MIP Equivalence (§4.1, eq. 17) -/

section DecisionIndicator
variable {I V : Type*} {D : I → Digraph (ConnVertex V)} (routes : ∀ i : I, AircraftRoute D i)
/-- Binary route-selection indicator `y^i_r = 1` if `r = routes i` and `0` otherwise. -/
noncomputable def decisionIndicatorMIP (i : I) (r : AircraftRoute D i) : ℝ :=
  by classical exact if r = routes i then 1 else 0
lemma decisionIndicatorMIP_def (i : I) (r : AircraftRoute D i) :
    decisionIndicatorMIP routes i r = (by classical exact if r = routes i then 1 else 0) := by rfl
@[simp] theorem decisionIndicatorMIP_self (i : I) :
    decisionIndicatorMIP routes i (routes i) = 1 := by classical simp [decisionIndicatorMIP_def]
theorem decisionIndicatorMIP_of_ne {i : I} {r : AircraftRoute D i} (hne : r ≠ routes i) :
    decisionIndicatorMIP routes i r = 0 := by classical simp [decisionIndicatorMIP_def, hne]
end DecisionIndicator
private lemma existsUnique_eq_one_of_binary_sum_eq_one {α : Type*} {s : Finset α} {f : α → ℝ}
    (hbin : ∀ a ∈ s, Optimization.IsBinary (f a)) (hsum : ∑ a ∈ s, f a = 1) :
    ∃! a : α, a ∈ s ∧ f a = 1 := by
  classical
  have ⟨a₀, ha₀s, ha₀1⟩ : ∃ a ∈ s, f a = 1 := by
    by_contra hall; push Not at hall
    linarith [Finset.sum_eq_zero fun a ha ↦ (hbin a ha).eq_zero_of_ne_one (hall a ha)]
  refine ⟨a₀, ⟨ha₀s, ha₀1⟩, fun b ⟨hbs, hb1⟩ ↦ ?_⟩; by_contra hba
  have hmem : b ∈ s.erase a₀ := Finset.mem_erase.mpr ⟨hba, hbs⟩
  have hrest : 0 ≤ ∑ x ∈ (s.erase a₀).erase b, f x := Finset.sum_nonneg fun x hx ↦
    (hbin x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))).nonneg
  rw [← Finset.add_sum_erase s f ha₀s, ha₀1, ← Finset.add_sum_erase _ f hmem, hb1] at hsum; linarith

section SetPartitioningEquiv
variable {I V K Scen : Type*} [Fintype I] [Fintype V] [Fintype Scen] (S : ActivitySchedule I V K)
  (legCost : I → V → ℝ) (connCost : I → ConnVertex V → ConnVertex V → ℝ)
  (cDelay : DelayCostFunction) (ε : V → Scen → ℝ)
/-- Forward MIP equivalence (eq. 17): a feasible decision induces a feasible binary MIP vector. -/
theorem isSetPartitioningMIPFeasible_decisionIndicator {D : I → Digraph (ConnVertex V)}
    {Rset : ∀ i : I, Finset (AircraftRoute D i)} {routes : ∀ i : I, AircraftRoute D i}
    (hmem : ∀ i, routes i ∈ Rset i) (hfeas : IsFeasibleDecision D routes) :
    IsSetPartitioningMIPFeasible S Rset (decisionIndicatorMIP routes) ∧
      setPartitioningMIPObj S legCost connCost cDelay ε Rset (decisionIndicatorMIP routes) =
        decisionTotalSAACost S legCost connCost cDelay ε routes := by
  classical
  rw [isSetPartitioningMIPFeasible_def]
  refine ⟨⟨fun _ _ _ ↦ by simp only [decisionIndicatorMIP_def]; exact Optimization.isBinary_ite _,
    fun ℓ _ ↦ ?_, fun i ↦ by simp [decisionIndicatorMIP_def, hmem i]⟩, ?_⟩
  · obtain ⟨i₀, hi₀, huniq⟩ := isFeasibleDecision_iff.mp hfeas ℓ
    have hrow (i : I) : ∑ r ∈ (Rset i).filter (fun r ↦ routeVisits r ℓ),
        decisionIndicatorMIP routes i r = if routeVisits (routes i) ℓ then 1 else 0 := by
      simp [decisionIndicatorMIP_def, Finset.mem_filter, hmem i]
    simp_rw [hrow]; rw [Finset.sum_eq_single i₀]; · simp only [hi₀, ↓reduceIte]
    · intro j _ hj
      simp only [show ¬ routeVisits (routes j) ℓ from fun hv ↦ hj (huniq j hv), ↓reduceIte]
    · intro h; exact (h (Finset.mem_univ i₀)).elim
  · simp only [setPartitioningMIPObj_def, decisionTotalSAACost_def, decisionIndicatorMIP_def,
      mul_ite, mul_one, mul_zero]; exact Finset.sum_congr rfl fun i _ ↦ by simp [hmem i]
/-- Converse MIP bijection (eq. 17) on `S.aircraftSubdigraph D` (`D ≤ S.connectionDigraph`). -/
theorem existsUnique_feasibleDecision_of_isSetPartitioningMIPFeasible {D : Digraph (ConnVertex V)}
    (hD : D ≤ S.connectionDigraph) {y : ∀ i : I, AircraftRoute (S.aircraftSubdigraph D) i → ℝ}
    (hy : IsSetPartitioningMIPFeasible S
      (fun i ↦ allRoutesFinset (S.isAcyclic_aircraftSubdigraph hD i)) y) :
    ∃! routes : ∀ i : I, AircraftRoute (S.aircraftSubdigraph D) i,
      IsFeasibleDecision (S.aircraftSubdigraph D) routes ∧ y = decisionIndicatorMIP routes ∧
        decisionTotalSAACost S legCost connCost cDelay ε routes = setPartitioningMIPObj S legCost
          connCost cDelay ε (fun i ↦ allRoutesFinset (S.isAcyclic_aircraftSubdigraph hD i)) y := by
  classical
  let Rset := fun i ↦ allRoutesFinset (S.isAcyclic_aircraftSubdigraph hD i)
  rcases isSetPartitioningMIPFeasible_def S Rset y ▸ hy with ⟨hbin, hleg, hair⟩
  have huniq_r := fun i ↦ existsUnique_eq_one_of_binary_sum_eq_one (hbin i) (hair i)
  let routes : ∀ i : I, AircraftRoute (S.aircraftSubdigraph D) i := fun i ↦ (huniq_r i).choose
  have hy_eq : y = decisionIndicatorMIP routes := by
    ext i r; rw [decisionIndicatorMIP_def]; split_ifs with hr
    · exact hr ▸ (huniq_r i).choose_spec.1.2
    · exact (hbin i r (mem_allRoutesFinset _ r)).eq_zero_of_ne_one fun h1 ↦
        hr ((huniq_r i).choose_spec.2 r ⟨mem_allRoutesFinset _ r, h1⟩)
  have hfeas : IsFeasibleDecision (S.aircraftSubdigraph D) routes := by
    rw [isFeasibleDecision_aircraftSubdigraph_iff S (fun _ ↦ hD) routes]; intro ℓ hℓ
    have hsum : (∑ i : I, if routeVisits (routes i) ℓ then (1 : ℝ) else 0) = 1 := by
      have hrow (i : I) : ∑ r ∈ (Rset i).filter (fun r ↦ routeVisits r ℓ), y i r =
          if routeVisits (routes i) ℓ then 1 else 0 := by
        rw [hy_eq]; simp [decisionIndicatorMIP_def, Finset.mem_filter, Rset]
      simpa only [hrow] using hleg ℓ hℓ
    obtain ⟨i₀, ⟨-, hi₀1⟩, hi₀_u⟩ := existsUnique_eq_one_of_binary_sum_eq_one
      (fun _ _ ↦ Optimization.isBinary_ite _) hsum
    have hi₀_v : routeVisits (routes i₀) ℓ := by
      by_contra hnv; simp only [hnv, ↓reduceIte] at hi₀1; norm_num at hi₀1
    exact ⟨i₀, hi₀_v, fun j hj_v ↦ hi₀_u j ⟨Finset.mem_univ j, by simp only [hj_v, ↓reduceIte]⟩⟩
  refine ⟨routes, ⟨hfeas, hy_eq, ?_⟩, fun routes' ⟨_, hy_eq', _⟩ ↦ funext fun i ↦ ?_⟩
  · rw [hy_eq]; exact (isSetPartitioningMIPFeasible_decisionIndicator S legCost connCost cDelay ε
      (fun i ↦ mem_allRoutesFinset _ (routes i)) hfeas).2.symm
  · have h1 := decisionIndicatorMIP_self routes' i
    rw [← hy_eq', hy_eq, decisionIndicatorMIP_def] at h1
    by_contra hne; simp only [hne, ↓reduceIte] at h1; norm_num at h1
end SetPartitioningEquiv

/-! ### 2. Canonical LP Relaxation and Dual Formulation (§4.2, eqs. 17–19) -/

section MasterLPRelaxation
variable {I V K Scen : Type*}
/-- Column index `Σ i : I, {r // r ∈ Rset i}` of the restricted set-partitioning master LP. -/
abbrev ColIdx {D : I → Digraph (ConnVertex V)} (Rset : ∀ i : I, Finset (AircraftRoute D i)) :
    Type _ := Σ i : I, {r : AircraftRoute D i // r ∈ Rset i}
/-- Row index `{ℓ // ℓ ∈ S.legsFinset} ⊕ I` of leg-partitioning and aircraft convexity rows. -/
abbrev RowIdx [Fintype V] (S : ActivitySchedule I V K) (I : Type*) : Type _ :=
  {ℓ : V // ℓ ∈ S.legsFinset} ⊕ I
/-- Constraint matrix of the restricted set-partitioning master LP over column subsets `Rset`. -/
noncomputable def setPartMatrix [Fintype V] (S : ActivitySchedule I V K)
    {D : I → Digraph (ConnVertex V)} (Rset : ∀ i : I, Finset (AircraftRoute D i)) :
    Matrix (RowIdx S I) (ColIdx Rset) ℝ := Matrix.of fun row col ↦ match row with
  | .inl ℓ => by classical exact if routeVisits col.2.1 ℓ.1 then 1 else 0
  | .inr i₀ => by classical exact if col.1 = i₀ then 1 else 0
/-- Right-hand side vector `1` of the set-partitioning master LP (eqs. 17b–17c). -/
def setPartRHS [Fintype V] (S : ActivitySchedule I V K) (I : Type*) : RowIdx S I → ℝ := fun _ ↦ 1
/-- Packed dual vector on `RowIdx S I` combining leg multipliers `lam` and aircraft multipliers. -/
def dualVec [Fintype V] (S : ActivitySchedule I V K) (lam : V → ℝ) (mu : I → ℝ) : RowIdx S I → ℝ :=
  Sum.elim (fun ℓ ↦ lam ℓ.1) mu
/-- Dual objective identity (eq. 18a): `b ⬝ᵥ dualVec S lam mu = ∑_{ℓ ∈ L} λ_ℓ + ∑_{i ∈ I} μ_i`. -/
theorem setPartRHS_dotProduct_dualVec [Fintype I] [Fintype V] (S : ActivitySchedule I V K)
    (lam : V → ℝ) (mu : I → ℝ) :
    setPartRHS S I ⬝ᵥ dualVec S lam mu = (∑ ℓ ∈ S.legsFinset, lam ℓ) + ∑ i : I, mu i := by
  classical
  simp only [setPartRHS, dualVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    one_mul]; rw [Finset.univ_eq_attach, Finset.sum_attach S.legsFinset]
variable [Fintype V] [Fintype Scen] (S : ActivitySchedule I V K) (legCost : I → V → ℝ)
  (connCost : I → ConnVertex V → ConnVertex V → ℝ) (cDelay : DelayCostFunction) (ε : V → Scen → ℝ)
/-- Column cost vector `c^i_r` of the restricted set-partitioning master LP (eq. 17a). -/
noncomputable def setPartCost {D : I → Digraph (ConnVertex V)}
    (Rset : ∀ i : I, Finset (AircraftRoute D i)) : ColIdx Rset → ℝ :=
  fun col ↦ routeTotalCost S legCost connCost cDelay ε col.1 col.2.1
/-- Reduced cost `c^i_r - ∑_{ℓ ∈ r ∩ L} λ_ℓ - μ_i` of route `r` for aircraft `i`
(eqs. 18b & 19). -/
noncomputable def routeReducedCost (lam : V → ℝ) (mu : I → ℝ) (i : I)
    {D : I → Digraph (ConnVertex V)} (r : AircraftRoute D i) : ℝ :=
  routeTotalCost S legCost connCost cDelay ε i r -
    (by classical exact ∑ ℓ ∈ S.legsFinset.filter (fun ℓ ↦ routeVisits r ℓ), lam ℓ) - mu i
lemma routeReducedCost_def (lam : V → ℝ) (mu : I → ℝ) (i : I) {D : I → Digraph (ConnVertex V)}
    (r : AircraftRoute D i) : routeReducedCost S legCost connCost cDelay ε lam mu i r =
      routeTotalCost S legCost connCost cDelay ε i r -
        (by classical exact ∑ ℓ ∈ S.legsFinset.filter (fun ℓ ↦ routeVisits r ℓ), lam ℓ) - mu i := by
  rfl
/-- Every feasible MIP solution `y` restricts to a primal-feasible LP vector with equal cost. -/
theorem isPrimalFeasible_of_isSetPartitioningMIPFeasible [Fintype I]
    {D : I → Digraph (ConnVertex V)} {Rset : ∀ i : I, Finset (AircraftRoute D i)}
    {y : ∀ i : I, AircraftRoute D i → ℝ} (hy : IsSetPartitioningMIPFeasible S Rset y) :
    IsPrimalFeasible (setPartMatrix S Rset) (setPartRHS S I) (fun col ↦ y col.1 col.2.1) ∧
      setPartCost S legCost connCost cDelay ε Rset ⬝ᵥ (fun col ↦ y col.1 col.2.1) =
        setPartitioningMIPObj S legCost connCost cDelay ε Rset y := by
  classical
  rcases isSetPartitioningMIPFeasible_def S Rset y ▸ hy with ⟨hbin, hleg, hair⟩
  refine ⟨⟨funext fun row ↦ ?_, fun col ↦ (hbin col.1 col.2.1 col.2.2).nonneg⟩, ?_⟩
  · cases row with
    | inl ℓ =>
      simp only [setPartMatrix, setPartRHS, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Fintype.sum_sigma, one_mul, zero_mul, ite_mul]; rw [← hleg ℓ.1 (S.mem_legsFinset.mp ℓ.2)]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.univ_eq_attach, Finset.sum_attach (Rset i)
        (fun r ↦ if routeVisits r ℓ.1 then y i r else 0), Finset.sum_filter]
    | inr i₀ =>
      simp only [setPartMatrix, setPartRHS, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Fintype.sum_sigma, one_mul, zero_mul, ite_mul]; rw [Finset.sum_eq_single i₀]
      · simp only [↓reduceIte]; rw [← hair i₀, Finset.univ_eq_attach, Finset.sum_attach (Rset i₀)]
      · intro i _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ i₀)).elim
  · simp only [setPartCost, setPartitioningMIPObj_def, dotProduct, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.univ_eq_attach,
      Finset.sum_attach (Rset i) (fun r ↦ routeTotalCost S legCost connCost cDelay ε i r * y i r)]
/-- Any dual-feasible vector `z` on `Rset` lower-bounds every feasible MIP objective on `Rset`. -/
theorem dualObj_le_setPartitioningMIPObj [Fintype I] {D : I → Digraph (ConnVertex V)}
    {Rset : ∀ i : I, Finset (AircraftRoute D i)} {y : ∀ i : I, AircraftRoute D i → ℝ}
    {z : RowIdx S I → ℝ} (hy : IsSetPartitioningMIPFeasible S Rset y)
    (hz : IsDualFeasible (setPartMatrix S Rset) (setPartCost S legCost connCost cDelay ε Rset) z) :
    setPartRHS S I ⬝ᵥ z ≤ setPartitioningMIPObj S legCost connCost cDelay ε Rset y := by
  obtain ⟨hx, hobj⟩ :=
    isPrimalFeasible_of_isSetPartitioningMIPFeasible S legCost connCost cDelay ε hy
  exact hobj ▸ weak_duality hx hz
/-- Dual feasibility equivalence (eq. 18b) in terms of non-negative `routeReducedCost`. -/
theorem isDualFeasible_dualVec_iff [Fintype I] {D : I → Digraph (ConnVertex V)}
    (Rset : ∀ i : I, Finset (AircraftRoute D i)) (lam : V → ℝ) (mu : I → ℝ) :
    IsDualFeasible (setPartMatrix S Rset) (setPartCost S legCost connCost cDelay ε Rset)
        (dualVec S lam mu) ↔ ∀ (i : I) (r : AircraftRoute D i), r ∈ Rset i →
          0 ≤ routeReducedCost S legCost connCost cDelay ε lam mu i r := by
  classical
  rw [isDualFeasible_iff]
  have hmul (i : I) (r : {r // r ∈ Rset i}) : ((setPartMatrix S Rset)ᵀ *ᵥ dualVec S lam mu) ⟨i, r⟩ =
      (∑ ℓ ∈ S.legsFinset.filter (fun ℓ ↦ routeVisits r.1 ℓ), lam ℓ) + mu i := by
    simp only [setPartMatrix, dualVec, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul]
    congr 1
    · rw [Finset.univ_eq_attach, Finset.sum_attach S.legsFinset
        (fun ℓ ↦ if routeVisits r.1 ℓ then lam ℓ else 0), Finset.sum_filter]
    · rw [Finset.sum_eq_single i]; · simp
      · intro i₀ _ hne; simp [Ne.symm hne]
      · intro h; exact (h (Finset.mem_univ i)).elim
  refine ⟨fun h i r hr ↦ ?_, fun h ⟨i, r⟩ ↦ ?_⟩
  · have hcol := h ⟨i, ⟨r, hr⟩⟩; rw [hmul, setPartCost] at hcol; rw [routeReducedCost_def]; linarith
  · have hr := h i r.1 r.2; rw [hmul, setPartCost]; rw [routeReducedCost_def] at hr; linarith
/-- Unconditional restricted strong LP duality whenever `Rset` admits a primal-feasible vector. -/
theorem exists_restricted_primal_dual_optimal [Fintype I] {D : I → Digraph (ConnVertex V)}
    (Rset : ∀ i : I, Finset (AircraftRoute D i))
    (hP : ∃ x, IsPrimalFeasible (setPartMatrix S Rset) (setPartRHS S I) x) :
    ∃ (x : ColIdx Rset → ℝ) (lam : V → ℝ) (mu : I → ℝ),
      IsPrimalOptimal (setPartMatrix S Rset) (setPartRHS S I)
        (setPartCost S legCost connCost cDelay ε Rset) x ∧
      IsDualOptimal (setPartMatrix S Rset) (setPartRHS S I)
        (setPartCost S legCost connCost cDelay ε Rset) (dualVec S lam mu) ∧
      setPartCost S legCost connCost cDelay ε Rset ⬝ᵥ x =
        (∑ ℓ ∈ S.legsFinset, lam ℓ) + ∑ i : I, mu i := by
  classical
  let mu₀ : I → ℝ := fun i ↦ -∑ r ∈ Rset i, |routeTotalCost S legCost connCost cDelay ε i r|
  have hD : IsDualFeasible (setPartMatrix S Rset) (setPartCost S legCost connCost cDelay ε Rset)
      (dualVec S (fun _ ↦ 0) mu₀) := by
    rw [isDualFeasible_dualVec_iff]; intro i r hr; rw [routeReducedCost_def]
    simp only [mu₀, Finset.sum_const_zero, sub_zero, sub_neg_eq_add]
    linarith [Finset.single_le_sum (f := fun r' ↦ |routeTotalCost S legCost connCost cDelay ε i r'|)
      (fun _ _ ↦ abs_nonneg _) hr, neg_abs_le (routeTotalCost S legCost connCost cDelay ε i r)]
  obtain ⟨x, z, hx, hz, hEq⟩ := exists_isPrimalOptimal_and_isDualOptimal_of_feasible hP ⟨_, hD⟩
  let lam : V → ℝ := fun v ↦ if hv : v ∈ S.legsFinset then z (.inl ⟨v, hv⟩) else 0
  let mu : I → ℝ := fun i ↦ z (.inr i)
  have hz_eq : dualVec S lam mu = z := by
    ext row; cases row with
    | inl ℓ => simp only [dualVec, Sum.elim_inl, lam]; split_ifs with hv; · rfl
               · exact (hv ℓ.2).elim
    | inr _ => rfl
  refine ⟨x, lam, mu, hx, hz_eq ▸ hz, ?_⟩; rw [hEq, ← hz_eq, setPartRHS_dotProduct_dualVec]
end MasterLPRelaxation

/-! ### 3. Column Generation Algorithm (§4.2, Algorithm 1) -/

/-- Zero-pad a primal vector `x` from column subsets `Rset` to target subsets `Rset'`. -/
noncomputable def zeroPadCol {I V : Type*} {D : I → Digraph (ConnVertex V)}
    {Rset : ∀ i : I, Finset (AircraftRoute D i)} (Rset' : ∀ i : I, Finset (AircraftRoute D i))
    (x : ColIdx Rset → ℝ) : ColIdx Rset' → ℝ :=
  fun col ↦ by classical exact if h : col.2.1 ∈ Rset col.1 then x ⟨col.1, ⟨col.2.1, h⟩⟩ else 0

section ColumnGenerationAlgo
variable {I V K Scen : Type*} [Fintype V] [Fintype Scen] (S : ActivitySchedule I V K)
  (legCost : I → V → ℝ) (connCost : I → ConnVertex V → ConnVertex V → ℝ)
  (cDelay : DelayCostFunction) (ε : V → Scen → ℝ)
/-- Zero-padding along `∀ i, Rset i ⊆ Rset' i` preserves primal feasibility and LP objective. -/
theorem isPrimalFeasible_zeroPadCol [Fintype I] {D : I → Digraph (ConnVertex V)}
    {Rset Rset' : ∀ i : I, Finset (AircraftRoute D i)} (hsub : ∀ i, Rset i ⊆ Rset' i)
    {x : ColIdx Rset → ℝ} (hx : IsPrimalFeasible (setPartMatrix S Rset) (setPartRHS S I) x) :
    IsPrimalFeasible (setPartMatrix S Rset') (setPartRHS S I) (zeroPadCol Rset' x) ∧
      setPartCost S legCost connCost cDelay ε Rset' ⬝ᵥ zeroPadCol Rset' x =
        setPartCost S legCost connCost cDelay ε Rset ⬝ᵥ x := by
  classical
  have hsum_eq (i : I) (g : AircraftRoute D i → ℝ) :
      (∑ r : {r // r ∈ Rset' i}, g r.1 * (if h : r.1 ∈ Rset i then x ⟨i, ⟨r.1, h⟩⟩ else 0)) =
      ∑ r : {r // r ∈ Rset i}, g r.1 * x ⟨i, r⟩ := by
    rw [Finset.univ_eq_attach, Finset.univ_eq_attach,
      Finset.sum_attach (Rset' i) (fun r ↦ g r * if h : r ∈ Rset i then x ⟨i, ⟨r, h⟩⟩ else 0),
      ← Finset.sum_subset (hsub i) (fun r _ hn ↦ by simp [hn]),
      ← Finset.sum_attach (Rset i) (fun r ↦ g r * if h : r ∈ Rset i then x ⟨i, ⟨r, h⟩⟩ else 0)]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [r.2]
  refine ⟨⟨funext fun row ↦ ?_, fun col ↦ ?_⟩, ?_⟩
  · have hrow := congrFun hx.mulVec_eq row
    simp only [setPartMatrix, zeroPadCol, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fintype.sum_sigma] at hrow ⊢; rw [← hrow]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases row with
    | inl ℓ => exact hsum_eq i (fun r ↦ if routeVisits r ℓ.1 then 1 else 0)
    | inr i₀ => exact hsum_eq i (fun _ ↦ if i = i₀ then 1 else 0)
  · simp only [zeroPadCol]; split_ifs with h; · exact hx.nonneg ⟨col.1, ⟨col.2.1, h⟩⟩
    · exact le_rfl
  · simp only [setPartCost, zeroPadCol, dotProduct, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ ↦ hsum_eq i (routeTotalCost S legCost connCost cDelay ε i)
/-- Pricing optimality certificate on `allRoutesFinset` when all minimal reduced costs are `≥ 0`. -/
theorem columnGen_full_optimal_of_nonneg_pricing [Fintype I] {D : I → Digraph (ConnVertex V)}
    (hacyc : ∀ i, (D i).IsAcyclic) {Rset : ∀ i : I, Finset (AircraftRoute D i)}
    {x : ColIdx Rset → ℝ} {lam : V → ℝ} {mu : I → ℝ}
    (hx : IsPrimalFeasible (setPartMatrix S Rset) (setPartRHS S I) x)
    (hgap : setPartCost S legCost connCost cDelay ε Rset ⬝ᵥ x =
      (∑ ℓ ∈ S.legsFinset, lam ℓ) + ∑ i : I, mu i) {r_min : ∀ i : I, AircraftRoute D i}
    (hmin : ∀ (i : I) (r : AircraftRoute D i), routeReducedCost S legCost connCost cDelay ε lam mu i
      (r_min i) ≤ routeReducedCost S legCost connCost cDelay ε lam mu i r)
    (hnonneg : ∀ i : I, 0 ≤ routeReducedCost S legCost connCost cDelay ε lam mu i (r_min i)) :
    let Rfull := fun i ↦ allRoutesFinset (hacyc i)
    IsPrimalOptimal (setPartMatrix S Rfull) (setPartRHS S I)
        (setPartCost S legCost connCost cDelay ε Rfull) (zeroPadCol Rfull x) ∧
      IsDualOptimal (setPartMatrix S Rfull) (setPartRHS S I)
        (setPartCost S legCost connCost cDelay ε Rfull) (dualVec S lam mu) ∧
      setPartCost S legCost connCost cDelay ε Rfull ⬝ᵥ zeroPadCol Rfull x =
        (∑ ℓ ∈ S.legsFinset, lam ℓ) + ∑ i : I, mu i := by
  intro Rfull; obtain ⟨hx_f, hobj_f⟩ := isPrimalFeasible_zeroPadCol S legCost connCost cDelay ε
    (fun i r _ ↦ mem_allRoutesFinset (hacyc i) r) hx
  have hD_f := (isDualFeasible_dualVec_iff S legCost connCost cDelay ε Rfull lam mu).mpr
    fun i r _ ↦ (hnonneg i).trans (hmin i r)
  have hEq : setPartCost S legCost connCost cDelay ε Rfull ⬝ᵥ zeroPadCol Rfull x =
      setPartRHS S I ⬝ᵥ dualVec S lam mu := by rw [hobj_f, hgap, setPartRHS_dotProduct_dualVec]
  exact ⟨isPrimalOptimal_iff_exists_isDualFeasible_eq.mpr ⟨hx_f, _, hD_f, hEq⟩,
    isDualOptimal_iff_exists_isPrimalFeasible_eq.mpr ⟨hD_f, _, hx_f, hEq⟩, hobj_f.trans hgap⟩
/-- Repaired column-generation route update: insert `r_min i` whenever its reduced cost is `< 0`. -/
noncomputable def columnGenStepRoutes (lam : V → ℝ) (mu : I → ℝ) {D : I → Digraph (ConnVertex V)}
    (Rset : ∀ i : I, Finset (AircraftRoute D i)) (r_min : ∀ i : I, AircraftRoute D i) (i : I) :
    Finset (AircraftRoute D i) := by
  classical exact if routeReducedCost S legCost connCost cDelay ε lam mu i (r_min i) < 0
    then insert (r_min i) (Rset i) else Rset i
/-- Subset monotonicity of `columnGenStepRoutes`. -/
theorem subset_columnGenStepRoutes (lam : V → ℝ) (mu : I → ℝ) {D : I → Digraph (ConnVertex V)}
    (Rset : ∀ i : I, Finset (AircraftRoute D i)) (r_min : ∀ i : I, AircraftRoute D i) (i : I) :
    Rset i ⊆ columnGenStepRoutes S legCost connCost cDelay ε lam mu Rset r_min i := by
  classical unfold columnGenStepRoutes; split_ifs <;> simp [Finset.subset_insert]
/-- Strict column-set growth when some `r_min i₀` has strictly negative reduced cost. -/
theorem columnGenStepRoutes_card_gt [Fintype I] {D : I → Digraph (ConnVertex V)}
    (hacyc : ∀ i, (D i).IsAcyclic) {Rset : ∀ i : I, Finset (AircraftRoute D i)} {lam : V → ℝ}
    {mu : I → ℝ} (hD : ∀ (i : I) (r : AircraftRoute D i), r ∈ Rset i →
      0 ≤ routeReducedCost S legCost connCost cDelay ε lam mu i r)
    {r_min : ∀ i : I, AircraftRoute D i}
    (hneg : ∃ i₀ : I, routeReducedCost S legCost connCost cDelay ε lam mu i₀ (r_min i₀) < 0) :
    (∑ i : I, (Rset i).card) <
        (∑ i : I, (columnGenStepRoutes S legCost connCost cDelay ε lam mu Rset r_min i).card) ∧
      (∑ i : I, (columnGenStepRoutes S legCost connCost cDelay ε lam mu Rset r_min i).card) ≤
        ∑ i : I, (allRoutesFinset (hacyc i)).card := by
  classical
  obtain ⟨i₀, hi₀⟩ := hneg
  refine ⟨Finset.sum_lt_sum (fun i _ ↦ Finset.card_le_card
      (subset_columnGenStepRoutes S legCost connCost cDelay ε lam mu Rset r_min i))
      ⟨i₀, Finset.mem_univ i₀, ?_⟩,
    Finset.sum_le_sum fun i _ ↦ Finset.card_le_card fun r _ ↦ mem_allRoutesFinset (hacyc i) r⟩
  have hnot : r_min i₀ ∉ Rset i₀ := fun hm ↦ not_le_of_gt hi₀ (hD i₀ (r_min i₀) hm)
  unfold columnGenStepRoutes; split_ifs; rw [Finset.card_insert_of_notMem hnot]; omega
private lemma nonempty_allRoutes_of_primal [Fintype I] {D : I → Digraph (ConnVertex V)}
    (hacyc : ∀ i, (D i).IsAcyclic) {Rset : ∀ i : I, Finset (AircraftRoute D i)}
    (hP : ∃ x, IsPrimalFeasible (setPartMatrix S Rset) (setPartRHS S I) x) (i : I) :
    (allRoutesFinset (hacyc i)).Nonempty := by
  classical
  obtain ⟨x, hx⟩ := hP; have ⟨r₀, _⟩ : (Rset i).Nonempty := by
    by_contra hemp; have hi := congrFun hx.mulVec_eq (.inr i)
    have h0 : setPartMatrix S Rset (.inr i) = 0 := funext fun c ↦ by
      simp only [setPartMatrix, Matrix.of_apply, Pi.zero_apply, ite_eq_right_iff, one_ne_zero]
      rintro rfl; exact hemp ⟨c.2.1, c.2.2⟩
    simp only [Matrix.mulVec, h0, zero_dotProduct, setPartRHS] at hi; norm_num at hi
  exact ⟨r₀, mem_allRoutesFinset (hacyc i) r₀⟩
/-- Iterated repaired Algorithm 1 inserting negative reduced-cost minimizers until optimal. -/
noncomputable def runColumnGeneration [Fintype I] {D : I → Digraph (ConnVertex V)}
    (hacyc : ∀ i, (D i).IsAcyclic) (Rset : ∀ i : I, Finset (AircraftRoute D i))
    (hP : ∃ x, IsPrimalFeasible (setPartMatrix S Rset) (setPartRHS S I) x) :
    (∀ i : I, Finset (AircraftRoute D i)) × (V → ℝ) × (I → ℝ) := by
  classical
  let opt := exists_restricted_primal_dual_optimal S legCost connCost cDelay ε Rset hP
  let lam := opt.choose_spec.choose; let mu := opt.choose_spec.choose_spec.choose
  let r_min : ∀ i : I, AircraftRoute D i := fun i ↦ ((allRoutesFinset (hacyc i)).exists_min_image
    (routeReducedCost S legCost connCost cDelay ε lam mu i)
    (nonempty_allRoutes_of_primal S hacyc hP i)).choose
  exact if hstop : ∀ i : I, 0 ≤ routeReducedCost S legCost connCost cDelay ε lam mu i (r_min i)
    then (Rset, lam, mu) else
      let Rset' := columnGenStepRoutes S legCost connCost cDelay ε lam mu Rset r_min
      have hsub := subset_columnGenStepRoutes S legCost connCost cDelay ε lam mu Rset r_min
      runColumnGeneration hacyc Rset' ⟨zeroPadCol Rset' hP.choose,
        (isPrimalFeasible_zeroPadCol S legCost connCost cDelay ε hsub hP.choose_spec).1⟩
termination_by (∑ i : I, (allRoutesFinset (hacyc i)).card) - ∑ i : I, (Rset i).card
decreasing_by
  have hneg : ∃ i : I, routeReducedCost S legCost connCost cDelay ε lam mu i (r_min i) < 0 := by
    push Not at hstop; exact hstop
  have hD_f := (isDualFeasible_dualVec_iff S legCost connCost cDelay ε Rset lam mu).mp
    opt.choose_spec.choose_spec.choose_spec.2.1.isDualFeasible
  have hlt := columnGenStepRoutes_card_gt S legCost connCost cDelay ε hacyc hD_f hneg
  exact Nat.sub_lt_sub_left (lt_of_lt_of_le hlt.1 hlt.2) hlt.1
/-- Finite convergence and full-LP optimality of repaired Algorithm 1 (`runColumnGeneration`). -/
theorem runColumnGeneration_optimal [Fintype I] {D : I → Digraph (ConnVertex V)}
    (hacyc : ∀ i, (D i).IsAcyclic) (Rset : ∀ i : I, Finset (AircraftRoute D i))
    (hP : ∃ x, IsPrimalFeasible (setPartMatrix S Rset) (setPartRHS S I) x) :
    let res := runColumnGeneration S legCost connCost cDelay ε hacyc Rset hP
    let Rfull := fun i ↦ allRoutesFinset (hacyc i)
    (∀ i, Rset i ⊆ res.1 i) ∧
      IsDualOptimal (setPartMatrix S Rfull) (setPartRHS S I)
        (setPartCost S legCost connCost cDelay ε Rfull) (dualVec S res.2.1 res.2.2) ∧
      ∃ x : ColIdx res.1 → ℝ, IsPrimalOptimal (setPartMatrix S Rfull) (setPartRHS S I)
          (setPartCost S legCost connCost cDelay ε Rfull) (zeroPadCol Rfull x) ∧
        setPartCost S legCost connCost cDelay ε res.1 ⬝ᵥ x =
          (∑ ℓ ∈ S.legsFinset, res.2.1 ℓ) + ∑ i : I, res.2.2 i := by
  fun_induction runColumnGeneration S legCost connCost cDelay ε hacyc Rset hP with
  | case1 Rset hP opt lam mu r_min hstop =>
    obtain ⟨hx₀, _, hgap₀⟩ := opt.choose_spec.choose_spec.choose_spec
    have hmin (i : I) (r : AircraftRoute D i) : routeReducedCost S legCost connCost cDelay ε lam
        mu i (r_min i) ≤ routeReducedCost S legCost connCost cDelay ε lam mu i r :=
      ((allRoutesFinset (hacyc i)).exists_min_image
        (routeReducedCost S legCost connCost cDelay ε lam mu i)
        (nonempty_allRoutes_of_primal S hacyc hP i)).choose_spec.2 r
        (mem_allRoutesFinset (hacyc i) r)
    obtain ⟨hP_f, hD_f, _⟩ := columnGen_full_optimal_of_nonneg_pricing S legCost connCost cDelay ε
      hacyc hx₀.isPrimalFeasible hgap₀ hmin hstop
    exact ⟨fun _ ↦ Subset.rfl, hD_f, opt.choose, hP_f, hgap₀⟩
  | case2 Rset hP opt lam mu r_min hstop Rset' hsub ih =>
    exact ⟨fun i ↦ (hsub i).trans (ih.1 i), ih.2.1, ih.2.2⟩
/-- Literal reduced-cost formula `c^i_r - ∑_{ℓ ∈ r ∩ L} λ_ℓ + μ_i` printed in Algorithm 1. -/
noncomputable def literalAlgo1ReducedCost (lam : V → ℝ) (mu : I → ℝ) (i : I)
    {D : I → Digraph (ConnVertex V)} (r : AircraftRoute D i) : ℝ :=
  routeTotalCost S legCost connCost cDelay ε i r -
    (by classical exact ∑ ℓ ∈ S.legsFinset.filter (fun ℓ ↦ routeVisits r ℓ), lam ℓ) + mu i
lemma literalAlgo1ReducedCost_eq_add_two_mul (lam : V → ℝ) (mu : I → ℝ) (i : I)
    {D : I → Digraph (ConnVertex V)} (r : AircraftRoute D i) :
    literalAlgo1ReducedCost S legCost connCost cDelay ε lam mu i r =
      routeReducedCost S legCost connCost cDelay ε lam mu i r + 2 * mu i := by
  rw [literalAlgo1ReducedCost, routeReducedCost_def]; ring
end ColumnGenerationAlgo

/-! ### 4. Diving Heuristic with Limited Backtracking (§4.4) -/

section DivingHeuristic
variable {I V K : Type*}
section ExtendFixedRoute
variable {D : I → Digraph (ConnVertex V)} {i₀ : I} (r₀ : AircraftRoute D i₀)
  (routes' : ∀ i : I, i ≠ i₀ → AircraftRoute D i)
/-- Combine fixed route `r₀` for aircraft `i₀` with residual routes `routes'` on
`{i // i ≠ i₀}`. -/
noncomputable def extendFixedRoute (i : I) : AircraftRoute D i := by
  classical exact if h : i = i₀ then h ▸ r₀ else routes' i h
@[simp] theorem extendFixedRoute_self : extendFixedRoute r₀ routes' i₀ = r₀ := by
  classical simp [extendFixedRoute]
@[simp] theorem extendFixedRoute_of_ne {i : I} (hi : i ≠ i₀) :
    extendFixedRoute r₀ routes' i = routes' i hi := by
  classical simp [extendFixedRoute, hi]
end ExtendFixedRoute
/-- Schedule/graph pruning equivalence (§4.4, `main.tex:606`) after fixing aircraft `i₀` to `r₀`. -/
theorem fixing_route_iff_pruned_partition (S : ActivitySchedule I V K)
    {D : Digraph (ConnVertex V)} (hD : D ≤ S.connectionDigraph) {i₀ : I}
    (r₀ : AircraftRoute (S.aircraftSubdigraph D) i₀)
    (routes' : ∀ i : I, i ≠ i₀ → AircraftRoute (S.aircraftSubdigraph D) i) :
    IsFeasibleDecision (S.aircraftSubdigraph D) (extendFixedRoute r₀ routes') ↔
      (∀ ℓ ∈ S.legs, routeVisits r₀ ℓ → ∀ (i : I) (hi : i ≠ i₀), ¬ routeVisits (routes' i hi) ℓ) ∧
        ∀ ℓ ∈ S.legs, ¬ routeVisits r₀ ℓ →
          ∃! i : {i : I // i ≠ i₀}, routeVisits (routes' i.1 i.2) ℓ := by
  classical
  rw [isFeasibleDecision_aircraftSubdigraph_iff S (fun _ ↦ hD) (extendFixedRoute r₀ routes')]
  refine ⟨fun h ↦ ⟨fun ℓ hℓ hr₀ i hi hri ↦ ?_, fun ℓ hℓ hnr₀ ↦ ?_⟩, fun ⟨hcov, hrem⟩ ℓ hℓ ↦ ?_⟩
  · obtain ⟨j, _, hj_u⟩ := h ℓ hℓ
    exact hi ((hj_u i (by simpa [hi] using hri)).trans (hj_u i₀ (by simpa using hr₀)).symm)
  · obtain ⟨j, hj_v, hj_u⟩ := h ℓ hℓ
    have hj_ne : j ≠ i₀ := by rintro rfl; exact hnr₀ (by simpa using hj_v)
    exact ⟨⟨j, hj_ne⟩, by simpa [hj_ne] using hj_v,
      fun ⟨i, hi⟩ hi_v ↦ Subtype.ext (hj_u i (by simpa [hi] using hi_v))⟩
  · by_cases hr₀ : routeVisits r₀ ℓ
    · exact ⟨i₀, by simpa using hr₀, fun i hi_v ↦ by
        by_contra hne; exact hcov ℓ hℓ hr₀ i hne (by simpa [hne] using hi_v)⟩
    · obtain ⟨⟨j, hj_ne⟩, hj_v, hj_u⟩ := hrem ℓ hℓ hr₀
      refine ⟨j, by simpa [hj_ne] using hj_v, fun i hi_v ↦ ?_⟩
      have hi_ne : i ≠ i₀ := by rintro rfl; exact hr₀ (by simpa using hi_v)
      exact congrArg Subtype.val (hj_u ⟨i, hi_ne⟩ (by simpa [hi_ne] using hi_v))
/-- Total selected route weight in any feasible MIP solution equals `Fintype.card I`. -/
theorem sum_setPartitioningMIP_eq_card_fleet [Fintype I] (S : ActivitySchedule I V K)
    {D : I → Digraph (ConnVertex V)} {Rset : ∀ i : I, Finset (AircraftRoute D i)}
    {y : ∀ i : I, AircraftRoute D i → ℝ} (hy : IsSetPartitioningMIPFeasible S Rset y) :
    ∑ i : I, ∑ r ∈ Rset i, y i r = (Fintype.card I : ℝ) := by
  rcases isSetPartitioningMIPFeasible_def S Rset y ▸ hy with ⟨_, _, hair⟩; simp [hair]

section ExtractMIPSol
/-- Extract a route-indexed MIP vector `y i r` from a node-LP vector `x`, zero-padded outside
`Rset i`. -/
noncomputable def extractMIPSol {D : I → Digraph (ConnVertex V)}
    (Rset : ∀ i : I, Finset (AircraftRoute D i)) (x : ColIdx Rset → ℝ)
    (i : I) (r : AircraftRoute D i) : ℝ := by
  classical exact if hr : r ∈ Rset i then x ⟨i, ⟨r, hr⟩⟩ else 0

@[simp] theorem extractMIPSol_of_mem {D : I → Digraph (ConnVertex V)}
    {Rset : ∀ i : I, Finset (AircraftRoute D i)} {x : ColIdx Rset → ℝ} {i : I}
    {r : AircraftRoute D i} (hr : r ∈ Rset i) :
    extractMIPSol Rset x i r = x ⟨i, ⟨r, hr⟩⟩ := by
  classical simp [extractMIPSol, hr]

@[simp] theorem extractMIPSol_of_notMem {D : I → Digraph (ConnVertex V)}
    {Rset : ∀ i : I, Finset (AircraftRoute D i)} {x : ColIdx Rset → ℝ} {i : I}
    {r : AircraftRoute D i} (hr : r ∉ Rset i) :
    extractMIPSol Rset x i r = 0 := by
  classical simp [extractMIPSol, hr]
end ExtractMIPSol

section FracCols
variable [Fintype I]

/-- Finset of columns with strictly fractional LP weights `0 < x col < 1`. -/
noncomputable def fracCols {D : I → Digraph (ConnVertex V)}
    {Rset : ∀ i : I, Finset (AircraftRoute D i)} (x : ColIdx Rset → ℝ) :
    Finset (ColIdx Rset) := by
  classical exact Finset.univ.filter fun col ↦ 0 < x col ∧ x col < 1

@[simp] theorem mem_fracCols_iff {D : I → Digraph (ConnVertex V)}
    {Rset : ∀ i : I, Finset (AircraftRoute D i)} {x : ColIdx Rset → ℝ} {col : ColIdx Rset} :
    col ∈ fracCols x ↔ 0 < x col ∧ x col < 1 := by
  classical simp [fracCols]

/-- Select a fractional column maximizing `x col` (`main.tex:594`). -/
noncomputable def selectLargestFracCol {D : I → Digraph (ConnVertex V)}
    {Rset : ∀ i : I, Finset (AircraftRoute D i)} (x : ColIdx Rset → ℝ)
    (hne : (fracCols x).Nonempty) : ColIdx Rset :=
  ((fracCols x).exists_max_image x hne).choose

/-- `selectLargestFracCol x hne` belongs to `fracCols x`. -/
theorem selectLargestFracCol_mem {D : I → Digraph (ConnVertex V)}
    {Rset : ∀ i : I, Finset (AircraftRoute D i)} (x : ColIdx Rset → ℝ)
    (hne : (fracCols x).Nonempty) : selectLargestFracCol x hne ∈ fracCols x :=
  ((fracCols x).exists_max_image x hne).choose_spec.1

/-- Every fractional column has LP value at most `x (selectLargestFracCol x hne)`. -/
theorem le_selectLargestFracCol {D : I → Digraph (ConnVertex V)}
    {Rset : ∀ i : I, Finset (AircraftRoute D i)} (x : ColIdx Rset → ℝ)
    (hne : (fracCols x).Nonempty) {col : ColIdx Rset} (hcol : col ∈ fracCols x) :
    x col ≤ x (selectLargestFracCol x hne) :=
  ((fracCols x).exists_max_image x hne).choose_spec.2 col hcol
end FracCols

section NodeLPDiving
variable [Fintype I] [Fintype V]

/-- Node LP primal feasibility at `(fixed, taboo)`: master LP feasibility with `x col = 1` for
`col ∈ fixed` and `x col = 0` for `col ∈ taboo` (`main.tex:594–599`). -/
def IsNodeLPFeasible (S : ActivitySchedule I V K) {D : I → Digraph (ConnVertex V)}
    (Rset : ∀ i : I, Finset (AircraftRoute D i)) (fixed taboo : Finset (ColIdx Rset))
    (x : ColIdx Rset → ℝ) : Prop :=
  IsPrimalFeasible (setPartMatrix S Rset) (setPartRHS S I) x ∧
    (∀ col ∈ fixed, x col = 1) ∧ (∀ col ∈ taboo, x col = 0)
lemma isNodeLPFeasible_def (S : ActivitySchedule I V K) {D : I → Digraph (ConnVertex V)}
    (Rset : ∀ i : I, Finset (AircraftRoute D i)) (fixed taboo : Finset (ColIdx Rset))
    (x : ColIdx Rset → ℝ) :
    IsNodeLPFeasible S Rset fixed taboo x =
      (IsPrimalFeasible (setPartMatrix S Rset) (setPartRHS S I) x ∧
        (∀ col ∈ fixed, x col = 1) ∧ (∀ col ∈ taboo, x col = 0)) := by rfl
/-- A node-LP feasible vector is primal feasible for the restricted set-partitioning master LP. -/
theorem IsNodeLPFeasible.isPrimalFeasible {S : ActivitySchedule I V K}
    {D : I → Digraph (ConnVertex V)} {Rset : ∀ i : I, Finset (AircraftRoute D i)}
    {fixed taboo : Finset (ColIdx Rset)} {x : ColIdx Rset → ℝ}
    (hx : IsNodeLPFeasible S Rset fixed taboo x) :
    IsPrimalFeasible (setPartMatrix S Rset) (setPartRHS S I) x := hx.1
/-- Fixed columns take value `1` in any node-LP feasible vector. -/
theorem IsNodeLPFeasible.eq_one_of_mem_fixed {S : ActivitySchedule I V K}
    {D : I → Digraph (ConnVertex V)} {Rset : ∀ i : I, Finset (AircraftRoute D i)}
    {fixed taboo : Finset (ColIdx Rset)} {x : ColIdx Rset → ℝ}
    (hx : IsNodeLPFeasible S Rset fixed taboo x) {col : ColIdx Rset} (hc : col ∈ fixed) :
    x col = 1 := hx.2.1 col hc
/-- Taboo columns take value `0` in any node-LP feasible vector. -/
theorem IsNodeLPFeasible.eq_zero_of_mem_taboo {S : ActivitySchedule I V K}
    {D : I → Digraph (ConnVertex V)} {Rset : ∀ i : I, Finset (AircraftRoute D i)}
    {fixed taboo : Finset (ColIdx Rset)} {x : ColIdx Rset → ℝ}
    (hx : IsNodeLPFeasible S Rset fixed taboo x) {col : ColIdx Rset} (hc : col ∈ taboo) :
    x col = 0 := hx.2.2 col hc

/-- Node LP optimality at `(fixed, taboo)`: `x` is node-LP feasible and minimizes
`setPartCost ... Rset ⬝ᵥ x`. -/
def IsNodeLPOptimal {Scen : Type*} [Fintype Scen] (S : ActivitySchedule I V K)
    (legCost : I → V → ℝ) (connCost : I → ConnVertex V → ConnVertex V → ℝ)
    (cDelay : DelayCostFunction) (ε : V → Scen → ℝ) {D : I → Digraph (ConnVertex V)}
    (Rset : ∀ i : I, Finset (AircraftRoute D i)) (fixed taboo : Finset (ColIdx Rset))
    (x : ColIdx Rset → ℝ) : Prop :=
  IsNodeLPFeasible S Rset fixed taboo x ∧
    ∀ x', IsNodeLPFeasible S Rset fixed taboo x' →
      setPartCost S legCost connCost cDelay ε Rset ⬝ᵥ x ≤
        setPartCost S legCost connCost cDelay ε Rset ⬝ᵥ x'
lemma isNodeLPOptimal_def {Scen : Type*} [Fintype Scen] (S : ActivitySchedule I V K)
    (legCost : I → V → ℝ) (connCost : I → ConnVertex V → ConnVertex V → ℝ)
    (cDelay : DelayCostFunction) (ε : V → Scen → ℝ) {D : I → Digraph (ConnVertex V)}
    (Rset : ∀ i : I, Finset (AircraftRoute D i)) (fixed taboo : Finset (ColIdx Rset))
    (x : ColIdx Rset → ℝ) :
    IsNodeLPOptimal S legCost connCost cDelay ε Rset fixed taboo x =
      (IsNodeLPFeasible S Rset fixed taboo x ∧
        ∀ x', IsNodeLPFeasible S Rset fixed taboo x' →
          setPartCost S legCost connCost cDelay ε Rset ⬝ᵥ x ≤
            setPartCost S legCost connCost cDelay ε Rset ⬝ᵥ x') := by rfl
/-- Any node-LP optimal vector is node-LP feasible. -/
theorem IsNodeLPOptimal.isNodeLPFeasible {Scen : Type*} [Fintype Scen]
    {S : ActivitySchedule I V K} {legCost : I → V → ℝ}
    {connCost : I → ConnVertex V → ConnVertex V → ℝ} {cDelay : DelayCostFunction}
    {ε : V → Scen → ℝ} {D : I → Digraph (ConnVertex V)}
    {Rset : ∀ i : I, Finset (AircraftRoute D i)} {fixed taboo : Finset (ColIdx Rset)}
    {x : ColIdx Rset → ℝ} (hx : IsNodeLPOptimal S legCost connCost cDelay ε Rset fixed taboo x) :
    IsNodeLPFeasible S Rset fixed taboo x := hx.1
/-- Any node-LP optimal vector minimizes the master LP objective over node-LP feasible vectors. -/
theorem IsNodeLPOptimal.le_dotProduct {Scen : Type*} [Fintype Scen]
    {S : ActivitySchedule I V K} {legCost : I → V → ℝ}
    {connCost : I → ConnVertex V → ConnVertex V → ℝ} {cDelay : DelayCostFunction}
    {ε : V → Scen → ℝ} {D : I → Digraph (ConnVertex V)}
    {Rset : ∀ i : I, Finset (AircraftRoute D i)} {fixed taboo : Finset (ColIdx Rset)}
    {x x' : ColIdx Rset → ℝ} (hx : IsNodeLPOptimal S legCost connCost cDelay ε Rset fixed taboo x)
    (hx' : IsNodeLPFeasible S Rset fixed taboo x') :
    setPartCost S legCost connCost cDelay ε Rset ⬝ᵥ x ≤
      setPartCost S legCost connCost cDelay ε Rset ⬝ᵥ x' := hx.2 x' hx'

/-- Whenever `(fixed, taboo)` admits a node-LP feasible vector, an LP-optimal vector exists. -/
theorem exists_isNodeLPOptimal_of_isNodeLPFeasible {Scen : Type*} [Fintype Scen]
    (S : ActivitySchedule I V K) (legCost : I → V → ℝ)
    (connCost : I → ConnVertex V → ConnVertex V → ℝ) (cDelay : DelayCostFunction)
    (ε : V → Scen → ℝ) {D : I → Digraph (ConnVertex V)}
    (Rset : ∀ i : I, Finset (AircraftRoute D i)) (fixed taboo : Finset (ColIdx Rset))
    (hfeas : ∃ x, IsNodeLPFeasible S Rset fixed taboo x) :
    ∃ x, IsNodeLPOptimal S legCost connCost cDelay ε Rset fixed taboo x := by
  classical
  let A_aug : Matrix (RowIdx S I ⊕ {c : ColIdx Rset // c ∈ fixed} ⊕
      {c : ColIdx Rset // c ∈ taboo}) (ColIdx Rset) ℝ := Matrix.of fun row col ↦ match row with
    | .inl r => setPartMatrix S Rset r col
    | .inr (.inl c) => if col = c.1 then 1 else 0
    | .inr (.inr c) => if col = c.1 then 1 else 0
  let b_aug : RowIdx S I ⊕ {c : ColIdx Rset // c ∈ fixed} ⊕
      {c : ColIdx Rset // c ∈ taboo} → ℝ :=
    Sum.elim (setPartRHS S I) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0))
  have haug_iff (x : ColIdx Rset → ℝ) :
      IsPrimalFeasible A_aug b_aug x ↔ IsNodeLPFeasible S Rset fixed taboo x := by
    rw [isPrimalFeasible_iff, isNodeLPFeasible_def, isPrimalFeasible_iff]
    constructor
    · rintro ⟨hAx, hx0⟩
      refine ⟨⟨funext fun r ↦ ?_, hx0⟩, fun c hc ↦ ?_, fun c hc ↦ ?_⟩
      · simpa [A_aug, b_aug, Matrix.mulVec, dotProduct] using congrFun hAx (.inl r)
      · simpa [A_aug, b_aug, Matrix.mulVec, dotProduct] using congrFun hAx (.inr (.inl ⟨c, hc⟩))
      · simpa [A_aug, b_aug, Matrix.mulVec, dotProduct] using congrFun hAx (.inr (.inr ⟨c, hc⟩))
    · rintro ⟨⟨hAx, hx0⟩, hfix, htab⟩
      refine ⟨funext fun row ↦ ?_, hx0⟩
      rcases row with r | (c | c)
      · simpa [A_aug, b_aug, Matrix.mulVec, dotProduct] using congrFun hAx r
      · simpa [A_aug, b_aug, Matrix.mulVec, dotProduct] using hfix c.1 c.2
      · simpa [A_aug, b_aug, Matrix.mulVec, dotProduct] using htab c.1 c.2
  let mu₀ : I → ℝ := fun i ↦ -∑ r ∈ Rset i, |routeTotalCost S legCost connCost cDelay ε i r|
  have hD_base : IsDualFeasible (setPartMatrix S Rset)
      (setPartCost S legCost connCost cDelay ε Rset) (dualVec S (fun _ ↦ 0) mu₀) := by
    rw [isDualFeasible_dualVec_iff]; intro i r hr; rw [routeReducedCost_def]
    simp only [mu₀, Finset.sum_const_zero, sub_zero, sub_neg_eq_add]
    linarith [Finset.single_le_sum (f := fun r' ↦ |routeTotalCost S legCost connCost cDelay ε i r'|)
      (fun _ _ ↦ abs_nonneg _) hr, neg_abs_le (routeTotalCost S legCost connCost cDelay ε i r)]
  let z_aug : RowIdx S I ⊕ {c : ColIdx Rset // c ∈ fixed} ⊕
      {c : ColIdx Rset // c ∈ taboo} → ℝ :=
    Sum.elim (dualVec S (fun _ ↦ 0) mu₀) (Sum.elim (fun _ ↦ 0) (fun _ ↦ 0))
  have hD_aug :
      IsDualFeasible A_aug (setPartCost S legCost connCost cDelay ε Rset) z_aug := by
    rw [isDualFeasible_iff]
    intro col
    have hcol : ((setPartMatrix S Rset)ᵀ *ᵥ dualVec S (fun _ ↦ 0) mu₀) col ≤
        setPartCost S legCost connCost cDelay ε Rset col := hD_base.le col
    have heq : (A_augᵀ *ᵥ z_aug) col =
        ((setPartMatrix S Rset)ᵀ *ᵥ dualVec S (fun _ ↦ 0) mu₀) col := by
      simp [A_aug, z_aug, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    exact heq ▸ hcol
  obtain ⟨x₀, hx₀⟩ := hfeas
  obtain ⟨x, _, hx_opt, _, _⟩ := exists_isPrimalOptimal_and_isDualOptimal_of_feasible
    ⟨x₀, (haug_iff x₀).mpr hx₀⟩ ⟨z_aug, hD_aug⟩
  exact ⟨x, (haug_iff x).mp hx_opt.isPrimalFeasible,
    fun x' hx' ↦ hx_opt.le_dotProduct ((haug_iff x').mpr hx')⟩

private lemma sum_eq_one_entry_zero {α : Type*} [Fintype α] {g : α → ℝ}
    (hg : ∀ a, 0 ≤ g a) (hsum : ∑ a : α, g a = 1) {a₀ a₁ : α} (hne : a₁ ≠ a₀)
    (ha₀ : g a₀ = 1) : g a₁ = 0 := by
  classical
  have hle : ∑ a ∈ ({a₀, a₁} : Finset α), g a ≤ ∑ a : α, g a :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ ↦ hg a
  rw [Finset.sum_pair hne.symm, ha₀, hsum] at hle
  linarith [hg a₁]

/-- LP variable-fixing pruning (§4.4, `main.tex:606`): if `c₀ ∈ fixed` in a node-LP feasible
vector `x`, then every distinct column `c' ≠ c₀` sharing aircraft `c₀.1` or visiting any flight
leg `ℓ ∈ S.legs` covered by `c₀.2.1` is forced to `x c' = 0` (the LP counterpart of
`fixing_route_iff_pruned_partition`). -/
theorem isNodeLPFeasible_fixed_prunes (S : ActivitySchedule I V K)
    {D : I → Digraph (ConnVertex V)} {Rset : ∀ i : I, Finset (AircraftRoute D i)}
    {fixed taboo : Finset (ColIdx Rset)} {x : ColIdx Rset → ℝ}
    (hx : IsNodeLPFeasible S Rset fixed taboo x) {c₀ c' : ColIdx Rset} (hc₀ : c₀ ∈ fixed)
    (hne : c' ≠ c₀)
    (hconflict : c'.1 = c₀.1 ∨ ∃ ℓ ∈ S.legs, routeVisits c₀.2.1 ℓ ∧ routeVisits c'.2.1 ℓ) :
    x c' = 0 := by
  classical
  have h0 : ∀ col, 0 ≤ x col := hx.isPrimalFeasible.nonneg
  rcases hconflict with hc_air | ⟨ℓ, hℓ, hv₀, hv'⟩
  · have hrow : (∑ col : ColIdx Rset, setPartMatrix S Rset (.inr c₀.1) col * x col) = 1 :=
      congrFun hx.isPrimalFeasible.mulVec_eq (.inr c₀.1)
    have hnonneg : ∀ col : ColIdx Rset, 0 ≤ setPartMatrix S Rset (.inr c₀.1) col * x col :=
      fun col ↦ by simp only [setPartMatrix, Matrix.of_apply]; split_ifs <;> simp [h0 col]
    have hc₀_val : setPartMatrix S Rset (.inr c₀.1) c₀ * x c₀ = 1 := by
      simp only [setPartMatrix, Matrix.of_apply, ↓reduceIte, hx.eq_one_of_mem_fixed hc₀,
        mul_one]
    have hz := sum_eq_one_entry_zero hnonneg hrow hne hc₀_val
    simp only [setPartMatrix, Matrix.of_apply, hc_air, ↓reduceIte, one_mul] at hz; exact hz
  · have hrow : (∑ col : ColIdx Rset,
        setPartMatrix S Rset (.inl ⟨ℓ, S.mem_legsFinset.mpr hℓ⟩) col * x col) = 1 :=
      congrFun hx.isPrimalFeasible.mulVec_eq (.inl ⟨ℓ, S.mem_legsFinset.mpr hℓ⟩)
    have hnonneg : ∀ col : ColIdx Rset,
        0 ≤ setPartMatrix S Rset (.inl ⟨ℓ, S.mem_legsFinset.mpr hℓ⟩) col * x col :=
      fun col ↦ by simp only [setPartMatrix, Matrix.of_apply]; split_ifs <;> simp [h0 col]
    have hc₀_val : setPartMatrix S Rset (.inl ⟨ℓ, S.mem_legsFinset.mpr hℓ⟩) c₀ * x c₀ = 1 := by
      simp only [setPartMatrix, Matrix.of_apply, hv₀, ↓reduceIte, hx.eq_one_of_mem_fixed hc₀,
        mul_one]
    have hz := sum_eq_one_entry_zero hnonneg hrow hne hc₀_val
    simp only [setPartMatrix, Matrix.of_apply, hv', ↓reduceIte, one_mul] at hz; exact hz

/-- Any strictly fractional column `0 < x cStar < 1` in a node-LP feasible vector `x` must belong
to an unfixed aircraft (`∀ c ∈ fixed, c.1 ≠ cStar.1`), yielding `fixed.card < Fintype.card I`. -/
theorem isNodeLPFeasible_frac_unfixed_aircraft (S : ActivitySchedule I V K)
    {D : I → Digraph (ConnVertex V)} {Rset : ∀ i : I, Finset (AircraftRoute D i)}
    {fixed taboo : Finset (ColIdx Rset)} {x : ColIdx Rset → ℝ}
    (hx : IsNodeLPFeasible S Rset fixed taboo x) {cStar : ColIdx Rset}
    (hfrac : 0 < x cStar ∧ x cStar < 1) :
    (∀ c ∈ fixed, c.1 ≠ cStar.1) ∧ fixed.card < Fintype.card I := by
  classical
  have hunfix : ∀ c ∈ fixed, c.1 ≠ cStar.1 := by
    intro c hc hc1
    have hne : cStar ≠ c := fun h ↦ by linarith [h ▸ hx.eq_one_of_mem_fixed hc]
    have hz := isNodeLPFeasible_fixed_prunes S hx hc hne (Or.inl hc1.symm)
    linarith
  have hinj : Set.InjOn Sigma.fst (fixed : Set (ColIdx Rset)) := by
    intro c₁ hc₁ c₂ hc₂ h12
    by_contra hne
    have hz := isNodeLPFeasible_fixed_prunes S hx hc₂ hne (Or.inl h12)
    linarith [hx.eq_one_of_mem_fixed hc₁]
  have hnot : cStar.1 ∉ fixed.image Sigma.fst := by
    simp only [Finset.mem_image, not_exists, not_and]
    exact fun c hc heq ↦ hunfix c hc heq
  have hcard : fixed.card + 1 ≤ Fintype.card I := by
    calc fixed.card + 1
        = (fixed.image Sigma.fst).card + 1 := by rw [Finset.card_image_of_injOn hinj]
      _ = (insert cStar.1 (fixed.image Sigma.fst)).card := (Finset.card_insert_of_notMem hnot).symm
      _ ≤ (Finset.univ : Finset I).card := Finset.card_le_univ _
      _ = Fintype.card I := Finset.card_univ
  exact ⟨hunfix, by omega⟩

/-- Solve the node LP relaxation at `(fixed, taboo)`, returning `some x` with an LP-optimal vector
whenever feasible and `none` when infeasible. -/
noncomputable def solveNodeLP {Scen : Type*} [Fintype Scen] (S : ActivitySchedule I V K)
    (legCost : I → V → ℝ) (connCost : I → ConnVertex V → ConnVertex V → ℝ)
    (cDelay : DelayCostFunction) (ε : V → Scen → ℝ) {D : I → Digraph (ConnVertex V)}
    (Rset : ∀ i : I, Finset (AircraftRoute D i)) (fixed taboo : Finset (ColIdx Rset)) :
    Option (ColIdx Rset → ℝ) :=
  @dite _ (∃ x, IsNodeLPOptimal S legCost connCost cDelay ε Rset fixed taboo x)
    (Classical.propDecidable _)
    (fun h ↦ some h.choose) (fun _ ↦ none)

/-- `solveNodeLP` returns `none` if and only if the node LP at `(fixed, taboo)` is infeasible. -/
theorem solveNodeLP_eq_none_iff {Scen : Type*} [Fintype Scen] (S : ActivitySchedule I V K)
    (legCost : I → V → ℝ) (connCost : I → ConnVertex V → ConnVertex V → ℝ)
    (cDelay : DelayCostFunction) (ε : V → Scen → ℝ) {D : I → Digraph (ConnVertex V)}
    (Rset : ∀ i : I, Finset (AircraftRoute D i)) (fixed taboo : Finset (ColIdx Rset)) :
    solveNodeLP S legCost connCost cDelay ε Rset fixed taboo = none ↔
      ¬ ∃ x, IsNodeLPFeasible S Rset fixed taboo x := by
  by_cases h : ∃ x, IsNodeLPOptimal S legCost connCost cDelay ε Rset fixed taboo x
  · rw [solveNodeLP, dite_eq_left h]
    exact ⟨fun hno ↦ (by cases hno),
      fun hnf ↦ (hnf ⟨h.choose, h.choose_spec.isNodeLPFeasible⟩).elim⟩
  · rw [solveNodeLP, dite_eq_right h]
    exact ⟨fun _ ⟨x, hx⟩ ↦
      h (exists_isNodeLPOptimal_of_isNodeLPFeasible S legCost connCost cDelay ε Rset fixed taboo
        ⟨x, hx⟩),
      fun _ ↦ rfl⟩

/-- Any vector `x` returned by `solveNodeLP ... = some x` is node-LP optimal. -/
theorem solveNodeLP_eq_some {Scen : Type*} [Fintype Scen] {S : ActivitySchedule I V K}
    {legCost : I → V → ℝ} {connCost : I → ConnVertex V → ConnVertex V → ℝ}
    {cDelay : DelayCostFunction} {ε : V → Scen → ℝ} {D : I → Digraph (ConnVertex V)}
    {Rset : ∀ i : I, Finset (AircraftRoute D i)} {fixed taboo : Finset (ColIdx Rset)}
    {x : ColIdx Rset → ℝ}
    (h : solveNodeLP S legCost connCost cDelay ε Rset fixed taboo = some x) :
    IsNodeLPOptimal S legCost connCost cDelay ε Rset fixed taboo x := by
  by_cases hopt : ∃ x', IsNodeLPOptimal S legCost connCost cDelay ε Rset fixed taboo x'
  · rw [solveNodeLP, dite_eq_left hopt] at h
    cases h; exact hopt.choose_spec
  · rw [solveNodeLP, dite_eq_right hopt] at h
    cases h

/-- At the root node `(∅, ∅)` over all feasible routes `Rfull`, `solveNodeLP` returns `some x_root`
whose objective matches the Algorithm 1 `runColumnGeneration` dual optimum. -/
theorem solveNodeLP_root_eq_runColumnGeneration {Scen : Type*} [Fintype Scen]
    (S : ActivitySchedule I V K) (legCost : I → V → ℝ)
    (connCost : I → ConnVertex V → ConnVertex V → ℝ) (cDelay : DelayCostFunction)
    (ε : V → Scen → ℝ) {D : I → Digraph (ConnVertex V)} (hacyc : ∀ i, (D i).IsAcyclic)
    (R₀ : ∀ i : I, Finset (AircraftRoute D i))
    (hP : ∃ x, IsPrimalFeasible (setPartMatrix S R₀) (setPartRHS S I) x) :
    let Rfull := fun i ↦ allRoutesFinset (hacyc i)
    let res := runColumnGeneration S legCost connCost cDelay ε hacyc R₀ hP
    ∃ x_root : ColIdx Rfull → ℝ,
      solveNodeLP S legCost connCost cDelay ε Rfull ∅ ∅ = some x_root ∧
      IsNodeLPOptimal S legCost connCost cDelay ε Rfull ∅ ∅ x_root ∧
      setPartCost S legCost connCost cDelay ε Rfull ⬝ᵥ x_root =
        (∑ ℓ ∈ S.legsFinset, res.2.1 ℓ) + ∑ i : I, res.2.2 i := by
  intro Rfull res
  obtain ⟨_, hD_full, x_cg, hP_full, _⟩ :=
    runColumnGeneration_optimal S legCost connCost cDelay ε hacyc R₀ hP
  have hfeas : ∃ x, IsNodeLPFeasible S Rfull ∅ ∅ x :=
    ⟨zeroPadCol Rfull x_cg, hP_full.isPrimalFeasible,
      fun _ hc ↦ (Finset.notMem_empty _ hc).elim, fun _ hc ↦ (Finset.notMem_empty _ hc).elim⟩
  have hne : solveNodeLP S legCost connCost cDelay ε Rfull ∅ ∅ ≠ none :=
    (solveNodeLP_eq_none_iff S legCost connCost cDelay ε Rfull ∅ ∅).not.mpr (not_not.mpr hfeas)
  cases hLP : solveNodeLP S legCost connCost cDelay ε Rfull ∅ ∅ with
  | none => exact (hne hLP).elim
  | some x_root =>
    have hxOpt := solveNodeLP_eq_some hLP
    obtain ⟨x', hx', hEq'⟩ := exists_isPrimalFeasible_of_isDualOptimal hD_full
    have hx'_node : IsNodeLPFeasible S Rfull ∅ ∅ x' :=
      ⟨hx', fun _ hc ↦ (Finset.notMem_empty _ hc).elim,
        fun _ hc ↦ (Finset.notMem_empty _ hc).elim⟩
    have hle := hxOpt.le_dotProduct hx'_node
    have hge := weak_duality hxOpt.isNodeLPFeasible.isPrimalFeasible hD_full.isDualFeasible
    have hobj : setPartCost S legCost connCost cDelay ε Rfull ⬝ᵥ x_root =
        (∑ ℓ ∈ S.legsFinset, res.2.1 ℓ) + ∑ i : I, res.2.2 i := by
      have hval : setPartCost S legCost connCost cDelay ε Rfull ⬝ᵥ x_root =
          setPartRHS S I ⬝ᵥ dualVec S res.2.1 res.2.2 := le_antisymm (hle.trans_eq hEq') hge
      exact hval.trans (setPartRHS_dotProduct_dualVec S res.2.1 res.2.2)
    exact ⟨x_root, rfl, hxOpt, hobj⟩

/-- Every primal-feasible master LP vector satisfies `0 ≤ x col ≤ 1` from the convexity rows. -/
theorem primalFeasible_mem_Icc_zero_one (S : ActivitySchedule I V K)
    {D : I → Digraph (ConnVertex V)} {Rset : ∀ i : I, Finset (AircraftRoute D i)}
    {x : ColIdx Rset → ℝ} (hx : IsPrimalFeasible (setPartMatrix S Rset) (setPartRHS S I) x)
    (col : ColIdx Rset) : 0 ≤ x col ∧ x col ≤ 1 := by
  classical
  refine ⟨hx.nonneg col, ?_⟩
  have hrow : (∑ c : ColIdx Rset, setPartMatrix S Rset (.inr col.1) c * x c) = 1 :=
    congrFun hx.mulVec_eq (.inr col.1)
  have hle : setPartMatrix S Rset (.inr col.1) col * x col ≤
      ∑ c : ColIdx Rset, setPartMatrix S Rset (.inr col.1) c * x c :=
    Finset.single_le_sum (f := fun c ↦ setPartMatrix S Rset (.inr col.1) c * x c)
      (fun c _ ↦ by
        simp only [setPartMatrix, Matrix.of_apply]; split_ifs <;> simp [hx.nonneg c])
      (Finset.mem_univ col)
  simp only [setPartMatrix, Matrix.of_apply] at hrow
  simp only [setPartMatrix, Matrix.of_apply, ↓reduceIte, one_mul, hrow] at hle
  exact hle

/-- If `x` is node-LP feasible and has no strictly fractional columns (`fracCols x = ∅`), then
every column weight is binary (`0` or `1`). -/
theorem forall_isBinary_of_isNodeLPFeasible_fracCols_empty (S : ActivitySchedule I V K)
    {D : I → Digraph (ConnVertex V)} {Rset : ∀ i : I, Finset (AircraftRoute D i)}
    {fixed taboo : Finset (ColIdx Rset)} {x : ColIdx Rset → ℝ}
    (hx : IsNodeLPFeasible S Rset fixed taboo x) (hfrac : fracCols x = ∅) :
    ∀ col : ColIdx Rset, Optimization.IsBinary (x col) := by
  intro col
  obtain ⟨h0, h1⟩ := primalFeasible_mem_Icc_zero_one S hx.isPrimalFeasible col
  by_contra hnb
  rw [Optimization.isBinary_iff, not_or] at hnb
  have hlt0 : 0 < x col := lt_of_le_of_ne h0 (Ne.symm hnb.1)
  have hlt1 : x col < 1 := lt_of_le_of_ne h1 hnb.2
  have hmem : col ∈ fracCols x := mem_fracCols_iff.mpr ⟨hlt0, hlt1⟩
  rw [hfrac] at hmem
  exact Finset.notMem_empty col hmem

/-- Extracting `extractMIPSol Rset x` from a binary node-LP feasible vector `x` yields a
set-partitioning MIP feasible solution preserving fixed and taboo column assignments. -/
theorem isSetPartitioningMIPFeasible_extractMIPSol (S : ActivitySchedule I V K)
    {D : I → Digraph (ConnVertex V)} {Rset : ∀ i : I, Finset (AircraftRoute D i)}
    {fixed taboo : Finset (ColIdx Rset)} {x : ColIdx Rset → ℝ}
    (hx : IsNodeLPFeasible S Rset fixed taboo x)
    (hbin : ∀ col : ColIdx Rset, Optimization.IsBinary (x col)) :
    let y := extractMIPSol Rset x
    IsSetPartitioningMIPFeasible S Rset y ∧ (∀ c ∈ fixed, y c.1 c.2.1 = 1) ∧
      (∀ c ∈ taboo, y c.1 c.2.1 = 0) ∧ ∀ i r, r ∉ Rset i → y i r = 0 := by
  classical
  dsimp only
  rw [isSetPartitioningMIPFeasible_def]
  refine ⟨⟨fun i r hr ↦ by rw [extractMIPSol_of_mem hr]; exact hbin _, fun ℓ hℓ ↦ ?_,
      fun i ↦ ?_⟩,
    fun c hc ↦ by rw [extractMIPSol_of_mem c.2.2]; exact hx.eq_one_of_mem_fixed hc,
    fun c hc ↦ by rw [extractMIPSol_of_mem c.2.2]; exact hx.eq_zero_of_mem_taboo hc,
    fun i r hr ↦ extractMIPSol_of_notMem hr⟩
  · have hrow := congrFun hx.isPrimalFeasible.mulVec_eq (.inl ⟨ℓ, S.mem_legsFinset.mpr hℓ⟩)
    simp only [setPartMatrix, setPartRHS, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fintype.sum_sigma, one_mul, zero_mul, ite_mul] at hrow
    rw [← hrow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_filter, Finset.univ_eq_attach,
      ← Finset.sum_attach (Rset i)
        (fun r ↦ if routeVisits r ℓ then extractMIPSol Rset x i r else 0)]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [extractMIPSol_of_mem r.2]
  · have hrow := congrFun hx.isPrimalFeasible.mulVec_eq (.inr i)
    simp only [setPartMatrix, setPartRHS, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fintype.sum_sigma, one_mul, zero_mul, ite_mul] at hrow
    rw [Finset.sum_eq_single i] at hrow
    · simp only [↓reduceIte] at hrow
      rw [← hrow, Finset.univ_eq_attach, ← Finset.sum_attach (Rset i)]
      exact Finset.sum_congr rfl fun r _ ↦ extractMIPSol_of_mem r.2
    · intro j _ hj; simp [hj]
    · intro h; exact (h (Finset.mem_univ i)).elim

/-- `extractMIPSol Rset x` preserves the master LP objective value. -/
theorem setPartitioningMIPObj_extractMIPSol {Scen : Type*} [Fintype Scen]
    (S : ActivitySchedule I V K) (legCost : I → V → ℝ)
    (connCost : I → ConnVertex V → ConnVertex V → ℝ) (cDelay : DelayCostFunction)
    (ε : V → Scen → ℝ) {D : I → Digraph (ConnVertex V)}
    (Rset : ∀ i : I, Finset (AircraftRoute D i)) (x : ColIdx Rset → ℝ) :
    setPartitioningMIPObj S legCost connCost cDelay ε Rset (extractMIPSol Rset x) =
      setPartCost S legCost connCost cDelay ε Rset ⬝ᵥ x := by
  simp only [setPartitioningMIPObj_def, setPartCost, dotProduct, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.univ_eq_attach, ← Finset.sum_attach (Rset i)
    (fun r ↦ routeTotalCost S legCost connCost cDelay ε i r * extractMIPSol Rset x i r)]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [extractMIPSol_of_mem r.2]

private noncomputable def insCol {α : Type*} (c : α) (s : Finset α) : Finset α := by
  classical exact insert c s
private lemma mem_insCol {α : Type*} {x c : α} {s : Finset α} :
    x ∈ insCol c s ↔ x = c ∨ x ∈ s := by classical simp [insCol]
private lemma subset_insCol {α : Type*} (c : α) (s : Finset α) : s ⊆ insCol c s := by
  classical simp [insCol, Finset.subset_insert]
private lemma card_insCol {α : Type*} {c : α} {s : Finset α} (h : c ∉ s) :
    (insCol c s).card = s.card + 1 := by classical simp [insCol, Finset.card_insert_of_notMem h]

private noncomputable def runDivingSearchAux {Scen : Type*} [Fintype Scen]
    (S : ActivitySchedule I V K) (legCost : I → V → ℝ)
    (connCost : I → ConnVertex V → ConnVertex V → ℝ) (cDelay : DelayCostFunction)
    (ε : V → Scen → ℝ) {D : I → Digraph (ConnVertex V)}
    (Rset : ∀ i : I, Finset (AircraftRoute D i)) (k maxDepth : ℕ)
    (fixed taboo : Finset (ColIdx Rset)) (hdisj : ∀ c ∈ fixed, c ∉ taboo) :
    { p : Option (∀ i : I, AircraftRoute D i → ℝ) × Finset (ColIdx Rset) //
        taboo ⊆ p.2 ∧ (∀ c ∈ fixed, c ∉ p.2) ∧
        ∀ y, p.1 = some y → IsSetPartitioningMIPFeasible S Rset y ∧
          (∀ c ∈ fixed, y c.1 c.2.1 = 1) ∧ (∀ c ∈ taboo, y c.1 c.2.1 = 0) ∧
          ∀ i r, r ∉ Rset i → y i r = 0 } :=
  if htab : k < taboo.card then
    ⟨(none, taboo), Subset.rfl, hdisj, fun _ h ↦ by cases h⟩
  else
    let optLP := solveNodeLP S legCost connCost cDelay ε Rset fixed taboo
    if hLP : optLP.isSome then
      let x := optLP.get hLP
      have hxFeas : IsNodeLPFeasible S Rset fixed taboo x :=
        (solveNodeLP_eq_some (Option.some_get hLP).symm).isNodeLPFeasible
      @dite _ (fracCols x).Nonempty (Classical.propDecidable _)
        (fun hfrac ↦
          if hdepth : fixed.card < maxDepth then
            let colStar := selectLargestFracCol x hfrac
            have hmemFrac : 0 < x colStar ∧ x colStar < 1 :=
              mem_fracCols_iff.mp (selectLargestFracCol_mem x hfrac)
            have hnotFix : colStar ∉ fixed := fun hc ↦ by
              linarith [hxFeas.eq_one_of_mem_fixed hc]
            have hnotTab : colStar ∉ taboo := fun hc ↦ by
              linarith [hxFeas.eq_zero_of_mem_taboo hc]
            have hdisj1 : ∀ c ∈ insCol colStar fixed, c ∉ taboo := fun c hc ↦
              (mem_insCol.mp hc).elim (fun h ↦ h ▸ hnotTab) (hdisj c)
            let res1 := runDivingSearchAux S legCost connCost cDelay ε Rset k maxDepth
              (insCol colStar fixed) taboo hdisj1
            if hres1 : res1.1.1.isSome then
              let y := res1.1.1.get hres1
              have hy1 : res1.1.1 = some y := (Option.some_get hres1).symm
              ⟨(some y, res1.1.2), res1.2.1,
                fun c hc ↦ res1.2.2.1 c (mem_insCol.mpr (.inr hc)),
                fun y' hy' ↦ by
                  cases hy'
                  obtain ⟨hmip, hfix1, htab1, hsupp1⟩ := res1.2.2.2 y hy1
                  exact ⟨hmip, fun c hc ↦ hfix1 c (mem_insCol.mpr (.inr hc)), htab1, hsupp1⟩⟩
            else
              if htabLim : k < res1.1.2.card then
                ⟨(none, res1.1.2), res1.2.1,
                  fun c hc ↦ res1.2.2.1 c (mem_insCol.mpr (.inr hc)),
                  fun _ h ↦ by cases h⟩
              else
                have hcolNotTab1 : colStar ∉ res1.1.2 :=
                  res1.2.2.1 colStar (mem_insCol.mpr (.inl rfl))
                have hdisj2 : ∀ c ∈ fixed, c ∉ insCol colStar res1.1.2 := fun c hc hm ↦
                  (mem_insCol.mp hm).elim (fun h ↦ hnotFix (h ▸ hc))
                    (res1.2.2.1 c (mem_insCol.mpr (.inr hc)))
                let res2 := runDivingSearchAux S legCost connCost cDelay ε Rset k maxDepth
                  fixed (insCol colStar res1.1.2) hdisj2
                ⟨res2.1, res1.2.1.trans ((subset_insCol colStar res1.1.2).trans res2.2.1),
                  res2.2.2.1,
                  fun y' hy' ↦ by
                    obtain ⟨hmip, hfix2, htab2, hsupp2⟩ := res2.2.2.2 y' hy'
                    exact ⟨hmip, hfix2, fun c hc ↦
                      htab2 c (subset_insCol colStar res1.1.2 (res1.2.1 hc)), hsupp2⟩⟩
          else ⟨(none, taboo), Subset.rfl, hdisj, fun _ h ↦ by cases h⟩)
        (fun hnofrac ↦
          have hbin : ∀ col : ColIdx Rset, Optimization.IsBinary (x col) :=
            forall_isBinary_of_isNodeLPFeasible_fracCols_empty S hxFeas
              (Finset.not_nonempty_iff_eq_empty.mp hnofrac)
          have hext := isSetPartitioningMIPFeasible_extractMIPSol S hxFeas hbin
          ⟨(some (extractMIPSol Rset x), taboo), Subset.rfl, hdisj, fun y' hy' ↦ by
            cases hy'; exact hext⟩)
    else ⟨(none, taboo), Subset.rfl, hdisj, fun _ h ↦ by cases h⟩
termination_by (k + 1 - taboo.card) * (maxDepth + 1) + (maxDepth - fixed.card)
decreasing_by
  · have hcard : (insCol colStar fixed).card = fixed.card + 1 := card_insCol hnotFix
    rw [hcard]; omega
  · have hcard : (insCol colStar res1.1.2).card = res1.1.2.card + 1 := card_insCol hcolNotTab1
    have hle : taboo.card ≤ res1.1.2.card := Finset.card_le_card res1.2.1
    rw [hcard]
    have h1 : k + 1 - taboo.card = (k - taboo.card) + 1 := by omega
    have h2 : k + 1 - (res1.1.2.card + 1) = k - res1.1.2.card := by omega
    rw [h1, h2, Nat.succ_mul]
    have hmul : (k - res1.1.2.card) * (maxDepth + 1) ≤ (k - taboo.card) * (maxDepth + 1) :=
      Nat.mul_le_mul_right (maxDepth + 1) (Nat.sub_le_sub_left hle k)
    omega

/-- LP-based depth-first diving heuristic with largest-fractional branching, limited backtracking,
and taboo list (`main.tex:590–607`). -/
noncomputable def runDivingSearch {Scen : Type*} [Fintype Scen] (S : ActivitySchedule I V K)
    (legCost : I → V → ℝ) (connCost : I → ConnVertex V → ConnVertex V → ℝ)
    (cDelay : DelayCostFunction) (ε : V → Scen → ℝ) {D : I → Digraph (ConnVertex V)}
    (Rset : ∀ i : I, Finset (AircraftRoute D i)) (k maxDepth : ℕ)
    (fixed taboo : Finset (ColIdx Rset)) (hdisj : ∀ c ∈ fixed, c ∉ taboo) :
    Option (∀ i : I, AircraftRoute D i → ℝ) × Finset (ColIdx Rset) :=
  (runDivingSearchAux S legCost connCost cDelay ε Rset k maxDepth fixed taboo hdisj).1

/-- Soundness and taboo-list monotonicity of `runDivingSearch`: any returned solution is
set-partitioning MIP feasible on `Rset`, obeys all `fixed`/`taboo` bindings, and vanishes outside
`Rset`. -/
theorem runDivingSearch_sound {Scen : Type*} [Fintype Scen] (S : ActivitySchedule I V K)
    (legCost : I → V → ℝ) (connCost : I → ConnVertex V → ConnVertex V → ℝ)
    (cDelay : DelayCostFunction) (ε : V → Scen → ℝ) {D : I → Digraph (ConnVertex V)}
    (Rset : ∀ i : I, Finset (AircraftRoute D i)) (k maxDepth : ℕ)
    (fixed taboo : Finset (ColIdx Rset)) (hdisj : ∀ c ∈ fixed, c ∉ taboo) :
    let res := runDivingSearch S legCost connCost cDelay ε Rset k maxDepth fixed taboo hdisj
    taboo ⊆ res.2 ∧ (∀ c ∈ fixed, c ∉ res.2) ∧
      ∀ y, res.1 = some y → IsSetPartitioningMIPFeasible S Rset y ∧
        (∀ c ∈ fixed, y c.1 c.2.1 = 1) ∧ (∀ c ∈ taboo, y c.1 c.2.1 = 0) ∧
        ∀ i r, r ∉ Rset i → y i r = 0 :=
  (runDivingSearchAux S legCost connCost cDelay ε Rset k maxDepth fixed taboo hdisj).2

/-- When the root node LP `(∅, ∅)` admits a binary optimal solution `x`, `runDivingSearch`
terminates immediately at the root with `some y`, an empty taboo list, and equal objective. -/
theorem runDivingSearch_eq_some_of_root_integral {Scen : Type*} [Fintype Scen]
    (S : ActivitySchedule I V K) (legCost : I → V → ℝ)
    (connCost : I → ConnVertex V → ConnVertex V → ℝ) (cDelay : DelayCostFunction)
    (ε : V → Scen → ℝ) {D : I → Digraph (ConnVertex V)}
    (Rset : ∀ i : I, Finset (AircraftRoute D i)) (k maxDepth : ℕ) {x : ColIdx Rset → ℝ}
    (hLP : solveNodeLP S legCost connCost cDelay ε Rset ∅ ∅ = some x)
    (hint : ∀ col : ColIdx Rset, Optimization.IsBinary (x col)) :
    let res := runDivingSearch S legCost connCost cDelay ε Rset k maxDepth ∅ ∅
      (fun _ hc ↦ (Finset.notMem_empty _ hc).elim)
    ∃ y, res.1 = some y ∧ res.2 = ∅ ∧ IsSetPartitioningMIPFeasible S Rset y ∧
      (∀ c : ColIdx Rset, y c.1 c.2.1 = x c) ∧
      setPartitioningMIPObj S legCost connCost cDelay ε Rset y =
        setPartCost S legCost connCost cDelay ε Rset ⬝ᵥ x := by
  dsimp only
  have hnofrac : ¬ (fracCols x).Nonempty := by
    rintro ⟨col, hcol⟩
    rw [mem_fracCols_iff] at hcol
    rcases hint col with h0 | h1 <;> linarith
  have hres : runDivingSearch S legCost connCost cDelay ε Rset k maxDepth ∅ ∅
      (fun _ hc ↦ (Finset.notMem_empty _ hc).elim) = (some (extractMIPSol Rset x), ∅) := by
    rw [runDivingSearch, runDivingSearchAux]
    simp [hLP, hnofrac]
  have hxFeas := (solveNodeLP_eq_some hLP).isNodeLPFeasible
  have hmip := (isSetPartitioningMIPFeasible_extractMIPSol S hxFeas hint).1
  refine ⟨extractMIPSol Rset x, by rw [hres], by rw [hres], hmip,
    fun c ↦ extractMIPSol_of_mem c.2.2,
    setPartitioningMIPObj_extractMIPSol S legCost connCost cDelay ε Rset x⟩

end NodeLPDiving
end DivingHeuristic

/-! ### 5. Restricted Master Heuristic and Source Discrepancy Witnesses (Appendix B) -/

/-- Literal restricted master heuristic feasibility (Appendix B, eq. 41, `≤ 1` convexity). -/
def IsRestrictedMasterLiteralFeasible {I V K : Type*} [Fintype I] (S : ActivitySchedule I V K)
    {D : I → Digraph (ConnVertex V)} (Rset : ∀ i : I, Finset (AircraftRoute D i))
    (y : ∀ i : I, AircraftRoute D i → ℝ) : Prop :=
  (∀ i : I, ∀ r ∈ Rset i, Optimization.IsBinary (y i r)) ∧
  (∀ ℓ ∈ S.legs, by classical exact
    ∑ i : I, ∑ r ∈ (Rset i).filter (fun r ↦ routeVisits r ℓ), y i r = 1) ∧
  ∀ i : I, ∑ r ∈ Rset i, y i r ≤ 1
/-- Soundness of the `= 1` restricted master heuristic (`main.tex:1035`) on `allRoutesFinset`. -/
theorem restricted_master_repaired_sound {I V K Scen : Type*} [Fintype I] [Fintype V] [Fintype Scen]
    (S : ActivitySchedule I V K) (legCost : I → V → ℝ)
    (connCost : I → ConnVertex V → ConnVertex V → ℝ) (cDelay : DelayCostFunction)
    (ε : V → Scen → ℝ) {D : I → Digraph (ConnVertex V)} (hacyc : ∀ i, (D i).IsAcyclic)
    {Rset : ∀ i : I, Finset (AircraftRoute D i)} {y : ∀ i : I, AircraftRoute D i → ℝ}
    (hsupp : ∀ (i : I) (r : AircraftRoute D i), r ∉ Rset i → y i r = 0)
    (hy : IsSetPartitioningMIPFeasible S Rset y) :
    let Rfull := fun i ↦ allRoutesFinset (hacyc i)
    IsSetPartitioningMIPFeasible S Rfull y ∧
      setPartitioningMIPObj S legCost connCost cDelay ε Rfull y =
        setPartitioningMIPObj S legCost connCost cDelay ε Rset y := by
  classical
  intro Rfull
  rcases isSetPartitioningMIPFeasible_def S Rset y ▸ hy with ⟨hbin, hleg, hair⟩
  rw [isSetPartitioningMIPFeasible_def]
  refine ⟨⟨fun i r _ ↦ if hr : r ∈ Rset i then hbin i r hr else
      hsupp i r hr ▸ Optimization.isBinary_zero, fun ℓ hℓ ↦ ?_, fun i ↦ ?_⟩, ?_⟩
  · rw [← hleg ℓ hℓ]; refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_subset ?_ ?_).symm
    · intro r hr; rw [Finset.mem_filter] at hr ⊢; exact ⟨mem_allRoutesFinset (hacyc i) r, hr.2⟩
    · intro r hr hn; rw [Finset.mem_filter] at hr hn; exact hsupp i r fun hm ↦ hn ⟨hm, hr.2⟩
  · rw [← hair i]; exact (Finset.sum_subset (fun r _ ↦ mem_allRoutesFinset (hacyc i) r)
      (fun r _ hn ↦ hsupp i r hn)).symm
  · simp only [setPartitioningMIPObj_def]; refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_subset
      (fun r _ ↦ mem_allRoutesFinset (hacyc i) r) fun r _ hn ↦ ?_).symm; rw [hsupp i r hn, mul_zero]

/-- Any solution `some y` returned by `runDivingSearch` on `D := S.aircraftSubdigraph D₀`
(`D₀ ≤ S.connectionDigraph`) induces a unique feasible fleet decision `routes` with identical total
SAA cost. -/
theorem runDivingSearch_feasibleDecision_of_some {I V K Scen : Type*} [Fintype I] [Fintype V]
    [Fintype Scen] (S : ActivitySchedule I V K) (legCost : I → V → ℝ)
    (connCost : I → ConnVertex V → ConnVertex V → ℝ) (cDelay : DelayCostFunction)
    (ε : V → Scen → ℝ) {D₀ : Digraph (ConnVertex V)} (hD₀ : D₀ ≤ S.connectionDigraph)
    (Rset : ∀ i : I, Finset (AircraftRoute (S.aircraftSubdigraph D₀) i)) (k maxDepth : ℕ)
    (fixed taboo : Finset (ColIdx Rset)) (hdisj : ∀ c ∈ fixed, c ∉ taboo)
    {y : ∀ i : I, AircraftRoute (S.aircraftSubdigraph D₀) i → ℝ}
    (hsome : (runDivingSearch S legCost connCost cDelay ε Rset k maxDepth fixed taboo hdisj).1 =
      some y) :
    ∃! routes : ∀ i : I, AircraftRoute (S.aircraftSubdigraph D₀) i,
      IsFeasibleDecision (S.aircraftSubdigraph D₀) routes ∧ y = decisionIndicatorMIP routes ∧
        decisionTotalSAACost S legCost connCost cDelay ε routes =
          setPartitioningMIPObj S legCost connCost cDelay ε Rset y := by
  obtain ⟨_, _, hsound⟩ :=
    runDivingSearch_sound S legCost connCost cDelay ε Rset k maxDepth fixed taboo hdisj
  obtain ⟨hmip, _, _, hsupp⟩ := hsound y hsome
  obtain ⟨hmip_full, hobj_full⟩ := restricted_master_repaired_sound S legCost connCost cDelay ε
    (S.isAcyclic_aircraftSubdigraph hD₀) hsupp hmip
  obtain ⟨routes, ⟨hfeas, hind, hcost⟩, huniq⟩ :=
    existsUnique_feasibleDecision_of_isSetPartitioningMIPFeasible S legCost connCost cDelay ε hD₀
      hmip_full
  refine ⟨routes, ⟨hfeas, hind, hcost.trans hobj_full⟩, fun routes' ⟨hf', hi', _⟩ ↦
    huniq routes' ⟨hf', hi', ?_⟩⟩
  have hobj' := (isSetPartitioningMIPFeasible_decisionIndicator S legCost connCost cDelay ε
    (fun i ↦ mem_allRoutesFinset (S.isAcyclic_aircraftSubdigraph hD₀ i) (routes' i)) hf').2
  rw [← hi'] at hobj'
  exact hobj'.symm

section DiscrepancyWitnesses
private def wInit (i : Fin 2) : Fin 3 := if i = 0 then 0 else 1
private def wS : ActivitySchedule (Fin 2) (Fin 3) Unit where
  legs := {(2 : Fin 3)}; maintenances i := {wInit i}
  disjoint_legs_maintenances i := by fin_cases i <;> simp [wInit]
  pairwise_disjoint_maintenances i j hij := by fin_cases i <;> fin_cases j <;> simp_all [wInit]
  mem_legs_or_maintenances v := by fin_cases v <;> simp [wInit, Fin.exists_fin_two]
  depAirport _ := (); arrAirport _ := (); maintenance_airport_eq _ _ _ := rfl
  schedDep v := if v = 2 then 2 else 0; schedArr v := if v = 2 then 3 else 1
  schedDep_lt_schedArr v := by fin_cases v <;> norm_num
  minTurnTime _ := 0; minTurnTime_nonneg _ := le_rfl; schedTurnTime _ := 0
  firstActivity := wInit; mandatoryConns := ∅
private def wD : DelayCostFunction where
  numPieces := 1; breakpoints _ := 0; slopes _ := 1; first_breakpoint_zero _ := rfl
  strictMono_breakpoints i j hij := by fin_cases i; fin_cases j; simp at hij
  slopes_pos _ := zero_lt_one; strictMono_slopes i j hij := by fin_cases i; fin_cases j; simp at hij
private abbrev wG := wS.aircraftSubdigraph wS.connectionDigraph
private abbrev wEps : Fin 3 → Fin 1 → ℝ := 0
private lemma w_adj_src (i : Fin 2) : (wG i).Adj .source (.act (wInit i)) := by
  fin_cases i <;> simp [wG, wS, wInit]
private lemma w_adj_idle (i : Fin 2) : (wG i).Adj (.act (wInit i)) .sink := by
  fin_cases i <;> simp [wG, wS, wInit]
private lemma w_adj_leg (i : Fin 2) : (wG i).Adj (.act (wInit i)) (.act 2) := by
  fin_cases i <;> simp [wG, wS, wInit]
private lemma w_adj_end (i : Fin 2) : (wG i).Adj (.act 2) .sink := by
  fin_cases i <;> simp [wG, wS, wInit]
private abbrev wNil (i : Fin 2) : TauCeti.ArrowWalk (wG i).AdjHom .source .source :=
  TauCeti.ArrowWalk.nil ConnVertex.source
private def wR0 (i : Fin 2) : AircraftRoute wG i :=
  ((wNil i).cons ⟨w_adj_src i⟩).cons ⟨w_adj_idle i⟩
private def wR1 (i : Fin 2) : AircraftRoute wG i :=
  (((wNil i).cons ⟨w_adj_src i⟩).cons ⟨w_adj_leg i⟩).cons ⟨w_adj_end i⟩
private lemma w_pred {i : Fin 2} {u v : ConnVertex (Fin 3)} (h : (wG i).Adj u v) :
    (u = .source ∧ v = .act (wInit i)) ∨ (u = .act (wInit i) ∧ (v = .sink ∨ v = .act 2)) ∨
      (u = .act 2 ∧ v = .sink) := by
  obtain ⟨hc, hother, hfirst, _⟩ := (wS.aircraftSubdigraph_adj _ i u v).mp h
  cases u with
  | source => exact Or.inl ⟨rfl, hfirst.1 rfl⟩
  | sink => exact (wS.not_connectionDigraph_adj_sink _ hc).elim
  | act a =>
    have ha_or : a = wInit i ∨ a = 2 :=
      (wS.mem_legs_or_maintenances a).elim Or.inr fun ⟨j, hj⟩ ↦
        if hji : j = i then Or.inl (hji ▸ hj) else ((hother j hji a hj).1 rfl).elim
    cases v with
    | source => exact (wS.not_connectionDigraph_adj_to_source _ hc).elim
    | sink =>
      rcases ha_or with rfl | rfl; · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    | act b =>
      have hle := ((wS.connectionDigraph_adj_act_act a b).mp hc).2
      rcases ha_or with rfl | rfl
      · have hb : b = 2 := by
          fin_cases b
          · fin_cases i <;> norm_num [wS, wInit] at hle
          · fin_cases i <;> norm_num [wS, wInit] at hle
          · rfl
        exact Or.inr (Or.inl ⟨rfl, Or.inr (hb ▸ rfl)⟩)
      · fin_cases b <;> norm_num [wS] at hle
private lemma w_walk_init {i : Fin 2}
    (p : TauCeti.ArrowWalk (wG i).AdjHom .source (.act (wInit i))) :
    p = (wNil i).cons ⟨w_adj_src i⟩ := by
  cases p with | @cons u _ q e =>
    have hu : u = .source := by
      rcases w_pred e.down with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩; · rfl
      · fin_cases i <;> simp [wInit] at h
      · cases h
    subst hu; cases q with
    | nil => cases e; rfl
    | @cons _ _ _ e' => rcases w_pred e'.down with ⟨_, h⟩ | ⟨_, h | h⟩ | ⟨_, h⟩ <;> cases h
private lemma w_route_eq (i : Fin 2) (r : AircraftRoute wG i) : r = wR0 i ∨ r = wR1 i := by
  cases r with | @cons u _ q e =>
    rcases w_pred e.down with ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩; · cases h
    · left; rw [w_walk_init q]; cases e; rfl
    · right; cases q with | @cons w _ q' e' =>
      have hw : w = .act (wInit i) := by
        rcases w_pred e'.down with ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩; · fin_cases i <;> simp [wInit] at h
        · rfl
        · cases h
      subst hw; rw [w_walk_init q']; cases e'; cases e; rfl
private lemma w_idle_ne_leg (i : Fin 2) : wR0 i ≠ wR1 i := fun h ↦ by
  have hv := congrArg TauCeti.ArrowWalk.vertices h
  fin_cases i <;> simp [wR0, wR1, wNil, wInit] at hv
private lemma w_legsFinset : wS.legsFinset = {(2 : Fin 3)} := by ext v; fin_cases v <;> simp [wS]
private lemma w_visits_idle (i : Fin 2) : ¬ routeVisits (wR0 i) 2 := by
  fin_cases i <;> simp [routeVisits_iff, wR0, wNil, wInit]
private lemma w_visits_leg (i : Fin 2) : routeVisits (wR1 i) 2 := by
  fin_cases i <;> simp [routeVisits_iff, wR1, wNil, wInit]
private lemma w_init_not_leg (i : Fin 2) : wInit i ∉ wS.legs := by fin_cases i <;> simp [wS, wInit]
private def wC (a b c : ℝ) (i : Fin 2) (x y : ConnVertex (Fin 3)) : ℝ := match i, x, y with
  | 0, .source, .act 0 => 2 | 0, .act 0, .act 2 => a
  | 1, .source, .act 1 => b | 1, .act 1, .act 2 => c | _, _, _ => 0
private noncomputable abbrev wSC (a b c : ℝ) := setPartCost (D := wG) wS 0 (wC a b c) wD wEps
private noncomputable abbrev wRTC (a b c : ℝ) := routeTotalCost (D := wG) wS 0 (wC a b c) wD wEps
private noncomputable abbrev wRC (a b c : ℝ) := routeReducedCost (D := wG) wS 0 (wC a b c) wD wEps
private noncomputable abbrev wLRC (a b c : ℝ) :=
  literalAlgo1ReducedCost (D := wG) wS 0 (wC a b c) wD wEps
private lemma w_cost_idle (a b c : ℝ) (i : Fin 2) :
    wRTC a b c i (wR0 i) = if i = 0 then 2 else b := by
  rw [wRTC, routeTotalCost_def, routeOperationalCost_eq_walkOperationalCost _ _ _
    (wS.isAcyclic_aircraftSubdigraph le_rfl i)]
  have h : walkOperationalCost wS 0 (wC a b c) i (wR0 i) + routeSAADelayCost wS wD wEps (wR0 i) =
      wC a b c i .source (.act (wInit i)) + wC a b c i (.act (wInit i)) .sink := by
    simp [walkOperationalCost_def, routeSAADelayCost_def, wR0, wNil, wEps, w_init_not_leg i]
  rw [h]; fin_cases i <;> norm_num [wC, wInit]
private lemma w_cost_leg (a b c : ℝ) (i : Fin 2) :
    wRTC a b c i (wR1 i) = if i = 0 then 2 + a else b + c := by
  have hd0 : max (wS.schedTurnTime 2 - (wS.schedDep 2 - wS.schedArr (wInit i))) 0 = 0 := by
    fin_cases i <;> norm_num [wS, wInit]
  rw [wRTC, routeTotalCost_def, routeOperationalCost_eq_walkOperationalCost _ _ _
    (wS.isAcyclic_aircraftSubdigraph le_rfl i)]
  have h : walkOperationalCost wS 0 (wC a b c) i (wR1 i) + routeSAADelayCost wS wD wEps (wR1 i) =
      wC a b c i .source (.act (wInit i)) + wC a b c i (.act (wInit i)) (.act 2) +
        wC a b c i (.act 2) .sink := by
    simp [walkOperationalCost_def, routeSAADelayCost_def, wR1, wNil, wEps, w_init_not_leg i,
      show (2 : Fin 3) ∈ wS.legs from rfl, hd0, add_assoc]
  rw [h]; fin_cases i <;> norm_num [wC, wInit]
private def wRoutes0 : ∀ i : Fin 2, AircraftRoute wG i
  | ⟨0, _⟩ => wR1 0 | ⟨1, _⟩ => wR0 1 | ⟨_ + 2, h⟩ => (by omega : False).elim
private def wRoutes1 : ∀ i : Fin 2, AircraftRoute wG i
  | ⟨0, _⟩ => wR0 0 | ⟨1, _⟩ => wR1 1 | ⟨_ + 2, h⟩ => (by omega : False).elim
private lemma w_feas0 : IsFeasibleDecision wG wRoutes0 := by
  rw [isFeasibleDecision_aircraftSubdigraph_iff wS (fun _ ↦ le_rfl)]; intro ℓ hℓ
  rw [show ℓ = 2 from hℓ]; refine ⟨0, w_visits_leg 0, fun j hj ↦ ?_⟩; fin_cases j; · rfl
  · exact (w_visits_idle 1 hj).elim
private lemma w_feas1 : IsFeasibleDecision wG wRoutes1 := by
  rw [isFeasibleDecision_aircraftSubdigraph_iff wS (fun _ ↦ le_rfl)]; intro ℓ hℓ
  rw [show ℓ = 2 from hℓ]; refine ⟨1, w_visits_leg 1, fun j hj ↦ ?_⟩
  fin_cases j; · exact (w_visits_idle 0 hj).elim
  · rfl
private lemma w_primal_ind (a b c : ℝ) {R : ∀ i : Fin 2, Finset (AircraftRoute wG i)}
    {rt : ∀ i : Fin 2, AircraftRoute wG i} (hm : ∀ i, rt i ∈ R i) (hf : IsFeasibleDecision wG rt) :
    IsSetPartitioningMIPFeasible wS R (decisionIndicatorMIP rt) ∧
      IsPrimalFeasible (setPartMatrix wS R) (setPartRHS wS (Fin 2))
        (fun col ↦ decisionIndicatorMIP rt col.1 col.2.1) ∧
      wSC a b c R ⬝ᵥ (fun col ↦ decisionIndicatorMIP rt col.1 col.2.1) =
        wRTC a b c 0 (rt 0) + wRTC a b c 1 (rt 1) := by
  obtain ⟨hmip, hobj⟩ :=
    isSetPartitioningMIPFeasible_decisionIndicator wS 0 (wC a b c) wD wEps hm hf
  obtain ⟨hx, hx_obj⟩ :=
    isPrimalFeasible_of_isSetPartitioningMIPFeasible wS 0 (wC a b c) wD wEps hmip
  exact ⟨hmip, hx, by rw [wSC, hx_obj, hobj, decisionTotalSAACost_def, Fin.sum_univ_two]⟩
/-- Genuine-carrier discrepancy counterexample for literal Algorithm 1 (`main.tex:374–377`). -/
theorem exists_algo1_literal_discrepancy :
    ∃ (S : ActivitySchedule (Fin 2) (Fin 3) Unit) (legCost : Fin 2 → Fin 3 → ℝ)
      (connCost : Fin 2 → ConnVertex (Fin 3) → ConnVertex (Fin 3) → ℝ) (cDelay : DelayCostFunction)
      (ε : Fin 3 → Fin 1 → ℝ)
      (Rset₀ : ∀ i : Fin 2, Finset (AircraftRoute (S.aircraftSubdigraph S.connectionDigraph) i))
      (r_imp : AircraftRoute (S.aircraftSubdigraph S.connectionDigraph) 1)
      (lam₀ : Fin 3 → ℝ) (mu₀ : Fin 2 → ℝ),
      let D := S.aircraftSubdigraph S.connectionDigraph
      let Rfull := fun i ↦ allRoutesFinset (S.isAcyclic_aircraftSubdigraph le_rfl i)
      let sc := setPartCost S legCost connCost cDelay ε
      let rc := routeReducedCost S legCost connCost cDelay ε
      let lrc := literalAlgo1ReducedCost S legCost connCost cDelay ε
      Rset₀ 0 = Rfull 0 ∧ r_imp ∉ Rset₀ 1 ∧
      IsDualOptimal (setPartMatrix S Rset₀) (setPartRHS S (Fin 2)) (sc Rset₀) (dualVec S lam₀ mu₀) ∧
      (∀ r : AircraftRoute D 1, rc lam₀ mu₀ 1 r_imp ≤ rc lam₀ mu₀ 1 r) ∧
      (∀ r : AircraftRoute D 1, lrc lam₀ mu₀ 1 r_imp ≤ lrc lam₀ mu₀ 1 r) ∧
      rc lam₀ mu₀ 1 r_imp < 0 ∧ lrc lam₀ mu₀ 1 r_imp < 0 ∧
      (∃ x_f, IsPrimalOptimal (setPartMatrix S Rfull) (setPartRHS S (Fin 2)) (sc Rfull) x_f ∧
        sc Rfull ⬝ᵥ x_f < setPartRHS S (Fin 2) ⬝ᵥ dualVec S lam₀ mu₀) ∧
      ∃ lam_opt mu_opt, IsDualOptimal (setPartMatrix S Rfull) (setPartRHS S (Fin 2)) (sc Rfull)
          (dualVec S lam_opt mu_opt) ∧
        ∀ i (r : AircraftRoute D i), 0 ≤ rc lam_opt mu_opt i r ∧ 0 < lrc lam_opt mu_opt i r := by
  classical
  let hacyc := wS.isAcyclic_aircraftSubdigraph (le_rfl : _ ≤ _)
  let Rfull := fun i : Fin 2 ↦ allRoutesFinset (hacyc i)
  let Rset₀ : ∀ i : Fin 2, Finset (AircraftRoute wG i)
    | ⟨0, _⟩ => Rfull 0 | ⟨1, _⟩ => {wR0 1} | ⟨_ + 2, h⟩ => (by omega : False).elim
  have hrc (lam : Fin 3 → ℝ) (mu : Fin 2 → ℝ) (i : Fin 2) (r : AircraftRoute wG i) :
      wRC 10 2 1 lam mu i r = wRTC 10 2 1 i r - (if routeVisits r 2 then lam 2 else 0) - mu i := by
    rw [wRC, routeReducedCost_def, w_legsFinset, Finset.sum_filter, Finset.sum_singleton]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  obtain ⟨-, hx₀, hc₀⟩ := w_primal_ind 10 2 1 (R := Rset₀)
    (fun i ↦ by fin_cases i <;> simp [wRoutes0, Rset₀, Rfull]) w_feas0
  obtain ⟨-, hx_opt, hc_opt⟩ := w_primal_ind 10 2 1 (R := Rfull)
    (fun i ↦ mem_allRoutesFinset (hacyc i) _) w_feas1
  have hcost_opt : wSC 10 2 1 Rfull ⬝ᵥ (fun col ↦ decisionIndicatorMIP wRoutes1 col.1 col.2.1) =
      5 := by rw [hc_opt]; dsimp only [wRoutes1]; rw [w_cost_idle, w_cost_leg]; norm_num
  have hD₀ : IsDualFeasible (setPartMatrix wS Rset₀) (wSC 10 2 1 Rset₀)
      (dualVec wS (fun _ ↦ 10) (fun _ ↦ 2)) := by
    rw [isDualFeasible_dualVec_iff]; intro i r hr; change 0 ≤ wRC 10 2 1 _ _ i r; rw [hrc]
    fin_cases i
    · rcases w_route_eq 0 r with rfl | rfl <;>
        simp only [w_cost_idle, w_cost_leg, w_visits_idle, w_visits_leg, ↓reduceIte,
          Fin.zero_eta] <;> norm_num
    · have hr' : r = wR0 1 := Finset.mem_singleton.mp hr
      subst hr'; simp only [w_cost_idle, w_visits_idle, ↓reduceIte, Fin.mk_one]; norm_num
  have hEq₀ : wSC 10 2 1 Rset₀ ⬝ᵥ (fun col ↦ decisionIndicatorMIP wRoutes0 col.1 col.2.1) =
      setPartRHS wS (Fin 2) ⬝ᵥ dualVec wS (fun _ ↦ 10) (fun _ ↦ 2) := by
    rw [hc₀, setPartRHS_dotProduct_dualVec, w_legsFinset, Fin.sum_univ_two]; dsimp only [wRoutes0]
    rw [w_cost_leg, w_cost_idle]; norm_num
  have hopt_rc (i : Fin 2) (r : AircraftRoute wG i) :
      0 ≤ wRC 10 2 1 (fun _ ↦ 1) (fun _ ↦ 2) i r ∧ 0 < wLRC 10 2 1 (fun _ ↦ 1) (fun _ ↦ 2) i r := by
    rw [wLRC, literalAlgo1ReducedCost_eq_add_two_mul, ← wRC, hrc]
    fin_cases i <;> rcases w_route_eq _ r with rfl | rfl <;>
      simp only [w_cost_idle, w_cost_leg, w_visits_idle, w_visits_leg, ↓reduceIte,
        Fin.zero_eta, Fin.mk_one] <;> constructor <;> norm_num
  have hD_opt := (isDualFeasible_dualVec_iff wS 0 (wC 10 2 1) wD wEps Rfull (fun _ ↦ 1)
    (fun _ ↦ 2)).mpr fun i r _ ↦ (hopt_rc i r).1
  have hEq_opt : wSC 10 2 1 Rfull ⬝ᵥ (fun col ↦ decisionIndicatorMIP wRoutes1 col.1 col.2.1) =
      setPartRHS wS (Fin 2) ⬝ᵥ dualVec wS (fun _ ↦ 1) (fun _ ↦ 2) := by
    rw [hcost_opt, setPartRHS_dotProduct_dualVec, w_legsFinset, Fin.sum_univ_two]; norm_num
  have hmin_rc (r : AircraftRoute wG 1) :
      wRC 10 2 1 (fun _ ↦ 10) (fun _ ↦ 2) 1 (wR1 1) ≤ wRC 10 2 1 (fun _ ↦ 10) (fun _ ↦ 2) 1 r := by
    rcases w_route_eq 1 r with rfl | rfl <;>
      simp only [hrc, w_cost_leg, w_cost_idle, w_visits_leg, w_visits_idle, h10, ↓reduceIte] <;>
      norm_num
  have hrc_imp : wRC 10 2 1 (fun _ ↦ 10) (fun _ ↦ 2) 1 (wR1 1) = -9 := by
    simp only [hrc, w_cost_leg, w_visits_leg, h10, ↓reduceIte]; norm_num
  refine ⟨wS, 0, wC 10 2 1, wD, wEps, Rset₀, wR1 1, fun _ ↦ 10, fun _ ↦ 2, rfl,
    by simp [Rset₀, Ne.symm (w_idle_ne_leg 1)],
    isDualOptimal_iff_exists_isPrimalFeasible_eq.mpr ⟨hD₀, _, hx₀, hEq₀⟩, hmin_rc, fun r ↦ ?_,
    by change wRC 10 2 1 _ _ 1 _ < 0; linarith, ?_,
    ⟨_, isPrimalOptimal_iff_exists_isDualFeasible_eq.mpr ⟨hx_opt, _, hD_opt, hEq_opt⟩, ?_⟩,
    fun _ ↦ 1, fun _ ↦ 2,
    isDualOptimal_iff_exists_isPrimalFeasible_eq.mpr ⟨hD_opt, _, hx_opt, hEq_opt⟩, hopt_rc⟩
  · rw [literalAlgo1ReducedCost_eq_add_two_mul, literalAlgo1ReducedCost_eq_add_two_mul]
    linarith [hmin_rc r]
  · rw [literalAlgo1ReducedCost_eq_add_two_mul]; change wRC 10 2 1 _ _ 1 _ + _ < 0; linarith
  · change wSC 10 2 1 Rfull ⬝ᵥ _ < _
    rw [hcost_opt, setPartRHS_dotProduct_dualVec, w_legsFinset, Fin.sum_univ_two]; norm_num
/-- Genuine-carrier discrepancy counterexample for Appendix B eq. (41)
(Remark 7, `main.tex:1041`). -/
theorem exists_rmh_le_one_discrepancy :
    ∃ (S : ActivitySchedule (Fin 2) (Fin 3) Unit) (legCost : Fin 2 → Fin 3 → ℝ)
      (connCost : Fin 2 → ConnVertex (Fin 3) → ConnVertex (Fin 3) → ℝ) (cDelay : DelayCostFunction)
      (ε : Fin 3 → Fin 1 → ℝ) (m₁ : Fin 3)
      (y_lit : ∀ i : Fin 2, AircraftRoute (S.aircraftSubdigraph S.connectionDigraph) i → ℝ),
      let Rfull := fun i ↦ allRoutesFinset (S.isAcyclic_aircraftSubdigraph le_rfl i)
      m₁ ∈ S.maintenances 1 ∧ IsRestrictedMasterLiteralFeasible S Rfull y_lit ∧
      (by classical exact
        (∑ i : Fin 2, ∑ r ∈ (Rfull i).filter (fun r ↦ routeVisits r m₁), y_lit i r) = 0) ∧
      (∃ y_feas, IsSetPartitioningMIPFeasible S Rfull y_feas) ∧
      ∀ y_full, IsSetPartitioningMIPFeasible S Rfull y_full →
        setPartitioningMIPObj S legCost connCost cDelay ε Rfull y_lit <
          setPartitioningMIPObj S legCost connCost cDelay ε Rfull y_full := by
  classical
  let hacyc := wS.isAcyclic_aircraftSubdigraph (le_rfl : _ ≤ _)
  let Rfull := fun i : Fin 2 ↦ allRoutesFinset (hacyc i)
  let y_lit : ∀ i : Fin 2, AircraftRoute wG i → ℝ
    | ⟨0, _⟩, r => if r = wR1 0 then 1 else 0 | ⟨1, _⟩, _ => 0
    | ⟨_ + 2, h⟩, _ => (by omega : False).elim
  have hRfull (i : Fin 2) : Rfull i = {wR0 i, wR1 i} := by
    ext r; simp only [Rfull, mem_allRoutesFinset, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact w_route_eq i r
  have hy_lit : IsRestrictedMasterLiteralFeasible wS Rfull y_lit := by
    refine ⟨fun i r _ ↦ ?_, fun ℓ hℓ ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i; · exact Optimization.isBinary_ite _
      · exact Optimization.isBinary_zero
    · rw [show ℓ = 2 from hℓ, Fin.sum_univ_two, hRfull 0, Finset.sum_filter,
        Finset.sum_pair (w_idle_ne_leg 0),
        Finset.sum_eq_zero (fun _ _ ↦ rfl : ∀ r ∈ _, y_lit 1 r = 0)]
      simp only [y_lit, w_visits_idle 0, w_visits_leg 0, ↓reduceIte, zero_add, add_zero]
    · fin_cases i
      · rw [Fin.zero_eta, hRfull 0, Finset.sum_pair (w_idle_ne_leg 0)]
        simp only [y_lit, w_idle_ne_leg 0, ↓reduceIte, zero_add, le_refl]
      · simp [y_lit]
  have hmaint : (∑ i : Fin 2, ∑ r ∈ (Rfull i).filter (fun r ↦ routeVisits r 1), y_lit i r) = 0 := by
    rw [Fin.sum_univ_two]
    have h0 : ∑ r ∈ (Rfull 0).filter (fun r ↦ routeVisits r 1), y_lit 0 r = 0 :=
      Finset.sum_eq_zero fun r hr ↦ (routeVisits_iff.not.mpr
        (wS.aircraftSubdigraph_walk_not_visits_other_maintenance
          (by decide : (1 : Fin 2) ≠ 0) rfl r) (Finset.mem_filter.mp hr).2).elim
    rw [h0, Finset.sum_eq_zero (fun _ _ ↦ rfl : ∀ r ∈ _, y_lit 1 r = 0), add_zero]
  have hobj_lit : setPartitioningMIPObj wS 0 (wC 1 10 0) wD wEps Rfull y_lit = 3 := by
    rw [setPartitioningMIPObj_def, Fin.sum_univ_two, hRfull 0, Finset.sum_pair (w_idle_ne_leg 0),
      Finset.sum_eq_zero (fun _ _ ↦ mul_zero _ : ∀ r ∈ Rfull 1, _ * y_lit 1 r = 0)]
    change (_ + wRTC 1 10 0 0 (wR1 0) * y_lit 0 (wR1 0)) + 0 = 3
    simp only [y_lit, w_idle_ne_leg 0, ↓reduceIte, mul_zero, mul_one, zero_add, add_zero,
      w_cost_leg]; norm_num
  obtain ⟨hmip_f, -⟩ := w_primal_ind 1 10 0 (R := Rfull) (fun i ↦ mem_allRoutesFinset (hacyc i) _)
    w_feas0
  refine ⟨wS, 0, wC 1 10 0, wD, wEps, 1, y_lit, rfl, hy_lit, hmaint, ⟨_, hmip_f⟩,
    fun y_full hy_full ↦ ?_⟩
  rcases isSetPartitioningMIPFeasible_def wS Rfull y_full ▸ hy_full with ⟨hbin, _, hair⟩
  rw [hobj_lit, setPartitioningMIPObj_def, Fin.sum_univ_two]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hle0 := Finset.sum_le_sum (s := Rfull 0) fun r hr ↦ mul_le_mul_of_nonneg_right
    (show 2 ≤ wRTC 1 10 0 0 r by
      rcases w_route_eq 0 r with rfl | rfl <;>
        simp only [w_cost_idle, w_cost_leg, ↓reduceIte] <;> norm_num) (hbin 0 r hr).nonneg
  have hle1 := Finset.sum_le_sum (s := Rfull 1) fun r hr ↦ mul_le_mul_of_nonneg_right
    (show 10 ≤ wRTC 1 10 0 1 r by
      rcases w_route_eq 1 r with rfl | rfl <;>
        simp only [w_cost_idle, w_cost_leg, h10, ↓reduceIte] <;> norm_num) (hbin 1 r hr).nonneg
  rw [← Finset.mul_sum, hair 0] at hle0; rw [← Finset.mul_sum, hair 1] at hle1; linarith
end DiscrepancyWitnesses

end Papers.arxiv_2602_10866
