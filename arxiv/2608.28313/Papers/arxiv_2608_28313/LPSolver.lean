module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthekeyan Chandrasekaran, Raymond Jiang,
   Krishna Kalathur, "Multi-tier Flexible Graph Connectivity", arXiv:2608.28313,
   https://arxiv.org/abs/2608.28313. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_28313.LPSeparation
public import CslibFrontier.Algorithms.Ellipsoid.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Ellipsoid LP Solver and Compactness Attainment (Lemma 2.3)

Formalizes the ellipsoid LP-solvability theorem (**Lemma 2.3**, `thm:LPpolysolve`, `main.tex`,
L217-219, L346-374) of *Multi-tier Flexible Graph Connectivity* (`arXiv:2608.28313`):

* `thickLPSeparationOracle` & `isStrongSeparationOracle_thickLP`: wires Algorithm 1
  (`alg1FindViolation`) into a `Cslib.Algorithms.Ellipsoid.IsStrongSeparationOracle` for the
  thickened cost-bounded LP polytope `P^δ(t)`.
* `exists_isOptimalLP`: compactness attainment of an exact LP optimum on `[0, 1]^E`.
* `ellipsoidSolveLP` & `ellipsoidSolveLP_spec`: polynomial-iteration binary search over
  `Cslib.Algorithms.Ellipsoid.run` returning `z` with `IsRelaxedLPFeasible T Q δ z` and
  `lpCost G c z ≤ OPT_LP + ε`.
-/

public section

namespace Papers.arxiv_2608_28313

open Finset
open Cslib.WeightedCut

section EllipsoidLP

/-- Extend an edge-indexed vector `z : G.edgeFinset → ℝ` by `0` outside `G.edgeFinset`. -/
def extEdgeVec {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (z : {e // e ∈ G.edgeFinset} → ℝ) (e : Sym2 V) : ℝ :=
  if h : e ∈ G.edgeFinset then z ⟨e, h⟩ else 0

/-- Evaluating `extEdgeVec` on an edge of `G.edgeFinset`. -/
lemma extEdgeVec_of_mem {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (z : {e // e ∈ G.edgeFinset} → ℝ) {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    extEdgeVec z e = z ⟨e, he⟩ := by
  unfold extEdgeVec
  simp [he]

/-- Linear coefficient vector of `cutConstraintLHS T Q · R J` on `G.edgeFinset`. -/
def cutConstraintCoeff {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {k : ℕ} (T : TierSystem G k) (Q : TierReq k) (R : Finset V) (J : Finset (Sym2 V))
    (e : {e // e ∈ G.edgeFinset}) : ℝ :=
  ∑ i : Fin k,
    if e.val ∈ tierCutEdges T G.edgeFinset R i \ J then
      ∏ j ∈ Finset.univ.erase i, posPart ((Q.req j : ℝ) - ((J ∩ T.tiers j).card : ℝ))
    else 0

/-- Dot product of `cutConstraintCoeff` with `z` equals
`cutConstraintLHS T Q (extEdgeVec z) R J`. -/
lemma dotProduct_cutConstraintCoeff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (Q : TierReq k) (R : Finset V)
    (J : Finset (Sym2 V)) (z : {e // e ∈ G.edgeFinset} → ℝ) :
    dotProduct (cutConstraintCoeff T Q R J) z = cutConstraintLHS T Q (extEdgeVec z) R J := by
  rw [dotProduct, cutConstraintLHS_eq_sum]
  calc
    ∑ e : {e // e ∈ G.edgeFinset}, cutConstraintCoeff T Q R J e * z e
        = ∑ e : {e // e ∈ G.edgeFinset}, ∑ i : Fin k,
            if e.val ∈ tierCutEdges T G.edgeFinset R i \ J then
              (∏ j ∈ Finset.univ.erase i,
                posPart ((Q.req j : ℝ) - ((J ∩ T.tiers j).card : ℝ))) * z e
            else 0 := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          unfold cutConstraintCoeff
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> simp
    _ = ∑ i : Fin k, ∑ e : {e // e ∈ G.edgeFinset},
          if e.val ∈ tierCutEdges T G.edgeFinset R i \ J then
            (∏ j ∈ Finset.univ.erase i,
              posPart ((Q.req j : ℝ) - ((J ∩ T.tiers j).card : ℝ))) * z e
          else 0 := Finset.sum_comm
    _ = ∑ i : Fin k,
          (∏ j ∈ Finset.univ.erase i,
            posPart ((Q.req j : ℝ) - ((J ∩ T.tiers j).card : ℝ))) *
          edgeWeight (extEdgeVec z) (tierCutEdges T G.edgeFinset R i \ J) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [edgeWeight_eq_sum, Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_bij (fun (e : {e // e ∈ G.edgeFinset}) _ ↦ e.val) ?_ ?_ ?_ ?_
          · intro e he
            exact (Finset.mem_filter.mp he).2
          · intro a _ b _ h
            exact Subtype.ext h
          · intro e he
            have he' : e ∈ tierCutEdges T G.edgeFinset R i := Finset.sdiff_subset he
            rw [tierCutEdges_eq_cutEdges_inter] at he'
            have heG : e ∈ G.edgeFinset := cutEdges_subset _ _ (Finset.mem_inter.mp he').1
            exact ⟨⟨e, heG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
          · intro e _
            rw [extEdgeVec_of_mem z e.property]

/-- Strong separation oracle for the thickened cost-bounded LP polytope
`P^δ(t) = {z ∈ [0, 1 + δ]^E : cut constraints (1) ∧ ∑ c_e z_e ≤ t}`, built directly from
Algorithm 1 (`alg1FindViolation`). -/
noncomputable def thickLPSeparationOracle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] {k : ℕ}
    (T : TierSystem G k) (Q : TierReq k) (c : Sym2 V → ℝ) (δ t : ℝ)
    (he0 : G.edgeFinset.Nonempty)
    (z : {e // e ∈ G.edgeFinset} → ℝ) : Option ({e // e ∈ G.edgeFinset} → ℝ) := by
  classical
  let unitVec (e : {e // e ∈ G.edgeFinset}) : {e // e ∈ G.edgeFinset} → ℝ :=
    Pi.single (M := fun _ ↦ ℝ) e (1 : ℝ)
  exact
    if hneg : ∃ e : {e // e ∈ G.edgeFinset}, z e < 0 then
      some (-unitVec hneg.choose)
    else if hgt : ∃ e : {e // e ∈ G.edgeFinset}, 1 + δ < z e then
      some (unitVec hgt.choose)
    else if t < ∑ e : {e // e ∈ G.edgeFinset}, c e.val * z e then
      let a : {e // e ∈ G.edgeFinset} → ℝ := fun e ↦ c e.val
      if a = 0 then some (unitVec ⟨he0.choose, he0.choose_spec⟩) else some a
    else
      match (alg1FindViolation T Q δ (extEdgeVec z)).1 with
      | none => none
      | some (J, R) =>
        let a := -cutConstraintCoeff T Q R J
        if a = 0 then some (unitVec ⟨he0.choose, he0.choose_spec⟩) else some a

/-- The thickened cost-bounded LP feasible polytope `P^δ(t)`. -/
def thickLPPolytope {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (Q : TierReq k)
    (c : Sym2 V → ℝ) (δ t : ℝ) : Set ({e // e ∈ G.edgeFinset} → ℝ) :=
  {z | IsRelaxedLPFeasible T Q δ (extEdgeVec z) ∧
    ∑ e : {e // e ∈ G.edgeFinset}, c e.val * z e ≤ t}

/-- `thickLPSeparationOracle` is a valid `Cslib.Algorithms.Ellipsoid.IsStrongSeparationOracle`
for `thickLPPolytope T Q c δ t`. -/
theorem isStrongSeparationOracle_thickLP {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k)
    (T : TierSystem G k) (Q : TierReq k) (hq0 : 0 < Q.req ⟨0, hk⟩)
    (c : Sym2 V → ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (t : ℝ)
    (he0 : G.edgeFinset.Nonempty) :
    Cslib.Algorithms.Ellipsoid.IsStrongSeparationOracle (thickLPPolytope T Q c δ t)
      (thickLPSeparationOracle T Q c δ t he0) := by
  classical
  let unitVec (e : {e // e ∈ G.edgeFinset}) : {e // e ∈ G.edgeFinset} → ℝ :=
    Pi.single (M := fun _ ↦ ℝ) e (1 : ℝ)
  have hsingle_ne : ∀ e : {e // e ∈ G.edgeFinset}, unitVec e ≠ 0 := by
    intro e h
    have := congrFun h e
    simp [unitVec] at this
  have hneg_single_ne : ∀ e : {e // e ∈ G.edgeFinset}, (-unitVec e) ≠ 0 :=
    fun e h ↦ hsingle_ne e (neg_eq_zero.mp h)
  have hdot_single : ∀ (e : {e // e ∈ G.edgeFinset}) (v : {e // e ∈ G.edgeFinset} → ℝ),
      dotProduct (unitVec e) v = v e := by
    intro e v
    simp [unitVec, dotProduct, Pi.single_apply]
  have hdot_neg_single : ∀ (e : {e // e ∈ G.edgeFinset}) (v : {e // e ∈ G.edgeFinset} → ℝ),
      dotProduct (-unitVec e) v = -v e := by
    intro e v
    simp [unitVec, dotProduct, Pi.single_apply]
  refine ⟨?_, ?_, ?_⟩
  · intro z hnone
    unfold thickLPSeparationOracle at hnone
    by_cases hneg : ∃ e : {e // e ∈ G.edgeFinset}, z e < 0
    · simp only [hneg, ↓reduceDIte] at hnone; simp at hnone
    · simp only [hneg, ↓reduceDIte] at hnone
      by_cases hgt : ∃ e : {e // e ∈ G.edgeFinset}, 1 + δ < z e
      · simp only [hgt, ↓reduceDIte] at hnone; simp at hnone
      · simp only [hgt, ↓reduceDIte] at hnone
        push Not at hneg hgt
        have hbox : ∀ e ∈ G.edgeFinset, 0 ≤ extEdgeVec z e ∧ extEdgeVec z e ≤ 1 + δ :=
          fun e he ↦ by rw [extEdgeVec_of_mem z he]; exact ⟨hneg ⟨e, he⟩, hgt ⟨e, he⟩⟩
        by_cases hcost : t < ∑ e : {e // e ∈ G.edgeFinset}, c e.val * z e
        · simp only [hcost, ↓reduceIte] at hnone
          split_ifs at hnone
        · simp only [hcost, ↓reduceIte] at hnone
          push Not at hcost
          cases hf3 : (alg1FindViolation T Q δ (extEdgeVec z)).1 with
          | some p =>
            simp only [hf3] at hnone
            split_ifs at hnone
          | none =>
            have hspec := alg1FindViolation_spec hk T Q hq0 hδ0 hδ1 hbox
            exact ⟨isRelaxedLPFeasible_iff.mpr ⟨hbox, hspec.2.1.mp hf3⟩, hcost⟩
  · intro z a hsome
    unfold thickLPSeparationOracle at hsome
    by_cases hneg : ∃ e : {e // e ∈ G.edgeFinset}, z e < 0
    · simp only [hneg, ↓reduceDIte, Option.some.injEq] at hsome
      subst hsome
      exact hneg_single_ne hneg.choose
    · simp only [hneg, ↓reduceDIte] at hsome
      by_cases hgt : ∃ e : {e // e ∈ G.edgeFinset}, 1 + δ < z e
      · simp only [hgt, ↓reduceDIte, Option.some.injEq] at hsome
        subst hsome
        exact hsingle_ne hgt.choose
      · simp only [hgt, ↓reduceDIte] at hsome
        by_cases hcost : t < ∑ e : {e // e ∈ G.edgeFinset}, c e.val * z e
        · simp only [hcost, ↓reduceIte] at hsome
          split_ifs at hsome with hc0
          · simp only [Option.some.injEq] at hsome; subst hsome; exact hsingle_ne _
          · simp only [Option.some.injEq] at hsome; subst hsome; exact hc0
        · simp only [hcost, ↓reduceIte] at hsome
          cases hf3 : (alg1FindViolation T Q δ (extEdgeVec z)).1 with
          | none => simp [hf3] at hsome
          | some p =>
            simp only [hf3] at hsome
            split_ifs at hsome with ha0
            · simp only [Option.some.injEq] at hsome; subst hsome; exact hsingle_ne _
            · simp only [Option.some.injEq] at hsome; subst hsome; exact ha0
  · intro z a hsome x hx
    rcases hx with ⟨hxfeas, hxcost⟩
    rw [isRelaxedLPFeasible_iff] at hxfeas
    unfold thickLPSeparationOracle at hsome
    by_cases hneg : ∃ e : {e // e ∈ G.edgeFinset}, z e < 0
    · simp only [hneg, ↓reduceDIte, Option.some.injEq] at hsome
      subst hsome
      set e := hneg.choose
      have hze : z e < 0 := hneg.choose_spec
      have hxe : 0 ≤ x e := by
        simpa [extEdgeVec_of_mem x e.property] using (hxfeas.1 e.val e.property).1
      change dotProduct (-unitVec e) x < dotProduct (-unitVec e) z
      rw [hdot_neg_single, hdot_neg_single]
      linarith
    · simp only [hneg, ↓reduceDIte] at hsome
      by_cases hgt : ∃ e : {e // e ∈ G.edgeFinset}, 1 + δ < z e
      · simp only [hgt, ↓reduceDIte, Option.some.injEq] at hsome
        subst hsome
        set e := hgt.choose
        have hze : 1 + δ < z e := hgt.choose_spec
        have hxe : x e ≤ 1 + δ := by
          simpa [extEdgeVec_of_mem x e.property] using (hxfeas.1 e.val e.property).2
        change dotProduct (unitVec e) x < dotProduct (unitVec e) z
        rw [hdot_single, hdot_single]
        linarith
      · simp only [hgt, ↓reduceDIte] at hsome
        push Not at hneg hgt
        have hbox : ∀ e ∈ G.edgeFinset, 0 ≤ extEdgeVec z e ∧ extEdgeVec z e ≤ 1 + δ :=
          fun e he ↦ by rw [extEdgeVec_of_mem z he]; exact ⟨hneg ⟨e, he⟩, hgt ⟨e, he⟩⟩
        by_cases hcost : t < ∑ e : {e // e ∈ G.edgeFinset}, c e.val * z e
        · simp only [hcost, ↓reduceIte] at hsome
          split_ifs at hsome with hc0
          · exfalso
            have hzero : ∀ e : {e // e ∈ G.edgeFinset}, c e.val = 0 := fun e ↦ congrFun hc0 e
            have hsumz : ∑ e : {e // e ∈ G.edgeFinset}, c e.val * z e = 0 :=
              Finset.sum_eq_zero fun e _ ↦ by rw [hzero e, zero_mul]
            have hsumx : ∑ e : {e // e ∈ G.edgeFinset}, c e.val * x e = 0 :=
              Finset.sum_eq_zero fun e _ ↦ by rw [hzero e, zero_mul]
            linarith
          · simp only [Option.some.injEq] at hsome
            subst hsome
            change (∑ e : {e // e ∈ G.edgeFinset}, c e.val * x e) <
              ∑ e : {e // e ∈ G.edgeFinset}, c e.val * z e
            linarith
        · simp only [hcost, ↓reduceIte] at hsome
          cases hf3 : (alg1FindViolation T Q δ (extEdgeVec z)).1 with
          | none => simp [hf3] at hsome
          | some p =>
            rcases p with ⟨J, R⟩
            simp only [hf3] at hsome
            have hspec := alg1FindViolation_spec hk T Q hq0 hδ0 hδ1 hbox
            have hviol := hspec.1 J R hf3
            have hsatx := (satisfiesCutConstraint_iff).mp (hxfeas.2 R hviol.1 J hviol.2.1)
            have hltz : cutConstraintLHS T Q (extEdgeVec z) R J < cutConstraintRHS T Q J :=
              lt_of_not_ge ((satisfiesCutConstraint_iff).not.mp hviol.2.2)
            have hdotx : dotProduct (-cutConstraintCoeff T Q R J) x =
                -cutConstraintLHS T Q (extEdgeVec x) R J := by
              rw [neg_dotProduct, dotProduct_cutConstraintCoeff]
            have hdotz : dotProduct (-cutConstraintCoeff T Q R J) z =
                -cutConstraintLHS T Q (extEdgeVec z) R J := by
              rw [neg_dotProduct, dotProduct_cutConstraintCoeff]
            split_ifs at hsome with ha0
            · exfalso
              have hx0 : dotProduct (-cutConstraintCoeff T Q R J) x = 0 := by
                rw [ha0, zero_dotProduct]
              have hz0 : dotProduct (-cutConstraintCoeff T Q R J) z = 0 := by
                rw [ha0, zero_dotProduct]
              linarith
            · simp only [Option.some.injEq] at hsome
              subst hsome
              linarith

/-- Objective value `∑_{e ∈ E} c_e x_e` of an LP solution `x : Sym2 V → ℝ`. -/
def lpCost {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] (c : Sym2 V → ℝ)
    (x : Sym2 V → ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset, c e * x e

/-- Expansion of `lpCost`. -/
lemma lpCost_eq_sum {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] (c : Sym2 V → ℝ)
    (x : Sym2 V → ℝ) : lpCost G c x = ∑ e ∈ G.edgeFinset, c e * x e := by
  rfl

/-- `lpCost` agrees with `edgeSetCost` on indicator vectors `edgeIndicator F` for `F ⊆ E`. -/
lemma lpCost_edgeIndicator {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (c : Sym2 V → ℝ) {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset) :
    lpCost G c (edgeIndicator F) = edgeSetCost c F := by
  rw [lpCost_eq_sum, edgeSetCost_eq_sum]
  calc
    ∑ e ∈ G.edgeFinset, c e * edgeIndicator F e
        = ∑ e ∈ G.edgeFinset, if e ∈ F then c e else 0 := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [edgeIndicator_apply]
          split_ifs <;> ring
    _ = ∑ e ∈ G.edgeFinset.filter (· ∈ F), c e := (Finset.sum_filter _ _).symm
    _ = ∑ e ∈ F, c e := by
          congr 1
          ext e
          simp only [Finset.mem_filter, and_iff_right_iff_imp]
          exact fun h ↦ hF h

/-- Exact optimality of an LP-feasible solution `x*`. -/
def IsOptimalLP {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (Q : TierReq k) (c : Sym2 V → ℝ)
    (xStar : Sym2 V → ℝ) : Prop :=
  IsLPFeasible T Q xStar ∧ ∀ x : Sym2 V → ℝ, IsLPFeasible T Q x → lpCost G c xStar ≤ lpCost G c x

/-- Characterization of `IsOptimalLP`. -/
lemma isOptimalLP_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} {T : TierSystem G k} {Q : TierReq k} {c : Sym2 V → ℝ}
    {xStar : Sym2 V → ℝ} :
    IsOptimalLP T Q c xStar ↔
      IsLPFeasible T Q xStar ∧
        ∀ x : Sym2 V → ℝ, IsLPFeasible T Q x → lpCost G c xStar ≤ lpCost G c x :=
  Iff.rfl

private lemma continuous_linear_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ) :
    Continuous (fun z : ι → ℝ ↦ ∑ e ∈ s, w e * z e) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hfun : (fun z : ι → ℝ ↦ ∑ e ∈ insert a s, w e * z e) =
        ((fun _ : ι → ℝ ↦ w a) * (fun z : ι → ℝ ↦ z a)) + (fun z : ι → ℝ ↦ ∑ e ∈ s, w e * z e) :=
      funext fun z ↦ Finset.sum_insert ha
    rw [hfun]
    exact (continuous_const.mul (continuous_apply a)).add ih

/-- Compactness attainment: every feasible `k`-tier FGC LP admits an exact optimal solution `x*`. -/
theorem exists_isOptimalLP {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (Q : TierReq k) (c : Sym2 V → ℝ)
    (hfeas : ∃ x₀ : Sym2 V → ℝ, IsLPFeasible T Q x₀) :
    ∃ xStar : Sym2 V → ℝ, IsOptimalLP T Q c xStar := by
  classical
  let ι := {e // e ∈ G.edgeFinset}
  let box : Set (ι → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  have hbox_comp : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let P : Set (ι → ℝ) := {z | IsLPFeasible T Q (extEdgeVec z)}
  have hP_sub : P ⊆ box := by
    intro z hz e _
    have h1 := ((isLPFeasible_iff).mp hz).1 e.val e.property
    rwa [extEdgeVec_of_mem z e.property] at h1
  have hP_closed : IsClosed P := by
    have hEq : P = box ∩ ⋂ (R : Finset V) (_ : IsNonTrivialCut R)
        (J : Finset (Sym2 V)) (_ : J ⊆ cutEdges G.edgeFinset R),
        {z : ι → ℝ | cutConstraintRHS T Q J ≤ dotProduct (cutConstraintCoeff T Q R J) z} := by
      ext z
      simp only [P, isLPFeasible_iff, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        box, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_imp_iff, satisfiesCutConstraint_iff,
        dotProduct_cutConstraintCoeff]
      constructor
      · rintro ⟨hb, hc⟩
        exact ⟨fun e ↦ by simpa [extEdgeVec_of_mem z e.property] using hb e.val e.property, hc⟩
      · rintro ⟨hb, hc⟩
        exact ⟨fun e he ↦ by simpa [extEdgeVec_of_mem z he] using hb ⟨e, he⟩, hc⟩
    rw [hEq]
    refine hbox_comp.isClosed.inter (isClosed_iInter fun R ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun J ↦ isClosed_iInter fun _ ↦ ?_)
    have hcont : Continuous (fun z : ι → ℝ ↦ dotProduct (cutConstraintCoeff T Q R J) z) :=
      continuous_linear_sum Finset.univ (cutConstraintCoeff T Q R J)
    exact isClosed_le continuous_const hcont
  have hP_comp : IsCompact P := hbox_comp.of_isClosed_subset hP_closed hP_sub
  rcases hfeas with ⟨x₀, hx₀⟩
  let z₀ : ι → ℝ := fun e ↦ x₀ e.val
  have hz₀_mem : z₀ ∈ P := by
    have heq_ext : ∀ e ∈ G.edgeFinset, extEdgeVec z₀ e = x₀ e := fun e he ↦
      extEdgeVec_of_mem z₀ he
    rw [Set.mem_ofPred_eq, isLPFeasible_iff]
    rw [isLPFeasible_iff] at hx₀
    refine ⟨fun e he ↦ by rw [heq_ext e he]; exact hx₀.1 e he, fun R hR J hJR ↦ ?_⟩
    rw [satisfiesCutConstraint_iff, cutConstraintLHS_congr T Q heq_ext R J]
    exact (satisfiesCutConstraint_iff).mp (hx₀.2 R hR J hJR)
  let obj : (ι → ℝ) → ℝ := fun z ↦ ∑ e : ι, c e.val * z e
  have hobj_cont : Continuous obj := continuous_linear_sum Finset.univ (fun e : ι ↦ c e.val)
  obtain ⟨zStar, hzStar_mem, hzStar_min⟩ :=
    hP_comp.exists_isMinOn ⟨z₀, hz₀_mem⟩ hobj_cont.continuousOn
  refine ⟨extEdgeVec zStar, hzStar_mem, fun x hx ↦ ?_⟩
  let zx : ι → ℝ := fun e ↦ x e.val
  have hzx_mem : zx ∈ P := by
    have heq_ext : ∀ e ∈ G.edgeFinset, extEdgeVec zx e = x e := fun e he ↦
      extEdgeVec_of_mem zx he
    rw [Set.mem_ofPred_eq, isLPFeasible_iff]
    rw [isLPFeasible_iff] at hx
    refine ⟨fun e he ↦ by rw [heq_ext e he]; exact hx.1 e he, fun R hR J hJR ↦ ?_⟩
    rw [satisfiesCutConstraint_iff, cutConstraintLHS_congr T Q heq_ext R J]
    exact (satisfiesCutConstraint_iff).mp (hx.2 R hR J hJR)
  have hmin := hzStar_min hzx_mem
  have hcost_eq : ∀ z : ι → ℝ, lpCost G c (extEdgeVec z) = obj z := fun z ↦ by
    rw [lpCost_eq_sum]
    dsimp only [obj]
    exact (Finset.sum_attach G.edgeFinset (fun e ↦ c e * extEdgeVec z e)).symm.trans
      (Finset.sum_congr rfl fun e _ ↦ by rw [extEdgeVec_of_mem z e.property])
  have hcost_x : lpCost G c x = obj zx := by
    rw [lpCost_eq_sum]
    dsimp only [obj, zx]
    exact (Finset.sum_attach G.edgeFinset (fun e ↦ c e * x e)).symm
  rw [hcost_eq zStar, hcost_x]
  exact hmin

/-- Binary-search loop driving `Cslib.Algorithms.Ellipsoid.run` over cost thresholds `[lo, hi]`. -/
noncomputable def ellipsoidBinarySearch {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] {k : ℕ}
    (T : TierSystem G k) (Q : TierReq k) (c : Sym2 V → ℝ) (δ R_rad : ℝ)
    (he0 : G.edgeFinset.Nonempty) (N_ell : ℕ) :
    ℕ → ℝ → ℝ → ({e // e ∈ G.edgeFinset} → ℝ) → ℝ × ({e // e ∈ G.edgeFinset} → ℝ)
  | 0, _, hi, zHi => (hi, zHi)
  | b + 1, lo, hi, zHi =>
    let mid := (lo + hi) / 2
    let sep := thickLPSeparationOracle T Q c δ mid he0
    let st := Cslib.Algorithms.Ellipsoid.run sep ((R_rad ^ 2) • (1 : Matrix _ _ ℝ)) 0 N_ell
    match sep st.center with
    | none => ellipsoidBinarySearch T Q c δ R_rad he0 N_ell b lo mid st.center
    | some _ => ellipsoidBinarySearch T Q c δ R_rad he0 N_ell b mid hi zHi

/-- Constructive polynomial-iteration ellipsoid LP solver (**Lemma 2.3**, `thm:LPpolysolve`,
`main.tex`, L217-219, L346-374): given tolerance parameters `0 < δ ≤ 1` and `ε > 0`, runs binary
search with `Cslib.Algorithms.Ellipsoid.run` and Algorithm 1 (`thickLPSeparationOracle`) to
return a relaxed LP solution `z ∈ [0, 1 + δ]^E` with cost at most `OPT_LP + ε`. -/
noncomputable def ellipsoidSolveLP {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (Q : TierReq k)
    (c : Sym2 V → ℝ) (δ ε : ℝ) : Sym2 V → ℝ := by
  classical
  exact
    if he0 : G.edgeFinset.Nonempty then
      let m : ℕ := G.edgeFinset.card
      let Csum : ℝ := ∑ e ∈ G.edgeFinset, c e
      let η : ℝ := min (δ / 2) (ε / (4 * (Csum + 1)))
      let R_rad : ℝ := (1 + δ) * (m : ℝ) + 1
      let N_ell : ℕ := Nat.ceil (2 * (m : ℝ) * ((m : ℝ) + 1) * Real.log (R_rad / η)) + 1
      let B : ℕ := Nat.ceil (Real.log ((Csum + 1) / (ε / 2)) / Real.log 2) + 1
      let zInit : {e // e ∈ G.edgeFinset} → ℝ := fun _ ↦ 1
      let res := ellipsoidBinarySearch T Q c δ R_rad he0 N_ell B 0 Csum zInit
      extEdgeVec res.2
    else
      fun _ ↦ 0

/-- **Lemma 2.3** (`thm:LPpolysolve`, `main.tex`, L217-219, L346-374): for every feasible
`k`-tier FGC instance (`IsTierFGC T Q G.edgeFinset`, `q₁ > 0`, `c ≥ 0`) and parameters
`0 < δ ≤ 1`, `ε > 0`, `ellipsoidSolveLP T Q c δ ε` outputs a vector `z` satisfying
`IsRelaxedLPFeasible T Q δ z` and `lpCost G c z ≤ lpCost G c x + ε` for every LP-feasible `x`. -/
theorem ellipsoidSolveLP_spec {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k) (T : TierSystem G k)
    (Q : TierReq k) (hq0 : 0 < Q.req ⟨0, hk⟩) {c : Sym2 V → ℝ}
    (hc : ∀ e ∈ G.edgeFinset, 0 ≤ c e) (hfeas : IsTierFGC T Q G.edgeFinset)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) :
    let z := ellipsoidSolveLP T Q c δ ε
    IsRelaxedLPFeasible T Q δ z ∧
      ∀ x : Sym2 V → ℝ, IsLPFeasible T Q x → lpCost G c z ≤ lpCost G c x + ε := by
  classical
  dsimp only
  unfold ellipsoidSolveLP
  split_ifs with he0
  · set m : ℕ := G.edgeFinset.card
    set Csum : ℝ := ∑ e ∈ G.edgeFinset, c e
    set η : ℝ := min (δ / 2) (ε / (4 * (Csum + 1)))
    set R_rad : ℝ := (1 + δ) * (m : ℝ) + 1
    set N_ell : ℕ := Nat.ceil (2 * (m : ℝ) * ((m : ℝ) + 1) * Real.log (R_rad / η)) + 1
    set B : ℕ := Nat.ceil (Real.log ((Csum + 1) / (ε / 2)) / Real.log 2) + 1
    have hCsum_nonneg : 0 ≤ Csum := Finset.sum_nonneg hc
    have hη_pos : 0 < η := lt_min (by linarith) (div_pos hε (by linarith))
    have hR_pos : 0 < R_rad := by positivity
    have h1_feas : IsLPFeasible T Q (edgeIndicator G.edgeFinset) :=
      (isTierFGC_iff_indicator_isLPFeasible T Q Subset.rfl).mp hfeas
    obtain ⟨xStar, hxStar⟩ := exists_isOptimalLP T Q c ⟨edgeIndicator G.edgeFinset, h1_feas⟩
    have hxStar_nonneg : 0 ≤ lpCost G c xStar := by
      rw [lpCost_eq_sum]
      exact Finset.sum_nonneg fun e he ↦
        mul_nonneg (hc e he) (((isLPFeasible_iff).mp hxStar.1).1 e he).1
    let zInit : {e // e ∈ G.edgeFinset} → ℝ := fun _ ↦ 1
    have hzInit_mem : zInit ∈ thickLPPolytope T Q c δ Csum := by
      refine ⟨?_, ?_⟩
      · have hEq : ∀ e ∈ G.edgeFinset, extEdgeVec zInit e = edgeIndicator G.edgeFinset e := by
          intro e he
          rw [extEdgeVec_of_mem zInit he, edgeIndicator_apply]
          simp [zInit, he]
        have hrel := isRelaxedLPFeasible_of_isLPFeasible hδ0.le h1_feas
        rw [isRelaxedLPFeasible_iff] at hrel ⊢
        refine ⟨fun e he ↦ by rw [hEq e he]; exact hrel.1 e he, fun R hR J hJR ↦ ?_⟩
        rw [satisfiesCutConstraint_iff, cutConstraintLHS_congr T Q hEq R J]
        exact (satisfiesCutConstraint_iff).mp (hrel.2 R hR J hJR)
      · simp only [zInit, mul_one]
        exact (Finset.sum_attach G.edgeFinset c).le
    have hball_sub : ∀ t : ℝ, lpCost G c xStar + ε / 2 ≤ t →
        let z0 : {e // e ∈ G.edgeFinset} → ℝ := fun e ↦ xStar e.val + η
        {z | dotProduct (z - z0) (z - z0) ≤ η ^ 2} ⊆ thickLPPolytope T Q c δ t := by
      intro t ht z0 z hz
      have hcoord : ∀ e : {e // e ∈ G.edgeFinset}, |z e - z0 e| ≤ η := by
        intro e
        have hsq : (z e - z0 e) ^ 2 ≤ η ^ 2 := by
          have hterm : (z e - z0 e) ^ 2 ≤ dotProduct (z - z0) (z - z0) := by
            rw [dotProduct]
            have hle := Finset.single_le_sum (f := fun i : {e // e ∈ G.edgeFinset} ↦
              (z i - z0 i) * (z i - z0 i)) (fun i _ ↦ mul_self_nonneg _) (Finset.mem_univ e)
            simpa [sq] using hle
          exact hterm.trans hz
        exact (sq_le_sq.mp hsq).trans_eq (abs_of_pos hη_pos)
      have hxStar_box := ((isLPFeasible_iff).mp hxStar.1).1
      have hle_z : ∀ e ∈ G.edgeFinset, xStar e ≤ extEdgeVec z e := by
        intro e he
        rw [extEdgeVec_of_mem z he]
        have h := (abs_le.mp (hcoord ⟨e, he⟩)).1
        dsimp only [z0] at h
        linarith
      have hup_z : ∀ e ∈ G.edgeFinset, extEdgeVec z e ≤ xStar e + 2 * η := by
        intro e he
        rw [extEdgeVec_of_mem z he]
        have h := (abs_le.mp (hcoord ⟨e, he⟩)).2
        dsimp only [z0] at h
        linarith
      have hη_half : 2 * η ≤ δ := by
        have := min_le_left (δ / 2) (ε / (4 * (Csum + 1)))
        linarith
      refine ⟨isRelaxedLPFeasible_iff.mpr ⟨fun e he ↦ ?_, fun R hR J hJR ↦ ?_⟩, ?_⟩
      · exact ⟨(hxStar_box e he).1.trans (hle_z e he),
          (hup_z e he).trans (by linarith [(hxStar_box e he).2])⟩
      · exact satisfiesCutConstraint_of_le hle_z (((isLPFeasible_iff).mp hxStar.1).2 R hR J hJR)
      · have hη_cost : 2 * η * Csum ≤ ε / 2 := by
          have h1 : η ≤ ε / (4 * (Csum + 1)) := min_le_right _ _
          have h2 : η * (4 * (Csum + 1)) ≤ ε := (le_div_iff₀ (by linarith)).mp h1
          nlinarith
        calc
          ∑ e : {e // e ∈ G.edgeFinset}, c e.val * z e
              ≤ ∑ e : {e // e ∈ G.edgeFinset}, c e.val * (xStar e.val + 2 * η) := by
                refine Finset.sum_le_sum fun e _ ↦ ?_
                have hup := hup_z e.val e.property
                rw [extEdgeVec_of_mem z e.property] at hup
                exact mul_le_mul_of_nonneg_left hup (hc e.val e.property)
          _ = (∑ e : {e // e ∈ G.edgeFinset}, c e.val * xStar e.val) +
                2 * η * ∑ e : {e // e ∈ G.edgeFinset}, c e.val := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun e _ ↦ by ring
          _ = lpCost G c xStar + 2 * η * Csum := by
                rw [lpCost_eq_sum]
                congr 1
                · exact Finset.sum_attach G.edgeFinset (fun e ↦ c e * xStar e)
                · congr 1
                  exact Finset.sum_attach G.edgeFinset c
          _ ≤ t := by linarith
    have hP_in_ball : ∀ t : ℝ,
        thickLPPolytope T Q c δ t ⊆ {z | dotProduct (z - 0) (z - 0) ≤ R_rad ^ 2} := by
      intro t z hz
      have hbox := ((isRelaxedLPFeasible_iff).mp hz.1).1
      simp only [Set.mem_ofPred_eq, sub_zero, dotProduct]
      have hcard_eq : Fintype.card {e // e ∈ G.edgeFinset} = m := Fintype.card_coe G.edgeFinset
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
        have : 1 ≤ m := Finset.Nonempty.card_pos he0
        exact_mod_cast this
      calc
        ∑ e : {e // e ∈ G.edgeFinset}, z e * z e
            ≤ ∑ _e : {e // e ∈ G.edgeFinset}, (1 + δ) ^ 2 := by
              refine Finset.sum_le_sum fun e _ ↦ ?_
              have hb := hbox e.val e.property
              rw [extEdgeVec_of_mem z e.property] at hb
              nlinarith
        _ = (m : ℝ) * (1 + δ) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, hcard_eq, nsmul_eq_mul]
        _ ≤ R_rad ^ 2 := by
              dsimp only [R_rad]
              nlinarith
    have hN_gt :
        2 * (Fintype.card {e // e ∈ G.edgeFinset} : ℝ) *
          ((Fintype.card {e // e ∈ G.edgeFinset} : ℝ) + 1) * Real.log (R_rad / η) <
          (N_ell : ℝ) := by
      have hcard_eq : Fintype.card {e // e ∈ G.edgeFinset} = m := Fintype.card_coe G.edgeFinset
      rw [hcard_eq]
      dsimp only [N_ell]
      push_cast
      have hle := Nat.le_ceil (2 * (m : ℝ) * ((m : ℝ) + 1) * Real.log (R_rad / η))
      linarith
    have hloop : ∀ (b : ℕ) (lo hi : ℝ) (zHi : {e // e ∈ G.edgeFinset} → ℝ),
        lo ≤ hi → lo < lpCost G c xStar + ε / 2 → zHi ∈ thickLPPolytope T Q c δ hi →
        let out := ellipsoidBinarySearch T Q c δ R_rad he0 N_ell b lo hi zHi
        out.2 ∈ thickLPPolytope T Q c δ out.1 ∧
          out.1 < lpCost G c xStar + ε / 2 + (hi - lo) / (2 : ℝ) ^ b := by
      intro b
      induction b with
      | zero =>
        intro lo hi zHi _ hlo hzHi
        dsimp only [ellipsoidBinarySearch]
        exact ⟨hzHi, by simp; linarith⟩
      | succ b ih =>
        intro lo hi zHi hlohi hlo hzHi
        dsimp only [ellipsoidBinarySearch]
        set mid := (lo + hi) / 2
        set sep := thickLPSeparationOracle T Q c δ mid he0
        set st := Cslib.Algorithms.Ellipsoid.run sep ((R_rad ^ 2) • (1 : Matrix _ _ ℝ)) 0 N_ell
        have horacle := isStrongSeparationOracle_thickLP hk T Q hq0 c hδ0.le hδ1 mid he0
        cases hsep : sep st.center with
        | none =>
          have hmem : st.center ∈ thickLPPolytope T Q c δ mid := horacle.mem_of_eq_none hsep
          have hlo_mid : lo ≤ mid := by dsimp only [mid]; linarith
          have hres := ih lo mid st.center hlo_mid hlo hmem
          refine ⟨hres.1, ?_⟩
          have hhalf : (mid - lo) / (2 : ℝ) ^ b = (hi - lo) / (2 : ℝ) ^ (b + 1) := by
            dsimp only [mid]; rw [pow_succ]; ring
          linarith [hres.2]
        | some a =>
          have hmid_lt : mid < lpCost G c xStar + ε / 2 := by
            by_contra hge
            push Not at hge
            have hmem := Cslib.Algorithms.Ellipsoid.center_mem_of_ball_subset horacle hη_pos hR_pos
              (hball_sub mid hge) (hP_in_ball mid) hN_gt
            have hnone : sep st.center = none := horacle.eq_none_iff.mpr hmem
            rw [hsep] at hnone
            simp at hnone
          have hmid_hi : mid ≤ hi := by dsimp only [mid]; linarith
          have hres := ih mid hi zHi hmid_hi hmid_lt hzHi
          refine ⟨hres.1, ?_⟩
          have hhalf : (hi - mid) / (2 : ℝ) ^ b = (hi - lo) / (2 : ℝ) ^ (b + 1) := by
            dsimp only [mid]; rw [pow_succ]; ring
          linarith [hres.2]
    set out := ellipsoidBinarySearch T Q c δ R_rad he0 N_ell B 0 Csum zInit
    have hrun := hloop B 0 Csum zInit hCsum_nonneg (by linarith) hzInit_mem
    have hgap_le : (Csum - 0) / (2 : ℝ) ^ B ≤ ε / 2 := by
      rw [sub_zero, div_le_iff₀ (by positivity)]
      have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have hB_ge : Real.log ((Csum + 1) / (ε / 2)) / Real.log 2 ≤ (B : ℝ) := by
        dsimp only [B]
        push_cast
        have := Nat.le_ceil (Real.log ((Csum + 1) / (ε / 2)) / Real.log 2)
        linarith
      have hpow : (Csum + 1) / (ε / 2) ≤ (2 : ℝ) ^ B := by
        have hmul : Real.log ((Csum + 1) / (ε / 2)) ≤ Real.log 2 * (B : ℝ) := by
          have := (div_le_iff₀ hlog2).mp hB_ge
          linarith
        have hexp := Real.exp_le_exp.mpr hmul
        rw [Real.exp_log (by positivity), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          Real.rpow_natCast] at hexp
        exact hexp
      have hmul2 : Csum + 1 ≤ (2 : ℝ) ^ B * (ε / 2) := (div_le_iff₀ (by positivity)).mp hpow
      linarith
    refine ⟨hrun.1.1, fun x hx ↦ ?_⟩
    have hcost_out : lpCost G c (extEdgeVec out.2) ≤ out.1 := by
      rw [lpCost_eq_sum]
      calc
        ∑ e ∈ G.edgeFinset, c e * extEdgeVec out.2 e
            = ∑ e : {e // e ∈ G.edgeFinset}, c e.val * out.2 e :=
              (Finset.sum_attach G.edgeFinset (fun e ↦ c e * extEdgeVec out.2 e)).symm.trans
                (Finset.sum_congr rfl fun e _ ↦ by rw [extEdgeVec_of_mem out.2 e.property])
        _ ≤ out.1 := hrun.1.2
    have hopt := hxStar.2 x hx
    change lpCost G c (extEdgeVec out.2) ≤ lpCost G c x + ε
    linarith [hrun.2]
  · have hemp : G.edgeFinset = ∅ := Finset.not_nonempty_iff_eq_empty.mp he0
    refine ⟨?_, fun x _ ↦ ?_⟩
    · have h1 := isRelaxedLPFeasible_of_isLPFeasible hδ0.le
        ((isTierFGC_iff_indicator_isLPFeasible T Q Subset.rfl).mp hfeas)
      rw [isRelaxedLPFeasible_iff] at h1 ⊢
      have hEq : ∀ e ∈ G.edgeFinset, (0 : ℝ) = edgeIndicator G.edgeFinset e := by
        intro e he; rw [hemp] at he; simp at he
      refine ⟨fun e he ↦ by rw [hemp] at he; simp at he, fun R hR J hJR ↦ ?_⟩
      rw [satisfiesCutConstraint_iff, cutConstraintLHS_congr T Q hEq R J]
      exact (satisfiesCutConstraint_iff).mp (h1.2 R hR J hJR)
    · rw [lpCost_eq_sum, lpCost_eq_sum, hemp, Finset.sum_empty, Finset.sum_empty]
      linarith

end EllipsoidLP

end Papers.arxiv_2608_28313
