module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasmine Beck, "Exact and Heuristic Methods
   for $\Gamma$-Robust Min-Max Problems", arXiv:2608.17876, https://arxiv.org/abs/2608.17876.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17876.Defs
public import PaperLib.Optimization.Bilevel.Classical

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Int

/-!
# Problem Formulation for $\Gamma$-Robust Mixed-Integer Min-Max Problems

Formalization of Section 1 of Yasmine Beck,
*Exact and Heuristic Methods for $\Gamma$-Robust Min-Max Problems* (`arXiv:2608.17876`):
mixed-integer domain properties, `Assumption 1`, $\Gamma$-robust counterpart
(`Optimization.discreteBudgetMax`, `Optimization.budgetPolytope`), nominal / literal
`\eqref{eq:rob-min-max}` / epigraph `\eqref{eq:rob-min-max-epi}` formulations and attainment,
canonical `Optimization.Bilevel.MixedIntBilevelProgram` bridge, separation counterexample
(`exists_literal_robMinMax_ne_epigraph`, `not_literalRobOptVal_eq_robOptVal`), and mixed
continuous-integer witness (`mixedContIntWitness_spec`).

## Formalization Notes

Eq. `\eqref{eq:rob-min-max}` minimizes $c^\top x + f^\top y$ for $y \in S_\Gamma(x)$, omitting
$-\max_{|S| \le \Gamma} \sum_{i \in S} \Delta f_i y_i$ from the leader's objective, whereas
`\eqref{eq:rob-min-max-epi}` minimizes $c^\top x + \eta$ with $\eta \ge \Phi_{\mathrm{rob}}(x)$.
Theorems `exists_literal_robMinMax_ne_epigraph` and `not_literalRobOptVal_eq_robOptVal` record
this statement divergence (`robOptVal 1 = 1 < 2 = literalRobOptVal 1`).
-/

namespace Papers.arxiv_2608_17876

@[expose] public section

open Optimization PaperLib.Optimization
open scoped Matrix

/-! ### 1. Upper-level mixed-integer domain properties -/

lemma inr_mem_intCoordSet (nC nD : ℕ) (j : Fin nD) : Sum.inr j ∈ intCoordSet nC nD :=
  (mem_intCoordSet_iff nC nD (Sum.inr j)).mpr ⟨j, rfl⟩
lemma not_inl_mem_intCoordSet (nC nD : ℕ) (i : Fin nC) : Sum.inl i ∉ intCoordSet nC nD := by
  rw [mem_intCoordSet_iff]; rintro ⟨_, h⟩; cases h
lemma isClosed_mixedIntPoints_intCoordSet (nC nD : ℕ) :
    IsClosed (mixedIntPoints (intCoordSet nC nD)) := by
  have hEq : mixedIntPoints (intCoordSet nC nD) = ⋂ j : Fin nD, (fun x : (Fin nC ⊕ Fin nD) → ℝ ↦
      x (Sum.inr j)) ⁻¹' Set.range (Int.cast : ℤ → ℝ) := by
    ext x; simp only [mem_mixedIntPoints_iff, mem_intCoordSet_iff, Set.mem_iInter,
      Set.mem_preimage, Set.mem_range]
    exact ⟨fun h j ↦ h _ ⟨j, rfl⟩, fun h i ⟨j, hij⟩ ↦ hij ▸ h j⟩
  rw [hEq]; exact isClosed_iInter fun j ↦
    Int.isClosedEmbedding_coe_real.isClosed_range.preimage (continuous_apply (Sum.inr j))

namespace GammaRobustMinMaxProblem

section Domain
variable {nC nD nY m : ℕ} (P : GammaRobustMinMaxProblem nC nD nY m)
theorem convex_contFeasUpper : Convex ℝ P.contFeasUpper :=
  P.contFeasUpper_def ▸ Matrix.convex_halfspacePolyhedron (-P.A) (-P.a)
theorem isClosed_contFeasUpper : IsClosed P.contFeasUpper :=
  P.contFeasUpper_def ▸ Matrix.isClosed_halfspacePolyhedron (-P.A) (-P.a)
theorem feasUpper_subset_contFeasUpper : P.feasUpper ⊆ P.contFeasUpper :=
  P.feasUpper_def ▸ Set.inter_subset_left
theorem isClosed_feasUpper : IsClosed P.feasUpper :=
  P.feasUpper_def ▸ P.isClosed_contFeasUpper.inter (isClosed_mixedIntPoints_intCoordSet nC nD)
end Domain

/-! ### 2. Standing assumptions (Assumption 1) and finite integer fibers -/

section Assumptions
variable {nC nD nY m : ℕ} (P : GammaRobustMinMaxProblem nC nD nY m)
theorem finite_lower_of_hasBinaryLowerDomain (hbin : P.HasBinaryLowerDomain)
    (x : (Fin nC ⊕ Fin nD) → ℝ) : (P.Y x).Finite := by
  rw [hasBinaryLowerDomain_iff] at hbin
  exact (Set.Finite.pi' fun _ ↦ (Set.finite_singleton (1 : ℝ)).insert 0).subset
    fun y hy i ↦ (isBinary_iff (y i)).mp (hbin x y hy i)
theorem fst_image_jointFeasibleSet_eq (hne : P.HasNonemptyLowerLevel) :
    Prod.fst '' P.jointFeasibleSet = P.feasUpper := by
  rw [hasNonemptyLowerLevel_iff] at hne; ext x; simp only [Set.mem_image,
    mem_jointFeasibleSet_iff, Prod.exists]
  exact ⟨fun ⟨_, _, ⟨hx', _⟩, rfl⟩ ↦ hx', fun hx ↦ let ⟨y, hy⟩ := hne x hx; ⟨x, y, ⟨hx, hy⟩, rfl⟩⟩
theorem nonempty_feasUpper_of_compactJoint (hne : P.HasNonemptyLowerLevel)
    (hcomp : P.HasCompactJointFeasible) : P.feasUpper.Nonempty :=
  P.fst_image_jointFeasibleSet_eq hne ▸ ((hasCompactJointFeasible_iff P).mp hcomp).1.image Prod.fst
theorem isCompact_feasUpper_of_compactJoint (hne : P.HasNonemptyLowerLevel)
    (hcomp : P.HasCompactJointFeasible) : IsCompact P.feasUpper :=
  P.fst_image_jointFeasibleSet_eq hne ▸ ((hasCompactJointFeasible_iff P).mp hcomp).2.image
    continuous_fst
end Assumptions

section LinkingAndAttainment
variable {nC nD nY m : ℕ} (P : GammaRobustMinMaxProblem nC nD nY m)
theorem hasBoundedIntLowerLinking_of_compact_intCoords {I : Set (Fin nC ⊕ Fin nD)}
    (hI : I ⊆ intCoordSet nC nD) (hdep : DependsOnlyOn P.Y I) (hcomp : IsCompact P.feasUpper) :
    P.HasBoundedIntLowerLinking I :=
  (hasBoundedIntLowerLinking_iff P I).mpr
    ⟨hI, hdep, fun i _ ↦ (hcomp.image (continuous_apply i)).isBounded⟩
theorem hasBoundedIntLowerLinking_intCoordSet_iff :
    P.HasBoundedIntLowerLinking (intCoordSet nC nD) ↔ DependsOnlyOn P.Y (intCoordSet nC nD) ∧
      ∀ j : Fin nD, Bornology.IsBounded ((fun x ↦ x (Sum.inr j)) '' P.feasUpper) := by
  simp only [hasBoundedIntLowerLinking_iff, Set.Subset.rfl, true_and, mem_intCoordSet_iff]
  exact and_congr_right' ⟨fun h j ↦ h (Sum.inr j) ⟨j, rfl⟩, fun h i ⟨j, hij⟩ ↦ hij ▸ h j⟩
private lemma finite_bounded_int_subset {S : Set ℝ}
    (hbdd : Bornology.IsBounded S) (hsub : S ⊆ Set.range (Int.cast : ℤ → ℝ)) : S.Finite := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  refine ((Finset.Icc (-⌈R⌉) ⌈R⌉).finite_toSet.image (Int.cast : ℤ → ℝ)).subset fun r hr ↦ ?_
  obtain ⟨z, rfl⟩ := hsub hr
  have hn : |(z : ℝ)| ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hr
  exact ⟨z, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨(Int.cast_le (R := ℝ)).mp (by
      rw [Int.cast_neg]; linarith [(abs_le.mp hn).1, Int.le_ceil R]),
    (Int.cast_le (R := ℝ)).mp ((abs_le.mp hn).2.trans (Int.le_ceil R))⟩), rfl⟩
theorem finite_restrict_feasUpper_of_hasBoundedIntLowerLinking {I : Set (Fin nC ⊕ Fin nD)}
    (hlink : P.HasBoundedIntLowerLinking I) : ((fun x (i : I) ↦ x i.1) '' P.feasUpper).Finite := by
  rw [hasBoundedIntLowerLinking_iff] at hlink
  refine (Set.Finite.pi' fun i : I ↦ finite_bounded_int_subset (hlink.2.2 i.1 i.2) ?_).subset
    fun _ ⟨x, hx, h⟩ i ↦ h ▸ ⟨x, hx, rfl⟩
  rintro _ ⟨x, hx, rfl⟩; obtain ⟨j, hj⟩ := (mem_intCoordSet_iff nC nD i.1).mp (hlink.1 i.2)
  obtain ⟨z, hz⟩ := ((mem_feasUpper_iff P).mp hx).2 j; exact ⟨z, hz.trans (congrArg x hj)⟩
end LinkingAndAttainment

end GammaRobustMinMaxProblem

theorem exists_isMinOn_of_compact_finiteIntFiber {nC nD : ℕ} {X : Set ((Fin nC ⊕ Fin nD) → ℝ)}
    {I : Set (Fin nC ⊕ Fin nD)} {f₀ g : ((Fin nC ⊕ Fin nD) → ℝ) → ℝ}
    (hXne : X.Nonempty) (hXcomp : IsCompact X) (hf₀ : ContinuousOn f₀ X)
    (hfin : ((fun x (i : I) ↦ x i.1) '' X).Finite) (hg : DependsOnlyOn g I) :
    ∃ xStar ∈ X, IsMinOn (fun x ↦ f₀ x + g x) X xStar := by
  classical
  let proj : ((Fin nC ⊕ Fin nD) → ℝ) → (I → ℝ) := fun x i ↦ x i.1
  have hfiber : ∀ z ∈ proj '' X, ∃ x_z ∈ X ∩ {x | proj x = z},
      IsMinOn (fun x ↦ f₀ x + g x) (X ∩ {x | proj x = z}) x_z := by
    rintro z ⟨x₀, hx₀, rfl⟩
    obtain ⟨x_z, hx_z, hmin⟩ := (hXcomp.of_isClosed_subset (hXcomp.isClosed.inter
      (isClosed_eq (continuous_pi fun i : I ↦ continuous_apply i.1) continuous_const))
      Set.inter_subset_left).exists_isMinOn ⟨x₀, hx₀, rfl⟩
      ((hf₀.mono Set.inter_subset_left).add continuousOn_const)
    exact ⟨x_z, hx_z, fun x hx ↦ by
      change f₀ x_z + g x_z ≤ f₀ x + g x
      rw [hg.eq_of_agree_on fun i hi ↦ congrFun hx.2 ⟨i, hi⟩,
        hg.eq_of_agree_on fun i hi ↦ congrFun hx_z.2 ⟨i, hi⟩]; exact hmin hx⟩
  choose x_z hx_z_mem hx_z_min using fun z : proj '' X ↦ hfiber z.1 z.2
  let Zfin : Finset (proj '' X) := hfin.toFinset.attach.map
    ⟨fun z ↦ ⟨z.1, hfin.mem_toFinset.mp z.2⟩, fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl⟩
  obtain ⟨zStar, _, hzStar_min⟩ := Zfin.exists_min_image (fun z ↦ f₀ (x_z z) + g (x_z z))
    (let ⟨z₀, hz₀⟩ := hXne.image proj; ⟨⟨z₀, hz₀⟩, Finset.mem_map.mpr
      ⟨⟨z₀, hfin.mem_toFinset.mpr hz₀⟩, Finset.mem_attach _ _, rfl⟩⟩)
  exact ⟨x_z zStar, (hx_z_mem zStar).1, fun x hx ↦ (hzStar_min ⟨proj x, x, hx, rfl⟩
    (Finset.mem_map.mpr ⟨⟨proj x, hfin.mem_toFinset.mpr ⟨x, hx, rfl⟩⟩, Finset.mem_attach _ _,
      rfl⟩)).trans (hx_z_min ⟨proj x, x, hx, rfl⟩ ⟨hx, rfl⟩)⟩

/-! ### 3. $\Gamma$-robust lower-level counterpart, nominal problem, and formulations -/

section RobustLowerObjProps
theorem robustLowerObj_le_dotProduct {nY : ℕ} (f Δf : Fin nY → ℝ) (Γ : ℕ) (y : Fin nY → ℝ) :
    robustLowerObj f Δf Γ y ≤ f ⬝ᵥ y := by
  rw [robustLowerObj_apply]; linarith [discreteBudgetMax_nonneg Γ (fun i ↦ Δf i * y i)]
theorem robustLowerObj_eq_sub_sSup_budgetPolytope {nY : ℕ} (f Δf : Fin nY → ℝ) (Γ : ℕ)
    (y : Fin nY → ℝ) : robustLowerObj f Δf Γ y = f ⬝ᵥ y -
      sSup ((fun δ ↦ ∑ i : Fin nY, (Δf i * y i) * δ i) '' budgetPolytope (Fin nY) (Γ : ℝ)) := by
  rw [robustLowerObj_apply, discreteBudgetMax_eq_sSup_budgetPolytope]
end RobustLowerObjProps

namespace GammaRobustMinMaxProblem

section Formulations
variable {nC nD nY m : ℕ} (P : GammaRobustMinMaxProblem nC nD nY m)
private lemma exists_isGreatest_of_finite {S : Set (Fin nY → ℝ)} (hfin : S.Finite)
    (hne : S.Nonempty) (φ : (Fin nY → ℝ) → ℝ) :
    ∃ y ∈ S, φ y = sSup (φ '' S) ∧ IsGreatest (φ '' S) (sSup (φ '' S)) := by
  obtain ⟨r, hr, hrm⟩ := (hfin.image φ).toFinset.exists_max_image id
    ((hfin.image φ).toFinset_nonempty.mpr (hne.image φ))
  have hgreat : IsGreatest (φ '' S) r :=
    ⟨(hfin.image φ).mem_toFinset.mp hr, fun z hz ↦ hrm z ((hfin.image φ).mem_toFinset.mpr hz)⟩
  obtain ⟨y, hy, hyr⟩ := (hfin.image φ).mem_toFinset.mp hr
  exact ⟨y, hy, hyr.trans hgreat.csSup_eq.symm, hgreat.csSup_eq.symm ▸ hgreat⟩
theorem exists_isGreatest_robustLowerVal (hbin : P.HasBinaryLowerDomain) {Γ : ℕ}
    {x : (Fin nC ⊕ Fin nD) → ℝ} (hx : (P.Y x).Nonempty) :
    ∃ y ∈ P.Y x, robustLowerObj P.f P.Δf Γ y = P.robustLowerVal Γ x ∧
      IsGreatest (robustLowerObj P.f P.Δf Γ '' P.Y x) (P.robustLowerVal Γ x) := by
  simpa only [← P.robustLowerVal_def Γ x] using exists_isGreatest_of_finite
    (P.finite_lower_of_hasBinaryLowerDomain hbin x) hx (robustLowerObj P.f P.Δf Γ)
theorem robustLowerObj_le_robustLowerVal (hbin : P.HasBinaryLowerDomain) {Γ : ℕ}
    {x : (Fin nC ⊕ Fin nD) → ℝ} {y : Fin nY → ℝ} (hy : y ∈ P.Y x) :
    robustLowerObj P.f P.Δf Γ y ≤ P.robustLowerVal Γ x :=
  (P.exists_isGreatest_robustLowerVal hbin (Γ := Γ) ⟨y, hy⟩).choose_spec.2.2.2 ⟨y, hy, rfl⟩
theorem robustLowerVal_le_of_forall {Γ : ℕ} {x : (Fin nC ⊕ Fin nD) → ℝ} {r : ℝ}
    (hne : (P.Y x).Nonempty) (hle : ∀ y ∈ P.Y x, robustLowerObj P.f P.Δf Γ y ≤ r) :
    P.robustLowerVal Γ x ≤ r :=
  P.robustLowerVal_def Γ x ▸ csSup_le (hne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hle y hy)
theorem robustLowerOptSet_nonempty (hbin : P.HasBinaryLowerDomain) (Γ : ℕ)
    {x : (Fin nC ⊕ Fin nD) → ℝ} (hx : (P.Y x).Nonempty) : (P.robustLowerOptSet Γ x).Nonempty :=
  let ⟨y, hy, hEq, _⟩ := P.exists_isGreatest_robustLowerVal hbin (Γ := Γ) hx
  ⟨y, (mem_robustLowerOptSet_iff P).mpr ⟨hy, hEq⟩⟩
theorem robustLowerVal_le_dotProduct_of_mem_optSet {Γ : ℕ} {x : (Fin nC ⊕ Fin nD) → ℝ}
    {y : Fin nY → ℝ} (hy : y ∈ P.robustLowerOptSet Γ x) : P.robustLowerVal Γ x ≤ P.f ⬝ᵥ y :=
  ((mem_robustLowerOptSet_iff P).mp hy).2 ▸ robustLowerObj_le_dotProduct P.f P.Δf Γ y
theorem robustLowerVal_dependsOnlyOn (Γ : ℕ) {I : Set (Fin nC ⊕ Fin nD)}
    (hdep : DependsOnlyOn P.Y I) : DependsOnlyOn (P.robustLowerVal Γ) I :=
  (dependsOnlyOn_iff _ _).mpr fun _ _ ha ↦ by
    rw [robustLowerVal_def, robustLowerVal_def, hdep.eq_of_agree_on ha]
theorem robustLowerOptSet_dependsOnlyOn (Γ : ℕ) {I : Set (Fin nC ⊕ Fin nD)}
    (hdep : DependsOnlyOn P.Y I) : DependsOnlyOn (P.robustLowerOptSet Γ) I :=
  (dependsOnlyOn_iff _ _).mpr fun _ _ ha ↦ by
    ext y; rw [mem_robustLowerOptSet_iff, mem_robustLowerOptSet_iff, hdep.eq_of_agree_on ha,
      (P.robustLowerVal_dependsOnlyOn Γ hdep).eq_of_agree_on ha]
/-- Nominal lower-level optimal response set `\arg\max_{y' ∈ Y(x)} f^\top y'`. -/
def nominalLowerOptSet (x : (Fin nC ⊕ Fin nD) → ℝ) : Set (Fin nY → ℝ) :=
  {y ∈ P.Y x | P.f ⬝ᵥ y = sSup ((fun y' ↦ P.f ⬝ᵥ y') '' P.Y x)}
lemma nominalLowerOptSet_def (x : (Fin nC ⊕ Fin nD) → ℝ) :
    P.nominalLowerOptSet x = {y ∈ P.Y x | P.f ⬝ᵥ y = sSup ((fun y' ↦ P.f ⬝ᵥ y') '' P.Y x)} := rfl
@[simp, grind =] lemma mem_nominalLowerOptSet_iff {x : (Fin nC ⊕ Fin nD) → ℝ} {y : Fin nY → ℝ} :
    y ∈ P.nominalLowerOptSet x ↔ y ∈ P.Y x ∧ P.f ⬝ᵥ y = sSup ((fun y' ↦ P.f ⬝ᵥ y') '' P.Y x) :=
  Iff.rfl
/-- Nominal optimistic bilevel feasible set. -/
def nominalFeasibleSet : Set (((Fin nC ⊕ Fin nD) → ℝ) × (Fin nY → ℝ)) :=
  {p | p.1 ∈ P.feasUpper ∧ p.2 ∈ P.nominalLowerOptSet p.1}
lemma nominalFeasibleSet_def :
    P.nominalFeasibleSet = {p | p.1 ∈ P.feasUpper ∧ p.2 ∈ P.nominalLowerOptSet p.1} := rfl
@[simp, grind =] lemma mem_nominalFeasibleSet_iff {p : ((Fin nC ⊕ Fin nD) → ℝ) × (Fin nY → ℝ)} :
    p ∈ P.nominalFeasibleSet ↔ p.1 ∈ P.feasUpper ∧ p.2 ∈ P.nominalLowerOptSet p.1 := Iff.rfl
/-- Optimal objective value of the nominal min-max problem. -/
noncomputable def nominalOptVal : ℝ :=
  sInf ((fun p ↦ P.c ⬝ᵥ p.1 + P.f ⬝ᵥ p.2) '' P.nominalFeasibleSet)
lemma nominalOptVal_def :
    P.nominalOptVal = sInf ((fun p ↦ P.c ⬝ᵥ p.1 + P.f ⬝ᵥ p.2) '' P.nominalFeasibleSet) := rfl
private lemma sInf_eq_value_of_isMinOn_local {α : Type*} {S : Set α} {φ : α → ℝ} {a : α}
    (hMin : IsMinOn φ S a) (ha : a ∈ S) : sInf (φ '' S) = φ a :=
  le_antisymm (csInf_le ⟨φ a, by rintro _ ⟨b, hb, rfl⟩; exact hMin hb⟩ ⟨a, ha, rfl⟩)
    (le_csInf ⟨φ a, a, ha, rfl⟩ (by rintro _ ⟨b, hb, rfl⟩; exact hMin hb))
private lemma continuous_dotProduct_left (c : (Fin nC ⊕ Fin nD) → ℝ) :
    Continuous (fun x : (Fin nC ⊕ Fin nD) → ℝ ↦ c ⬝ᵥ x) :=
  continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i)
theorem exists_isMinOn_epiFeasibleSet {I : Set (Fin nC ⊕ Fin nD)} (Γ : ℕ)
    (hbin : P.HasBinaryLowerDomain) (hne : P.HasNonemptyLowerLevel)
    (hcomp : P.HasCompactJointFeasible) (hlink : P.HasBoundedIntLowerLinking I) :
    ∃ xStar ∈ P.feasUpper, (xStar, P.robustLowerVal Γ xStar) ∈ P.epiFeasibleSet Γ ∧
      IsGreatest (robustLowerObj P.f P.Δf Γ '' P.Y xStar) (P.robustLowerVal Γ xStar) ∧
      IsMinOn (fun p ↦ P.c ⬝ᵥ p.1 + p.2) (P.epiFeasibleSet Γ) (xStar, P.robustLowerVal Γ xStar) ∧
      P.robOptVal Γ = P.c ⬝ᵥ xStar + P.robustLowerVal Γ xStar := by
  obtain ⟨xStar, hxStar, hmin⟩ := exists_isMinOn_of_compact_finiteIntFiber
    (f₀ := fun x ↦ P.c ⬝ᵥ x) (g := P.robustLowerVal Γ)
    (P.nonempty_feasUpper_of_compactJoint hne hcomp)
    (P.isCompact_feasUpper_of_compactJoint hne hcomp) (continuous_dotProduct_left P.c).continuousOn
    (P.finite_restrict_feasUpper_of_hasBoundedIntLowerLinking hlink)
    (P.robustLowerVal_dependsOnlyOn Γ ((hasBoundedIntLowerLinking_iff P I).mp hlink).2.1)
  have hmem : (xStar, P.robustLowerVal Γ xStar) ∈ P.epiFeasibleSet Γ :=
    (mem_epiFeasibleSet_iff P).mpr ⟨hxStar, le_rfl⟩
  have hminEpi : IsMinOn (fun p ↦ P.c ⬝ᵥ p.1 + p.2) (P.epiFeasibleSet Γ)
      (xStar, P.robustLowerVal Γ xStar) := fun ⟨x, _⟩ hm ↦ by
    rcases (mem_epiFeasibleSet_iff P).mp hm with ⟨hx, hη⟩
    exact (hmin hx).trans (add_le_add_right hη (P.c ⬝ᵥ x))
  exact ⟨xStar, hxStar, hmem, (P.exists_isGreatest_robustLowerVal hbin (Γ := Γ)
    ((hasNonemptyLowerLevel_iff P).mp hne xStar hxStar)).choose_spec.2.2, hminEpi,
    P.robOptVal_def Γ ▸ sInf_eq_value_of_isMinOn_local hminEpi hmem⟩
private lemma exists_isMinOn_fiberResponse (hbin : P.HasBinaryLowerDomain)
    {I : Set (Fin nC ⊕ Fin nD)} (hne : P.HasNonemptyLowerLevel)
    (hcomp : P.HasCompactJointFeasible) (hlink : P.HasBoundedIntLowerLinking I)
    (R : ((Fin nC ⊕ Fin nD) → ℝ) → Set (Fin nY → ℝ)) (hR_sub : ∀ x ∈ P.feasUpper, R x ⊆ P.Y x)
    (hR_ne : ∀ x ∈ P.feasUpper, (R x).Nonempty) (hR_dep : DependsOnlyOn R I) :
    ∃ xStar ∈ P.feasUpper, ∃ yStar ∈ R xStar, IsMinOn (fun p ↦ P.c ⬝ᵥ p.1 + P.f ⬝ᵥ p.2)
      {p | p.1 ∈ P.feasUpper ∧ p.2 ∈ R p.1} (xStar, yStar) := by
  let minY (x : (Fin nC ⊕ Fin nD) → ℝ) : ℝ := sInf ((fun y ↦ P.f ⬝ᵥ y) '' R x)
  obtain ⟨xStar, hxStar, hminX⟩ := exists_isMinOn_of_compact_finiteIntFiber
    (f₀ := fun x ↦ P.c ⬝ᵥ x) (g := minY) (P.nonempty_feasUpper_of_compactJoint hne hcomp)
    (P.isCompact_feasUpper_of_compactJoint hne hcomp) (continuous_dotProduct_left P.c).continuousOn
    (P.finite_restrict_feasUpper_of_hasBoundedIntLowerLinking hlink)
    ((dependsOnlyOn_iff _ _).mpr fun _ _ ha ↦ by dsimp [minY]; rw [hR_dep.eq_of_agree_on ha])
  have hAtt : ∀ x ∈ P.feasUpper, ∃ y ∈ R x, P.f ⬝ᵥ y = minY x ∧
      ∀ y' ∈ R x, minY x ≤ P.f ⬝ᵥ y' := fun x hx ↦ by
    have hfin := ((P.finite_lower_of_hasBinaryLowerDomain hbin x).subset (hR_sub x hx)).image
      (fun y ↦ P.f ⬝ᵥ y)
    obtain ⟨r, hr, hrm⟩ := hfin.toFinset.exists_max_image (-·)
      (hfin.toFinset_nonempty.mpr ((hR_ne x hx).image _))
    have hleast : IsLeast ((fun y ↦ P.f ⬝ᵥ y) '' R x) r :=
      ⟨hfin.mem_toFinset.mp hr, fun z hz ↦ by linarith [hrm z (hfin.mem_toFinset.mpr hz)]⟩
    obtain ⟨y, hy, hyr⟩ := hfin.mem_toFinset.mp hr
    exact ⟨y, hy, hyr.trans hleast.csInf_eq.symm,
      fun y' hy' ↦ by rw [show minY x = r from hleast.csInf_eq]; exact hleast.2 ⟨y', hy', rfl⟩⟩
  obtain ⟨yStar, hyStar, hyStar_eq, _⟩ := hAtt xStar hxStar
  refine ⟨xStar, hxStar, yStar, hyStar, fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_⟩
  obtain ⟨_, _, _, hle⟩ := hAtt x hx
  have h1 : P.c ⬝ᵥ xStar + minY xStar ≤ P.c ⬝ᵥ x + minY x := hminX hx
  have h2 : minY x ≤ P.f ⬝ᵥ y := hle y hy
  change P.c ⬝ᵥ xStar + P.f ⬝ᵥ yStar ≤ P.c ⬝ᵥ x + P.f ⬝ᵥ y; linarith
theorem exists_isMinOn_literalRobFeasibleSet {I : Set (Fin nC ⊕ Fin nD)} (Γ : ℕ)
    (hbin : P.HasBinaryLowerDomain) (hne : P.HasNonemptyLowerLevel)
    (hcomp : P.HasCompactJointFeasible) (hlink : P.HasBoundedIntLowerLinking I) :
    ∃ xStar ∈ P.feasUpper, ∃ yStar ∈ P.robustLowerOptSet Γ xStar,
      IsMinOn (fun p ↦ P.c ⬝ᵥ p.1 + P.f ⬝ᵥ p.2) (P.literalRobFeasibleSet Γ) (xStar, yStar) ∧
        P.literalRobOptVal Γ = P.c ⬝ᵥ xStar + P.f ⬝ᵥ yStar := by
  obtain ⟨xStar, hxStar, yStar, hyStar, hmin⟩ := P.exists_isMinOn_fiberResponse hbin hne hcomp
    hlink (P.robustLowerOptSet Γ) (fun _ _ _ hy ↦ ((mem_robustLowerOptSet_iff P).mp hy).1)
    (fun x hx ↦ P.robustLowerOptSet_nonempty hbin Γ ((hasNonemptyLowerLevel_iff P).mp hne x hx))
    (P.robustLowerOptSet_dependsOnlyOn Γ ((hasBoundedIntLowerLinking_iff P I).mp hlink).2.1)
  have hmin' : IsMinOn (fun p ↦ P.c ⬝ᵥ p.1 + P.f ⬝ᵥ p.2) (P.literalRobFeasibleSet Γ)
      (xStar, yStar) := fun _ hp ↦ hmin ((mem_literalRobFeasibleSet_iff P).mp hp)
  exact ⟨xStar, hxStar, yStar, hyStar, hmin', P.literalRobOptVal_def Γ ▸
    sInf_eq_value_of_isMinOn_local hmin' ((mem_literalRobFeasibleSet_iff P).mpr ⟨hxStar, hyStar⟩)⟩
theorem exists_isMinOn_nominalFeasibleSet {I : Set (Fin nC ⊕ Fin nD)}
    (hbin : P.HasBinaryLowerDomain) (hne : P.HasNonemptyLowerLevel)
    (hcomp : P.HasCompactJointFeasible) (hlink : P.HasBoundedIntLowerLinking I) :
    ∃ xStar ∈ P.feasUpper, ∃ yStar ∈ P.nominalLowerOptSet xStar,
      IsMinOn (fun p ↦ P.c ⬝ᵥ p.1 + P.f ⬝ᵥ p.2) P.nominalFeasibleSet (xStar, yStar) ∧
        P.nominalOptVal = P.c ⬝ᵥ xStar + P.f ⬝ᵥ yStar := by
  obtain ⟨xStar, hxStar, yStar, hyStar, hmin⟩ := P.exists_isMinOn_fiberResponse hbin hne hcomp
    hlink P.nominalLowerOptSet (fun _ _ _ hy ↦ hy.1) (fun x hx ↦ by
      obtain ⟨y, hy, hEq, _⟩ := exists_isGreatest_of_finite
        (P.finite_lower_of_hasBinaryLowerDomain hbin x)
          ((hasNonemptyLowerLevel_iff P).mp hne x hx) _
      exact ⟨y, hy, hEq⟩) ((dependsOnlyOn_iff _ _).mpr fun _ _ ha ↦ by
      ext y; simp only [mem_nominalLowerOptSet_iff,
        ((hasBoundedIntLowerLinking_iff P I).mp hlink).2.1.eq_of_agree_on ha])
  exact ⟨xStar, hxStar, yStar, hyStar, hmin,
    P.nominalOptVal_def ▸ sInf_eq_value_of_isMinOn_local hmin ⟨hxStar, hyStar⟩⟩
theorem robOptVal_le_literalRobOptVal {I : Set (Fin nC ⊕ Fin nD)} (Γ : ℕ)
    (hbin : P.HasBinaryLowerDomain) (hne : P.HasNonemptyLowerLevel)
    (hcomp : P.HasCompactJointFeasible) (hlink : P.HasBoundedIntLowerLinking I) :
    P.robOptVal Γ ≤ P.literalRobOptVal Γ := by
  obtain ⟨xL, hxL, _, hyL, _, hEqL⟩ := P.exists_isMinOn_literalRobFeasibleSet Γ hbin hne hcomp hlink
  obtain ⟨xE, _, _, _, hminE, hEqE⟩ := P.exists_isMinOn_epiFeasibleSet Γ hbin hne hcomp hlink
  have h1 : P.c ⬝ᵥ xE + P.robustLowerVal Γ xE ≤ P.c ⬝ᵥ xL + P.robustLowerVal Γ xL :=
    hminE (show (xL, P.robustLowerVal Γ xL) ∈ P.epiFeasibleSet Γ from
      (mem_epiFeasibleSet_iff P).mpr ⟨hxL, le_rfl⟩)
  linarith [P.robustLowerVal_le_dotProduct_of_mem_optSet hyL]
end Formulations

/-! ### 4. Canonical mixed-integer bilevel bridge -/

section BilevelBridge
variable {nC nD nY m : ℕ} (P : GammaRobustMinMaxProblem nC nD nY m)
/-- Mixed-integer bilevel representation of the nominal min-max problem
`\eqref{eq:min-max-prob}`. -/
noncomputable def toNominalBilevelProgram :
    Bilevel.MixedIntBilevelProgram (Fin nC ⊕ Fin nD) (Fin nY) (Fin m) Unit where
  base := { upperObj := fun x y ↦ P.c ⬝ᵥ x + P.f ⬝ᵥ y, lowerObj := fun _ y ↦ -(P.f ⬝ᵥ y)
            upperCon := fun r x _ ↦ P.a r - (P.A *ᵥ x) r
            lowerCon := fun _ x y ↦ @ite ℝ (y ∈ P.Y x) (Classical.propDecidable _) 0 1 }
  upperInt := intCoordSet nC nD; lowerInt := Set.univ
/-- Mixed-integer bilevel representation of the literal $\Gamma$-robust formulation
`\eqref{eq:rob-min-max}`. -/
noncomputable def toLiteralRobBilevelProgram (Γ : ℕ) :
    Bilevel.MixedIntBilevelProgram (Fin nC ⊕ Fin nD) (Fin nY) (Fin m) Unit where
  base := { upperObj := fun x y ↦ P.c ⬝ᵥ x + P.f ⬝ᵥ y
            lowerObj := fun _ y ↦ -robustLowerObj P.f P.Δf Γ y
            upperCon := fun r x _ ↦ P.a r - (P.A *ᵥ x) r
            lowerCon := fun _ x y ↦ @ite ℝ (y ∈ P.Y x) (Classical.propDecidable _) 0 1 }
  upperInt := intCoordSet nC nD; lowerInt := Set.univ
/-- Mixed-integer bilevel representation of the worst-case $\Gamma$-robust formulation
`\eqref{eq:rob-min-max-epi}`. -/
noncomputable def toRobustBilevelProgram (Γ : ℕ) :
    Bilevel.MixedIntBilevelProgram (Fin nC ⊕ Fin nD) (Fin nY) (Fin m) Unit where
  base := { upperObj := fun x y ↦ P.c ⬝ᵥ x + robustLowerObj P.f P.Δf Γ y
            lowerObj := fun _ y ↦ -robustLowerObj P.f P.Δf Γ y
            upperCon := fun r x _ ↦ P.a r - (P.A *ᵥ x) r
            lowerCon := fun _ x y ↦ @ite ℝ (y ∈ P.Y x) (Classical.propDecidable _) 0 1 }
  upperInt := intCoordSet nC nD; lowerInt := Set.univ
private lemma mem_ite_lowerFeasibleSet_iff {x : (Fin nC ⊕ Fin nD) → ℝ} {y : Fin nY → ℝ} :
    (∀ _ : Unit, @ite ℝ (y ∈ P.Y x) (Classical.propDecidable _) 0 1 ≤ 0) ↔ y ∈ P.Y x :=
  ⟨fun h ↦ by by_contra hy; have h1 := h (); simp [hy] at h1; norm_num at h1,
    fun hy _ ↦ by simp [hy]⟩
private lemma mem_mixedIntPoints_univ_of_binary (hbin : P.HasBinaryLowerDomain)
    {x : (Fin nC ⊕ Fin nD) → ℝ} {y : Fin nY → ℝ} (hy : y ∈ P.Y x) :
    y ∈ mixedIntPoints (Set.univ : Set (Fin nY)) := by
  rw [mem_mixedIntPoints_iff]; intro i _
  rcases (isBinary_iff (y i)).mp ((hasBinaryLowerDomain_iff P).mp hbin x y hy i) with h | h <;>
    [exact ⟨0, by simp [h]⟩; exact ⟨1, by simp [h]⟩]
private lemma max_eq_sSup_iff_of_finite {S : Set (Fin nY → ℝ)} (hfin : S.Finite)
    {φ : (Fin nY → ℝ) → ℝ} {y : Fin nY → ℝ} (hy : y ∈ S) :
    (∀ z ∈ S, φ z ≤ φ y) ↔ φ y = sSup (φ '' S) := by
  have hbdd : BddAbove (φ '' S) := (hfin.image φ).bddAbove
  exact ⟨fun hm ↦ le_antisymm (le_csSup hbdd ⟨y, hy, rfl⟩)
      (csSup_le ⟨φ y, y, hy, rfl⟩ (by rintro _ ⟨z, hz, rfl⟩; exact hm z hz)),
    fun hEq z hz ↦ hEq ▸ le_csSup hbdd ⟨z, hz, rfl⟩⟩
private lemma mixedIntReactionSet_bridge (hbin : P.HasBinaryLowerDomain)
    (B : Bilevel.MixedIntBilevelProgram (Fin nC ⊕ Fin nD) (Fin nY) (Fin m) Unit)
    (φ : (Fin nY → ℝ) → ℝ) (hlower : B.base.lowerObj = fun _ y ↦ -φ y)
    (hcon : B.base.lowerCon = fun _ x y ↦ @ite ℝ (y ∈ P.Y x) (Classical.propDecidable _) 0 1)
    (hlInt : B.lowerInt = Set.univ) (x : (Fin nC ⊕ Fin nD) → ℝ) :
    Bilevel.mixedIntReactionSet B x = {y ∈ P.Y x | φ y = sSup (φ '' P.Y x)} := by
  ext y; rw [Bilevel.mem_mixedIntReactionSet_iff]
  simp only [Bilevel.BilevelProgram.mem_lowerFeasibleSet_iff, hlower, hcon, hlInt,
    mem_ite_lowerFeasibleSet_iff, Set.mem_ofPred_eq]
  have hiff := fun {y'} (hy' : y' ∈ P.Y x) ↦ max_eq_sSup_iff_of_finite (φ := φ)
    (P.finite_lower_of_hasBinaryLowerDomain hbin x) hy'
  exact ⟨fun ⟨hy, _, hm⟩ ↦ ⟨hy, (hiff hy).mp fun z hz ↦
      by linarith [hm z hz (mem_mixedIntPoints_univ_of_binary P hbin hz)]⟩,
    fun ⟨hy, hEq⟩ ↦ ⟨hy, mem_mixedIntPoints_univ_of_binary P hbin hy, fun z hz _ ↦
      by linarith [(hiff hy).mpr hEq z hz]⟩⟩
private lemma mixedIntInducibleRegion_bridge (hbin : P.HasBinaryLowerDomain)
    (B : Bilevel.MixedIntBilevelProgram (Fin nC ⊕ Fin nD) (Fin nY) (Fin m) Unit)
    (φ : (Fin nY → ℝ) → ℝ) (hlower : B.base.lowerObj = fun _ y ↦ -φ y)
    (huc : B.base.upperCon = fun r x _ ↦ P.a r - (P.A *ᵥ x) r)
    (hlc : B.base.lowerCon = fun _ x y ↦ @ite ℝ (y ∈ P.Y x) (Classical.propDecidable _) 0 1)
    (huInt : B.upperInt = intCoordSet nC nD) (hlInt : B.lowerInt = Set.univ) :
    Bilevel.mixedIntInducibleRegion B =
      {p | p.1 ∈ P.feasUpper ∧ p.2 ∈ {y ∈ P.Y p.1 | φ y = sSup (φ '' P.Y p.1)}} := by
  ext ⟨x, y⟩; rw [Bilevel.mem_mixedIntInducibleRegion_iff,
    Bilevel.BilevelProgram.mem_constraintSet_iff]
  change ((∀ r, B.base.upperCon r x y ≤ 0) ∧ (∀ q, B.base.lowerCon q x y ≤ 0)) ∧
    x ∈ mixedIntPoints B.upperInt ∧ y ∈ Bilevel.mixedIntReactionSet B x ↔ _
  rw [P.mixedIntReactionSet_bridge hbin B φ hlower hlc hlInt x, huc, hlc, huInt]
  simp only [Set.mem_ofPred_eq, mem_feasUpper_iff, mem_ite_lowerFeasibleSet_iff,
    mem_mixedIntPoints_iff, mem_intCoordSet_iff, sub_nonpos]
  exact ⟨fun ⟨⟨hA, _⟩, hxint, hy⟩ ↦ ⟨⟨hA, fun j ↦ hxint (Sum.inr j) ⟨j, rfl⟩⟩, hy⟩,
    fun ⟨⟨hA, hxint⟩, hy⟩ ↦ ⟨⟨hA, hy.1⟩, fun i ⟨j, hij⟩ ↦ hij ▸ hxint j, hy⟩⟩
theorem mixedIntReactionSet_toNominalBilevelProgram (hbin : P.HasBinaryLowerDomain)
    (x : (Fin nC ⊕ Fin nD) → ℝ) :
    Bilevel.mixedIntReactionSet P.toNominalBilevelProgram x = P.nominalLowerOptSet x :=
  P.mixedIntReactionSet_bridge hbin _ _ rfl rfl rfl x
theorem mixedIntInducibleRegion_toNominalBilevelProgram (hbin : P.HasBinaryLowerDomain) :
    Bilevel.mixedIntInducibleRegion P.toNominalBilevelProgram = P.nominalFeasibleSet :=
  P.mixedIntInducibleRegion_bridge hbin _ _ rfl rfl rfl rfl rfl
theorem isMixedIntOptimisticOptimum_toNominalBilevelProgram_iff (hbin : P.HasBinaryLowerDomain)
    (z : ((Fin nC ⊕ Fin nD) → ℝ) × (Fin nY → ℝ)) :
    Bilevel.IsMixedIntOptimisticOptimum P.toNominalBilevelProgram z ↔ z ∈ P.nominalFeasibleSet ∧
      IsMinOn (fun p ↦ P.c ⬝ᵥ p.1 + P.f ⬝ᵥ p.2) P.nominalFeasibleSet z := by
  rw [Bilevel.isMixedIntOptimisticOptimum_iff,
    P.mixedIntInducibleRegion_toNominalBilevelProgram hbin]; rfl
theorem mixedIntReactionSet_toLiteralRobBilevelProgram (hbin : P.HasBinaryLowerDomain)
    (Γ : ℕ) (x : (Fin nC ⊕ Fin nD) → ℝ) :
    Bilevel.mixedIntReactionSet (P.toLiteralRobBilevelProgram Γ) x = P.robustLowerOptSet Γ x := by
  rw [P.mixedIntReactionSet_bridge hbin _ (robustLowerObj P.f P.Δf Γ) rfl rfl rfl x]
  ext y; rw [mem_robustLowerOptSet_iff, robustLowerVal_def]; rfl
theorem mixedIntInducibleRegion_toLiteralRobBilevelProgram (hbin : P.HasBinaryLowerDomain) (Γ : ℕ) :
    Bilevel.mixedIntInducibleRegion (P.toLiteralRobBilevelProgram Γ) =
      P.literalRobFeasibleSet Γ := by
  rw [P.mixedIntInducibleRegion_bridge hbin _ (robustLowerObj P.f P.Δf Γ) rfl rfl rfl rfl rfl]
  ext ⟨x, y⟩; rw [mem_literalRobFeasibleSet_iff, mem_robustLowerOptSet_iff, robustLowerVal_def]; rfl
theorem isMixedIntOptimisticOptimum_toLiteralRobBilevelProgram_iff
    (hbin : P.HasBinaryLowerDomain) (Γ : ℕ) (z : ((Fin nC ⊕ Fin nD) → ℝ) × (Fin nY → ℝ)) :
    Bilevel.IsMixedIntOptimisticOptimum (P.toLiteralRobBilevelProgram Γ) z ↔
      z ∈ P.literalRobFeasibleSet Γ ∧
        IsMinOn (fun p ↦ P.c ⬝ᵥ p.1 + P.f ⬝ᵥ p.2) (P.literalRobFeasibleSet Γ) z := by
  rw [Bilevel.isMixedIntOptimisticOptimum_iff,
    P.mixedIntInducibleRegion_toLiteralRobBilevelProgram hbin Γ]; rfl
private lemma sInf_eq_sInf_of_sub_dom {S₁ S₂ : Set ℝ} (hsub : S₁ ⊆ S₂)
    (hdom : ∀ r ∈ S₂, ∃ s ∈ S₁, s ≤ r) : sInf S₁ = sInf S₂ := by
  by_cases hne1 : S₁.Nonempty
  · by_cases hbdd1 : BddBelow S₁
    · obtain ⟨b, hb⟩ := hbdd1
      exact le_antisymm (le_csInf (hne1.mono hsub) fun r hr ↦
          let ⟨s, hs, hsr⟩ := hdom r hr; (csInf_le ⟨b, hb⟩ hs).trans hsr)
        (csInf_le_csInf ⟨b, fun r hr ↦ let ⟨s, hs, hsr⟩ := hdom r hr; (hb hs).trans hsr⟩ hne1 hsub)
    · rw [Real.sInf_of_not_bddBelow hbdd1, Real.sInf_of_not_bddBelow fun h ↦ hbdd1 (h.mono hsub)]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne1, Set.not_nonempty_iff_eq_empty.mp
      fun ⟨r, hr⟩ ↦ hne1 (let ⟨s, hs, _⟩ := hdom r hr; ⟨s, hs⟩)]
theorem sInf_toRobustBilevelProgram_eq_robOptVal (Γ : ℕ)
    (hbin : P.HasBinaryLowerDomain) (hne : P.HasNonemptyLowerLevel) :
    sInf ((fun z : ((Fin nC ⊕ Fin nD) → ℝ) × (Fin nY → ℝ) ↦
        (P.toRobustBilevelProgram Γ).base.upperObj z.1 z.2) ''
      Bilevel.mixedIntInducibleRegion (P.toRobustBilevelProgram Γ)) = P.robOptVal Γ := by
  have hreg : Bilevel.mixedIntInducibleRegion (P.toRobustBilevelProgram Γ) =
      P.literalRobFeasibleSet Γ := by
    rw [P.mixedIntInducibleRegion_bridge hbin _ (robustLowerObj P.f P.Δf Γ) rfl rfl rfl rfl rfl]
    ext ⟨x, y⟩; rw [mem_literalRobFeasibleSet_iff, mem_robustLowerOptSet_iff,
      robustLowerVal_def]; rfl
  rw [robOptVal_def]; refine sInf_eq_sInf_of_sub_dom (fun _ ⟨⟨x, y⟩, hz, hEq⟩ ↦ ?_)
    (fun _ ⟨⟨x, η⟩, hmem, hEq⟩ ↦ ?_)
  · rw [hreg, mem_literalRobFeasibleSet_iff, mem_robustLowerOptSet_iff] at hz
    exact ⟨(x, P.robustLowerVal Γ x), (mem_epiFeasibleSet_iff P).mpr ⟨hz.1, le_rfl⟩,
      by dsimp [toRobustBilevelProgram] at hEq; rw [← hEq, hz.2.2]⟩
  · rcases (mem_epiFeasibleSet_iff P).mp hmem with ⟨hx, hη⟩
    obtain ⟨y, hy⟩ :=
      P.robustLowerOptSet_nonempty hbin Γ ((hasNonemptyLowerLevel_iff P).mp hne x hx)
    exact ⟨P.c ⬝ᵥ x + P.robustLowerVal Γ x, ⟨(x, y), hreg ▸ (mem_literalRobFeasibleSet_iff P).mpr
      ⟨hx, hy⟩, by dsimp [toRobustBilevelProgram]; rw [((mem_robustLowerOptSet_iff P).mp hy).2]⟩,
      hEq ▸ add_le_add_right hη _⟩
end BilevelBridge

end GammaRobustMinMaxProblem

/-! ### 5. Counterexample separating the literal and epigraph $\Gamma$-robust objectives -/

section EpigraphLiteralGap

/-- Concrete `GammaRobustMinMaxProblem 0 1 2 2` instance separating `robOptVal 1 = 1` from
`literalRobOptVal 1 = 2`. -/
noncomputable def epigraphLiteralGapProblem : GammaRobustMinMaxProblem 0 1 2 2 where
  c := 0; f := ![3, 2]; Δf := ![2, 1 / 2]
  A := Matrix.of fun r _ ↦ if r = 0 then 1 else -1; a := ![0, -1]
  Y := fun x ↦ if x (Sum.inr 0) = 0 then {![1, 0]} else {![0, 1]}
theorem hasBinaryLowerDomain_epigraphLiteralGapProblem :
    epigraphLiteralGapProblem.HasBinaryLowerDomain :=
  (GammaRobustMinMaxProblem.hasBinaryLowerDomain_iff _).mpr fun _ y hy ↦ by
    dsimp [epigraphLiteralGapProblem] at hy; split_ifs at hy <;> rcases Set.mem_singleton_iff.mp hy
      with rfl <;> exact fun i ↦ by fin_cases i <;> simp [isBinary_iff]
theorem dev_pos_epigraphLiteralGapProblem : ∀ i : Fin 2, 0 < epigraphLiteralGapProblem.Δf i :=
  fun i ↦ by fin_cases i <;> norm_num [epigraphLiteralGapProblem]
theorem hasNonnegDev_epigraphLiteralGapProblem : epigraphLiteralGapProblem.HasNonnegDev :=
  (GammaRobustMinMaxProblem.hasNonnegDev_iff _).mpr fun i ↦ (dev_pos_epigraphLiteralGapProblem i).le
theorem feasUpper_epigraphLiteralGapProblem :
    epigraphLiteralGapProblem.feasUpper = {Sum.elim Fin.elim0 ![0], Sum.elim Fin.elim0 ![1]} := by
  ext x; rw [epigraphLiteralGapProblem.mem_feasUpper_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hA, hz⟩ ↦ ?_,
    fun h ↦ by rcases h with rfl | rfl <;> [exact ⟨fun r ↦ by fin_cases r <;>
    norm_num [epigraphLiteralGapProblem, Matrix.mulVec, dotProduct], fun _ ↦ ⟨0, by simp⟩⟩;
    exact ⟨fun r ↦ by fin_cases r <;> norm_num [epigraphLiteralGapProblem, Matrix.mulVec,
      dotProduct], fun _ ↦ ⟨1, by simp⟩⟩]⟩
  obtain ⟨z, hz0⟩ := hz 0; have h0 := hA 0; have h1 := hA 1
  simp only [epigraphLiteralGapProblem, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Finset.univ_eq_empty, Finset.sum_empty, Fintype.sum_unique, Matrix.of_apply,
    Matrix.cons_val_one, Matrix.cons_val_zero, zero_add] at h0 h1; norm_num at h0 h1
  have : (0 : ℤ) ≤ z ∧ z ≤ 1 := ⟨(Int.cast_le (R := ℝ)).mp (by simpa [hz0] using h0),
    (Int.cast_le (R := ℝ)).mp (by simpa [hz0] using h1)⟩
  rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;> [left; right] <;>
    exact funext fun k ↦ match k with
      | Sum.inl i => i.elim0 | Sum.inr j => by fin_cases j; simp [← hz0]
theorem hasNonemptyLowerLevel_epigraphLiteralGapProblem :
    epigraphLiteralGapProblem.HasNonemptyLowerLevel :=
  (GammaRobustMinMaxProblem.hasNonemptyLowerLevel_iff _).mpr fun _ _ ↦ by
    dsimp [epigraphLiteralGapProblem]; split_ifs <;> exact Set.singleton_nonempty _
theorem hasCompactJointFeasible_epigraphLiteralGapProblem :
    epigraphLiteralGapProblem.HasCompactJointFeasible := by
  have hjoint : epigraphLiteralGapProblem.jointFeasibleSet =
      {(Sum.elim Fin.elim0 ![0], ![1, 0]), (Sum.elim Fin.elim0 ![1], ![0, 1])} := by
    ext ⟨x, y⟩; simp only [epigraphLiteralGapProblem.mem_jointFeasibleSet_iff,
      feasUpper_epigraphLiteralGapProblem, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    exact ⟨by rintro ⟨rfl | rfl, hy⟩ <;> [left; right] <;> exact ⟨rfl, by simpa
        [epigraphLiteralGapProblem] using hy⟩, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      [exact ⟨Or.inl rfl, by simp [epigraphLiteralGapProblem]⟩;
       exact ⟨Or.inr rfl, by simp [epigraphLiteralGapProblem]⟩]⟩
  exact (GammaRobustMinMaxProblem.hasCompactJointFeasible_iff _).mpr
    ⟨⟨_, hjoint ▸ Set.mem_insert _ _⟩, hjoint ▸ (isCompact_singleton.insert _)⟩
theorem hasBoundedIntLowerLinking_epigraphLiteralGapProblem :
    epigraphLiteralGapProblem.HasBoundedIntLowerLinking (intCoordSet 0 1) :=
  epigraphLiteralGapProblem.hasBoundedIntLowerLinking_of_compact_intCoords Set.Subset.rfl
    ((dependsOnlyOn_iff _ _).mpr fun _ _ ha ↦ by simp only [epigraphLiteralGapProblem,
      ha (Sum.inr 0) (inr_mem_intCoordSet 0 1 0)])
    (epigraphLiteralGapProblem.isCompact_feasUpper_of_compactJoint
      hasNonemptyLowerLevel_epigraphLiteralGapProblem
      hasCompactJointFeasible_epigraphLiteralGapProblem)
private lemma discreteBudgetMax_one_fin2 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    discreteBudgetMax 1 ![a, b] = max a b := by
  refine le_antisymm (discreteBudgetMax_le_iff.mpr fun S hS ↦ ?_) (max_le
    (by simpa using sum_le_discreteBudgetMax (Γ := 1) (w := ![a, b]) (S := {0}) (by simp))
    (by simpa using sum_le_discreteBudgetMax (Γ := 1) (w := ![a, b]) (S := {1}) (by simp)))
  rcases Finset.card_le_one_iff_subset_singleton.mp hS with ⟨i, hi⟩
  refine ((Finset.sum_le_sum_of_subset_of_nonneg hi fun j _ _ ↦ by
    fin_cases j <;> assumption).trans_eq (Finset.sum_singleton _ _)).trans ?_
  fin_cases i <;> [exact le_max_left a b; exact le_max_right a b]
theorem robustLowerVal_epigraphLiteralGapProblem_x0 :
    epigraphLiteralGapProblem.robustLowerVal 1 (Sum.elim Fin.elim0 ![0]) = 1 := by
  rw [epigraphLiteralGapProblem.robustLowerVal_def, show epigraphLiteralGapProblem.Y
      (Sum.elim Fin.elim0 ![0]) = {![1, 0]} by simp [epigraphLiteralGapProblem],
    Set.image_singleton, csSup_singleton, robustLowerObj_apply,
    show epigraphLiteralGapProblem.f ⬝ᵥ ![1, 0] = 3 by simp [epigraphLiteralGapProblem, dotProduct],
    show (fun i ↦ epigraphLiteralGapProblem.Δf i * (![1, 0] : Fin 2 → ℝ) i) = ![2, 0] by
      ext i; fin_cases i <;> norm_num [epigraphLiteralGapProblem],
    discreteBudgetMax_one_fin2 (by norm_num) (by norm_num)]; norm_num
theorem robustLowerVal_epigraphLiteralGapProblem_x1 :
    epigraphLiteralGapProblem.robustLowerVal 1 (Sum.elim Fin.elim0 ![1]) = 3 / 2 := by
  rw [epigraphLiteralGapProblem.robustLowerVal_def, show epigraphLiteralGapProblem.Y
      (Sum.elim Fin.elim0 ![1]) = {![0, 1]} by simp [epigraphLiteralGapProblem],
    Set.image_singleton, csSup_singleton, robustLowerObj_apply,
    show epigraphLiteralGapProblem.f ⬝ᵥ ![0, 1] = 2 by simp [epigraphLiteralGapProblem, dotProduct],
    show (fun i ↦ epigraphLiteralGapProblem.Δf i * (![0, 1] : Fin 2 → ℝ) i) = ![0, 1 / 2] by
      ext i; fin_cases i <;> norm_num [epigraphLiteralGapProblem],
    discreteBudgetMax_one_fin2 (by norm_num) (by norm_num)]; norm_num
theorem robOptVal_epigraphLiteralGapProblem : epigraphLiteralGapProblem.robOptVal 1 = 1 := by
  let x₀ : (Fin 0 ⊕ Fin 1) → ℝ := Sum.elim Fin.elim0 ![0]
  have hc : epigraphLiteralGapProblem.c = 0 := rfl
  have hmin : IsMinOn (fun p ↦ epigraphLiteralGapProblem.c ⬝ᵥ p.1 + p.2)
      (epigraphLiteralGapProblem.epiFeasibleSet 1) (x₀, 1) := fun ⟨x, η⟩ h ↦ by
    rcases (epigraphLiteralGapProblem.mem_epiFeasibleSet_iff).mp h with ⟨hx, hη⟩
    rw [feasUpper_epigraphLiteralGapProblem] at hx
    change epigraphLiteralGapProblem.c ⬝ᵥ x₀ + 1 ≤ epigraphLiteralGapProblem.c ⬝ᵥ x + η
    simp only [hc, zero_dotProduct, zero_add]
    rcases hx with rfl | rfl <;> linarith [robustLowerVal_epigraphLiteralGapProblem_x0,
      robustLowerVal_epigraphLiteralGapProblem_x1]
  rw [epigraphLiteralGapProblem.robOptVal_def,
    GammaRobustMinMaxProblem.sInf_eq_value_of_isMinOn_local hmin
      ((epigraphLiteralGapProblem.mem_epiFeasibleSet_iff).mpr ⟨feasUpper_epigraphLiteralGapProblem ▸
        Set.mem_insert _ _, robustLowerVal_epigraphLiteralGapProblem_x0.le⟩)]
  simp only [hc, zero_dotProduct, zero_add]
theorem literalRobOptVal_epigraphLiteralGapProblem :
    epigraphLiteralGapProblem.literalRobOptVal 1 = 2 := by
  let x₁ : (Fin 0 ⊕ Fin 1) → ℝ := Sum.elim Fin.elim0 ![1]
  have hc : epigraphLiteralGapProblem.c = 0 := rfl
  have hfy1 : epigraphLiteralGapProblem.f ⬝ᵥ ![0, 1] = 2 := by simp [epigraphLiteralGapProblem,
    dotProduct]
  have hmem : (x₁, ![0, 1]) ∈ epigraphLiteralGapProblem.literalRobFeasibleSet 1 :=
    (epigraphLiteralGapProblem.mem_literalRobFeasibleSet_iff).mpr
      ⟨feasUpper_epigraphLiteralGapProblem ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _),
        (epigraphLiteralGapProblem.mem_robustLowerOptSet_iff).mpr ⟨by simp
          [epigraphLiteralGapProblem, x₁], by rw [epigraphLiteralGapProblem.robustLowerVal_def,
            show epigraphLiteralGapProblem.Y x₁ = {![0, 1]} by simp [epigraphLiteralGapProblem, x₁],
            Set.image_singleton, csSup_singleton]⟩⟩
  have hmin : IsMinOn (fun p ↦ epigraphLiteralGapProblem.c ⬝ᵥ p.1 + epigraphLiteralGapProblem.f ⬝ᵥ
      p.2) (epigraphLiteralGapProblem.literalRobFeasibleSet 1) (x₁, ![0, 1]) := fun ⟨x, y⟩ h ↦ by
    rcases (epigraphLiteralGapProblem.mem_literalRobFeasibleSet_iff).mp h with ⟨hx, hy⟩
    rw [feasUpper_epigraphLiteralGapProblem] at hx
    have hyY := ((epigraphLiteralGapProblem.mem_robustLowerOptSet_iff).mp hy).1
    change epigraphLiteralGapProblem.c ⬝ᵥ x₁ + epigraphLiteralGapProblem.f ⬝ᵥ ![0, 1] ≤
      epigraphLiteralGapProblem.c ⬝ᵥ x + epigraphLiteralGapProblem.f ⬝ᵥ y
    simp only [hc, zero_dotProduct, zero_add, hfy1]
    rcases hx with rfl | rfl
    · obtain rfl : y = ![1, 0] := Set.mem_singleton_iff.mp
        (by simpa [epigraphLiteralGapProblem] using hyY)
      linarith [show epigraphLiteralGapProblem.f ⬝ᵥ ![1, 0] = 3 by
        simp [epigraphLiteralGapProblem, dotProduct]]
    · obtain rfl : y = ![0, 1] := Set.mem_singleton_iff.mp
        (by simpa [epigraphLiteralGapProblem, x₁] using hyY)
      linarith
  rw [epigraphLiteralGapProblem.literalRobOptVal_def,
    GammaRobustMinMaxProblem.sInf_eq_value_of_isMinOn_local hmin hmem]
  simp only [hc, zero_dotProduct, zero_add, hfy1]
theorem exists_literal_robMinMax_ne_epigraph :
    ∃ (P : GammaRobustMinMaxProblem 0 1 2 2) (Γ : ℕ) (I : Set (Fin 0 ⊕ Fin 1)),
      P.HasBinaryLowerDomain ∧ P.HasNonnegDev ∧ (∀ i, 0 < P.Δf i) ∧ (1 ≤ Γ ∧ Γ ≤ 2) ∧
      P.HasNonemptyLowerLevel ∧ P.HasCompactJointFeasible ∧ P.HasBoundedIntLowerLinking I ∧
      P.robOptVal Γ = 1 ∧ P.literalRobOptVal Γ = 2 ∧ P.robOptVal Γ ≠ P.literalRobOptVal Γ :=
  ⟨epigraphLiteralGapProblem, 1, intCoordSet 0 1, hasBinaryLowerDomain_epigraphLiteralGapProblem,
    hasNonnegDev_epigraphLiteralGapProblem, dev_pos_epigraphLiteralGapProblem, ⟨le_rfl,
      by norm_num⟩,
    hasNonemptyLowerLevel_epigraphLiteralGapProblem,
      hasCompactJointFeasible_epigraphLiteralGapProblem,
    hasBoundedIntLowerLinking_epigraphLiteralGapProblem, robOptVal_epigraphLiteralGapProblem,
    literalRobOptVal_epigraphLiteralGapProblem, by rw [robOptVal_epigraphLiteralGapProblem,
      literalRobOptVal_epigraphLiteralGapProblem]; norm_num⟩
theorem not_literalRobOptVal_eq_robOptVal :
    ¬ (∀ (P : GammaRobustMinMaxProblem 0 1 2 2) (Γ : ℕ), P.robOptVal Γ = P.literalRobOptVal Γ) :=
  fun h ↦ exists_literal_robMinMax_ne_epigraph.elim fun P ⟨Γ, _, rest⟩ ↦
    rest.2.2.2.2.2.2.2.2.2 (h P Γ)
end EpigraphLiteralGap

/-! ### 6. Non-degenerate mixed continuous-integer witness -/

section MixedContIntWitness

/-- Concrete mixed continuous-integer `GammaRobustMinMaxProblem 1 2 3 7` witness with
fractional optimal continuous coordinate `x_C = 1 / 2`. -/
noncomputable def mixedContIntWitnessProblem : GammaRobustMinMaxProblem 1 2 3 7 where
  c := Sum.elim ![1] ![0, 0]; f := ![6, 4, 3]; Δf := ![3, 1, 0]
  A := Matrix.of fun r ↦ match r with
    | 0 => Sum.elim ![0] ![1, 0] | 1 => Sum.elim ![0] ![-1, 0]
    | 2 => Sum.elim ![0] ![0, 1] | 3 => Sum.elim ![0] ![0, -1]
    | 4 => Sum.elim ![0] ![-1, -1] | 5 => Sum.elim ![1] ![-1, -(1 / 2)]
    | 6 => Sum.elim ![-1] ![0, 0]
  a := ![0, -1, 0, -1, -1, 0, -2]
  Y := fun x ↦ {y | IsBinaryVec y ∧ y 0 + y 1 + y 2 ≤ 2 ∧
    y 0 ≤ 1 - x (Sum.inr 0) ∧ y 1 ≤ 1 - x (Sum.inr 1)}
private lemma mem_feasUpper_mixedContIntWitness_iff {x : (Fin 1 ⊕ Fin 2) → ℝ} :
    x ∈ mixedContIntWitnessProblem.feasUpper ↔
      (x (Sum.inr 0) = 0 ∧ x (Sum.inr 1) = 0 ∧ 0 ≤ x (Sum.inl 0) ∧ x (Sum.inl 0) ≤ 2) ∨
      (x (Sum.inr 0) = 1 ∧ x (Sum.inr 1) = 0 ∧ 1 ≤ x (Sum.inl 0) ∧ x (Sum.inl 0) ≤ 2) ∨
      (x (Sum.inr 0) = 0 ∧ x (Sum.inr 1) = 1 ∧ 1 / 2 ≤ x (Sum.inl 0) ∧ x (Sum.inl 0) ≤ 2) := by
  rw [mixedContIntWitnessProblem.mem_feasUpper_iff]; constructor
  · rintro ⟨hA, hz⟩; obtain ⟨z₀, hz₀⟩ := hz 0; obtain ⟨z₁, hz₁⟩ := hz 1
    have h0 := hA 0; have h1 := hA 1; have h2 := hA 2; have h3 := hA 3
    have h4 := hA 4; have h5 := hA 5; have h6 := hA 6
    simp only [mixedContIntWitnessProblem, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fin.sum_univ_one, Fin.sum_univ_two, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.isValue] at h0 h1 h2 h3 h4 h5 h6; norm_num at h0 h1 h2 h3 h4 h5 h6
    have : (0 : ℤ) ≤ z₀ ∧ z₀ ≤ 1 ∧ (0 : ℤ) ≤ z₁ ∧ z₁ ≤ 1 ∧ z₀ + z₁ ≤ 1 :=
      ⟨(Int.cast_le (R := ℝ)).mp (by simpa [hz₀] using h0), (Int.cast_le (R := ℝ)).mp
        (by simpa [hz₀] using h1), (Int.cast_le (R := ℝ)).mp (by simpa [hz₁] using h2),
       (Int.cast_le (R := ℝ)).mp (by simpa [hz₁] using h3), (Int.cast_le (R := ℝ)).mp (by
        push_cast; linarith)⟩
    rcases (by omega : (z₀ = 0 ∧ z₁ = 0) ∨ (z₀ = 1 ∧ z₁ = 0) ∨ (z₀ = 0 ∧ z₁ = 1)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [left; (right; left); (right; right)] <;>
      · norm_num at hz₀ hz₁; exact ⟨hz₀.symm, hz₁.symm, by linarith, by linarith⟩
  · rintro (⟨hx0, hx1, hlo, hhi⟩ | ⟨hx0, hx1, hlo, hhi⟩ | ⟨hx0, hx1, hlo, hhi⟩) <;>
      refine ⟨fun ⟨r, _⟩ ↦ by interval_cases r <;> simp [mixedContIntWitnessProblem, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, hx0, hx1] <;> norm_num <;> linarith,
        fun j ↦ ?_⟩ <;> fin_cases j <;> [exact ⟨0, by simp [hx0]⟩; exact ⟨0, by simp [hx1]⟩;
          exact ⟨1, by simp [hx0]⟩; exact ⟨0, by simp [hx1]⟩;
          exact ⟨0, by simp [hx0]⟩; exact ⟨1, by simp [hx1]⟩]
private lemma witness_robObj_ge {y : Fin 3 → ℝ} (hy0 : 0 ≤ y 0) (hy1 : 0 ≤ y 1) {r : ℝ}
    (h0 : 3 * y 0 + r ≤ 6 * y 0 + 4 * y 1 + 3 * y 2)
    (h1 : y 1 + r ≤ 6 * y 0 + 4 * y 1 + 3 * y 2) :
    r ≤ robustLowerObj mixedContIntWitnessProblem.f mixedContIntWitnessProblem.Δf 1 y := by
  have hdev : discreteBudgetMax 1 (fun i ↦ mixedContIntWitnessProblem.Δf i * y i) ≤
      6 * y 0 + 4 * y 1 + 3 * y 2 - r := by
    rw [discreteBudgetMax_le_iff]; intro S hS
    rcases Finset.card_le_one_iff_subset_singleton.mp hS with ⟨i, hi⟩
    refine ((Finset.sum_le_sum_of_subset_of_nonneg hi fun j _ _ ↦ by
      fin_cases j <;> [exact mul_nonneg (by norm_num [mixedContIntWitnessProblem]) hy0;
        exact mul_nonneg (by norm_num [mixedContIntWitnessProblem]) hy1;
        norm_num [mixedContIntWitnessProblem]]).trans_eq (Finset.sum_singleton _ _)).trans ?_
    fin_cases i <;> simp [mixedContIntWitnessProblem] <;> linarith
  rw [robustLowerObj_apply, show mixedContIntWitnessProblem.f ⬝ᵥ y = 6 * y 0 + 4 * y 1 + 3 * y 2
    by simp [mixedContIntWitnessProblem, dotProduct, Fin.sum_univ_three]]; linarith
private lemma mixedContIntWitness_hasCompactJointFeasible
    (hbin : mixedContIntWitnessProblem.HasBinaryLowerDomain) :
    mixedContIntWitnessProblem.HasCompactJointFeasible := by
  let xStar : (Fin 1 ⊕ Fin 2) → ℝ := Sum.elim ![1 / 2] ![0, 1]
  have hsub : mixedContIntWitnessProblem.jointFeasibleSet ⊆ (Set.pi Set.univ fun _ ↦
      Set.Icc (0 : ℝ) 2) ×ˢ (Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1) := fun ⟨x, y⟩ hm ↦ by
    rcases mixedContIntWitnessProblem.mem_jointFeasibleSet_iff.mp hm with ⟨hx, hy⟩
    refine ⟨fun k _ ↦ ?_, fun i _ ↦ ?_⟩
    · rcases k with i | j
      · rw [Subsingleton.elim i 0]; rcases mem_feasUpper_mixedContIntWitness_iff.mp hx with
          ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩ <;> exact ⟨by linarith, h2⟩
      · fin_cases j <;> simp only [Set.mem_Icc, Fin.zero_eta, Fin.mk_one] <;>
          rcases mem_feasUpper_mixedContIntWitness_iff.mp hx with
            ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩ <;> constructor <;> linarith
    · rcases (isBinary_iff (y i)).mp ((GammaRobustMinMaxProblem.hasBinaryLowerDomain_iff _).mp
        hbin x y hy i) with h | h <;> simp [h]
  have hEq : mixedContIntWitnessProblem.jointFeasibleSet = (Prod.fst ⁻¹'
      mixedContIntWitnessProblem.feasUpper) ∩ (⋂ i : Fin 3, ((fun p : ((Fin 1 ⊕ Fin 2) → ℝ) ×
        (Fin 3 → ℝ) ↦ p.2 i) ⁻¹' {0} ∪ (fun p ↦ p.2 i) ⁻¹' {1})) ∩
      {p | p.2 0 + p.2 1 + p.2 2 ≤ 2} ∩ {p | p.2 0 ≤ 1 - p.1 (Sum.inr 0)} ∩
      {p | p.2 1 ≤ 1 - p.1 (Sum.inr 1)} := by
    ext ⟨x, y⟩; simp [GammaRobustMinMaxProblem.mem_jointFeasibleSet_iff,
      mixedContIntWitnessProblem, isBinaryVec_iff, isBinary_iff, and_assoc]
  exact (GammaRobustMinMaxProblem.hasCompactJointFeasible_iff _).mpr ⟨⟨(xStar, 0),
    mixedContIntWitnessProblem.mem_jointFeasibleSet_iff.mpr
      ⟨mem_feasUpper_mixedContIntWitness_iff.mpr (Or.inr (Or.inr ⟨by simp [xStar], by simp [xStar],
        by norm_num [xStar], by norm_num [xStar]⟩)), fun _ ↦ isBinary_zero, by norm_num,
        by simp [xStar], by simp [xStar]⟩⟩, ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)).of_isClosed_subset (hEq ▸
      ((((mixedContIntWitnessProblem.isClosed_feasUpper.preimage continuous_fst).inter
        (isClosed_iInter fun _ ↦ (isClosed_singleton.preimage (by fun_prop)).union
          (isClosed_singleton.preimage (by fun_prop)))).inter (isClosed_le (by fun_prop)
          continuous_const)).inter (isClosed_le (by fun_prop) (by fun_prop))).inter
        (isClosed_le (by fun_prop) (by fun_prop))) hsub⟩
theorem mixedContIntWitness_spec :
    let P := mixedContIntWitnessProblem
    let xStar : (Fin 1 ⊕ Fin 2) → ℝ := Sum.elim ![1 / 2] ![0, 1]
    P.HasBinaryLowerDomain ∧ P.HasNonnegDev ∧ P.HasNonemptyLowerLevel ∧
    P.HasCompactJointFeasible ∧ P.HasBoundedIntLowerLinking (intCoordSet 1 2) ∧
    P.robOptVal 1 = 13 / 2 ∧ xStar ∈ P.feasUpper ∧
    (xStar, P.robustLowerVal 1 xStar) ∈ P.epiFeasibleSet 1 ∧
    IsMinOn (fun p ↦ P.c ⬝ᵥ p.1 + p.2) (P.epiFeasibleSet 1) (xStar, P.robustLowerVal 1 xStar) ∧
    P.c ⬝ᵥ xStar + P.robustLowerVal 1 xStar = 13 / 2 ∧ xStar (Sum.inl 0) = 1 / 2 := by
  let P := mixedContIntWitnessProblem
  let xStar : (Fin 1 ⊕ Fin 2) → ℝ := Sum.elim ![1 / 2] ![0, 1]
  have hbin : P.HasBinaryLowerDomain :=
    (GammaRobustMinMaxProblem.hasBinaryLowerDomain_iff _).mpr fun _ _ hy ↦ hy.1
  have hdev : P.HasNonnegDev := (GammaRobustMinMaxProblem.hasNonnegDev_iff _).mpr
    fun i ↦ by fin_cases i <;> norm_num [P, mixedContIntWitnessProblem]
  have hne : P.HasNonemptyLowerLevel := (GammaRobustMinMaxProblem.hasNonemptyLowerLevel_iff _).mpr
    fun x hx ↦ by rcases mem_feasUpper_mixedContIntWitness_iff.mp hx with ⟨_, _⟩ | ⟨_, _⟩ |
      ⟨_, _⟩ <;> exact ⟨0, fun _ ↦ isBinary_zero, by norm_num, by simp; linarith, by simp; linarith⟩
  have hxStar : xStar ∈ P.feasUpper := mem_feasUpper_mixedContIntWitness_iff.mpr
    (Or.inr (Or.inr ⟨by simp [xStar], by simp [xStar], by norm_num [xStar], by norm_num [xStar]⟩))
  have hcomp := mixedContIntWitness_hasCompactJointFeasible hbin
  have hlink : P.HasBoundedIntLowerLinking (intCoordSet 1 2) :=
    P.hasBoundedIntLowerLinking_of_compact_intCoords Set.Subset.rfl ((dependsOnlyOn_iff _ _).mpr
      fun _ _ ha ↦ by simp only [P, mixedContIntWitnessProblem, ha (Sum.inr 0)
        (inr_mem_intCoordSet 1 2 0), ha (Sum.inr 1) (inr_mem_intCoordSet 1 2 1)])
      (P.isCompact_feasUpper_of_compactJoint hne hcomp)
  have hval_xStar : P.robustLowerVal 1 xStar = 6 := by
    refine le_antisymm (P.robustLowerVal_le_of_forall
        ((GammaRobustMinMaxProblem.hasNonemptyLowerLevel_iff _).mp hne xStar hxStar) fun y hy ↦
        ?_) ((witness_robObj_ge (y := ![1, 0, 1]) (by norm_num) (by norm_num) (r := 6) (by norm_num)
      (by norm_num)).trans (P.robustLowerObj_le_robustLowerVal hbin ⟨fun i ↦ by fin_cases i <;>
        simp [isBinary_iff], by norm_num, by simp [xStar], by simp [xStar]⟩))
    rcases hy with ⟨hyb, _, _, hy1_le⟩
    have hy1_ge : 0 ≤ y 1 := by rcases (isBinary_iff (y 1)).mp (hyb 1) with h | h <;> linarith
    have hy1_eq : y 1 = 0 := by have hx1 : xStar (Sum.inr 1) = 1 := (by simp [xStar]); linarith
    have hy2_le : y 2 ≤ 1 := by rcases (isBinary_iff (y 2)).mp (hyb 2) with h | h <;> linarith
    rw [robustLowerObj_apply, show P.f ⬝ᵥ y = 6 * y 0 + 3 * y 2 by
      simp [P, mixedContIntWitnessProblem, dotProduct, Fin.sum_univ_three, hy1_eq]]
    rcases (isBinary_iff (y 0)).mp (hyb 0) with hy0 | hy0
    · linarith [discreteBudgetMax_nonneg 1 (fun i ↦ P.Δf i * y i)]
    · have hdev3 : 3 ≤ discreteBudgetMax 1 (fun i ↦ P.Δf i * y i) := le_trans (by
        simp [P, mixedContIntWitnessProblem, hy0]) (sum_le_discreteBudgetMax (Γ := 1)
          (w := fun i ↦ P.Δf i * y i) (S := {0}) (by simp)); linarith
  have hc_dot : ∀ x : (Fin 1 ⊕ Fin 2) → ℝ, P.c ⬝ᵥ x = x (Sum.inl 0) :=
    fun x ↦ by simp [P, mixedContIntWitnessProblem, dotProduct, Fintype.sum_sum_type]
  have hlower_all : ∀ x ∈ P.feasUpper, 13 / 2 ≤ P.c ⬝ᵥ x + P.robustLowerVal 1 x := fun x hx ↦ by
    rw [hc_dot]
    have hlow : ∀ (y : Fin 3 → ℝ) (r : ℝ), r ≤ robustLowerObj P.f P.Δf 1 y →
        (∀ i, IsBinary (y i)) → y 0 + y 1 + y 2 ≤ 2 → y 0 ≤ 1 - x (Sum.inr 0) →
        y 1 ≤ 1 - x (Sum.inr 1) → r ≤ P.robustLowerVal 1 x := fun y r hr hb hs h0 h1 ↦
      hr.trans (P.robustLowerObj_le_robustLowerVal hbin ⟨hb, hs, h0, h1⟩)
    rcases mem_feasUpper_mixedContIntWitness_iff.mp hx with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
    · linarith [hlow ![1, 1, 0] 7 (witness_robObj_ge (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)) (fun i ↦ by fin_cases i <;> simp [isBinary_iff]) (by norm_num)
        (by norm_num; linarith) (by norm_num; linarith)]
    · linarith [hlow ![0, 1, 1] 6 (witness_robObj_ge (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)) (fun i ↦ by fin_cases i <;> simp [isBinary_iff]) (by norm_num)
        (by norm_num; linarith) (by norm_num; linarith)]
    · linarith [hlow ![1, 0, 1] 6 (witness_robObj_ge (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)) (fun i ↦ by fin_cases i <;> simp [isBinary_iff]) (by norm_num)
        (by norm_num; linarith) (by norm_num; linarith)]
  have hobj : P.c ⬝ᵥ xStar + P.robustLowerVal 1 xStar = 13 / 2 := by
    rw [hc_dot, hval_xStar]; norm_num [xStar]
  have hminEpi : IsMinOn (fun p ↦ P.c ⬝ᵥ p.1 + p.2) (P.epiFeasibleSet 1)
      (xStar, P.robustLowerVal 1 xStar) := fun ⟨x, _⟩ hm ↦ by
    rcases P.mem_epiFeasibleSet_iff.mp hm with ⟨hx, hη⟩
    change P.c ⬝ᵥ xStar + P.robustLowerVal 1 xStar ≤ P.c ⬝ᵥ x + _; linarith [hlower_all x hx]
  exact ⟨hbin, hdev, hne, hcomp, hlink, by rw [P.robOptVal_def,
    GammaRobustMinMaxProblem.sInf_eq_value_of_isMinOn_local hminEpi
      (P.mem_epiFeasibleSet_iff.mpr ⟨hxStar, le_rfl⟩), hobj], hxStar,
    P.mem_epiFeasibleSet_iff.mpr ⟨hxStar, le_rfl⟩, hminEpi, hobj, rfl⟩
end MixedContIntWitness
end
end Papers.arxiv_2608_17876
