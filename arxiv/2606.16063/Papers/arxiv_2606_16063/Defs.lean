module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Sheshadri, "Contested Cluster
   Selectors: Local Ambiguity, Normal Forms, and Backtracking Cost in Random Constraint
   Satisfaction", arXiv:2606.16063, https://arxiv.org/abs/2606.16063. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Probability.Conditioning
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.MutualInformation
public import Mathlib.Data.Finset.Card
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Contested Cluster Selectors, Local Ambiguity, and Static Contestedness

Formalization of Sections 2.2, 3, 4, and 5.4 (`main.tex:105-216,288-310`) of Karthik Sheshadri,
*Contested Cluster Selectors: Local Ambiguity, Normal Forms, and Backtracking Cost in Random
Constraint Satisfaction* (`arXiv:2606.16063`).

## Main definitions

* `Papers.arxiv_2606_16063.solSet`, `IsBackbone`, `IsNonBackbone`: solution set `Sol(F)` and
  backbone / non-backbone status (`main.tex:107-111`).
* `Papers.arxiv_2606_16063.IsClusterFrozenSelector`: `(h₀, δ)` cluster-frozen selector
  (Definition 3.1, `main.tex:131-142`).
* `Papers.arxiv_2606_16063.IsLocallyUnreconstructableMI`, `IsLocallyUnreconstructableTV`:
  mutual-information and total-variation local ambiguity conditions (`main.tex:148-155`).
* `Papers.arxiv_2606_16063.IsLocallyContested`: `(ρ, ε)` local contestation relative to a local
  propagation process `M_r` taking values in `Option Bool` (Definition 3.2, `main.tex:164-174`).
* `Papers.arxiv_2606_16063.IsContestedClusterSelector`: `(h₀, δ, ρ, ε)` contested cluster
  selector (Definition 3.3, `main.tex:176-178`).
* `Papers.arxiv_2606_16063.DPLLTrace`, `meanChurn`, `conflictFreq`, `conflictIncidence`,
  `cwChurn`: instrumented DPLL trace statistics (`main.tex:188-206`).
* `Papers.arxiv_2606_16063.posOccurrences`, `negOccurrences`, `literalOccurrences`,
  `staticContestedness`: static degree–polarity contestedness score (`main.tex:208-215`).
* `Papers.arxiv_2606_16063.restrictCNF`: partial-assignment restriction for the CCS enumeration
  heuristic (`main.tex:292-310`).

## Main results

* `Papers.arxiv_2606_16063.mutualInfo_ge_of_isClusterFrozenSelector`:
  `I(σ_v; C | F) ≥ h₀ - δ` (`main.tex:138-141`).
* `Papers.arxiv_2606_16063.isNonBackbone_of_isClusterFrozenSelector`:
  every cluster-frozen selector with `h₀ > 0` supported on `Sol(F)` is non-backbone.
* `Papers.arxiv_2606_16063.localEstimator_le_half_add_half_tv`:
  total variation bounds every local estimator's accuracy (`main.tex:156`).
* `Papers.arxiv_2606_16063.exists_tv_zero_not_locallyContested` and
  `Papers.arxiv_2606_16063.exists_contestedClusterSelector_with_tv_one`:
  Remark 3.4 separation of local contestation from total variation (`main.tex:180-182`), together
  with joint non-vacuity of Definitions 3.1–3.3.
* `Papers.arxiv_2606_16063.staticContestedness_eq_min`:
  exact simplification of the static contestedness score to `min(p(v), q(v))`.
* `Papers.arxiv_2606_16063.ccsEnumeration_satisfiable_iff`:
  soundness and completeness of selector-set enumeration (`main.tex:292-310`).
-/

public section

namespace Papers.arxiv_2606_16063

open Cslib.Logic.PL
open Cslib.Probability.PMF
open scoped Cslib.Probability.PMF ENNReal

section Backbone

variable {V : Type*}

/-- The solution set `Sol(F) = {σ : V → Bool | σ ⊨ F}` of a CNF formula (`main.tex:109`). -/
def solSet (F : CNF V) : Set (V → Bool) :=
  {σ | F.eval σ = true}

@[simp]
theorem mem_solSet_iff {F : CNF V} {σ : V → Bool} :
    σ ∈ solSet F ↔ F.eval σ = true :=
  Iff.rfl

instance instDecidableMemSolSet (F : CNF V) (σ : V → Bool) : Decidable (σ ∈ solSet F) :=
  decidable_of_iff (F.eval σ = true) mem_solSet_iff.symm

/-- A CNF formula is satisfiable iff its solution set is nonempty. -/
theorem satisfiable_iff_solSet_nonempty {F : CNF V} :
    F.Satisfiable ↔ (solSet F).Nonempty :=
  Iff.rfl

/-- A variable `v` is a backbone variable of `F` if `σ v` is constant across all satisfying
assignments `σ ∈ Sol(F)` (`main.tex:111`). -/
def IsBackbone (F : CNF V) (v : V) : Prop :=
  ∀ σ₁ ∈ solSet F, ∀ σ₂ ∈ solSet F, σ₁ v = σ₂ v

/-- Characterization of `IsBackbone`. -/
theorem isBackbone_iff (F : CNF V) (v : V) :
    IsBackbone F v ↔ ∀ σ₁ ∈ solSet F, ∀ σ₂ ∈ solSet F, σ₁ v = σ₂ v :=
  Iff.rfl

/-- A variable `v` is non-backbone if it takes both Boolean values among satisfying assignments
(`main.tex:78,111`). -/
def IsNonBackbone (F : CNF V) (v : V) : Prop :=
  ∃ σ₁ ∈ solSet F, ∃ σ₂ ∈ solSet F, σ₁ v ≠ σ₂ v

/-- Characterization of `IsNonBackbone`. -/
theorem isNonBackbone_iff (F : CNF V) (v : V) :
    IsNonBackbone F v ↔ ∃ σ₁ ∈ solSet F, ∃ σ₂ ∈ solSet F, σ₁ v ≠ σ₂ v :=
  Iff.rfl

/-- Non-backbone status is the exact negation of backbone status. -/
theorem not_isBackbone_iff_isNonBackbone (F : CNF V) (v : V) :
    ¬ IsBackbone F v ↔ IsNonBackbone F v := by
  simp only [IsBackbone, IsNonBackbone, not_forall, exists_prop]

/-- For a satisfiable formula, a variable is backbone iff there is a single Boolean value forced
across all satisfying assignments. -/
theorem isBackbone_iff_exists_const {F : CNF V} (hsat : F.Satisfiable) (v : V) :
    IsBackbone F v ↔ ∃ b : Bool, ∀ σ ∈ solSet F, σ v = b := by
  constructor
  · intro h
    obtain ⟨σ₀, hσ₀⟩ := hsat
    exact ⟨σ₀ v, fun σ hσ ↦ h σ hσ σ₀ hσ₀⟩
  · rintro ⟨b, hb⟩ σ₁ h₁ σ₂ h₂
    rw [hb σ₁ h₁, hb σ₂ h₂]

/-- A variable is non-backbone iff there exist satisfying assignments setting it to `false` and
to `true`. -/
theorem isNonBackbone_iff_exists_false_true (F : CNF V) (v : V) :
    IsNonBackbone F v ↔
      (∃ σ₀ ∈ solSet F, σ₀ v = false) ∧ (∃ σ₁ ∈ solSet F, σ₁ v = true) := by
  constructor
  · rintro ⟨σ₁, h₁, σ₂, h₂, hne⟩
    cases hv₁ : σ₁ v <;> cases hv₂ : σ₂ v
    · exact absurd (hv₁.trans hv₂.symm) hne
    · exact ⟨⟨σ₁, h₁, hv₁⟩, ⟨σ₂, h₂, hv₂⟩⟩
    · exact ⟨⟨σ₂, h₂, hv₂⟩, ⟨σ₁, h₁, hv₁⟩⟩
    · exact absurd (hv₁.trans hv₂.symm) hne
  · rintro ⟨⟨σ₀, h₀, hv₀⟩, ⟨σ₁, h₁, hv₁⟩⟩
    exact ⟨σ₀, h₀, σ₁, h₁, by rw [hv₀, hv₁]; decide⟩

end Backbone

section ClusterSelectors

variable {Ω Cl V L : Type*}

/-- **Definition 3.1 (`main.tex:131-142`)**: Relative to a joint distribution `μ` of solution
cluster `cluster ω` and satisfying assignment `assign ω` (conditional on a fixed formula `F`), a
variable `v` is an `(h₀, δ)` *cluster-frozen selector* if `H(σ_v | F) ≥ h₀` and
`H(σ_v | F, C) ≤ δ`. -/
def IsClusterFrozenSelector [Finite Cl] (μ : PMF Ω) (cluster : Ω → Cl) (assign : Ω → V → Bool)
    (v : V) (h₀ δ : ℝ) : Prop :=
  h₀ ≤ entropy (μ.map fun ω ↦ assign ω v) ∧
  conditionalEntropy (μ.map fun ω ↦ (cluster ω, assign ω v)) ≤ δ

/-- Characterization of `IsClusterFrozenSelector`. -/
theorem isClusterFrozenSelector_iff [Finite Cl] (μ : PMF Ω) (cluster : Ω → Cl)
    (assign : Ω → V → Bool) (v : V) (h₀ δ : ℝ) :
    IsClusterFrozenSelector μ cluster assign v h₀ δ ↔
      h₀ ≤ entropy (μ.map fun ω ↦ assign ω v) ∧
      conditionalEntropy (μ.map fun ω ↦ (cluster ω, assign ω v)) ≤ δ :=
  Iff.rfl

/-- **Mutual-information bound (`main.tex:138-141`)**: Every `(h₀, δ)` cluster-frozen selector
satisfies `I(σ_v; C | F) ≥ h₀ - δ`. -/
theorem mutualInfo_ge_of_isClusterFrozenSelector [Finite Cl] {μ : PMF Ω}
    {cluster : Ω → Cl} {assign : Ω → V → Bool} {v : V} {h₀ δ : ℝ}
    (h : IsClusterFrozenSelector μ cluster assign v h₀ δ) :
    h₀ - δ ≤ mutualInfo (μ.map fun ω ↦ (cluster ω, assign ω v)) := by
  have hmi := mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy
    (μ.map fun ω ↦ (cluster ω, assign ω v))
  have hsnd : (μ.map fun ω ↦ (cluster ω, assign ω v)).map Prod.snd =
      μ.map fun ω ↦ assign ω v := by
    rw [PMF.map_comp]
    rfl
  rw [hsnd] at hmi
  linarith [h.1, h.2]

/-- A single Boolean variable carries at most `1` bit of cluster identity (`main.tex:144`). -/
theorem mutualInfo_selector_le_one [Finite Cl] (μ : PMF Ω)
    (cluster : Ω → Cl) (assign : Ω → V → Bool) (v : V) :
    mutualInfo (μ.map fun ω ↦ (cluster ω, assign ω v)) ≤ 1 := by
  have h1 := mutualInfo_le_entropy_map_snd (μ.map fun ω ↦ (cluster ω, assign ω v))
  have h2 := entropy_le_log_card ((μ.map fun ω ↦ (cluster ω, assign ω v)).map Prod.snd)
  have hcard : (Fintype.card Bool : ℝ) = 2 := by norm_num
  rw [hcard, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h2
  exact h1.trans h2

/-- Any cluster-frozen selector with strictly positive entropy threshold `h₀ > 0`, sampled from
satisfying assignments of `F`, is necessarily non-backbone (`main.tex:78,138`). -/
theorem isNonBackbone_of_isClusterFrozenSelector [Finite Cl] {F : CNF V} {μ : PMF Ω}
    {cluster : Ω → Cl} {assign : Ω → V → Bool} {v : V} {h₀ δ : ℝ}
    (hsupp : ∀ ω ∈ μ.support, assign ω ∈ solSet F)
    (hh₀ : 0 < h₀)
    (hsel : IsClusterFrozenSelector μ cluster assign v h₀ δ) :
    IsNonBackbone F v := by
  rw [← not_isBackbone_iff_isNonBackbone]
  intro hbb
  have hsub : (μ.map fun ω ↦ assign ω v).support.Subsingleton := by
    intro b₁ hb₁ b₂ hb₂
    obtain ⟨ω₁, hω₁, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hb₁
    obtain ⟨ω₂, hω₂, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hb₂
    exact hbb (assign ω₁) (hsupp ω₁ hω₁) (assign ω₂) (hsupp ω₂ hω₂)
  have hzero : entropy (μ.map fun ω ↦ assign ω v) = 0 :=
    entropy_eq_zero_of_subsingleton_support _ hsub
  linarith [hsel.1]

/-- Information-theoretic local ambiguity condition `I(σ_v; L_r(F, v) | F) ≤ ε`
(`main.tex:148-151`). -/
def IsLocallyUnreconstructableMI [Finite L] (μ : PMF Ω) (localView : Ω → L)
    (val : Ω → Bool) (ε : ℝ) : Prop :=
  mutualInfo (μ.map fun ω ↦ (localView ω, val ω)) ≤ ε

/-- Total-variation local ambiguity condition `TV(L(L_r | σ_v = 0), L(L_r | σ_v = 1)) ≤ ε`
(`main.tex:152-155`). -/
def IsLocallyUnreconstructableTV [Fintype L] (μ : PMF Ω) (localView : Ω → L)
    (val : Ω → Bool) (ε : ℝ) : Prop :=
  dist (conditionalSnd (μ.map fun ω ↦ (val ω, localView ω)) false)
    (conditionalSnd (μ.map fun ω ↦ (val ω, localView ω)) true) ≤ ε

/-- Characterization of `IsLocallyUnreconstructableTV`. -/
theorem isLocallyUnreconstructableTV_iff [Fintype L] (μ : PMF Ω) (localView : Ω → L)
    (val : Ω → Bool) (ε : ℝ) :
    IsLocallyUnreconstructableTV μ localView val ε ↔
      dist (conditionalSnd (μ.map fun ω ↦ (val ω, localView ω)) false)
        (conditionalSnd (μ.map fun ω ↦ (val ω, localView ω)) true) ≤ ε :=
  Iff.rfl

private theorem sum_filter_sub_le_dist [Fintype L] (p q : PMF L) (s : Finset L) :
    (∑ l ∈ s, ((q l).toReal - (p l).toReal)) ≤ dist p q := by
  classical
  have htot : ∑ l : L, ((q l).toReal - (p l).toReal) = 0 := by
    rw [Finset.sum_sub_distrib, sum_toReal, sum_toReal, sub_self]
  have hsplit : ∑ l ∈ s, ((q l).toReal - (p l).toReal) +
      ∑ l ∈ sᶜ, ((q l).toReal - (p l).toReal) = 0 := by
    rw [Finset.sum_add_sum_compl, htot]
  have hcompl : ∑ l ∈ s, ((q l).toReal - (p l).toReal) =
      ∑ l ∈ sᶜ, ((p l).toReal - (q l).toReal) := by
    have : ∑ l ∈ sᶜ, ((p l).toReal - (q l).toReal) =
        -(∑ l ∈ sᶜ, ((q l).toReal - (p l).toReal)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    linarith
  have h1 : ∑ l ∈ s, ((q l).toReal - (p l).toReal) ≤
      ∑ l ∈ s, |(p l).toReal - (q l).toReal| := by
    refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [abs_sub_comm]
    exact le_abs_self _
  have h2 : ∑ l ∈ sᶜ, ((p l).toReal - (q l).toReal) ≤
      ∑ l ∈ sᶜ, |(p l).toReal - (q l).toReal| :=
    Finset.sum_le_sum fun l _ ↦ le_abs_self _
  rw [dist_eq]
  have hsum : ∑ l ∈ s, |(p l).toReal - (q l).toReal| +
      ∑ l ∈ sᶜ, |(p l).toReal - (q l).toReal| =
      ∑ l : L, |(p l).toReal - (q l).toReal| :=
    Finset.sum_add_sum_compl s _
  linarith

/-- **Local estimator accuracy bound (`main.tex:156`)**: In the balanced binary setting
`P(σ_v = 0) = P(σ_v = 1) = 1/2`, every deterministic local estimator `est : L → Bool` satisfies
`P(est(L_r) = σ_v) ≤ 1/2 + TV(L(L_r | σ_v = 0), L(L_r | σ_v = 1)) / 2`. -/
theorem localEstimator_le_half_add_half_tv [Fintype L] {μ : PMF Ω}
    (localView : Ω → L) (val : Ω → Bool)
    (hbal : μ.map val = uniformOfFintype Bool)
    (est : L → Bool) :
    (μ.toOuterMeasure {ω | est (localView ω) = val ω}).toReal ≤
      1 / 2 + dist (conditionalSnd (μ.map fun ω ↦ (val ω, localView ω)) false)
        (conditionalSnd (μ.map fun ω ↦ (val ω, localView ω)) true) / 2 := by
  classical
  let joint : PMF (Bool × L) := μ.map fun ω ↦ (val ω, localView ω)
  let p₀ : PMF L := conditionalSnd joint false
  let p₁ : PMF L := conditionalSnd joint true
  have hfst : joint.map Prod.fst = uniformOfFintype Bool := by
    dsimp only [joint]
    rw [PMF.map_comp]
    exact hbal
  have hmass : ∀ b : Bool, ((joint.map Prod.fst) b).toReal = (1 : ℝ) / 2 := by
    intro b
    rw [hfst, uniformOfFintype_apply]
    norm_num
  have hev : μ.toOuterMeasure {ω | est (localView ω) = val ω} =
      joint.toOuterMeasure {z : Bool × L | est z.2 = z.1} := by
    rw [toOuterMeasure_eq_tsum_mul_indicator, toOuterMeasure_eq_tsum_mul_indicator]
    symm
    simpa [joint, Set.indicator] using
      tsum_map_mul μ (fun ω ↦ (val ω, localView ω))
        (fun z : Bool × L ↦ ({w : Bool × L | est w.2 = w.1}).indicator (1 : Bool × L → ℝ≥0∞) z)
  have hreal : (joint.toOuterMeasure {z : Bool × L | est z.2 = z.1}).toReal =
      ∑ z : Bool × L, if est z.2 = z.1 then (joint z).toReal else 0 := by
    rw [toOuterMeasure_apply_toReal]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz : est z.2 = z.1 <;> simp [hz]
  have hsplit : (∑ z : Bool × L, if est z.2 = z.1 then (joint z).toReal else 0) =
      (1 / 2) * (∑ l : L, if est l = false then (p₀ l).toReal else 0) +
      (1 / 2) * (∑ l : L, if est l = true then (p₁ l).toReal else 0) := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have hcond : ∀ b l, (joint (b, l)).toReal =
        (1 / 2 : ℝ) * (conditionalSnd joint b l).toReal := by
      intro b l
      rw [← marginal_mul_conditionalSnd joint b l, ENNReal.toReal_mul, hmass b]
    simp only [hcond, p₀, p₁, Finset.mul_sum, mul_ite, mul_zero]
    ring
  let s : Finset L := Finset.univ.filter fun l ↦ est l = true
  have hfalse : ∑ l : L, (if est l = false then (p₀ l).toReal else 0) =
      1 - ∑ l ∈ s, (p₀ l).toReal := by
    have hcomp : ∑ l ∈ s, (p₀ l).toReal +
        ∑ l : L, (if est l = false then (p₀ l).toReal else 0) = 1 := by
      rw [← sum_toReal p₀, ← Finset.sum_filter]
      have hdisj : ∑ l ∈ Finset.univ.filter (fun l ↦ est l = true), (p₀ l).toReal +
          ∑ l ∈ Finset.univ.filter (fun l ↦ est l ≠ true), (p₀ l).toReal =
          ∑ l : L, (p₀ l).toReal := Finset.sum_filter_add_sum_filter_not _ _ _
      have hne : Finset.univ.filter (fun l ↦ est l ≠ true) =
          Finset.univ.filter (fun l ↦ est l = false) := by
        ext l; simp
      rw [hne] at hdisj
      exact hdisj
    linarith
  have htrue : ∑ l : L, (if est l = true then (p₁ l).toReal else 0) =
      ∑ l ∈ s, (p₁ l).toReal := by
    simp [s, Finset.sum_filter]
  have hsub : ∑ l ∈ s, (p₁ l).toReal - ∑ l ∈ s, (p₀ l).toReal ≤ dist p₀ p₁ := by
    rw [← Finset.sum_sub_distrib]
    exact sum_filter_sub_le_dist p₀ p₁ s
  rw [hev, hreal, hsplit, hfalse, htrue]
  linarith

/-- Corollary of `localEstimator_le_half_add_half_tv`: under `IsLocallyUnreconstructableTV` with
parameter `ε`, every local estimator has accuracy at most `1/2 + ε/2`. -/
theorem localEstimator_le_of_isLocallyUnreconstructableTV [Fintype L] {μ : PMF Ω}
    {localView : Ω → L} {val : Ω → Bool} {ε : ℝ}
    (hbal : μ.map val = uniformOfFintype Bool)
    (htv : IsLocallyUnreconstructableTV μ localView val ε)
    (est : L → Bool) :
    (μ.toOuterMeasure {ω | est (localView ω) = val ω}).toReal ≤ 1 / 2 + ε / 2 := by
  have h := localEstimator_le_half_add_half_tv localView val hbal est
  rw [IsLocallyUnreconstructableTV] at htv
  linarith

/-- **Definition 3.2 (`main.tex:164-174`)**: Relative to a local propagation process `msg` taking
values in `Option Bool` (`none` representing `⊥`), a variable with true value `val` is `(ρ, ε)`
*locally contested* if `P(msg ≠ ⊥) ≥ ρ`, the firing event has positive probability (so the
conditional probability is well-defined without totalized division by zero), and
`P(msg = val | msg ≠ ⊥) ≤ 1/2 + ε`. -/
def IsLocallyContested (μ : PMF Ω) (val : Ω → Bool) (msg : Ω → Option Bool)
    (ρ ε : ℝ) : Prop :=
  ρ ≤ (μ.toOuterMeasure {ω | (msg ω).isSome}).toReal ∧
  ∃ hpos : ∃ ω ∈ {ω | (msg ω).isSome}, ω ∈ μ.support,
    ((μ.filter {ω | (msg ω).isSome} hpos).toOuterMeasure
      {ω | msg ω = some (val ω)}).toReal ≤ 1 / 2 + ε

/-- Exact formula for the conditional event probability under `PMF.filter`. -/
theorem filter_toOuterMeasure_toReal_eq_div (μ : PMF Ω) {E A : Set Ω}
    (hEA : E ⊆ A) (hpos : ∃ ω ∈ A, ω ∈ μ.support) :
    ((μ.filter A hpos).toOuterMeasure E).toReal =
      (μ.toOuterMeasure E).toReal / (μ.toOuterMeasure A).toReal := by
  classical
  have hApos : μ.toOuterMeasure A ≠ 0 := by
    intro h0
    have hlt := (toOuterMeasure_toReal_pos_iff μ A).mpr hpos
    simp [h0] at hlt
  have hAneTop : μ.toOuterMeasure A ≠ ⊤ := toOuterMeasure_ne_top μ A
  have hEeq : (μ.filter A hpos).toOuterMeasure E =
      μ.toOuterMeasure E / μ.toOuterMeasure A := by
    rw [toOuterMeasure_eq_tsum_mul_indicator, toOuterMeasure_eq_tsum_mul_indicator,
      ENNReal.div_eq_inv_mul, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun ω ↦ ?_
    by_cases hE : ω ∈ E
    · have hA : ω ∈ A := hEA hE
      simp only [Set.indicator_of_mem hE, Pi.one_apply, mul_one]
      rw [PMF.filter_apply, Set.indicator_of_mem hA, PMF.toOuterMeasure_apply, mul_comm]
    · simp [Set.indicator_of_notMem hE]
  rw [hEeq, ENNReal.toReal_div]

/-- Multiplicative characterization of `IsLocallyContested` when `0 < ρ`. -/
theorem isLocallyContested_iff_mul {μ : PMF Ω} {val : Ω → Bool} {msg : Ω → Option Bool}
    {ρ ε : ℝ} (hρ : 0 < ρ) :
    IsLocallyContested μ val msg ρ ε ↔
      ρ ≤ (μ.toOuterMeasure {ω | (msg ω).isSome}).toReal ∧
      (μ.toOuterMeasure {ω | msg ω = some (val ω)}).toReal ≤
        (1 / 2 + ε) * (μ.toOuterMeasure {ω | (msg ω).isSome}).toReal := by
  have hsub : {ω | msg ω = some (val ω)} ⊆ {ω | (msg ω).isSome} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hω]
    rfl
  constructor
  · rintro ⟨hfire, hpos, hcond⟩
    have hActPos : 0 < (μ.toOuterMeasure {ω | (msg ω).isSome}).toReal := lt_of_lt_of_le hρ hfire
    rw [filter_toOuterMeasure_toReal_eq_div μ hsub hpos, div_le_iff₀ hActPos] at hcond
    exact ⟨hfire, hcond⟩
  · rintro ⟨hfire, hmul⟩
    have hActPos : 0 < (μ.toOuterMeasure {ω | (msg ω).isSome}).toReal := lt_of_lt_of_le hρ hfire
    have hpos : ∃ ω ∈ {ω | (msg ω).isSome}, ω ∈ μ.support :=
      (toOuterMeasure_toReal_pos_iff μ _).mp hActPos
    refine ⟨hfire, hpos, ?_⟩
    rw [filter_toOuterMeasure_toReal_eq_div μ hsub hpos, div_le_iff₀ hActPos]
    exact hmul

/-- Division characterization of `IsLocallyContested` when `0 < ρ`. -/
theorem isLocallyContested_iff_div {μ : PMF Ω} {val : Ω → Bool} {msg : Ω → Option Bool}
    {ρ ε : ℝ} (hρ : 0 < ρ) :
    IsLocallyContested μ val msg ρ ε ↔
      ρ ≤ (μ.toOuterMeasure {ω | (msg ω).isSome}).toReal ∧
      (μ.toOuterMeasure {ω | msg ω = some (val ω)}).toReal /
        (μ.toOuterMeasure {ω | (msg ω).isSome}).toReal ≤ 1 / 2 + ε := by
  rw [isLocallyContested_iff_mul hρ]
  constructor
  · rintro ⟨hfire, hmul⟩
    exact ⟨hfire, (div_le_iff₀ (lt_of_lt_of_le hρ hfire)).mpr hmul⟩
  · rintro ⟨hfire, hdiv⟩
    exact ⟨hfire, (div_le_iff₀ (lt_of_lt_of_le hρ hfire)).mp hdiv⟩

/-- A locally silent process (`msg ω = none` on the support) is never locally contested, for any
parameters `ρ, ε : ℝ` (`main.tex:181`). -/
theorem not_isLocallyContested_of_silent {μ : PMF Ω} {val : Ω → Bool}
    {msg : Ω → Option Bool} (hsilent : ∀ ω ∈ μ.support, msg ω = none) (ρ ε : ℝ) :
    ¬ IsLocallyContested μ val msg ρ ε := by
  rintro ⟨_, ⟨ω, hsome, hsupp⟩, _⟩
  simp [hsilent ω hsupp] at hsome

/-- **Definition 3.3 (`main.tex:176-178`)**: A variable `v` is an `(h₀, δ, ρ, ε)` *contested
cluster selector* if it is an `(h₀, δ)` cluster-frozen selector and is `(ρ, ε)` locally contested
for the chosen propagation process `msg`. -/
def IsContestedClusterSelector [Finite Cl] (μ : PMF Ω) (cluster : Ω → Cl)
    (assign : Ω → V → Bool) (msg : Ω → Option Bool) (v : V) (h₀ δ ρ ε : ℝ) : Prop :=
  IsClusterFrozenSelector μ cluster assign v h₀ δ ∧
  IsLocallyContested μ (fun ω ↦ assign ω v) msg ρ ε

/-- **Remark 3.4 separation, part 1 (`main.tex:180-182`)**: There exists a satisfiable 2-variable
CNF formula with a `(1, 0)` cluster-frozen selector that is locally unreconstructable with `TV = 0`
yet is locally silent and therefore NOT `(ρ, ε)` locally contested for any `ρ, ε`. -/
theorem exists_tv_zero_not_locallyContested :
    let F : CNF (Fin 2) := [[(0, true), (1, false)], [(0, false), (1, true)]]
    let μ : PMF Bool := uniformOfFintype Bool
    let cluster : Bool → Bool := id
    let assign : Bool → Fin 2 → Bool := fun c _ ↦ c
    let localView : Bool → Unit := fun _ ↦ ()
    let msg : Bool → Option Bool := fun _ ↦ none
    (∀ ω ∈ μ.support, assign ω ∈ solSet F) ∧
    IsClusterFrozenSelector μ cluster assign 0 1 0 ∧
    IsLocallyUnreconstructableTV μ localView (fun ω ↦ assign ω 0) 0 ∧
    ∀ ρ ε, ¬ IsLocallyContested μ (fun ω ↦ assign ω 0) msg ρ ε := by
  intro F μ cluster assign localView msg
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c _
    rw [mem_solSet_iff]
    cases c <;> decide
  · constructor
    · have hmap : (μ.map fun ω ↦ assign ω 0) = uniformOfFintype Bool := by
        change PMF.map id (uniformOfFintype Bool) = uniformOfFintype Bool
        exact PMF.map_id _
      rw [hmap, entropy_uniform]
      norm_num
    · have hce : conditionalEntropy (μ.map fun ω ↦ (cluster ω, assign ω 0)) = 0 := by
        rw [conditionalEntropy]
        have h1 : entropy (μ.map fun ω ↦ (cluster ω, assign ω 0)) = entropy μ :=
          entropy_map_of_injective μ fun a b h ↦ by simpa [cluster] using congrArg Prod.fst h
        have h2 : (μ.map fun ω ↦ (cluster ω, assign ω 0)).map Prod.fst = μ := by
          rw [PMF.map_comp]
          change PMF.map id μ = μ
          exact PMF.map_id μ
        rw [h1, h2, sub_self]
      linarith
  · rw [IsLocallyUnreconstructableTV]
    have hsub : Subsingleton (PMF Unit) := ⟨fun p q ↦ by
      ext u
      cases u
      have hp := p.tsum_coe
      have hq := q.tsum_coe
      rw [tsum_fintype, Fintype.sum_unique] at hp hq
      rw [hp, hq]⟩
    rw [Subsingleton.elim (conditionalSnd (μ.map fun ω ↦ (assign ω 0, localView ω)) false)
      (conditionalSnd (μ.map fun ω ↦ (assign ω 0, localView ω)) true), dist_self]
  · intro ρ ε
    exact not_isLocallyContested_of_silent (fun _ _ ↦ rfl) ρ ε

/-- **Remark 3.4 separation, part 2 & joint non-vacuity of Definitions 3.1–3.3
(`main.tex:131-182`)**: There exists a satisfiable 2-variable CNF formula with two distinct
clusters where variable `0` is a `(1, 0, 1, 0)` contested cluster selector (carrying `1` full bit
of cluster mutual information, firing with probability `1`, and agreeing with conditional accuracy
`1/2`) even though its local neighborhood view has `TV = 1` (distinguishes the two values
perfectly). -/
theorem exists_contestedClusterSelector_with_tv_one :
    let F : CNF (Fin 2) := [[(0, true), (1, false)], [(0, false), (1, true)]]
    let μ : PMF (Bool × Bool) := uniformOfFintype (Bool × Bool)
    let cluster : Bool × Bool → Bool := Prod.fst
    let assign : Bool × Bool → Fin 2 → Bool := fun ω _ ↦ ω.1
    let localView : Bool × Bool → Bool := Prod.fst
    let msg : Bool × Bool → Option Bool := fun ω ↦ some ω.2
    (∀ ω ∈ μ.support, assign ω ∈ solSet F) ∧
    IsContestedClusterSelector μ cluster assign msg 0 1 0 1 0 ∧
    mutualInfo (μ.map fun ω ↦ (cluster ω, assign ω 0)) = 1 ∧
    dist (conditionalSnd (μ.map fun ω ↦ (assign ω 0, localView ω)) false)
      (conditionalSnd (μ.map fun ω ↦ (assign ω 0, localView ω)) true) = 1 := by
  intro F μ cluster assign localView msg
  have hfst : μ.map Prod.fst = uniformOfFintype Bool := by
    ext b
    simp only [μ, PMF.map_apply, uniformOfFintype_apply, tsum_fintype, Fintype.sum_prod_type,
      Fintype.sum_bool, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat,
      ENNReal.mul_inv (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ 0))
        (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))]
    cases b <;>
      simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, add_zero, zero_add] <;>
      rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
  have hHval : entropy (μ.map fun ω ↦ assign ω 0) = 1 := by
    have heq : (μ.map fun ω ↦ assign ω 0) = uniformOfFintype Bool := hfst
    rw [heq, entropy_uniform]
    norm_num
  have hCE : conditionalEntropy (μ.map fun ω ↦ (cluster ω, assign ω 0)) = 0 := by
    rw [conditionalEntropy]
    have hdiag : (μ.map fun ω ↦ (cluster ω, assign ω 0)) =
        (μ.map Prod.fst).map fun b ↦ (b, b) := by
      rw [PMF.map_comp]
      rfl
    rw [hdiag, entropy_map_of_injective _ fun a b h ↦ by simpa using congrArg Prod.fst h]
    have hfst2 : ((μ.map Prod.fst).map fun b ↦ (b, b)).map Prod.fst = μ.map Prod.fst := by
      rw [PMF.map_comp]
      change PMF.map id (μ.map Prod.fst) = μ.map Prod.fst
      exact PMF.map_id _
    rw [hfst2, sub_self]
  have hcf : IsClusterFrozenSelector μ cluster assign 0 1 0 :=
    ⟨by linarith [hHval], by linarith [hCE]⟩
  have hmi : mutualInfo (μ.map fun ω ↦ (cluster ω, assign ω 0)) = 1 := by
    have h := mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy
      (μ.map fun ω ↦ (cluster ω, assign ω 0))
    have hsnd : (μ.map fun ω ↦ (cluster ω, assign ω 0)).map Prod.snd =
        μ.map fun ω ↦ assign ω 0 := by
      rw [PMF.map_comp]; rfl
    rw [hsnd, hHval, hCE, sub_zero] at h
    exact h
  have hlc : IsLocallyContested μ (fun ω ↦ assign ω 0) msg 1 0 := by
    rw [isLocallyContested_iff_mul (by norm_num : (0 : ℝ) < 1)]
    have hfire : (μ.toOuterMeasure {ω | (msg ω).isSome}).toReal = 1 := by
      have huniv : {ω : Bool × Bool | (msg ω).isSome} = Set.univ := by
        ext ω; simp [msg]
      rw [huniv, toOuterMeasure_apply_toReal]
      simpa using sum_toReal μ
    have hmatch : (μ.toOuterMeasure {ω | msg ω = some (assign ω 0)}).toReal = 1 / 2 := by
      rw [toOuterMeasure_apply_toReal]
      simp [μ, msg, assign, uniformOfFintype_apply, Fintype.sum_prod_type]
      norm_num
    rw [hfire, hmatch]
    constructor <;> norm_num
  refine ⟨?_, ⟨hcf, hlc⟩, hmi, ?_⟩
  · intro ω _
    rw [mem_solSet_iff]
    rcases ω with ⟨b₁, _⟩
    cases b₁
    · change CNF.eval (fun _ : Fin 2 ↦ false) F = true; decide
    · change CNF.eval (fun _ : Fin 2 ↦ true) F = true; decide
  · apply dist_eq_one_of_disjoint_support
    rw [Set.disjoint_left]
    intro b hb0 hb1
    have h0mem : false ∈ ((μ.map fun ω ↦ (assign ω 0, localView ω)).map Prod.fst).support := by
      rw [PMF.map_comp]
      change false ∈ (μ.map Prod.fst).support
      rw [hfst]
      simp
    have h1mem : true ∈ ((μ.map fun ω ↦ (assign ω 0, localView ω)).map Prod.fst).support := by
      rw [PMF.map_comp]
      change true ∈ (μ.map Prod.fst).support
      rw [hfst]
      simp
    have hp0 := (mem_support_conditionalSnd_iff _ false h0mem b).mp hb0
    have hp1 := (mem_support_conditionalSnd_iff _ true h1mem b).mp hb1
    obtain ⟨ω₀, _, hω₀⟩ := (PMF.mem_support_map_iff _ _ _).mp hp0
    obtain ⟨ω₁, _, hω₁⟩ := (PMF.mem_support_map_iff _ _ _).mp hp1
    simp only [assign, localView, Prod.mk.injEq] at hω₀ hω₁
    have hbf : b = false := hω₀.2.symm.trans hω₀.1
    have hbt : b = true := hω₁.2.symm.trans hω₁.1
    exact Bool.false_ne_true (hbf.symm.trans hbt)

end ClusterSelectors

section TraceMetricsAndStaticScore

variable {V : Type*}

/-- Instrumented DPLL trace record for a single variable ordering (`main.tex:188-196`). -/
@[ext]
structure DPLLTrace (V : Type*) where
  /-- Number of times each variable is assigned by unit propagation (`forced_count[v]`). -/
  forcedCount : V → ℕ
  /-- Number of times each variable is undone during backtracking (`unset_count[v]`). -/
  unsetCount : V → ℕ
  /-- Set of clauses observed as conflict clauses during the trace. -/
  conflictClauses : Finset (Clause V)

/-- Total churn of variable `v` in a single trace: `forced_count[v] + unset_count[v]`
(`main.tex:192`). -/
def DPLLTrace.churn (t : DPLLTrace V) (v : V) : ℕ :=
  t.forcedCount v + t.unsetCount v

/-- Mean churn of variable `v` across `N` traces (`main.tex:194`). -/
noncomputable def meanChurn {N : ℕ} (traces : Fin N → DPLLTrace V) (v : V) : ℝ :=
  (∑ i : Fin N, ((traces i).churn v : ℝ)) / (N : ℝ)

/-- Empirical conflict frequency of clause `c` across `N` traces (`main.tex:196`). -/
noncomputable def conflictFreq [DecidableEq V] {N : ℕ}
    (traces : Fin N → DPLLTrace V) (c : Clause V) : ℝ :=
  ((Finset.univ.filter fun i : Fin N ↦ c ∈ (traces i).conflictClauses).card : ℝ) / (N : ℝ)

/-- Conflict incidence of variable `v` in formula `F` across `N` traces (`main.tex:198-200`). -/
noncomputable def conflictIncidence [DecidableEq V] {N : ℕ}
    (F : CNF V) (traces : Fin N → DPLLTrace V) (v : V) : ℝ :=
  ∑ c ∈ F.toFinset.filter (fun c ↦ ∃ b : Bool, (v, b) ∈ c), conflictFreq traces c

/-- Conflict-weighted churn `cw_churn(v) = mean_churn(v) * conflict_incidence(v)`
(`main.tex:202-205`). -/
noncomputable def cwChurn [DecidableEq V] {N : ℕ}
    (F : CNF V) (traces : Fin N → DPLLTrace V) (v : V) : ℝ :=
  meanChurn traces v * conflictIncidence F traces v

/-- Mean churn is nonnegative. -/
theorem meanChurn_nonneg {N : ℕ} (traces : Fin N → DPLLTrace V) (v : V) :
    0 ≤ meanChurn traces v := by
  unfold meanChurn
  positivity

/-- Conflict frequency is nonnegative and at most `1`. -/
theorem conflictFreq_nonneg [DecidableEq V] {N : ℕ}
    (traces : Fin N → DPLLTrace V) (c : Clause V) :
    0 ≤ conflictFreq traces c := by
  unfold conflictFreq
  positivity

/-- Conflict frequency is at most `1` whenever `N > 0`. -/
theorem conflictFreq_le_one [DecidableEq V] {N : ℕ} (hN : 0 < N)
    (traces : Fin N → DPLLTrace V) (c : Clause V) :
    conflictFreq traces c ≤ 1 := by
  unfold conflictFreq
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [div_le_one hNpos]
  have hle : (Finset.univ.filter fun i : Fin N ↦ c ∈ (traces i).conflictClauses).card ≤ N := by
    simpa [Fintype.card_fin] using
      Finset.card_filter_le (Finset.univ : Finset (Fin N)) (fun i ↦ c ∈ (traces i).conflictClauses)
  exact_mod_cast hle

/-- Conflict-weighted churn is nonnegative. -/
theorem cwChurn_nonneg [DecidableEq V] {N : ℕ}
    (F : CNF V) (traces : Fin N → DPLLTrace V) (v : V) :
    0 ≤ cwChurn F traces v := by
  refine mul_nonneg (meanChurn_nonneg traces v) ?_
  exact Finset.sum_nonneg fun c _ ↦ conflictFreq_nonneg traces c

/-- Positive occurrence count `p(v)` of variable `v` in a CNF formula (`main.tex:210`). -/
def posOccurrences [DecidableEq V] (F : CNF V) (v : V) : ℕ :=
  (F.map fun c ↦ c.count (v, true)).sum

/-- Negative occurrence count `q(v)` of variable `v` in a CNF formula (`main.tex:210`). -/
def negOccurrences [DecidableEq V] (F : CNF V) (v : V) : ℕ :=
  (F.map fun c ↦ c.count (v, false)).sum

/-- Total literal occurrence count `d(v)` of variable `v` in a CNF formula (`main.tex:210`). -/
def literalOccurrences [DecidableEq V] (F : CNF V) (v : V) : ℕ :=
  (F.map fun c ↦ c.countP fun l ↦ decide (l.1 = v)).sum

private theorem clause_count_pos_add_neg [DecidableEq V] (c : Clause V) (v : V) :
    c.count (v, true) + c.count (v, false) = c.countP fun l ↦ decide (l.1 = v) := by
  induction c with
  | nil => simp
  | cons l cs ih =>
    rcases l with ⟨u, b⟩
    simp only [List.count_cons, List.countP_cons, beq_iff_eq, Prod.mk.injEq]
    by_cases huv : u = v
    · subst huv
      cases b <;> simp <;> omega
    · simp [huv, ih]

/-- Total literal occurrences equal positive plus negative occurrences: `d(v) = p(v) + q(v)`. -/
theorem posOccurrences_add_negOccurrences [DecidableEq V] (F : CNF V) (v : V) :
    posOccurrences F v + negOccurrences F v = literalOccurrences F v := by
  induction F with
  | nil => simp [posOccurrences, negOccurrences, literalOccurrences]
  | cons c cs ih =>
    change (c.count (v, true) + posOccurrences cs v) +
        (c.count (v, false) + negOccurrences cs v) =
      c.countP (fun l ↦ decide (l.1 = v)) + literalOccurrences cs v
    have hc := clause_count_pos_add_neg c v
    omega

/-- When no clause mentions the same variable more than once (as in random 3-SAT without
replacement, `main.tex:219`), `literalOccurrences F v` coincides with `CNF.occurrences F v`. -/
theorem literalOccurrences_eq_occurrences [DecidableEq V] {F : CNF V} {v : V}
    (hnodup : ∀ c ∈ F, (c.map Prod.fst).Nodup) :
    literalOccurrences F v = F.occurrences v := by
  induction F with
  | nil => simp [literalOccurrences, CNF.occurrences]
  | cons c cs ih =>
    have hcs : ∀ c' ∈ cs, (c'.map Prod.fst).Nodup := fun c' hc' ↦ hnodup c' (by simp [hc'])
    have hcnd : (c.map Prod.fst).Nodup := hnodup c (by simp)
    simp only [literalOccurrences, CNF.occurrences, List.map_cons, List.sum_cons, List.countP_cons]
    change c.countP (fun l ↦ decide (l.1 = v)) + literalOccurrences cs v =
      CNF.occurrences cs v + if decide (∃ l ∈ c, l.1 = v) then 1 else 0
    rw [ih hcs]
    suffices h1 : c.countP (fun l ↦ decide (l.1 = v)) =
        if decide (∃ l ∈ c, l.1 = v) then 1 else 0 by
      omega
    have hcp : ∀ c' : Clause V,
        c'.countP (fun l ↦ decide (l.1 = v)) = (c'.map Prod.fst).count v := by
      intro c'
      induction c' with
      | nil => simp
      | cons l ls ihc =>
        simp only [List.countP_cons, List.map_cons, List.count_cons, beq_iff_eq]
        by_cases hlv : l.1 = v <;> simp [hlv, ihc]
    rw [hcp c]
    by_cases hv : ∃ l ∈ c, l.1 = v
    · have hmem : v ∈ c.map Prod.fst := by
        obtain ⟨l, hl, rfl⟩ := hv
        exact List.mem_map_of_mem hl
      simp [hv, List.Nodup.count hcnd, hmem]
    · have hnotmem : v ∉ c.map Prod.fst := by
        intro hmem
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hmem
        exact hv ⟨l, hl, rfl⟩
      simp [hv, List.count_eq_zero.mpr hnotmem]

/-- Static contestedness score `d(v) * min(p(v), q(v)) / (p(v) + q(v))` (`main.tex:212-214`). -/
noncomputable def staticContestedness [DecidableEq V] (F : CNF V) (v : V) : ℝ :=
  (literalOccurrences F v : ℝ) *
    ((min (posOccurrences F v) (negOccurrences F v) : ℕ) : ℝ) /
    ((posOccurrences F v + negOccurrences F v : ℕ) : ℝ)

/-- Exact identity: since `d(v) = p(v) + q(v)`, the static contestedness score equals
`min(p(v), q(v))` (`main.tex:212-214`). -/
theorem staticContestedness_eq_min [DecidableEq V] (F : CNF V) (v : V) :
    staticContestedness F v = ((min (posOccurrences F v) (negOccurrences F v) : ℕ) : ℝ) := by
  unfold staticContestedness
  rw [← posOccurrences_add_negOccurrences F v]
  by_cases h0 : posOccurrences F v + negOccurrences F v = 0
  · have hp : posOccurrences F v = 0 := by omega
    have hq : negOccurrences F v = 0 := by omega
    simp [hp, hq]
  · have hne : ((posOccurrences F v + negOccurrences F v : ℕ) : ℝ) ≠ 0 := by exact_mod_cast h0
    field_simp [hne]

/-- The static contestedness score is at most half the variable's literal occurrence count. -/
theorem staticContestedness_le_half_occurrences [DecidableEq V] (F : CNF V) (v : V) :
    staticContestedness F v ≤ (literalOccurrences F v : ℝ) / 2 := by
  rw [staticContestedness_eq_min, ← posOccurrences_add_negOccurrences F v]
  have h1 : 2 * min (posOccurrences F v) (negOccurrences F v) ≤
      posOccurrences F v + negOccurrences F v := by omega
  have h2 : (2 : ℝ) * ((min (posOccurrences F v) (negOccurrences F v) : ℕ) : ℝ) ≤
      ((posOccurrences F v + negOccurrences F v : ℕ) : ℝ) := by exact_mod_cast h1
  linarith

/-- The static contestedness score vanishes iff the variable is pure (or absent). -/
theorem staticContestedness_eq_zero_iff [DecidableEq V] (F : CNF V) (v : V) :
    staticContestedness F v = 0 ↔ posOccurrences F v = 0 ∨ negOccurrences F v = 0 := by
  rw [staticContestedness_eq_min]
  norm_cast
  simp

/-- The static contestedness score attains its maximum `d(v) / 2` iff `p(v) = q(v)`. -/
theorem staticContestedness_eq_half_iff [DecidableEq V] (F : CNF V) (v : V) :
    staticContestedness F v = (literalOccurrences F v : ℝ) / 2 ↔
      posOccurrences F v = negOccurrences F v := by
  rw [staticContestedness_eq_min, ← posOccurrences_add_negOccurrences F v]
  constructor
  · intro h
    have h2 : (2 : ℝ) * ((min (posOccurrences F v) (negOccurrences F v) : ℕ) : ℝ) =
        ((posOccurrences F v + negOccurrences F v : ℕ) : ℝ) := by linarith
    have hnat : 2 * min (posOccurrences F v) (negOccurrences F v) =
        posOccurrences F v + negOccurrences F v := by exact_mod_cast h2
    omega
  · intro h
    rw [h, min_self]
    push_cast
    ring

end TraceMetricsAndStaticScore

section CCSEnumeration

variable {V : Type*}

/-- Simplify a single clause by a partial assignment `τ : P → Bool` on a selector subset `P`.
Returns `none` if the clause is already satisfied by `τ`, and `some c'` with falsified literals
removed otherwise (`main.tex:303`). -/
def restrictClause [DecidableEq V] (P : Finset V) (τ : P → Bool) (c : Clause V) :
    Option (Clause V) :=
  if ∃ l ∈ c, ∃ h : l.1 ∈ P, τ ⟨l.1, h⟩ = l.2 then
    none
  else
    some (c.filter fun l ↦ decide (l.1 ∉ P))

/-- Simplify a CNF formula `F` by a partial assignment `τ : P → Bool` (`main.tex:303`). -/
def restrictCNF [DecidableEq V] (P : Finset V) (τ : P → Bool) (F : CNF V) : CNF V :=
  F.filterMap (restrictClause P τ)

/-- Override an assignment `σ : V → Bool` on a selector subset `P` by `τ : P → Bool`. -/
def overrideOn [DecidableEq V] (P : Finset V) (τ : P → Bool) (σ : V → Bool) : V → Bool :=
  fun v ↦ if h : v ∈ P then τ ⟨v, h⟩ else σ v

/-- `restrictCNF P τ F` evaluates to `true` under `σ` iff `F` evaluates to `true` under
`overrideOn P τ σ`. -/
theorem eval_restrictCNF [DecidableEq V] (P : Finset V) (τ : P → Bool)
    (F : CNF V) (σ : V → Bool) :
    (restrictCNF P τ F).eval σ = F.eval (overrideOn P τ σ) := by
  rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  constructor
  · intro h c hc
    rw [Clause.eval_eq_true_iff]
    by_cases hsat : ∃ l ∈ c, ∃ hp : l.1 ∈ P, τ ⟨l.1, hp⟩ = l.2
    · obtain ⟨l, hl, hp, hτ⟩ := hsat
      exact ⟨l, hl, by simp [overrideOn, hp, hτ]⟩
    · have hmem : c.filter (fun l ↦ decide (l.1 ∉ P)) ∈ restrictCNF P τ F := by
        rw [restrictCNF, List.mem_filterMap]
        exact ⟨c, hc, by simp [restrictClause, hsat]⟩
      obtain ⟨l, hl, hσl⟩ := (Clause.eval_eq_true_iff σ _).mp (h _ hmem)
      rw [List.mem_filter, decide_eq_true_eq] at hl
      exact ⟨l, hl.1, by simp [overrideOn, hl.2, hσl]⟩
  · intro h c' hc'
    rw [restrictCNF, List.mem_filterMap] at hc'
    obtain ⟨c, hc, hrc⟩ := hc'
    unfold restrictClause at hrc
    split_ifs at hrc with hsat
    obtain rfl := Option.some.inj hrc
    rw [Clause.eval_eq_true_iff]
    obtain ⟨l, hl, hσl⟩ := (Clause.eval_eq_true_iff _ c).mp (h c hc)
    by_cases hp : l.1 ∈ P
    · exfalso
      simp only [overrideOn, hp, ↓reduceDIte] at hσl
      exact hsat ⟨l, hl, hp, hσl⟩
    · simp only [overrideOn, hp, ↓reduceDIte] at hσl
      exact ⟨l, List.mem_filter.mpr ⟨hl, decide_eq_true hp⟩, hσl⟩

/-- **Soundness and completeness of the CCS enumeration heuristic (`main.tex:292-310`)**:
a CNF formula `F` is satisfiable iff some assignment `τ : P → Bool` on the chosen candidate
selector set `P` leaves the simplified residual formula `restrictCNF P τ F` satisfiable. -/
theorem ccsEnumeration_satisfiable_iff [DecidableEq V] (P : Finset V) (F : CNF V) :
    F.Satisfiable ↔ ∃ τ : P → Bool, (restrictCNF P τ F).Satisfiable := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨fun v ↦ σ v.1, σ, ?_⟩
    rw [eval_restrictCNF]
    have hov : overrideOn P (fun v ↦ σ v.1) σ = σ := by
      funext v
      by_cases h : v ∈ P <;> simp [overrideOn, h]
    rwa [hov]
  · rintro ⟨τ, σ, hσ⟩
    refine ⟨overrideOn P τ σ, ?_⟩
    rwa [← eval_restrictCNF]

end CCSEnumeration

end Papers.arxiv_2606_16063
