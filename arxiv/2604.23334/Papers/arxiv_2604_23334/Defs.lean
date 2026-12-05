module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Cong, Kangyi Tian, "A Note on
   Interdiction of Linear Minimization Problems", arXiv:2604.23334,
   https://arxiv.org/abs/2604.23334. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.Compact

/-!
# Interdiction of Linear Minimization Problems: Model and Lagrangian Relaxation

Formalizes the model (Section 1) and Lagrangian relaxation setup (Section 2), together with the
non-negative set-function generalization noted in Remark 3.1, of Yu Cong and Kangyi Tian,
*A Note on Interdiction of Linear Minimization Problems* (`arXiv:2604.23334`, `main.tex:569-642`,
`main.tex:722-727`).

## Main definitions

* `Papers.arxiv_2604_23334.setSum`: linear set function `∑ e ∈ S, g e`.
* `Papers.arxiv_2604_23334.truncatedWeight`: truncated weight `w_λ(e) = min (w e) (λ * c e)`.
* `Papers.arxiv_2604_23334.IsFeasiblePair`, `Papers.arxiv_2604_23334.IsOptimalSolution`,
  `Papers.arxiv_2604_23334.interdictionOpt`: feasibility, optimality, and optimal value `OPT`
  of the interdiction problem `(1)` (`eq:interdiction`, `main.tex:580-584`).
* `Papers.arxiv_2604_23334.innerMin`: inner Lagrangian minimum `L(λ)` (`main.tex:621-627`).
* `Papers.arxiv_2604_23334.lagrangianRelaxation`: Lagrangian relaxation `Φ(λ)`
  (`main.tex:609-614`).
* `Papers.arxiv_2604_23334.lagrangianDual`, `Papers.arxiv_2604_23334.IsLagrangianMaximizer`:
  Lagrangian dual `Λ = max_{λ ≥ 0} Φ(λ)` and finite maximizers `λ*` (`main.tex:617`).
* `Papers.arxiv_2604_23334.truncatedSetFn`: inner deletion minimum `f_λ(S)` for general
  set-function objectives (Remark 3.1, `main.tex:722-727`).
* `Papers.arxiv_2604_23334.knapsackDeletionVal`,
  `Papers.arxiv_2604_23334.strictTwoApproxFamily`: per-set knapsack deletion value `g_b(S)`
  and strict `2`-approximate candidate family (Figure 4.1, `main.tex:731-743`).

## Main results

* `Papers.arxiv_2604_23334.interdictionOpt_eq_unrestricted`: equivalence of `(1)` with
  deleting an arbitrary subset `R ⊆ E` with `c(R) ≤ b` (`main.tex:585-588`).
* `Papers.arxiv_2604_23334.lagrangianRelaxation_eq_innerMin_sub`: `Φ(λ) = L(λ) - λ * b`
  (`main.tex:627`).
* `Papers.arxiv_2604_23334.truncatedSetFn_linear`,
  `Papers.arxiv_2604_23334.innerMin_linear_eq_min_truncatedWeight`: absorption of deletion into
  truncated weights `w_λ(S)` (`main.tex:631-638`).
* `Papers.arxiv_2604_23334.continuous_lagrangianRelaxation`,
  `Papers.arxiv_2604_23334.concaveOn_lagrangianRelaxation`,
  `Papers.arxiv_2604_23334.exists_isLagrangianMaximizer`: continuity, concavity, and existence
  of a finite maximizer `λ* ≥ 0` (`main.tex:617, 640-641`).
* `Papers.arxiv_2604_23334.lagrangianDual_pos_iff_opt_pos`,
  `Papers.arxiv_2604_23334.lagrangianDual_pos_iff_forall_cost_gt`: exact characterizations of
  the standing positivity condition `Λ > 0`.
-/

public section

namespace Papers.arxiv_2604_23334

open Finset

universe u

variable {E : Type u}

/-- Private helper: `sInf` of the image of a nonempty finset in `ℝ` is attained. -/
private theorem exists_mem_eq_sInf_image {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (g : ι → ℝ) : ∃ x ∈ s, g x = sInf (g '' (s : Set ι)) := by
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image s g hs
  refine ⟨x, hx, le_antisymm ?_ (csInf_le (s.finite_toSet.image g).bddBelow ⟨x, hx, rfl⟩)⟩
  exact le_csInf (hs.to_set.image g) (by rintro _ ⟨y, hy, rfl⟩; exact hmin y hy)

/-! ### Linear weights and truncated weights -/

/-- Sum of a real-valued weight or cost function `g` over a finite subset `S`. -/
def setSum (g : E → ℝ) (S : Finset E) : ℝ :=
  ∑ e ∈ S, g e

@[simp]
theorem setSum_empty (g : E → ℝ) : setSum g ∅ = 0 := by
  simp [setSum]

@[simp]
theorem setSum_singleton (g : E → ℝ) (e : E) : setSum g {e} = g e := by
  simp [setSum]

theorem setSum_const (a : ℝ) (S : Finset E) : setSum (fun _ ↦ a) S = (S.card : ℝ) * a := by
  simp [setSum]

theorem setSum_natCast (g : E → ℕ) (S : Finset E) :
    setSum (fun e ↦ (g e : ℝ)) S = ((∑ e ∈ S, g e : ℕ) : ℝ) := by
  simp [setSum]

theorem setSum_eq_sum (g : E → ℝ) (S : Finset E) : setSum g S = ∑ e ∈ S, g e := by
  rfl

theorem setSum_nonneg {g : E → ℝ} (hg : ∀ e, 0 ≤ g e) (S : Finset E) : 0 ≤ setSum g S :=
  Finset.sum_nonneg fun e _ ↦ hg e

theorem setSum_mono {g : E → ℝ} (hg : ∀ e, 0 ≤ g e) {A B : Finset E} (hAB : A ⊆ B) :
    setSum g A ≤ setSum g B :=
  Finset.sum_le_sum_of_subset_of_nonneg hAB fun e _ _ ↦ hg e

theorem setSum_sdiff_add_setSum [DecidableEq E] (g : E → ℝ) {S R : Finset E} (hRS : R ⊆ S) :
    setSum g (S \ R) + setSum g R = setSum g S := by
  simpa [setSum] using Finset.sum_sdiff hRS (f := g)

/-- Truncated weight `w_λ(e) = min {w(e), λ * c(e)}` (`main.tex:629`). -/
def truncatedWeight (w c : E → ℝ) (lam : ℝ) (e : E) : ℝ :=
  min (w e) (lam * c e)

theorem truncatedWeight_le_weight (w c : E → ℝ) (lam : ℝ) (e : E) :
    truncatedWeight w c lam e ≤ w e :=
  min_le_left _ _

theorem truncatedWeight_le_mul_cost (w c : E → ℝ) (lam : ℝ) (e : E) :
    truncatedWeight w c lam e ≤ lam * c e :=
  min_le_right _ _

theorem truncatedWeight_nonneg {w c : E → ℝ} (hw : ∀ e, 0 ≤ w e) (hc : ∀ e, 0 ≤ c e)
    {lam : ℝ} (hlam : 0 ≤ lam) (e : E) : 0 ≤ truncatedWeight w c lam e :=
  le_min (hw e) (mul_nonneg hlam (hc e))

theorem truncatedWeight_zero (w c : E → ℝ) {e : E} (hw : 0 ≤ w e) :
    truncatedWeight w c 0 e = 0 := by
  simp [truncatedWeight, hw]

theorem truncatedWeight_const (a d lam : ℝ) (e : E) :
    truncatedWeight (fun _ ↦ a) (fun _ ↦ d) lam e = min a (lam * d) := by
  rfl

/-! ### Feasible pairs and the interdiction problem `(1)` -/

/-- All pairs `(S, R)` with `S ∈ F` and `R ⊆ S`. -/
def pairs [DecidableEq E] (F : Finset (Finset E)) : Finset (Finset E × Finset E) :=
  F.biUnion fun S ↦ S.powerset.image fun R ↦ (S, R)

theorem mem_pairs [DecidableEq E] {F : Finset (Finset E)} {p : Finset E × Finset E} :
    p ∈ pairs F ↔ p.1 ∈ F ∧ p.2 ⊆ p.1 := by
  simp only [pairs, mem_biUnion, mem_image, mem_powerset]
  constructor
  · rintro ⟨S, hS, R, hRS, rfl⟩
    exact ⟨hS, hRS⟩
  · rintro ⟨h1, h2⟩
    exact ⟨p.1, h1, p.2, h2, rfl⟩

theorem pairs_nonempty [DecidableEq E] {F : Finset (Finset E)} (hF : F.Nonempty) :
    (pairs F).Nonempty := by
  obtain ⟨S, hS⟩ := hF
  exact ⟨(S, ∅), mem_pairs.mpr ⟨hS, empty_subset S⟩⟩

/-- Feasibility predicate for `(1)` (`eq:interdiction`, `main.tex:580-584`):
`S ∈ F`, `R ⊆ S`, and `c(R) ≤ b`. -/
structure IsFeasiblePair (F : Finset (Finset E)) (c : Finset E → ℝ) (b : ℝ)
    (S R : Finset E) : Prop where
  /-- The chosen set `S` belongs to the feasible family `F`. -/
  mem_feasible : S ∈ F
  /-- The deleted set `R` is a subset of `S`. -/
  subset : R ⊆ S
  /-- The interdiction cost `c(R)` does not exceed the budget `b`. -/
  cost_le : c R ≤ b

/-- Finite set of all feasible pairs `(S, R)` for `(1)`. -/
noncomputable def feasiblePairs [DecidableEq E] (F : Finset (Finset E)) (c : Finset E → ℝ)
    (b : ℝ) : Finset (Finset E × Finset E) :=
  by classical exact (pairs F).filter fun p ↦ c p.2 ≤ b

theorem mem_feasiblePairs [DecidableEq E] {F : Finset (Finset E)} {c : Finset E → ℝ} {b : ℝ}
    {p : Finset E × Finset E} :
    p ∈ feasiblePairs F c b ↔ IsFeasiblePair F c b p.1 p.2 := by
  classical
  simp only [feasiblePairs, mem_filter, mem_pairs]
  exact ⟨fun ⟨⟨hS, hRS⟩, hc⟩ ↦ ⟨hS, hRS, hc⟩, fun h ↦ ⟨⟨h.mem_feasible, h.subset⟩, h.cost_le⟩⟩

theorem feasiblePairs_nonempty [DecidableEq E] {F : Finset (Finset E)} (hF : F.Nonempty)
    {c : Finset E → ℝ} {b : ℝ} (hc0 : c ∅ ≤ b) : (feasiblePairs F c b).Nonempty := by
  obtain ⟨S, hS⟩ := hF
  exact ⟨(S, ∅), mem_feasiblePairs.mpr ⟨hS, empty_subset S, hc0⟩⟩

/-- Optimal value `OPT = min { f(S \ R) | S ∈ F, R ⊆ S, c(R) ≤ b }` of `(1)`
(`eq:interdiction`, `main.tex:580-584`), stated for an arbitrary set-function objective `f`
and cost `c`. -/
noncomputable def interdictionOpt [DecidableEq E] (F : Finset (Finset E)) (f c : Finset E → ℝ)
    (b : ℝ) : ℝ :=
  sInf ((fun p : Finset E × Finset E ↦ f (p.1 \ p.2)) '' (feasiblePairs F c b : Set _))

/-- `(S, R)` is an optimal solution to the interdiction problem `(1)`. -/
structure IsOptimalSolution [DecidableEq E] (F : Finset (Finset E)) (f c : Finset E → ℝ) (b : ℝ)
    (S R : Finset E) : Prop where
  /-- The pair `(S, R)` is feasible for `(1)`. -/
  feasible : IsFeasiblePair F c b S R
  /-- The residual objective value equals `OPT`. -/
  eq_opt : f (S \ R) = interdictionOpt F f c b

theorem interdictionOpt_le [DecidableEq E] {F : Finset (Finset E)} {f c : Finset E → ℝ} {b : ℝ}
    {S R : Finset E} (h : IsFeasiblePair F c b S R) :
    interdictionOpt F f c b ≤ f (S \ R) := by
  apply csInf_le
  · exact ((feasiblePairs F c b).finite_toSet.image _).bddBelow
  · exact ⟨(S, R), mem_feasiblePairs.mpr h, rfl⟩

theorem le_interdictionOpt_iff [DecidableEq E] {F : Finset (Finset E)} (hF : F.Nonempty)
    {f c : Finset E → ℝ} {b : ℝ} (hc0 : c ∅ ≤ b) (m : ℝ) :
    m ≤ interdictionOpt F f c b ↔ ∀ S R, IsFeasiblePair F c b S R → m ≤ f (S \ R) := by
  have hne : ((fun p : Finset E × Finset E ↦ f (p.1 \ p.2)) ''
      (feasiblePairs F c b : Set _)).Nonempty :=
    (feasiblePairs_nonempty hF hc0).to_set.image _
  rw [interdictionOpt, le_csInf_iff ((feasiblePairs F c b).finite_toSet.image _).bddBelow hne]
  constructor
  · intro h S R hSR
    exact h _ ⟨(S, R), mem_feasiblePairs.mpr hSR, rfl⟩
  · rintro h _ ⟨⟨S, R⟩, hp, rfl⟩
    exact h S R (mem_feasiblePairs.mp hp)

theorem exists_isOptimalSolution [DecidableEq E] {F : Finset (Finset E)} (hF : F.Nonempty)
    (f : Finset E → ℝ) {c : Finset E → ℝ} {b : ℝ} (hc0 : c ∅ ≤ b) :
    ∃ S R, IsOptimalSolution F f c b S R := by
  obtain ⟨⟨S, R⟩, hp, hval⟩ := exists_mem_eq_sInf_image (feasiblePairs_nonempty hF hc0)
    (fun p : Finset E × Finset E ↦ f (p.1 \ p.2))
  exact ⟨S, R, mem_feasiblePairs.mp hp, hval⟩

theorem interdictionOpt_nonneg [DecidableEq E] {F : Finset (Finset E)} (hF : F.Nonempty)
    {f c : Finset E → ℝ} (hf : ∀ A, 0 ≤ f A) {b : ℝ} (hc0 : c ∅ ≤ b) :
    0 ≤ interdictionOpt F f c b :=
  (le_interdictionOpt_iff hF hc0 0).mpr fun S R _ ↦ hf (S \ R)

theorem isOptimalSolution_iff [DecidableEq E] {F : Finset (Finset E)} (hF : F.Nonempty)
    {f c : Finset E → ℝ} {b : ℝ} (hc0 : c ∅ ≤ b) {S R : Finset E} :
    IsOptimalSolution F f c b S R ↔
      IsFeasiblePair F c b S R ∧ ∀ S' R', IsFeasiblePair F c b S' R' → f (S \ R) ≤ f (S' \ R') := by
  constructor
  · rintro ⟨hSR, hval⟩
    refine ⟨hSR, fun S' R' hSR' ↦ ?_⟩
    rw [hval]
    exact interdictionOpt_le hSR'
  · rintro ⟨hSR, hmin⟩
    refine ⟨hSR, le_antisymm ?_ (interdictionOpt_le hSR)⟩
    exact (le_interdictionOpt_iff hF hc0 _).mpr hmin

/-- Unrestricted interdiction formulation where `R` ranges over arbitrary finite subsets
`R : Finset E` with `c(R) ≤ b` (`main.tex:585-588`). -/
noncomputable def interdictionOptUnrestricted [DecidableEq E]
    (F : Finset (Finset E)) (f c : Finset E → ℝ) (b : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ S ∈ F, ∃ R : Finset E, c R ≤ b ∧ f (S \ R) = v}

/-- Equivalence of `(1)` with deleting an arbitrary finite subset `R : Finset E` satisfying
`c(R) ≤ b`, for monotone interdiction cost `c` (`main.tex:585-588`). -/
theorem interdictionOpt_eq_unrestricted [DecidableEq E]
    {F : Finset (Finset E)} (hF : F.Nonempty) (f : Finset E → ℝ) {c : Finset E → ℝ}
    (hc_mono : ∀ ⦃A B : Finset E⦄, A ⊆ B → c A ≤ c B) {b : ℝ} (hc0 : c ∅ ≤ b) :
    interdictionOpt F f c b = interdictionOptUnrestricted F f c b := by
  have hfin : {v : ℝ | ∃ S ∈ F, ∃ R : Finset E, c R ≤ b ∧ f (S \ R) = v}.Finite := by
    refine ((pairs F).finite_toSet.image
      (fun p : Finset E × Finset E ↦ f (p.1 \ p.2))).subset ?_
    rintro v ⟨S, hS, R, _, rfl⟩
    refine ⟨(S, S ∩ R), Finset.mem_coe.mpr (mem_pairs.mpr ⟨hS, Finset.inter_subset_left⟩), ?_⟩
    dsimp only
    rw [Finset.sdiff_inter_self_left]
  have hne_u : {v : ℝ | ∃ S ∈ F, ∃ R : Finset E, c R ≤ b ∧ f (S \ R) = v}.Nonempty := by
    obtain ⟨S, hS⟩ := hF
    exact ⟨f (S \ ∅), S, hS, ∅, hc0, rfl⟩
  apply le_antisymm
  · rw [interdictionOptUnrestricted, le_csInf_iff hfin.bddBelow hne_u]
    rintro v ⟨S, hS, R, hR, rfl⟩
    have hsub : S ∩ R ⊆ S := Finset.inter_subset_left
    have hcost : c (S ∩ R) ≤ b := (hc_mono Finset.inter_subset_right).trans hR
    have hsdiff : S \ (S ∩ R) = S \ R := Finset.sdiff_inter_self_left S R
    rw [← hsdiff]
    exact interdictionOpt_le ⟨hS, hsub, hcost⟩
  · rw [le_interdictionOpt_iff hF hc0]
    rintro S R ⟨hS, _, hR⟩
    exact csInf_le hfin.bddBelow ⟨S, hS, R, hR, rfl⟩

/-! ### Inner minimization `L(λ)`, Lagrangian relaxation `Φ(λ)`, and dual `Λ` -/

/-- Inner minimization `L(λ) = min_{S ∈ F, R ⊆ S} (f(S \ R) + λ * c(R))`
(`main.tex:621-627`). -/
noncomputable def innerMin [DecidableEq E] (F : Finset (Finset E)) (f c : Finset E → ℝ)
    (lam : ℝ) : ℝ :=
  sInf ((fun p : Finset E × Finset E ↦ f (p.1 \ p.2) + lam * c p.2) '' (pairs F : Set _))

/-- Lagrangian relaxation `Φ(λ) = min_{S ∈ F, R ⊆ S} (f(S \ R) + λ * (c(R) - b))`
(`main.tex:609-614`). -/
noncomputable def lagrangianRelaxation [DecidableEq E] (F : Finset (Finset E))
    (f c : Finset E → ℝ) (b lam : ℝ) : ℝ :=
  sInf ((fun p : Finset E × Finset E ↦ f (p.1 \ p.2) + lam * (c p.2 - b)) '' (pairs F : Set _))

/-- Lagrangian dual `Λ = sup_{λ ≥ 0} Φ(λ)` (`main.tex:617`). -/
noncomputable def lagrangianDual [DecidableEq E] (F : Finset (Finset E)) (f c : Finset E → ℝ)
    (b : ℝ) : ℝ :=
  sSup (lagrangianRelaxation F f c b '' Set.Ici (0 : ℝ))

/-- `lam ≥ 0` is a finite maximizer of `Φ` over `[0, ∞)` (`main.tex:617, 656`). -/
structure IsLagrangianMaximizer [DecidableEq E] (F : Finset (Finset E)) (f c : Finset E → ℝ)
    (b lam : ℝ) : Prop where
  /-- The multiplier `lam` is non-negative. -/
  nonneg : 0 ≤ lam
  /-- No non-negative multiplier achieves a larger Lagrangian relaxation value. -/
  le_of_nonneg : ∀ μ : ℝ, 0 ≤ μ →
    lagrangianRelaxation F f c b μ ≤ lagrangianRelaxation F f c b lam

/-- Inner deletion value `f_λ(S) = min_{R ⊆ S} (f(S \ R) + λ * c(R))` for fixed `S` and `λ`
(`main.tex:633, 722-727`). -/
noncomputable def truncatedSetFn [DecidableEq E] (f c : Finset E → ℝ) (lam : ℝ)
    (S : Finset E) : ℝ :=
  sInf ((fun R : Finset E ↦ f (S \ R) + lam * c R) '' (S.powerset : Set _))

theorem innerMin_le [DecidableEq E] {F : Finset (Finset E)} (f c : Finset E → ℝ) (lam : ℝ)
    {S R : Finset E} (hS : S ∈ F) (hRS : R ⊆ S) :
    innerMin F f c lam ≤ f (S \ R) + lam * c R := by
  apply csInf_le ((pairs F).finite_toSet.image _).bddBelow
  exact ⟨(S, R), mem_pairs.mpr ⟨hS, hRS⟩, rfl⟩

theorem le_innerMin_iff [DecidableEq E] {F : Finset (Finset E)} (hF : F.Nonempty)
    (f c : Finset E → ℝ) (lam m : ℝ) :
    m ≤ innerMin F f c lam ↔ ∀ S ∈ F, ∀ R ⊆ S, m ≤ f (S \ R) + lam * c R := by
  have hne : ((fun p : Finset E × Finset E ↦ f (p.1 \ p.2) + lam * c p.2) ''
      (pairs F : Set _)).Nonempty :=
    (pairs_nonempty hF).to_set.image _
  rw [innerMin, le_csInf_iff ((pairs F).finite_toSet.image _).bddBelow hne]
  constructor
  · intro h S hS R hRS
    exact h _ ⟨(S, R), mem_pairs.mpr ⟨hS, hRS⟩, rfl⟩
  · rintro h _ ⟨⟨S, R⟩, hp, rfl⟩
    obtain ⟨hS, hRS⟩ := mem_pairs.mp hp
    exact h S hS R hRS

theorem exists_innerMin_attainer [DecidableEq E] {F : Finset (Finset E)} (hF : F.Nonempty)
    (f c : Finset E → ℝ) (lam : ℝ) :
    ∃ S ∈ F, ∃ R ⊆ S, f (S \ R) + lam * c R = innerMin F f c lam := by
  obtain ⟨⟨S, R⟩, hp, hval⟩ := exists_mem_eq_sInf_image (pairs_nonempty hF)
    (fun p : Finset E × Finset E ↦ f (p.1 \ p.2) + lam * c p.2)
  obtain ⟨hS, hRS⟩ := mem_pairs.mp hp
  exact ⟨S, hS, R, hRS, hval⟩

theorem lagrangianRelaxation_le [DecidableEq E] {F : Finset (Finset E)} (f c : Finset E → ℝ)
    (b lam : ℝ) {S R : Finset E} (hS : S ∈ F) (hRS : R ⊆ S) :
    lagrangianRelaxation F f c b lam ≤ f (S \ R) + lam * (c R - b) := by
  apply csInf_le ((pairs F).finite_toSet.image _).bddBelow
  exact ⟨(S, R), mem_pairs.mpr ⟨hS, hRS⟩, rfl⟩

theorem le_lagrangianRelaxation_iff [DecidableEq E] {F : Finset (Finset E)} (hF : F.Nonempty)
    (f c : Finset E → ℝ) (b lam m : ℝ) :
    m ≤ lagrangianRelaxation F f c b lam ↔
      ∀ S ∈ F, ∀ R ⊆ S, m ≤ f (S \ R) + lam * (c R - b) := by
  have hne : ((fun p : Finset E × Finset E ↦ f (p.1 \ p.2) + lam * (c p.2 - b)) ''
      (pairs F : Set _)).Nonempty :=
    (pairs_nonempty hF).to_set.image _
  rw [lagrangianRelaxation, le_csInf_iff ((pairs F).finite_toSet.image _).bddBelow hne]
  constructor
  · intro h S hS R hRS
    exact h _ ⟨(S, R), mem_pairs.mpr ⟨hS, hRS⟩, rfl⟩
  · rintro h _ ⟨⟨S, R⟩, hp, rfl⟩
    obtain ⟨hS, hRS⟩ := mem_pairs.mp hp
    exact h S hS R hRS

/-- Identity `Φ(λ) = L(λ) - λ * b` (`main.tex:627`). -/
theorem lagrangianRelaxation_eq_innerMin_sub [DecidableEq E] {F : Finset (Finset E)}
    (hF : F.Nonempty) (f c : Finset E → ℝ) (b lam : ℝ) :
    lagrangianRelaxation F f c b lam = innerMin F f c lam - lam * b := by
  apply le_antisymm
  · obtain ⟨S, hS, R, hRS, hval⟩ := exists_innerMin_attainer hF f c lam
    calc lagrangianRelaxation F f c b lam
        ≤ f (S \ R) + lam * (c R - b) := lagrangianRelaxation_le f c b lam hS hRS
      _ = (f (S \ R) + lam * c R) - lam * b := by ring
      _ = innerMin F f c lam - lam * b := by rw [hval]
  · rw [le_lagrangianRelaxation_iff hF]
    intro S hS R hRS
    have hle := innerMin_le f c lam hS hRS
    linarith

theorem truncatedSetFn_le [DecidableEq E] (f c : Finset E → ℝ) (lam : ℝ) {S R : Finset E}
    (hRS : R ⊆ S) :
    truncatedSetFn f c lam S ≤ f (S \ R) + lam * c R := by
  apply csInf_le (S.powerset.finite_toSet.image _).bddBelow
  exact ⟨R, Finset.mem_coe.mpr (Finset.mem_powerset.mpr hRS), rfl⟩

theorem le_truncatedSetFn_iff [DecidableEq E] (f c : Finset E → ℝ) (lam : ℝ) (S : Finset E)
    (m : ℝ) :
    m ≤ truncatedSetFn f c lam S ↔ ∀ R ⊆ S, m ≤ f (S \ R) + lam * c R := by
  have hne : ((fun R : Finset E ↦ f (S \ R) + lam * c R) '' (S.powerset : Set _)).Nonempty :=
    ⟨f (S \ ∅) + lam * c ∅, ∅, Finset.mem_coe.mpr (Finset.empty_mem_powerset S), rfl⟩
  rw [truncatedSetFn, le_csInf_iff (S.powerset.finite_toSet.image _).bddBelow hne]
  constructor
  · intro h R hRS
    exact h _ ⟨R, Finset.mem_coe.mpr (Finset.mem_powerset.mpr hRS), rfl⟩
  · rintro h _ ⟨R, hR, rfl⟩
    exact h R (Finset.mem_powerset.mp (Finset.mem_coe.mp hR))

theorem exists_truncatedSetFn_attainer [DecidableEq E] (f c : Finset E → ℝ) (lam : ℝ)
    (S : Finset E) :
    ∃ R ⊆ S, f (S \ R) + lam * c R = truncatedSetFn f c lam S := by
  have hpow : S.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset S⟩
  obtain ⟨R, hR, hval⟩ := exists_mem_eq_sInf_image hpow (fun R : Finset E ↦ f (S \ R) + lam * c R)
  exact ⟨R, Finset.mem_powerset.mp hR, hval⟩

/-- `L(λ) = min_{S ∈ F} f_λ(S)` for any set-function objective `f` and cost `c`. -/
theorem innerMin_eq_sInf_truncatedSetFn [DecidableEq E] {F : Finset (Finset E)}
    (hF : F.Nonempty) (f c : Finset E → ℝ) (lam : ℝ) :
    innerMin F f c lam = sInf (truncatedSetFn f c lam '' (F : Set _)) := by
  have hne : (truncatedSetFn f c lam '' (F : Set _)).Nonempty := hF.to_set.image _
  apply le_antisymm
  · rw [le_csInf_iff (F.finite_toSet.image _).bddBelow hne]
    rintro _ ⟨S, hS, rfl⟩
    obtain ⟨R, hRS, hval⟩ := exists_truncatedSetFn_attainer f c lam S
    rw [← hval]
    exact innerMin_le f c lam hS hRS
  · rw [le_innerMin_iff hF]
    intro S hS R hRS
    exact (csInf_le (F.finite_toSet.image _).bddBelow ⟨S, hS, rfl⟩).trans
      (truncatedSetFn_le f c lam hRS)

theorem innerMin_le_truncatedSetFn [DecidableEq E] {F : Finset (Finset E)} (hF : F.Nonempty)
    (f c : Finset E → ℝ) (lam : ℝ) {S : Finset E} (hS : S ∈ F) :
    innerMin F f c lam ≤ truncatedSetFn f c lam S := by
  rw [innerMin_eq_sInf_truncatedSetFn hF]
  exact csInf_le (F.finite_toSet.image _).bddBelow ⟨S, hS, rfl⟩

/-- Truncated-weight identity (`main.tex:631-636`): for linear weights `w` and costs `c`,
`min_{R ⊆ S} (w(S \ R) + λ * c(R)) = ∑_{e ∈ S} min {w(e), λ * c(e)} = w_λ(S)`. -/
theorem truncatedSetFn_linear [DecidableEq E] (w c : E → ℝ) (lam : ℝ) (S : Finset E) :
    truncatedSetFn (setSum w) (setSum c) lam S = setSum (truncatedWeight w c lam) S := by
  classical
  apply le_antisymm
  · set R₀ : Finset E := S.filter fun e ↦ lam * c e ≤ w e
    have hR₀ : R₀ ⊆ S := Finset.filter_subset _ S
    refine (truncatedSetFn_le (setSum w) (setSum c) lam hR₀).trans_eq ?_
    have hsplit : setSum (truncatedWeight w c lam) S =
        setSum (truncatedWeight w c lam) (S \ R₀) + setSum (truncatedWeight w c lam) R₀ :=
      (setSum_sdiff_add_setSum (truncatedWeight w c lam) hR₀).symm
    rw [hsplit]
    congr 1
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      have heS : e ∈ S := (Finset.mem_sdiff.mp he).1
      have hnot : ¬ lam * c e ≤ w e := fun hle ↦
        (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨heS, hle⟩)
      exact (min_eq_left (le_of_not_ge hnot)).symm
    · rw [setSum, setSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      exact (min_eq_right (Finset.mem_filter.mp hx).2).symm
  · rw [le_truncatedSetFn_iff]
    intro R hRS
    have hsplit : setSum (truncatedWeight w c lam) S =
        setSum (truncatedWeight w c lam) (S \ R) + setSum (truncatedWeight w c lam) R :=
      (setSum_sdiff_add_setSum (truncatedWeight w c lam) hRS).symm
    rw [hsplit]
    refine add_le_add ?_ ?_
    · exact Finset.sum_le_sum fun e _ ↦ truncatedWeight_le_weight w c lam e
    · rw [setSum, setSum, Finset.mul_sum]
      exact Finset.sum_le_sum fun e _ ↦ truncatedWeight_le_mul_cost w c lam e

/-- Inner minimization under linear weights (`main.tex:638`):
`L(λ) = min_{S ∈ F} w_λ(S)`. -/
theorem innerMin_linear_eq_min_truncatedWeight [DecidableEq E] {F : Finset (Finset E)}
    (hF : F.Nonempty) (w c : E → ℝ) (lam : ℝ) :
    innerMin F (setSum w) (setSum c) lam =
      sInf (setSum (truncatedWeight w c lam) '' (F : Set _)) := by
  rw [innerMin_eq_sInf_truncatedSetFn hF]
  congr 1
  ext v
  simp only [Set.mem_image, truncatedSetFn_linear]

theorem innerMin_linear_le_truncatedWeight [DecidableEq E] {F : Finset (Finset E)}
    (hF : F.Nonempty) (w c : E → ℝ) (lam : ℝ) {S : Finset E} (hS : S ∈ F) :
    innerMin F (setSum w) (setSum c) lam ≤ setSum (truncatedWeight w c lam) S := by
  simpa only [truncatedSetFn_linear] using
    innerMin_le_truncatedSetFn hF (setSum w) (setSum c) lam hS

/-! ### Concavity, continuity, piecewise-linearity, and existence of a finite maximizer -/

private theorem lagrangianRelaxation_eq_inf' [DecidableEq E] {F : Finset (Finset E)}
    (hF : F.Nonempty) (f c : Finset E → ℝ) (b lam : ℝ) :
    lagrangianRelaxation F f c b lam =
      (pairs F).inf' (pairs_nonempty hF) fun p ↦ f (p.1 \ p.2) + lam * (c p.2 - b) := by
  apply le_antisymm
  · obtain ⟨p, hp, hval⟩ :=
      Finset.exists_mem_eq_inf' (pairs_nonempty hF)
        (fun p : Finset E × Finset E ↦ f (p.1 \ p.2) + lam * (c p.2 - b))
    rw [hval]
    obtain ⟨hS, hRS⟩ := mem_pairs.mp hp
    exact lagrangianRelaxation_le f c b lam hS hRS
  · rw [le_lagrangianRelaxation_iff hF]
    intro S hS R hRS
    have hp : (S, R) ∈ pairs F := mem_pairs.mpr ⟨hS, hRS⟩
    exact Finset.inf'_le
      (f := fun p : Finset E × Finset E ↦ f (p.1 \ p.2) + lam * (c p.2 - b)) hp

/-- Helper: finite pointwise infimum of continuous real functions is continuous. -/
private theorem continuous_finset_inf' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {g : ι → ℝ → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x ↦ s.inf' hs (fun i ↦ g i x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hg a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    have hfun : (fun x ↦ (t.cons a ha).inf' (Finset.cons_nonempty ha) (fun i ↦ g i x)) =
        (fun x ↦ g a x ⊓ t.inf' ht (fun i ↦ g i x)) := by
      ext x
      exact Finset.inf'_cons (H := ht) (f := fun i ↦ g i x)
    rw [hfun]
    exact (hg a (Finset.mem_cons_self a t)).inf
      (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

/-- Helper: finite pointwise infimum of concave functions on a convex set is concave. -/
private theorem concaveOn_finset_inf' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {D : Set ℝ} {g : ι → ℝ → ℝ} (hg : ∀ i ∈ s, ConcaveOn ℝ D (g i)) :
    ConcaveOn ℝ D (fun x ↦ s.inf' hs (fun i ↦ g i x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hg a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    have hfun : (fun x ↦ (t.cons a ha).inf' (Finset.cons_nonempty ha) (fun i ↦ g i x)) =
        (fun x ↦ g a x ⊓ t.inf' ht (fun i ↦ g i x)) := by
      ext x
      exact Finset.inf'_cons (H := ht) (f := fun i ↦ g i x)
    rw [hfun]
    exact (hg a (Finset.mem_cons_self a t)).inf
      (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

/-- `Φ(λ)` is continuous on `ℝ` (`main.tex:640-641`). -/
@[fun_prop]
theorem continuous_lagrangianRelaxation [DecidableEq E] {F : Finset (Finset E)}
    (hF : F.Nonempty) (f c : Finset E → ℝ) (b : ℝ) :
    Continuous (lagrangianRelaxation F f c b) := by
  have hfun : lagrangianRelaxation F f c b =
      fun lam ↦ (pairs F).inf' (pairs_nonempty hF) fun p ↦ f (p.1 \ p.2) + lam * (c p.2 - b) := by
    ext lam
    exact lagrangianRelaxation_eq_inf' hF f c b lam
  rw [hfun]
  refine continuous_finset_inf' (pairs_nonempty hF) fun p _ ↦ ?_
  fun_prop

/-- `Φ(λ)` is concave on `ℝ` as the lower envelope of finitely many affine functions
(`main.tex:640-641`). -/
theorem concaveOn_lagrangianRelaxation [DecidableEq E] {F : Finset (Finset E)}
    (hF : F.Nonempty) (f c : Finset E → ℝ) (b : ℝ) :
    ConcaveOn ℝ Set.univ (lagrangianRelaxation F f c b) := by
  have hfun : lagrangianRelaxation F f c b =
      fun lam ↦ (pairs F).inf' (pairs_nonempty hF) fun p ↦ f (p.1 \ p.2) + lam * (c p.2 - b) := by
    ext lam
    exact lagrangianRelaxation_eq_inf' hF f c b lam
  rw [hfun]
  refine concaveOn_finset_inf' (pairs_nonempty hF) fun p _ ↦ ?_
  refine ⟨convex_univ, fun x _ y _ a b' _ _ hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hlin : f (p.1 \ p.2) + (a * x + b' * y) * (c p.2 - b) =
      a * (f (p.1 \ p.2) + x * (c p.2 - b)) + b' * (f (p.1 \ p.2) + y * (c p.2 - b)) := by
    calc f (p.1 \ p.2) + (a * x + b' * y) * (c p.2 - b)
        = (a + b') * f (p.1 \ p.2) + (a * x + b' * y) * (c p.2 - b) := by rw [hab, one_mul]
      _ = a * (f (p.1 \ p.2) + x * (c p.2 - b)) + b' * (f (p.1 \ p.2) + y * (c p.2 - b)) := by
          ring
  exact hlin.ge

/-- `Φ(λ)` is concave on `[0, ∞)` (`main.tex:640-641`). -/
theorem concaveOn_Ici_lagrangianRelaxation [DecidableEq E] {F : Finset (Finset E)}
    (hF : F.Nonempty) (f c : Finset E → ℝ) (b : ℝ) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (lagrangianRelaxation F f c b) :=
  (concaveOn_lagrangianRelaxation hF f c b).subset (Set.subset_univ _) (convex_Ici 0)

/-- Finite piecewise-linearity (lower envelope of finitely many affine functions): at every `λ`,
`Φ(λ)` equals one of the finitely many affine functions `lam ↦ f(S \ R) + lam * (c(R) - b)`
and lies below all of them (`main.tex:640-641`). -/
theorem lagrangianRelaxation_is_lower_envelope [DecidableEq E] {F : Finset (Finset E)}
    (hF : F.Nonempty) (f c : Finset E → ℝ) (b lam : ℝ) :
    (∀ p ∈ pairs F, lagrangianRelaxation F f c b lam ≤ f (p.1 \ p.2) + lam * (c p.2 - b)) ∧
    ∃ p ∈ pairs F, lagrangianRelaxation F f c b lam = f (p.1 \ p.2) + lam * (c p.2 - b) := by
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · obtain ⟨hS, hRS⟩ := mem_pairs.mp hp
    exact lagrangianRelaxation_le f c b lam hS hRS
  · obtain ⟨S, hS, R, hRS, hval⟩ := exists_innerMin_attainer hF f c lam
    refine ⟨(S, R), mem_pairs.mpr ⟨hS, hRS⟩, ?_⟩
    rw [lagrangianRelaxation_eq_innerMin_sub hF, ← hval]
    ring

/-- Existence of a finite maximizer `λ* ≥ 0` of `Φ` on `[0, ∞)` whenever `f, c ≥ 0`, `c(∅) = 0`,
and `b ≥ 0`. -/
theorem exists_isLagrangianMaximizer [DecidableEq E] {F : Finset (Finset E)} (hF : F.Nonempty)
    {f c : Finset E → ℝ} (hf : ∀ A, 0 ≤ f A) (hc : ∀ A, 0 ≤ c A) (hc0 : c ∅ = 0)
    {b : ℝ} (hb : 0 ≤ b) :
    ∃ lam : ℝ, IsLagrangianMaximizer F f c b lam := by
  classical
  have ⟨S₀, hS₀⟩ := hF
  set M : ℝ := (pairs F).sup' (pairs_nonempty hF)
    (fun p ↦ if 0 < c p.2 then f S₀ / c p.2 else 0)
  have hM_nonneg : 0 ≤ M := by
    have hp₀ : (S₀, ∅) ∈ pairs F := mem_pairs.mpr ⟨hS₀, empty_subset S₀⟩
    have hle := Finset.le_sup' (f := fun p : Finset E × Finset E ↦
      if 0 < c p.2 then f S₀ / c p.2 else 0) hp₀
    simpa [hc0] using hle
  have hPhi_tail : ∀ μ : ℝ, M ≤ μ →
      lagrangianRelaxation F f c b μ ≤ lagrangianRelaxation F f c b M := by
    intro μ hMμ
    rw [lagrangianRelaxation_eq_innerMin_sub hF, lagrangianRelaxation_eq_innerMin_sub hF]
    have hL : innerMin F f c μ ≤ innerMin F f c M := by
      obtain ⟨S, hS, R, hRS, hval⟩ := exists_innerMin_attainer hF f c M
      rcases eq_or_lt_of_le (hc R) with hcR0 | hcRpos
      · calc innerMin F f c μ
            ≤ f (S \ R) + μ * c R := innerMin_le f c μ hS hRS
          _ = f (S \ R) + M * c R := by rw [← hcR0]; ring
          _ = innerMin F f c M := hval
      · have hdiv : f S₀ / c R ≤ M := by
          have hp : (S, R) ∈ pairs F := mem_pairs.mpr ⟨hS, hRS⟩
          have hle := Finset.le_sup' (f := fun p : Finset E × Finset E ↦
            if 0 < c p.2 then f S₀ / c p.2 else 0) hp
          simpa [hcRpos] using hle
        have hmul : f S₀ ≤ M * c R := (div_le_iff₀ hcRpos).mp hdiv
        calc innerMin F f c μ
            ≤ f (S₀ \ ∅) + μ * c ∅ := innerMin_le f c μ hS₀ (empty_subset S₀)
          _ = f S₀ := by simp [hc0]
          _ ≤ f (S \ R) + M * c R := by linarith [hf (S \ R)]
          _ = innerMin F f c M := hval
    nlinarith
  have hcomp : IsCompact (Set.Icc (0 : ℝ) M) := isCompact_Icc
  have hne : (Set.Icc (0 : ℝ) M).Nonempty := ⟨0, le_rfl, hM_nonneg⟩
  obtain ⟨lam, hlam_mem, hlam_max⟩ :=
    hcomp.exists_isMaxOn hne (continuous_lagrangianRelaxation hF f c b).continuousOn
  refine ⟨lam, hlam_mem.1, fun μ hμ ↦ ?_⟩
  rcases le_or_gt μ M with hle | hgt
  · exact hlam_max ⟨hμ, hle⟩
  · exact (hPhi_tail μ hgt.le).trans (hlam_max ⟨hM_nonneg, le_rfl⟩)

/-- Upper bound on `Λ` from a uniform upper bound on `Φ(λ)` for all `λ ≥ 0`. -/
theorem lagrangianDual_le_of_forall [DecidableEq E] (F : Finset (Finset E)) (f c : Finset E → ℝ)
    (b m : ℝ) (h : ∀ lam : ℝ, 0 ≤ lam → lagrangianRelaxation F f c b lam ≤ m) :
    lagrangianDual F f c b ≤ m := by
  refine csSup_le ⟨_, ⟨0, le_rfl, rfl⟩⟩ ?_
  rintro _ ⟨lam, hlam, rfl⟩
  exact h lam hlam

/-- Every maximizer `λ*` attains the Lagrangian dual value `Λ = Φ(λ*)`. -/
theorem IsLagrangianMaximizer.eq_lagrangianDual [DecidableEq E] {F : Finset (Finset E)}
    {f c : Finset E → ℝ} {b lam : ℝ} (h : IsLagrangianMaximizer F f c b lam) :
    lagrangianRelaxation F f c b lam = lagrangianDual F f c b := by
  symm
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨_, ⟨lam, h.nonneg, rfl⟩⟩ ?_ ?_
  · rintro _ ⟨μ, hμ, rfl⟩
    exact h.le_of_nonneg μ hμ
  · intro w hw
    exact ⟨_, ⟨lam, h.nonneg, rfl⟩, hw⟩

theorem lagrangianRelaxation_le_dual [DecidableEq E] {F : Finset (Finset E)} (hF : F.Nonempty)
    {f c : Finset E → ℝ} (hf : ∀ A, 0 ≤ f A) (hc : ∀ A, 0 ≤ c A) (hc0 : c ∅ = 0)
    {b lam : ℝ} (hb : 0 ≤ b) (hlam : 0 ≤ lam) :
    lagrangianRelaxation F f c b lam ≤ lagrangianDual F f c b := by
  obtain ⟨lamStar, hStar⟩ := exists_isLagrangianMaximizer hF hf hc hc0 hb
  rw [← hStar.eq_lagrangianDual]
  exact hStar.le_of_nonneg lam hlam

theorem lagrangianRelaxation_zero [DecidableEq E] {F : Finset (Finset E)} (hF : F.Nonempty)
    {f c : Finset E → ℝ} (hf : ∀ A, 0 ≤ f A) (hf0 : f ∅ = 0) (b : ℝ) :
    lagrangianRelaxation F f c b 0 = 0 := by
  apply le_antisymm
  · obtain ⟨S, hS⟩ := hF
    calc lagrangianRelaxation F f c b 0
        ≤ f (S \ S) + 0 * (c S - b) := lagrangianRelaxation_le f c b 0 hS (Subset.refl S)
      _ = 0 := by simp [hf0]
  · rw [le_lagrangianRelaxation_iff hF]
    intro S _ R _
    simpa using hf (S \ R)

theorem lagrangianDual_nonneg [DecidableEq E] {F : Finset (Finset E)} (hF : F.Nonempty)
    {f c : Finset E → ℝ} (hf : ∀ A, 0 ≤ f A) (hf0 : f ∅ = 0) (hc : ∀ A, 0 ≤ c A) (hc0 : c ∅ = 0)
    {b : ℝ} (hb : 0 ≤ b) :
    0 ≤ lagrangianDual F f c b := by
  rw [← lagrangianRelaxation_zero hF hf hf0 b (c := c)]
  exact lagrangianRelaxation_le_dual hF hf hc hc0 hb le_rfl

/-! ### Exact characterizations of `Λ > 0` for linear objectives -/

private theorem exists_small_pos_multiplier (U : Finset E) {w c : E → ℝ}
    (hc : ∀ e, 0 ≤ c e) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ e ∈ U, 0 < w e → lam * c e ≤ w e := by
  classical
  let P : Finset E := U.filter fun e ↦ 0 < w e ∧ 0 < c e
  by_cases hP : P.Nonempty
  · refine ⟨P.inf' hP fun e ↦ w e / c e, ?_, ?_⟩
    · rw [Finset.lt_inf'_iff]
      intro e he
      have hmem := (Finset.mem_filter.mp he).2
      exact div_pos hmem.1 hmem.2
    · intro e heU hwe
      rcases eq_or_lt_of_le (hc e) with hce0 | hcepos
      · rw [← hce0, mul_zero]
        exact hwe.le
      · have heP : e ∈ P := Finset.mem_filter.mpr ⟨heU, hwe, hcepos⟩
        have hle : P.inf' hP (fun x ↦ w x / c x) ≤ w e / c e :=
          Finset.inf'_le (f := fun x ↦ w x / c x) heP
        exact (le_div_iff₀ hcepos).mp hle
  · refine ⟨1, zero_lt_one, fun e heU hwe ↦ ?_⟩
    have hce0 : c e = 0 := by
      rcases eq_or_lt_of_le (hc e) with h0 | hpos
      · exact h0.symm
      · exact absurd ⟨e, Finset.mem_filter.mpr ⟨heU, hwe, hpos⟩⟩ hP
    rw [hce0, mul_zero]
    exact hwe.le

/-- For linear objectives (`w, c ≥ 0, b ≥ 0`), `Λ > 0` holds if and only if every feasible set
`S ∈ F` has positive-weight elements of total interdiction cost strictly exceeding `b`. -/
theorem lagrangianDual_pos_iff_forall_posWeight_cost_gt [DecidableEq E] {F : Finset (Finset E)}
    (hF : F.Nonempty) {w c : E → ℝ} (hw : ∀ e, 0 ≤ w e) (hc : ∀ e, 0 ≤ c e) {b : ℝ}
    (hb : 0 ≤ b) :
    0 < lagrangianDual F (setSum w) (setSum c) b ↔
      ∀ S ∈ F, b < setSum c (S.filter fun e ↦ 0 < w e) := by
  classical
  have hfw : ∀ A, 0 ≤ setSum w A := setSum_nonneg hw
  have hfc : ∀ A, 0 ≤ setSum c A := setSum_nonneg hc
  constructor
  · intro hpos S hS
    obtain ⟨lamStar, hStar⟩ := exists_isLagrangianMaximizer hF hfw hfc (setSum_empty c) hb
    have hPhi_pos : 0 < lagrangianRelaxation F (setSum w) (setSum c) b lamStar := by
      rwa [hStar.eq_lagrangianDual]
    have hlam_pos : 0 < lamStar := by
      rcases eq_or_lt_of_le hStar.nonneg with h0 | hgt
      · rw [← h0, lagrangianRelaxation_zero hF hfw (setSum_empty w) b] at hPhi_pos
        exact absurd hPhi_pos (lt_irrefl 0)
      · exact hgt
    let Spos : Finset E := S.filter fun e ↦ 0 < w e
    have hle : lagrangianRelaxation F (setSum w) (setSum c) b lamStar ≤
        setSum w (S \ Spos) + lamStar * (setSum c Spos - b) :=
      lagrangianRelaxation_le (setSum w) (setSum c) b lamStar hS (Finset.filter_subset _ S)
    have hzero : setSum w (S \ Spos) = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ ?_
      have heS : e ∈ S := (Finset.mem_sdiff.mp he).1
      have hnot : ¬ 0 < w e := fun hp ↦
        (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨heS, hp⟩)
      exact le_antisymm (not_lt.mp hnot) (hw e)
    rw [hzero, zero_add] at hle
    have hmul_pos : 0 < lamStar * (setSum c Spos - b) := lt_of_lt_of_le hPhi_pos hle
    have hsub_pos : 0 < setSum c Spos - b := pos_of_mul_pos_right hmul_pos hlam_pos.le
    linarith
  · intro hall
    let U : Finset E := F.biUnion id
    obtain ⟨lam, hlam_pos, hlam_le⟩ := exists_small_pos_multiplier U hc
    let gap : Finset E → ℝ := fun T ↦ setSum c (T.filter fun e ↦ 0 < w e) - b
    let δ : ℝ := F.inf' hF gap
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_inf'_iff]
      intro S hS
      exact sub_pos.mpr (hall S hS)
    have hPhi_pos : 0 < lagrangianRelaxation F (setSum w) (setSum c) b lam := by
      rw [lagrangianRelaxation_eq_innerMin_sub hF, innerMin_linear_eq_min_truncatedWeight hF]
      have hne : (setSum (truncatedWeight w c lam) '' (F : Set _)).Nonempty := hF.to_set.image _
      have hlb : lam * δ + lam * b ≤ sInf (setSum (truncatedWeight w c lam) '' (F : Set _)) := by
        rw [le_csInf_iff (F.finite_toSet.image _).bddBelow hne]
        rintro _ ⟨S, hS, rfl⟩
        have htrunc : setSum (truncatedWeight w c lam) S =
            lam * setSum c (S.filter fun e ↦ 0 < w e) := by
          rw [setSum, setSum, Finset.mul_sum,
            ← Finset.sum_filter_add_sum_filter_not S (fun e ↦ 0 < w e)]
          have hzero : ∑ e ∈ S.filter (fun e ↦ ¬ 0 < w e), truncatedWeight w c lam e = 0 := by
            refine Finset.sum_eq_zero fun e he ↦ ?_
            have hwe0 : w e = 0 :=
              le_antisymm (not_lt.mp (Finset.mem_filter.mp he).2) (hw e)
            simp [truncatedWeight, hwe0, mul_nonneg hlam_pos.le (hc e)]
          rw [hzero, add_zero]
          refine Finset.sum_congr rfl fun e he ↦ ?_
          have ⟨heS, hwe⟩ := Finset.mem_filter.mp he
          have heU : e ∈ U := Finset.mem_biUnion.mpr ⟨S, hS, heS⟩
          exact min_eq_right (hlam_le e heU hwe)
        rw [htrunc]
        have hδ_le : δ ≤ setSum c (S.filter fun e ↦ 0 < w e) - b := Finset.inf'_le gap hS
        have hsum_le : δ + b ≤ setSum c (S.filter fun e ↦ 0 < w e) := by linarith
        calc lam * δ + lam * b = lam * (δ + b) := by ring
          _ ≤ lam * setSum c (S.filter fun e ↦ 0 < w e) :=
              mul_le_mul_of_nonneg_left hsum_le hlam_pos.le
      have hpos_mul : 0 < lam * δ := mul_pos hlam_pos hδ_pos
      linarith
    exact lt_of_lt_of_le hPhi_pos
      (lagrangianRelaxation_le_dual hF hfw hfc (setSum_empty c) hb hlam_pos.le)

/-- For linear objectives (`w, c ≥ 0, b ≥ 0`), `Λ > 0 ↔ OPT > 0`. -/
theorem lagrangianDual_pos_iff_opt_pos [DecidableEq E] {F : Finset (Finset E)} (hF : F.Nonempty)
    {w c : E → ℝ} (hw : ∀ e, 0 ≤ w e) (hc : ∀ e, 0 ≤ c e) {b : ℝ} (hb : 0 ≤ b) :
    0 < lagrangianDual F (setSum w) (setSum c) b ↔
      0 < interdictionOpt F (setSum w) (setSum c) b := by
  classical
  have hc0 : setSum c ∅ ≤ b := by simpa using hb
  rw [lagrangianDual_pos_iff_forall_posWeight_cost_gt hF hw hc hb]
  constructor
  · intro hall
    obtain ⟨S, R, ⟨hS, hRS, hRcost⟩, hval⟩ := exists_isOptimalSolution hF (setSum w) hc0
    rw [← hval]
    by_contra hnot
    have hzero : setSum w (S \ R) = 0 :=
      le_antisymm (not_lt.mp hnot) (setSum_nonneg hw (S \ R))
    have hsub : S.filter (fun e ↦ 0 < w e) ⊆ R := by
      intro e he
      obtain ⟨heS, hwe⟩ := Finset.mem_filter.mp he
      by_contra heR
      have hesdiff : e ∈ S \ R := Finset.mem_sdiff.mpr ⟨heS, heR⟩
      have hle : w e ≤ setSum w (S \ R) :=
        Finset.single_le_sum (fun x _ ↦ hw x) hesdiff
      linarith
    have hle : setSum c (S.filter fun e ↦ 0 < w e) ≤ b :=
      (setSum_mono hc hsub).trans hRcost
    exact not_lt_of_ge hle (hall S hS)
  · intro hopt S hS
    by_contra hle
    have hcost : setSum c (S.filter fun e ↦ 0 < w e) ≤ b := not_lt.mp hle
    have hfeas : IsFeasiblePair F (setSum c) b S (S.filter fun e ↦ 0 < w e) :=
      ⟨hS, Finset.filter_subset _ S, hcost⟩
    have hzero : setSum w (S \ S.filter fun e ↦ 0 < w e) = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ ?_
      have heS : e ∈ S := (Finset.mem_sdiff.mp he).1
      have hnot : ¬ 0 < w e := fun hp ↦
        (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨heS, hp⟩)
      exact le_antisymm (not_lt.mp hnot) (hw e)
    have hle_opt := interdictionOpt_le (f := setSum w) hfeas
    rw [hzero] at hle_opt
    linarith

/-- When all element weights are strictly positive (`w > 0`), `Λ > 0` holds if and only if
every feasible set `S ∈ F` has interdiction cost `c(S) > b` (`main.tex:617, 766-768`). -/
theorem lagrangianDual_pos_iff_forall_cost_gt [DecidableEq E] {F : Finset (Finset E)}
    (hF : F.Nonempty) {w c : E → ℝ} (hw : ∀ e, 0 < w e) (hc : ∀ e, 0 ≤ c e) {b : ℝ}
    (hb : 0 ≤ b) :
    0 < lagrangianDual F (setSum w) (setSum c) b ↔ ∀ S ∈ F, b < setSum c S := by
  classical
  rw [lagrangianDual_pos_iff_forall_posWeight_cost_gt hF (fun e ↦ (hw e).le) hc hb]
  refine forall₂_congr fun S _ ↦ ?_
  have hfilt : S.filter (fun e ↦ 0 < w e) = S :=
    Finset.filter_true_of_mem fun e _ ↦ hw e
  rw [hfilt]

/-! ### Knapsack deletion subproblem and strict `2`-approximate candidate family -/

/-- Per-set knapsack deletion optimum `g_b(S) = min { f(S \ R) | R ⊆ S, c(R) ≤ b }`
(Figure 4.1, `main.tex:738`). -/
noncomputable def knapsackDeletionVal [DecidableEq E] (f c : Finset E → ℝ) (b : ℝ)
    (S : Finset E) : ℝ :=
  sInf ((fun R : Finset E ↦ f (S \ R)) '' ((S.powerset.filter fun R ↦ c R ≤ b) : Set _))

theorem knapsackDeletionVal_le [DecidableEq E] (f : Finset E → ℝ) {c : Finset E → ℝ} {b : ℝ}
    {S R : Finset E} (hRS : R ⊆ S) (hR : c R ≤ b) :
    knapsackDeletionVal f c b S ≤ f (S \ R) := by
  classical
  apply csInf_le ((S.powerset.filter fun R ↦ c R ≤ b).finite_toSet.image _).bddBelow
  exact ⟨R, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hRS, hR⟩), rfl⟩

theorem le_knapsackDeletionVal_iff [DecidableEq E] (f : Finset E → ℝ) {c : Finset E → ℝ} {b : ℝ}
    (hc0 : c ∅ ≤ b) (S : Finset E) (m : ℝ) :
    m ≤ knapsackDeletionVal f c b S ↔ ∀ R ⊆ S, c R ≤ b → m ≤ f (S \ R) := by
  classical
  have hne : ((fun R : Finset E ↦ f (S \ R)) ''
      ((S.powerset.filter fun R ↦ c R ≤ b) : Set _)).Nonempty :=
    ⟨f (S \ ∅), ∅, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.empty_mem_powerset S, hc0⟩), rfl⟩
  rw [knapsackDeletionVal,
    le_csInf_iff ((S.powerset.filter fun R ↦ c R ≤ b).finite_toSet.image _).bddBelow hne]
  constructor
  · intro h R hRS hR
    exact h _ ⟨R, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hRS, hR⟩), rfl⟩
  · rintro h _ ⟨R, hR, rfl⟩
    obtain ⟨hRS, hRc⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hR)
    exact h R (Finset.mem_powerset.mp hRS) hRc

theorem exists_knapsackDeletionVal_attainer [DecidableEq E] (f : Finset E → ℝ)
    {c : Finset E → ℝ} {b : ℝ} (hc0 : c ∅ ≤ b) (S : Finset E) :
    ∃ R ⊆ S, c R ≤ b ∧ f (S \ R) = knapsackDeletionVal f c b S := by
  classical
  have hne : (S.powerset.filter fun R ↦ c R ≤ b).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset S, hc0⟩⟩
  obtain ⟨R, hR, hval⟩ := exists_mem_eq_sInf_image hne (fun R : Finset E ↦ f (S \ R))
  obtain ⟨hRS, hRc⟩ := Finset.mem_filter.mp hR
  exact ⟨R, Finset.mem_powerset.mp hRS, hRc, hval⟩

/-- Strict `2`-approximate candidate family `{S ∈ F | f_λ(S) < 2 * L(λ)}`
(Theorem 3.1 & Figure 4.1, `main.tex:696-697, 736`). -/
noncomputable def strictTwoApproxFamily [DecidableEq E] (F : Finset (Finset E))
    (f c : Finset E → ℝ) (lam : ℝ) : Finset (Finset E) :=
  by classical exact F.filter fun S ↦ truncatedSetFn f c lam S < 2 * innerMin F f c lam

theorem mem_strictTwoApproxFamily [DecidableEq E] {F : Finset (Finset E)} {f c : Finset E → ℝ}
    {lam : ℝ} {S : Finset E} :
    S ∈ strictTwoApproxFamily F f c lam ↔
      S ∈ F ∧ truncatedSetFn f c lam S < 2 * innerMin F f c lam := by
  classical
  simp [strictTwoApproxFamily]

theorem mem_strictTwoApproxFamily_linear [DecidableEq E] {F : Finset (Finset E)}
    {w c : E → ℝ} {lam : ℝ} {S : Finset E} :
    S ∈ strictTwoApproxFamily F (setSum w) (setSum c) lam ↔
      S ∈ F ∧ setSum (truncatedWeight w c lam) S < 2 * innerMin F (setSum w) (setSum c) lam := by
  rw [mem_strictTwoApproxFamily, truncatedSetFn_linear]

end Papers.arxiv_2604_23334
