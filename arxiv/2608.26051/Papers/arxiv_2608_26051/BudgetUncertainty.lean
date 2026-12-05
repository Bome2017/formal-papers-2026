module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bradley Sturt, "The Value of Human
   Expertise", arXiv:2608.26051, https://arxiv.org/abs/2608.26051. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.HypergraphBlocker
public import PaperLib.Optimization.Robust.BudgetedUncertainty.Basic
public import PaperLib.Optimization.Robust.BudgetedUncertainty.ExtremePoints
public import Papers.arxiv_2608_26051.Theory

import Mathlib.Data.Fin.VecNotation

/-!
# Combinatorial Optimization with Budget Uncertainty Sets

Problem setting, cost-space and negation bridges, support-disjointness characterizations,
hitting-set bounds, extreme-point structure, and separating instances for robust combinatorial
minimization over `Optimization.budgetPolytope` and `Optimization.budgetedUncertaintySet`
(Bradley Sturt, *The Value of Human Expertise*, `arXiv:2608.26051`, §5 and Appendix C).

## Main declarations

* **Problem setting and bridges (§5.1)**:
  `Papers.arxiv_2608_26051.nonRobustCost`, `Papers.arxiv_2608_26051.combCost`,
  `Papers.arxiv_2608_26051.nonRobustMin`, `Papers.arxiv_2608_26051.combNominalMin`,
  `Papers.arxiv_2608_26051.reducedBudgetSet`, `Papers.arxiv_2608_26051.combWorstCost`,
  `Papers.arxiv_2608_26051.combRobustMin`, `Papers.arxiv_2608_26051.combReducedRobustMin`,
  `Papers.arxiv_2608_26051.combMaxMinVal`, `Papers.arxiv_2608_26051.budgetThresholdInterval`,
  `Papers.arxiv_2608_26051.negCombPayoff`,
  `Papers.arxiv_2608_26051.image_reducedBudgetSet_eq`,
  `Papers.arxiv_2608_26051.combRobustMin_eq_costSpace`,
  `Papers.arxiv_2608_26051.combReducedRobustMin_eq_costSpace`,
  `Papers.arxiv_2608_26051.reducedBudgetSet_nonempty_iff`,
  `Papers.arxiv_2608_26051.combMaxMinVal_le_combReducedRobustMin`,
  `Papers.arxiv_2608_26051.combReducedRobustMin_combMaxMinVal_eq`,
  `Papers.arxiv_2608_26051.valueOfHumanExpertise_negCombPayoff`.
* **Structural characterizations (§5.2, Appendix C)**:
  `Papers.arxiv_2608_26051.nonRobustMin_le_combMaxMinVal`,
  `Papers.arxiv_2608_26051.reducedBudgetSet_eq_self_of_le`,
  `Papers.arxiv_2608_26051.combWorstCost_reducedBudgetSet_lt_iff`,
  `Papers.arxiv_2608_26051.existsUnique_isMaxOn_combCost_of_injOn`,
  `Papers.arxiv_2608_26051.combReducedRobustMin_lt_combRobustMin`,
  `Papers.arxiv_2608_26051.combReducedRobustMin_lt_of_card_and_disjoint`,
  `Papers.arxiv_2608_26051.combReducedRobustMin_lt_of_unique_and_disjoint`,
  `Papers.arxiv_2608_26051.combNominalMin_eq_nonRobustMin_of_cond`.
* **Hitting-set bounds and separating instances (§5.2, Appendix C)**:
  `Papers.arxiv_2608_26051.nearOptFamily`, `Papers.arxiv_2608_26051.hittingSetNum`,
  `Papers.arxiv_2608_26051.reducedBudgetSet_eq_nearOptFamily`,
  `Papers.arxiv_2608_26051.isLeast_hittingSetNum_zero_one`,
  `Papers.arxiv_2608_26051.hittingSetNum_eq_sInf_zero_one`,
  `Papers.arxiv_2608_26051.reducedBudgetSet_inter_zero_one_eq_empty`,
  `Papers.arxiv_2608_26051.combReducedRobustMin_lt_of_gt_hittingSetNum`,
  `Papers.arxiv_2608_26051.disjoint_paths_budget_improvement_example`,
  `Papers.arxiv_2608_26051.intersecting_triples_hittingSet_improvement_example`.

## Source correspondence

* `sections/casestudy_assortment.tex` &
  `sections/appendix_proofs_structure.tex`:
  `\label{sec:applications:optimizercurse:setting}`, `\eqref{prob:lp}`,
  `\eqref{line:budget_uncertaintyset}`, `\eqref{prob:lp_eta}`, `\eqref{line:comb_unc_eta}`,
  `\eqref{prob:lp_robust_exchange}`, `\eqref{prob:lp_robust}`, `\eqref{prob:nonrobust}`,
  `\eqref{line:H}`, `\eqref{line:unnec}`,
  `\eqref{prob:nonrobust_old}`, `\eqref{line:hittingset}`, `\label{prop:hitting}`.

## Formalization Notes

None.
-/

public section

open PaperLib

namespace Papers.arxiv_2608_26051

section SettingAndBridge

/-- Non-robust combinatorial objective `∑ j ∈ I, cHat j`. -/
def nonRobustCost {ι : Type*} (cHat : ι → ℝ) (I : Finset ι) : ℝ := ∑ j ∈ I, cHat j

/-- Perturbed combinatorial cost `∑ j ∈ I, (cHat j + d j * z j)`. -/
def combCost {ι : Type*} (cHat d : ι → ℝ) (I : Finset ι) (z : ι → ℝ) : ℝ :=
  ∑ j ∈ I, (cHat j + d j * z j)

/-- Optimal value of the non-robust combinatorial minimization problem. -/
noncomputable def nonRobustMin {ι : Type*} (ℐ : Set (Finset ι)) (cHat : ι → ℝ) : ℝ :=
  sInf (nonRobustCost cHat '' ℐ)

/-- Optimal value of the nominal combinatorial problem at realization `z`. -/
noncomputable def combNominalMin {ι : Type*} (ℐ : Set (Finset ι)) (cHat d : ι → ℝ)
    (z : ι → ℝ) : ℝ := sInf ((fun I ↦ combCost cHat d I z) '' ℐ)

/-- Reduced budget uncertainty set
`{z ∈ Optimization.budgetPolytope ι (Γ : ℝ) | ∀ I ∈ ℐ, η ≤ combCost cHat d I z}`. -/
def reducedBudgetSet {ι : Type*} [Fintype ι] (ℐ : Set (Finset ι)) (cHat d : ι → ℝ) (Γ : ℕ)
    (η : ℝ) : Set (ι → ℝ) :=
  {z ∈ Optimization.budgetPolytope ι (Γ : ℝ) | ∀ I ∈ ℐ, η ≤ combCost cHat d I z}

/-- Worst-case combinatorial cost `sup_{z ∈ S} combCost cHat d I z` of `I` over `S`. -/
noncomputable def combWorstCost {ι : Type*} (cHat d : ι → ℝ) (S : Set (ι → ℝ))
    (I : Finset ι) : ℝ := sSup ((combCost cHat d I) '' S)

/-- Optimal value of the robust combinatorial minimization problem over
`Optimization.budgetPolytope`. -/
noncomputable def combRobustMin {ι : Type*} [Fintype ι] (ℐ : Set (Finset ι)) (cHat d : ι → ℝ)
    (Γ : ℕ) : ℝ := sInf ((combWorstCost cHat d (Optimization.budgetPolytope ι (Γ : ℝ))) '' ℐ)

/-- Optimal value of the reduced robust combinatorial minimization problem at threshold `η`. -/
noncomputable def combReducedRobustMin {ι : Type*} [Fintype ι] (ℐ : Set (Finset ι))
    (cHat d : ι → ℝ) (Γ : ℕ) (η : ℝ) : ℝ :=
  sInf ((combWorstCost cHat d (reducedBudgetSet ℐ cHat d Γ η)) '' ℐ)

/-- Max-min value
`sup_{z ∈ Optimization.budgetPolytope ι (Γ : ℝ)} inf_{I ∈ ℐ} combCost cHat d I z`. -/
noncomputable def combMaxMinVal {ι : Type*} [Fintype ι] (ℐ : Set (Finset ι)) (cHat d : ι → ℝ)
    (Γ : ℕ) : ℝ := sSup ((combNominalMin ℐ cHat d) '' Optimization.budgetPolytope ι (Γ : ℝ))

/-- Half-open interval `(nonRobustMin ℐ cHat, combMaxMinVal ℐ cHat d Γ]` of informative beliefs. -/
noncomputable def budgetThresholdInterval {ι : Type*} [Fintype ι] (ℐ : Set (Finset ι))
    (cHat d : ι → ℝ) (Γ : ℕ) : Set ℝ :=
  Set.Ioc (nonRobustMin ℐ cHat) (combMaxMinVal ℐ cHat d Γ)

/-- Negated combinatorial cost `-combCost cHat d I z` bridging minimization to maximization. -/
def negCombPayoff {ι : Type*} (cHat d : ι → ℝ) (I : Finset ι) (z : ι → ℝ) : ℝ :=
  -combCost cHat d I z

variable {ι : Type*}

theorem nonRobustCost_def (cHat : ι → ℝ) : nonRobustCost cHat = fun I ↦ ∑ j ∈ I, cHat j := by rfl

@[simp, grind =] theorem nonRobustCost_apply (cHat : ι → ℝ) (I : Finset ι) :
    nonRobustCost cHat I = ∑ j ∈ I, cHat j := by rfl

theorem combCost_def (cHat d : ι → ℝ) :
    combCost cHat d = fun I z ↦ ∑ j ∈ I, (cHat j + d j * z j) := by rfl

@[simp, grind =] theorem combCost_apply (cHat d : ι → ℝ) (I : Finset ι) (z : ι → ℝ) :
    combCost cHat d I z = ∑ j ∈ I, (cHat j + d j * z j) := by rfl

theorem combCost_eq_nonRobustCost_add (cHat d : ι → ℝ) (I : Finset ι) (z : ι → ℝ) :
    combCost cHat d I z = nonRobustCost cHat I + ∑ j ∈ I, d j * z j := by
  rw [combCost_apply, nonRobustCost_apply, Finset.sum_add_distrib]

theorem nonRobustMin_def (ℐ : Set (Finset ι)) (cHat : ι → ℝ) :
    nonRobustMin ℐ cHat = sInf (nonRobustCost cHat '' ℐ) := by rfl

theorem combNominalMin_def (ℐ : Set (Finset ι)) (cHat d : ι → ℝ) (z : ι → ℝ) :
    combNominalMin ℐ cHat d z = sInf ((fun I ↦ combCost cHat d I z) '' ℐ) := by rfl

theorem reducedBudgetSet_def [Fintype ι] (ℐ : Set (Finset ι)) (cHat d : ι → ℝ) (Γ : ℕ)
    (η : ℝ) : reducedBudgetSet ℐ cHat d Γ η =
      {z ∈ Optimization.budgetPolytope ι (Γ : ℝ) | ∀ I ∈ ℐ, η ≤ combCost cHat d I z} := by rfl

@[simp, grind =] theorem mem_reducedBudgetSet_iff [Fintype ι] {ℐ : Set (Finset ι)}
    {cHat d : ι → ℝ} {Γ : ℕ} {η : ℝ} {z : ι → ℝ} :
    z ∈ reducedBudgetSet ℐ cHat d Γ η ↔
      z ∈ Optimization.budgetPolytope ι (Γ : ℝ) ∧ ∀ I ∈ ℐ, η ≤ combCost cHat d I z := by rfl

theorem combWorstCost_def (cHat d : ι → ℝ) (S : Set (ι → ℝ)) (I : Finset ι) :
    combWorstCost cHat d S I = sSup ((combCost cHat d I) '' S) := by rfl

theorem combRobustMin_def [Fintype ι] (ℐ : Set (Finset ι)) (cHat d : ι → ℝ) (Γ : ℕ) :
    combRobustMin ℐ cHat d Γ =
      sInf ((combWorstCost cHat d (Optimization.budgetPolytope ι (Γ : ℝ))) '' ℐ) := by rfl

theorem combReducedRobustMin_def [Fintype ι] (ℐ : Set (Finset ι)) (cHat d : ι → ℝ)
    (Γ : ℕ) (η : ℝ) : combReducedRobustMin ℐ cHat d Γ η =
      sInf ((combWorstCost cHat d (reducedBudgetSet ℐ cHat d Γ η)) '' ℐ) := by rfl

theorem combMaxMinVal_def [Fintype ι] (ℐ : Set (Finset ι)) (cHat d : ι → ℝ) (Γ : ℕ) :
    combMaxMinVal ℐ cHat d Γ =
      sSup ((combNominalMin ℐ cHat d) '' Optimization.budgetPolytope ι (Γ : ℝ)) := by rfl

theorem budgetThresholdInterval_def [Fintype ι] (ℐ : Set (Finset ι)) (cHat d : ι → ℝ)
    (Γ : ℕ) : budgetThresholdInterval ℐ cHat d Γ =
      Set.Ioc (nonRobustMin ℐ cHat) (combMaxMinVal ℐ cHat d Γ) := by rfl

@[simp, grind =] theorem mem_budgetThresholdInterval_iff [Fintype ι] {ℐ : Set (Finset ι)}
    {cHat d : ι → ℝ} {Γ : ℕ} {η : ℝ} :
    η ∈ budgetThresholdInterval ℐ cHat d Γ ↔
      nonRobustMin ℐ cHat < η ∧ η ≤ combMaxMinVal ℐ cHat d Γ := by rfl

theorem negCombPayoff_def (cHat d : ι → ℝ) :
    negCombPayoff cHat d = fun I z ↦ -combCost cHat d I z := by rfl

@[simp, grind =] theorem negCombPayoff_apply (cHat d : ι → ℝ) (I : Finset ι) (z : ι → ℝ) :
    negCombPayoff cHat d I z = -combCost cHat d I z := by rfl

private lemma mem_support_iff_pos_of_mem_budgetPolytope [Fintype ι] {Γ : ℕ} {z : ι → ℝ}
    (hz : z ∈ Optimization.budgetPolytope ι (Γ : ℝ)) {j : ι} :
    j ∈ Function.support z ↔ 0 < z j :=
  Function.mem_support.trans
    ⟨fun hne ↦ lt_of_le_of_ne ((Optimization.mem_budgetPolytope_iff.mp hz).1 j).1 hne.symm,
      ne_of_gt⟩

private lemma continuous_sum_pi {α : Type*} [TopologicalSpace α] (s : Finset ι) (g : ι → α → ℝ)
    (hg : ∀ j ∈ s, Continuous (g j)) : Continuous fun a ↦ ∑ j ∈ s, g j a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert j t hjt ih =>
    simp only [Finset.sum_insert hjt]
    exact (hg j (Finset.mem_insert_self j t)).add (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma continuous_combCost (cHat d : ι → ℝ) (I : Finset ι) :
    Continuous (combCost cHat d I) := by
  rw [combCost_def]
  exact continuous_sum_pi I _ fun j _ ↦
    continuous_const.add (continuous_const.mul (continuous_apply j))

private lemma combCost_affine (cHat d : ι → ℝ) (I : Finset ι) (z₁ z₂ : ι → ℝ) {a b : ℝ}
    (hab : a + b = 1) :
    combCost cHat d I (a • z₁ + b • z₂) = a * combCost cHat d I z₁ + b * combCost cHat d I z₂ := by
  simp only [combCost_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc cHat j + d j * (a * z₁ j + b * z₂ j)
      = (a + b) * cHat j + d j * (a * z₁ j + b * z₂ j) := by rw [hab, one_mul]
    _ = a * (cHat j + d j * z₁ j) + b * (cHat j + d j * z₂ j) := by ring

private lemma isCompact_reducedBudgetSet [Fintype ι] (ℐ : Set (Finset ι)) (cHat d : ι → ℝ)
    (Γ : ℕ) (η : ℝ) : IsCompact (reducedBudgetSet ℐ cHat d Γ η) := by
  have hset : reducedBudgetSet ℐ cHat d Γ η =
      Optimization.budgetPolytope ι (Γ : ℝ) ∩ ⋂ I ∈ ℐ, {z : ι → ℝ | η ≤ combCost cHat d I z} := by
    ext z; simp [mem_reducedBudgetSet_iff]
  rw [hset]
  exact (Optimization.isCompact_budgetPolytope (Γ : ℝ)).inter_right
    (isClosed_biInter fun I _ ↦ isClosed_le continuous_const (continuous_combCost cHat d I))

/-- Affine image of `reducedBudgetSet` equals the reduced cost set in
`Optimization.budgetedUncertaintySet`. -/
theorem image_reducedBudgetSet_eq [Fintype ι] (ℐ : Set (Finset ι)) (cHat d : ι → ℝ) (Γ : ℕ)
    (η : ℝ) : (fun z j ↦ cHat j + d j * z j) '' reducedBudgetSet ℐ cHat d Γ η =
      {c ∈ Optimization.budgetedUncertaintySet cHat d (Γ : ℝ) |
        ∀ I ∈ ℐ, η ≤ ∑ j ∈ I, c j} := by
  rw [Optimization.budgetedUncertaintySet_def]
  ext c; constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, (mem_reducedBudgetSet_iff.mp hz).1, rfl⟩, (mem_reducedBudgetSet_iff.mp hz).2⟩
  · rintro ⟨⟨z, hz, rfl⟩, hle⟩; exact ⟨z, mem_reducedBudgetSet_iff.mpr ⟨hz, hle⟩, rfl⟩

/-- Equivalence of cost-space and `z`-space formulations of `combRobustMin`. -/
theorem combRobustMin_eq_costSpace [Fintype ι] (ℐ : Set (Finset ι)) (cHat d : ι → ℝ) (Γ : ℕ) :
    combRobustMin ℐ cHat d Γ =
      sInf ((fun I ↦ sSup ((fun c : ι → ℝ ↦ ∑ j ∈ I, c j) ''
        Optimization.budgetedUncertaintySet cHat d (Γ : ℝ))) '' ℐ) := by
  rw [combRobustMin_def, Optimization.budgetedUncertaintySet_def]; congr 1; ext y
  simp only [Set.mem_image]
  exact exists_congr fun I ↦ and_congr_right fun _ ↦ by
    rw [combWorstCost_def, Set.image_image]; rfl

/-- Equivalence of cost-space and `z`-space formulations of `combReducedRobustMin`. -/
theorem combReducedRobustMin_eq_costSpace [Fintype ι] (ℐ : Set (Finset ι)) (cHat d : ι → ℝ)
    (Γ : ℕ) (η : ℝ) : combReducedRobustMin ℐ cHat d Γ η =
      sInf ((fun I ↦ sSup ((fun c : ι → ℝ ↦ ∑ j ∈ I, c j) ''
        {c ∈ Optimization.budgetedUncertaintySet cHat d (Γ : ℝ) |
          ∀ I' ∈ ℐ, η ≤ ∑ j ∈ I', c j})) '' ℐ) := by
  rw [combReducedRobustMin_def, ← image_reducedBudgetSet_eq]; congr 1; ext y
  simp only [Set.mem_image]
  exact exists_congr fun I ↦ and_congr_right fun _ ↦ by
    rw [combWorstCost_def, Set.image_image]; rfl

private lemma sSup_image_neg {α : Type*} (g : α → ℝ) (S : Set α) :
    sSup ((fun x ↦ -g x) '' S) = -sInf (g '' S) := by
  rw [← Set.image_image (fun y ↦ -y) g S, Set.image_neg_eq_neg, Real.sSup_neg]

private lemma sInf_image_neg {α : Type*} (g : α → ℝ) (S : Set α) :
    sInf ((fun x ↦ -g x) '' S) = -sSup (g '' S) := by
  rw [← Set.image_image (fun y ↦ -y) g S, Set.image_neg_eq_neg, Real.sInf_neg]

private lemma reducedBudgetSet_eq_neg [Fintype ι] (ℐ : Set (Finset ι)) (cHat d : ι → ℝ) (Γ : ℕ)
    (η : ℝ) : reducedBudgetSet ℐ cHat d Γ η = reducedUncertaintySet ℐ
      (Optimization.budgetPolytope ι (Γ : ℝ)) (negCombPayoff cHat d) (-η) := by
  ext z; simp [mem_reducedBudgetSet_iff, mem_reducedUncertaintySet_iff, neg_le_neg_iff]

private lemma minmaxVal_neg_eq [Fintype ι] (ℐ : Set (Finset ι)) (cHat d : ι → ℝ) (Γ : ℕ) :
    minmaxVal ℐ (Optimization.budgetPolytope ι (Γ : ℝ)) (negCombPayoff cHat d) =
      -combMaxMinVal ℐ cHat d Γ := by
  have hf : nominalOpt ℐ (negCombPayoff cHat d) = fun z ↦ -combNominalMin ℐ cHat d z :=
    funext fun z ↦ by rw [nominalOpt_def, combNominalMin_def]; exact sSup_image_neg _ ℐ
  rw [minmaxVal_def, combMaxMinVal_def, hf]; exact sInf_image_neg _ _

private lemma robustVal_neg_eq [Fintype ι] (ℐ : Set (Finset ι)) (cHat d : ι → ℝ) (Γ : ℕ) :
    robustVal ℐ (Optimization.budgetPolytope ι (Γ : ℝ)) (negCombPayoff cHat d) =
      -combRobustMin ℐ cHat d Γ := by
  have hf : worstCaseVal (Optimization.budgetPolytope ι (Γ : ℝ)) (negCombPayoff cHat d) =
      fun I ↦ -combWorstCost cHat d (Optimization.budgetPolytope ι (Γ : ℝ)) I :=
    funext fun I ↦ by rw [worstCaseVal_def, combWorstCost_def]; exact sInf_image_neg _ _
  rw [robustVal_def, combRobustMin_def, hf]; exact sSup_image_neg _ ℐ

private lemma reducedRobustVal_neg_eq [Fintype ι] (ℐ : Set (Finset ι)) (cHat d : ι → ℝ) (Γ : ℕ)
    (η : ℝ) :
    reducedRobustVal ℐ (Optimization.budgetPolytope ι (Γ : ℝ)) (negCombPayoff cHat d) (-η) =
      -combReducedRobustMin ℐ cHat d Γ η := by
  have hf : (fun I ↦ nominalCurveVal ℐ (Optimization.budgetPolytope ι (Γ : ℝ))
        (negCombPayoff cHat d) I (-η)) =
      fun I ↦ -combWorstCost cHat d (reducedBudgetSet ℐ cHat d Γ η) I :=
    funext fun I ↦ by
      rw [nominalCurveVal_def, ← reducedBudgetSet_eq_neg, combWorstCost_def]
      exact sInf_image_neg _ _
  rw [reducedRobustVal_def, combReducedRobustMin_def, hf]; exact sSup_image_neg _ ℐ

private lemma abs_combCost_le [Fintype ι] (cHat d : ι → ℝ) {Γ : ℕ} (I : Finset ι) {z : ι → ℝ}
    (hz : z ∈ Optimization.budgetPolytope ι (Γ : ℝ)) :
    |combCost cHat d I z| ≤ ∑ j : ι, (|cHat j| + |d j|) := by
  have hzb := (Optimization.mem_budgetPolytope_iff.mp hz).1
  calc |combCost cHat d I z| ≤ ∑ j ∈ I, |cHat j + d j * z j| := by
        rw [combCost_apply]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ I, (|cHat j| + |d j|) := Finset.sum_le_sum fun j _ ↦
        (abs_add_le _ _).trans (add_le_add_right (by
          rw [abs_mul, abs_of_nonneg (hzb j).1]
          exact mul_le_of_le_one_right (abs_nonneg _) (hzb j).2) _)
    _ ≤ ∑ j : ι, (|cHat j| + |d j|) :=
        Finset.sum_le_univ_sum_of_nonneg fun j ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)

private lemma negCombPayoff_regularity [Fintype ι] (ℐ : Set (Finset ι)) (cHat d : ι → ℝ)
    (Γ : ℕ) :
    BddBelow (Set.image2 (negCombPayoff cHat d) ℐ (Optimization.budgetPolytope ι (Γ : ℝ))) ∧
    BddAbove (Set.image2 (negCombPayoff cHat d) ℐ (Optimization.budgetPolytope ι (Γ : ℝ))) ∧
    (∀ I ∈ ℐ,
      LowerSemicontinuousOn (negCombPayoff cHat d I) (Optimization.budgetPolytope ι (Γ : ℝ))) ∧
    (∀ I ∈ ℐ,
      ConvexOn ℝ (Optimization.budgetPolytope ι (Γ : ℝ)) (negCombPayoff cHat d I)) := by
  let B : ℝ := ∑ j : ι, (|cHat j| + |d j|)
  refine ⟨⟨-B, ?_⟩, ⟨B, ?_⟩, fun I _ ↦
    (continuous_combCost cHat d I).neg.continuousOn.lowerSemicontinuousOn, fun I _ ↦ ?_⟩
  · rintro _ ⟨I, _, z, hz, rfl⟩; rw [negCombPayoff_apply, neg_le_neg_iff]
    exact (le_abs_self _).trans (abs_combCost_le cHat d I hz)
  · rintro _ ⟨I, _, z, hz, rfl⟩; rw [negCombPayoff_apply]
    exact (neg_le_abs _).trans (abs_combCost_le cHat d I hz)
  · refine ⟨Optimization.convex_budgetPolytope (Γ : ℝ),
      fun z₁ _ z₂ _ a b _ _ hab ↦ le_of_eq ?_⟩
    simp only [negCombPayoff_apply, combCost_affine cHat d I z₁ z₂ hab]; ring

/-- When `ℐ` is nonempty, `reducedBudgetSet` is nonempty iff `η ≤ combMaxMinVal`. -/
theorem reducedBudgetSet_nonempty_iff [Fintype ι] {ℐ : Set (Finset ι)} (hℐ : ℐ.Nonempty)
    (cHat d : ι → ℝ) (Γ : ℕ) (η : ℝ) :
    (reducedBudgetSet ℐ cHat d Γ η).Nonempty ↔ η ≤ combMaxMinVal ℐ cHat d Γ := by
  obtain ⟨_, hbA, hlsc, _⟩ := negCombPayoff_regularity ℐ cHat d Γ
  rw [reducedBudgetSet_eq_neg, reducedUncertaintySet_nonempty_iff hℐ
    (Optimization.budgetPolytope_nonempty_iff.mpr (Nat.cast_nonneg Γ))
    (Optimization.isCompact_budgetPolytope (Γ : ℝ)) hbA hlsc, minmaxVal_neg_eq, neg_le_neg_iff]

/-- Minimization lower bound: for `η ≤ combMaxMinVal`, `combMaxMinVal ≤ combReducedRobustMin`. -/
theorem combMaxMinVal_le_combReducedRobustMin [Fintype ι] {ℐ : Set (Finset ι)} (hℐ : ℐ.Nonempty)
    (cHat d : ι → ℝ) (Γ : ℕ) {η : ℝ} (hη : η ≤ combMaxMinVal ℐ cHat d Γ) :
    combMaxMinVal ℐ cHat d Γ ≤ combReducedRobustMin ℐ cHat d Γ η := by
  obtain ⟨hbB, hbA, hlsc, _⟩ := negCombPayoff_regularity ℐ cHat d Γ
  have hle := reducedRobustVal_le_minmaxVal (η := -η) hℐ
    (Optimization.budgetPolytope_nonempty_iff.mpr (Nat.cast_nonneg Γ))
    (Optimization.isCompact_budgetPolytope (Γ : ℝ)) hbB hbA hlsc
    (by rw [minmaxVal_neg_eq]; exact neg_le_neg hη)
  rwa [reducedRobustVal_neg_eq, minmaxVal_neg_eq, neg_le_neg_iff] at hle

/-- Exact attainment of `combMaxMinVal` by `combReducedRobustMin` at `η = combMaxMinVal`. -/
theorem combReducedRobustMin_combMaxMinVal_eq [Fintype ι] {ℐ : Set (Finset ι)} (hℐ : ℐ.Nonempty)
    (cHat d : ι → ℝ) (Γ : ℕ) :
    combReducedRobustMin ℐ cHat d Γ (combMaxMinVal ℐ cHat d Γ) = combMaxMinVal ℐ cHat d Γ := by
  let τ : TopologicalSpace (Finset ι) := ⊥
  have hdisc : @DiscreteTopology (Finset ι) τ := ⟨rfl⟩
  obtain ⟨hbB, hbA, hlsc, hconv⟩ := negCombPayoff_regularity ℐ cHat d Γ
  have heq := reducedRobustVal_minmaxVal_eq_minmaxVal hℐ ℐ.toFinite.isCompact
    (Optimization.budgetPolytope_nonempty_iff.mpr (Nat.cast_nonneg Γ))
    (Optimization.isCompact_budgetPolytope (Γ : ℝ)) hbB hbA
    (fun _ _ ↦ continuous_of_discreteTopology.continuousOn.upperSemicontinuousOn)
    hlsc (Optimization.convex_budgetPolytope (Γ : ℝ)) hconv
  rwa [minmaxVal_neg_eq, reducedRobustVal_neg_eq, neg_inj] at heq

/-- Value of human expertise on `negCombPayoff` equals `combRobustMin - combMaxMinVal`. -/
theorem valueOfHumanExpertise_negCombPayoff [Fintype ι] {ℐ : Set (Finset ι)} (hℐ : ℐ.Nonempty)
    (cHat d : ι → ℝ) (Γ : ℕ) :
    valueOfHumanExpertise ℐ (Optimization.budgetPolytope ι (Γ : ℝ)) (negCombPayoff cHat d) =
      combRobustMin ℐ cHat d Γ - combMaxMinVal ℐ cHat d Γ := by
  let τ : TopologicalSpace (Finset ι) := ⊥
  have hdisc : @DiscreteTopology (Finset ι) τ := ⟨rfl⟩
  obtain ⟨hbB, hbA, hlsc, hconv⟩ := negCombPayoff_regularity ℐ cHat d Γ
  rw [valueOfHumanExpertise_eq_minimaxGap hℐ ℐ.toFinite.isCompact
    (Optimization.budgetPolytope_nonempty_iff.mpr (Nat.cast_nonneg Γ))
    (Optimization.isCompact_budgetPolytope (Γ : ℝ)) hbB hbA
    (fun _ _ ↦ continuous_of_discreteTopology.continuousOn.upperSemicontinuousOn)
    hlsc (Optimization.convex_budgetPolytope (Γ : ℝ)) hconv,
    minmaxVal_neg_eq, robustVal_neg_eq]
  ring

end SettingAndBridge

section StructuralResults

variable {ι : Type*}

private lemma isMinOn_sInf_image_eq {α : Type*} {S : Set α} {g : α → ℝ} {x : α} (hx : x ∈ S)
    (hmin : IsMinOn g S x) : sInf (g '' S) = g x :=
  (hmin.isGLB hx).csInf_eq ⟨g x, Set.mem_image_of_mem g hx⟩

private lemma isMaxOn_combWorstCost_eq {S : Set (ι → ℝ)} {cHat d : ι → ℝ} {I : Finset ι}
    {z : ι → ℝ} (hz : z ∈ S) (hmax : IsMaxOn (combCost cHat d I) S z) :
    combWorstCost cHat d S I = combCost cHat d I z := by
  rw [combWorstCost_def]; exact (hmax.isLUB hz).csSup_eq ⟨_, Set.mem_image_of_mem _ hz⟩

private lemma exists_isMinOn_finset_family [Finite ι] {ℐ : Set (Finset ι)} (hℐ : ℐ.Nonempty)
    (g : Finset ι → ℝ) : ∃ IStar ∈ ℐ, IsMinOn g ℐ IStar ∧ sInf (g '' ℐ) = g IStar := by
  obtain ⟨IStar, hm, hmin⟩ :=
    Finset.exists_min_image ℐ.toFinite.toFinset g (ℐ.toFinite.toFinset_nonempty.mpr hℐ)
  have hIStar : IStar ∈ ℐ := ℐ.toFinite.mem_toFinset.mp hm
  have hmin' : IsMinOn g ℐ IStar :=
    isMinOn_iff.mpr fun I hI ↦ hmin I (ℐ.toFinite.mem_toFinset.mpr hI)
  exact ⟨IStar, hIStar, hmin', isMinOn_sInf_image_eq hIStar hmin'⟩

private lemma csInf_image_finset_le [Finite ι] {ℐ : Set (Finset ι)} (g : Finset ι → ℝ)
    {I : Finset ι} (hI : I ∈ ℐ) : sInf (g '' ℐ) ≤ g I :=
  csInf_le (ℐ.toFinite.image g).bddBelow (Set.mem_image_of_mem g hI)

private lemma exists_isMaxOn_combCost {S : Set (ι → ℝ)} (hS_ne : S.Nonempty)
    (hS_comp : IsCompact S) (cHat d : ι → ℝ) (I : Finset ι) :
    ∃ z ∈ S, IsMaxOn (combCost cHat d I) S z ∧ combWorstCost cHat d S I = combCost cHat d I z := by
  obtain ⟨z, hz, hmax⟩ :=
    (continuous_combCost cHat d I).continuousOn.upperSemicontinuousOn.exists_isMaxOn hS_ne hS_comp
  exact ⟨z, hz, hmax, isMaxOn_combWorstCost_eq hz hmax⟩

private lemma combCost_le_combWorstCost {S : Set (ι → ℝ)} (hS_comp : IsCompact S)
    (cHat d : ι → ℝ) (I : Finset ι) {z : ι → ℝ} (hz : z ∈ S) :
    combCost cHat d I z ≤ combWorstCost cHat d S I := by
  rw [combWorstCost_def]
  exact le_csSup (hS_comp.image (continuous_combCost cHat d I)).bddAbove (Set.mem_image_of_mem _ hz)

private lemma bddAbove_combNominalMin_image [Fintype ι] {ℐ : Set (Finset ι)} (hℐ : ℐ.Nonempty)
    (cHat d : ι → ℝ) (Γ : ℕ) :
    BddAbove ((combNominalMin ℐ cHat d) '' Optimization.budgetPolytope ι (Γ : ℝ)) := by
  obtain ⟨I₀, hI₀⟩ := hℐ
  refine ⟨∑ j : ι, (|cHat j| + |d j|), Set.forall_mem_image.mpr fun z hz ↦ ?_⟩
  rw [combNominalMin_def]
  exact (csInf_image_finset_le _ hI₀).trans ((le_abs_self _).trans (abs_combCost_le cHat d I₀ hz))

/-- `nonRobustMin` is a lower bound on `combMaxMinVal`. -/
theorem nonRobustMin_le_combMaxMinVal [Fintype ι] (ℐ : Set (Finset ι)) (cHat d : ι → ℝ) (Γ : ℕ) :
    nonRobustMin ℐ cHat ≤ combMaxMinVal ℐ cHat d Γ := by
  rcases ℐ.eq_empty_or_nonempty with rfl | hℐ
  · have hf : combNominalMin (∅ : Set (Finset ι)) cHat d = fun _ ↦ (0 : ℝ) :=
      funext fun _ ↦ by simp [combNominalMin_def]
    have hne : (Optimization.budgetPolytope ι (Γ : ℝ)).Nonempty :=
      Optimization.budgetPolytope_nonempty_iff.mpr (Nat.cast_nonneg Γ)
    simp [nonRobustMin_def, combMaxMinVal_def, hf, hne.image_const]
  · have h0 : combNominalMin ℐ cHat d 0 = nonRobustMin ℐ cHat := by
      simp [combNominalMin_def, nonRobustMin_def, combCost_apply]
    rw [← h0, combMaxMinVal_def]
    exact le_csSup (bddAbove_combNominalMin_image hℐ cHat d Γ)
      (Set.mem_image_of_mem _ (Optimization.zero_mem_budgetPolytope_iff.mpr (Nat.cast_nonneg Γ)))

/-- Strict inequality `nonRobustMin < combMaxMinVal` when `ℐ` is nonempty, `∅ ∉ ℐ`, `d > 0`,
and `1 ≤ Γ`. -/
theorem nonRobustMin_lt_combMaxMinVal [Fintype ι] {ℐ : Set (Finset ι)} (hℐ : ℐ.Nonempty)
    (hempty : ∅ ∉ ℐ) {cHat d : ι → ℝ} (hd : ∀ j, 0 < d j) {Γ : ℕ} (hΓ : 1 ≤ Γ) :
    nonRobustMin ℐ cHat < combMaxMinVal ℐ cHat d Γ := by
  obtain ⟨I₀, hI₀⟩ := hℐ
  have hI₀_ne : I₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ hempty (h ▸ hI₀)
  have hpos_n : 0 < Fintype.card ι := @Fintype.card_pos ι _ ⟨hI₀_ne.choose⟩
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hpos_n
  let z₀ : ι → ℝ := fun _ ↦ (Fintype.card ι : ℝ)⁻¹
  have hz₀_pos : 0 < (Fintype.card ι : ℝ)⁻¹ := inv_pos.mpr hcard_pos
  have hz₀_mem : z₀ ∈ Optimization.budgetPolytope ι (Γ : ℝ) :=
    Optimization.mem_budgetPolytope_iff.mpr
      ⟨fun _ ↦ ⟨hz₀_pos.le, inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hpos_n)⟩, by
        simp only [z₀, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_inv_cancel₀ hcard_pos.ne']
        exact Nat.one_le_cast.mpr hΓ⟩
  obtain ⟨I₁, hI₁, _, hI₁_eq⟩ := exists_isMinOn_finset_family ⟨I₀, hI₀⟩ fun I ↦ combCost cHat d I z₀
  obtain ⟨j₁, hj₁⟩ := Finset.nonempty_iff_ne_empty.mpr fun h ↦ hempty (h ▸ hI₁)
  have hpos_sum : 0 < ∑ j ∈ I₁, d j * z₀ j :=
    Finset.sum_pos' (fun j _ ↦ mul_nonneg (hd j).le hz₀_pos.le) ⟨j₁, hj₁, mul_pos (hd j₁) hz₀_pos⟩
  have hlt : nonRobustMin ℐ cHat < combNominalMin ℐ cHat d z₀ := by
    rw [combNominalMin_def, hI₁_eq, combCost_eq_nonRobustCost_add, nonRobustMin_def]
    linarith [csInf_image_finset_le (nonRobustCost cHat) hI₁]
  rw [combMaxMinVal_def]
  exact hlt.trans_le (le_csSup (bddAbove_combNominalMin_image ⟨I₀, hI₀⟩ cHat d Γ)
    (Set.mem_image_of_mem _ hz₀_mem))

/-- Nonemptiness of `budgetThresholdInterval` under standard positivity assumptions. -/
theorem budgetThresholdInterval_nonempty [Fintype ι] {ℐ : Set (Finset ι)} (hℐ : ℐ.Nonempty)
    (hempty : ∅ ∉ ℐ) {cHat d : ι → ℝ} (hd : ∀ j, 0 < d j) {Γ : ℕ} (hΓ : 1 ≤ Γ) :
    (budgetThresholdInterval ℐ cHat d Γ).Nonempty := by
  rw [budgetThresholdInterval_def, Set.nonempty_Ioc]
  exact nonRobustMin_lt_combMaxMinVal hℐ hempty hd hΓ

/-- For `η ≤ nonRobustMin ℐ cHat` and `d > 0`, `reducedBudgetSet` equals
`Optimization.budgetPolytope`. -/
theorem reducedBudgetSet_eq_self_of_le [Fintype ι] (ℐ : Set (Finset ι)) {cHat d : ι → ℝ}
    (hd : ∀ j, 0 < d j) (Γ : ℕ) {η : ℝ} (hη : η ≤ nonRobustMin ℐ cHat) :
    reducedBudgetSet ℐ cHat d Γ η = Optimization.budgetPolytope ι (Γ : ℝ) := by
  ext z; simp only [mem_reducedBudgetSet_iff, and_iff_left_iff_imp]; intro hz I hI
  have hnn : 0 ≤ ∑ j ∈ I, d j * z j := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hd j).le ((Optimization.mem_budgetPolytope_iff.mp hz).1 j).1
  rw [combCost_eq_nonRobustCost_add, nonRobustMin_def] at *
  linarith [csInf_image_finset_le (nonRobustCost cHat) hI]

/-- For `η ≤ nonRobustMin ℐ cHat` and `d > 0`, `combReducedRobustMin` equals `combRobustMin`. -/
theorem combReducedRobustMin_eq_combRobustMin_of_le [Fintype ι] (ℐ : Set (Finset ι))
    {cHat d : ι → ℝ} (hd : ∀ j, 0 < d j) (Γ : ℕ) {η : ℝ} (hη : η ≤ nonRobustMin ℐ cHat) :
    combReducedRobustMin ℐ cHat d Γ η = combRobustMin ℐ cHat d Γ := by
  rw [combReducedRobustMin_def, combRobustMin_def, reducedBudgetSet_eq_self_of_le ℐ hd Γ hη]

/-- `nonRobustMin` is a lower bound on `combReducedRobustMin` whenever `η ≤ combMaxMinVal`. -/
theorem nonRobustMin_le_combReducedRobustMin [Fintype ι] {ℐ : Set (Finset ι)} (hℐ : ℐ.Nonempty)
    (cHat d : ι → ℝ) (Γ : ℕ) {η : ℝ} (hη : η ≤ combMaxMinVal ℐ cHat d Γ) :
    nonRobustMin ℐ cHat ≤ combReducedRobustMin ℐ cHat d Γ η :=
  (nonRobustMin_le_combMaxMinVal ℐ cHat d Γ).trans
    (combMaxMinVal_le_combReducedRobustMin hℐ cHat d Γ hη)

/-- Whenever `reducedBudgetSet` is nonempty, `combReducedRobustMin ≤ combRobustMin`. -/
theorem combReducedRobustMin_le_combRobustMin [Fintype ι] (ℐ : Set (Finset ι)) (cHat d : ι → ℝ)
    (Γ : ℕ) {η : ℝ} (hne : (reducedBudgetSet ℐ cHat d Γ η).Nonempty) :
    combReducedRobustMin ℐ cHat d Γ η ≤ combRobustMin ℐ cHat d Γ := by
  rcases ℐ.eq_empty_or_nonempty with rfl | hℐ
  · simp [combReducedRobustMin_def, combRobustMin_def]
  · rw [combReducedRobustMin_def, combRobustMin_def]; refine le_csInf (hℐ.image _) ?_
    rintro _ ⟨I, hI, rfl⟩; refine (csInf_image_finset_le _ hI).trans ?_
    rw [combWorstCost_def, combWorstCost_def]
    exact csSup_le_csSup
      ((Optimization.isCompact_budgetPolytope (Γ : ℝ)).image
        (continuous_combCost cHat d I)).bddAbove
      (hne.image _) (Set.image_mono fun _ hz ↦ (mem_reducedBudgetSet_iff.mp hz).1)

/-- Any `η` with `reducedBudgetSet` nonempty and `combReducedRobustMin < combRobustMin` belongs
to `budgetThresholdInterval`. -/
theorem mem_budgetThresholdInterval_of_lt [Fintype ι] {ℐ : Set (Finset ι)} (hℐ : ℐ.Nonempty)
    {cHat d : ι → ℝ} (hd : ∀ j, 0 < d j) {Γ : ℕ} {η : ℝ}
    (hne : (reducedBudgetSet ℐ cHat d Γ η).Nonempty)
    (hlt : combReducedRobustMin ℐ cHat d Γ η < combRobustMin ℐ cHat d Γ) :
    η ∈ budgetThresholdInterval ℐ cHat d Γ :=
  mem_budgetThresholdInterval_iff.mpr ⟨by
    by_contra! hle; exact hlt.ne (combReducedRobustMin_eq_combRobustMin_of_le ℐ hd Γ hle),
    (reducedBudgetSet_nonempty_iff hℐ cHat d Γ η).mp hne⟩

/-- Support-disjointness characterization of strict worst-case improvement across
`budgetThresholdInterval` for a fixed feasible solution `I_tilde ∈ ℐ`. -/
theorem combWorstCost_reducedBudgetSet_lt_iff [Fintype ι] {ℐ : Set (Finset ι)} {cHat d : ι → ℝ}
    (hd : ∀ j, 0 < d j) {Γ : ℕ} {I_tilde : Finset ι} (hI_tilde : I_tilde ∈ ℐ) :
    (∀ η ∈ budgetThresholdInterval ℐ cHat d Γ,
      combWorstCost cHat d (reducedBudgetSet ℐ cHat d Γ η) I_tilde <
        combWorstCost cHat d (Optimization.budgetPolytope ι (Γ : ℝ)) I_tilde) ↔
    (∀ zTilde ∈ Optimization.budgetPolytope ι (Γ : ℝ),
      IsMaxOn (combCost cHat d I_tilde) (Optimization.budgetPolytope ι (Γ : ℝ)) zTilde →
      ∃ IStar ∈ ℐ, IsMinOn (nonRobustCost cHat) ℐ IStar ∧
        Disjoint (Function.support zTilde) (IStar : Set ι)) := by
  have hℐ : ℐ.Nonempty := ⟨I_tilde, hI_tilde⟩
  constructor
  · intro hstrict zTilde hzTilde hz_max; by_contra! hndisj
    have hz0 : ∀ j, 0 ≤ zTilde j :=
      fun j ↦ ((Optimization.mem_budgetPolytope_iff.mp hzTilde).1 j).1
    have hgt_all : ∀ I ∈ ℐ, nonRobustMin ℐ cHat < combCost cHat d I zTilde := fun I hI ↦ by
      by_cases hI_min : IsMinOn (nonRobustCost cHat) ℐ I
      · obtain ⟨j₀, hj₀_s, hj₀_I⟩ := Set.not_disjoint_iff.mp (hndisj I hI hI_min)
        have hj₀_pos := (mem_support_iff_pos_of_mem_budgetPolytope hzTilde).mp hj₀_s
        have hsum : 0 < ∑ j ∈ I, d j * zTilde j := Finset.sum_pos'
          (fun j _ ↦ mul_nonneg (hd j).le (hz0 j))
          ⟨j₀, Finset.mem_coe.mp hj₀_I, mul_pos (hd j₀) hj₀_pos⟩
        rw [nonRobustMin_def, isMinOn_sInf_image_eq hI hI_min, combCost_eq_nonRobustCost_add]
        linarith
      · obtain ⟨I₀, _, hI₀_min, hI₀_eq⟩ := exists_isMinOn_finset_family hℐ (nonRobustCost cHat)
        have hle_I : nonRobustMin ℐ cHat ≤ nonRobustCost cHat I := by
          rw [nonRobustMin_def]; exact csInf_image_finset_le _ hI
        have hlt_I : nonRobustMin ℐ cHat < nonRobustCost cHat I :=
          lt_of_le_of_ne hle_I fun heq ↦ hI_min <| isMinOn_iff.mpr fun I' hI' ↦ by
            have h0 : nonRobustMin ℐ cHat = nonRobustCost cHat I₀ := by
              rw [nonRobustMin_def, hI₀_eq]
            linarith [isMinOn_iff.mp hI₀_min I' hI']
        rw [combCost_eq_nonRobustCost_add]
        linarith [Finset.sum_nonneg fun j (_ : j ∈ I) ↦ mul_nonneg (hd j).le (hz0 j)]
    obtain ⟨I₁, hI₁, _, hI₁_eq⟩ := exists_isMinOn_finset_family hℐ fun I ↦ combCost cHat d I zTilde
    have hη_gt : nonRobustMin ℐ cHat < combNominalMin ℐ cHat d zTilde := by
      rw [combNominalMin_def, hI₁_eq]; exact hgt_all I₁ hI₁
    have hη_le : combNominalMin ℐ cHat d zTilde ≤ combMaxMinVal ℐ cHat d Γ := by
      rw [combMaxMinVal_def]
      exact le_csSup (bddAbove_combNominalMin_image hℐ cHat d Γ) (Set.mem_image_of_mem _ hzTilde)
    have hz_red : zTilde ∈ reducedBudgetSet ℐ cHat d Γ (combNominalMin ℐ cHat d zTilde) :=
      mem_reducedBudgetSet_iff.mpr ⟨hzTilde, fun I hI ↦ by
        rw [combNominalMin_def]; exact csInf_image_finset_le _ hI⟩
    linarith [hstrict _ (mem_budgetThresholdInterval_iff.mpr ⟨hη_gt, hη_le⟩),
      isMaxOn_combWorstCost_eq hzTilde hz_max,
      combCost_le_combWorstCost
        (isCompact_reducedBudgetSet ℐ cHat d Γ (combNominalMin ℐ cHat d zTilde))
        cHat d I_tilde hz_red]
  · intro hdisj η hη; rw [mem_budgetThresholdInterval_iff] at hη
    obtain ⟨z₁, hz₁_red, _, hz₁_eq⟩ := exists_isMaxOn_combCost
      ((reducedBudgetSet_nonempty_iff hℐ cHat d Γ η).mpr hη.2)
      (isCompact_reducedBudgetSet ℐ cHat d Γ η) cHat d I_tilde
    obtain ⟨z₂, _, hz₂_max, hz₂_eq⟩ := exists_isMaxOn_combCost
      (Optimization.budgetPolytope_nonempty_iff.mpr (Nat.cast_nonneg Γ))
      (Optimization.isCompact_budgetPolytope (Γ : ℝ)) cHat d I_tilde
    have hz₁_mem := (mem_reducedBudgetSet_iff.mp hz₁_red).1
    have hz₁_not :
        ¬ IsMaxOn (combCost cHat d I_tilde) (Optimization.budgetPolytope ι (Γ : ℝ)) z₁ :=
      fun hm ↦ by
        obtain ⟨IStar, hIStar, hIStar_min, hdisj_z₁⟩ := hdisj z₁ hz₁_mem hm
        have hzero : ∑ j ∈ IStar, d j * z₁ j = 0 := Finset.sum_eq_zero fun j hj ↦ by
          rw [Function.notMem_support.mp
            (Set.disjoint_right.mp hdisj_z₁ (Finset.mem_coe.mpr hj)), mul_zero]
        have hcost : combCost cHat d IStar z₁ = nonRobustMin ℐ cHat := by
          rw [combCost_eq_nonRobustCost_add, hzero, add_zero, nonRobustMin_def,
            isMinOn_sInf_image_eq hIStar hIStar_min]
        linarith [(mem_reducedBudgetSet_iff.mp hz₁_red).2 IStar hIStar, hη.1]
    rw [hz₁_eq, hz₂_eq]
    refine lt_of_le_of_ne (isMaxOn_iff.mp hz₂_max z₁ hz₁_mem) fun heq ↦ hz₁_not ?_
    exact isMaxOn_iff.mpr fun z hz ↦ (isMaxOn_iff.mp hz₂_max z hz).trans_eq heq.symm

private lemma sum_mul_update_mem [DecidableEq ι] (s : Finset ι) (w z : ι → ℝ) {j : ι}
    (hj : j ∈ s) (v : ℝ) :
    ∑ i ∈ s, w i * Function.update z j v i = w j * v + ∑ i ∈ s.erase j, w i * z i := by
  rw [← Finset.add_sum_erase s _ hj, Function.update_self]
  exact congrArg (w j * v + ·) (Finset.sum_congr rfl fun i hi ↦ by
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1])

private lemma sum_mul_update_pair [DecidableEq ι] (s : Finset ι) (w z : ι → ℝ) {j₁ j₂ : ι}
    (hne : j₁ ≠ j₂) (hj₁ : j₁ ∈ s) (hj₂ : j₂ ∈ s) (v₁ v₂ : ℝ) :
    ∑ i ∈ s, w i * Function.update (Function.update z j₁ v₁) j₂ v₂ i =
      ∑ i ∈ s, w i * z i + w j₁ * (v₁ - z j₁) + w j₂ * (v₂ - z j₂) := by
  have hj₁_er : j₁ ∈ s.erase j₂ := Finset.mem_erase.mpr ⟨hne, hj₁⟩
  linarith [sum_mul_update_mem s w (Function.update z j₁ v₁) hj₂ v₂,
    sum_mul_update_mem (s.erase j₂) w z hj₁_er v₁,
    Finset.add_sum_erase (s.erase j₂) (fun i ↦ w i * z i) hj₁_er,
    Finset.add_sum_erase s (fun i ↦ w i * z i) hj₂,
    show w j₁ * v₁ + w j₂ * v₂ =
      w j₁ * z j₁ + w j₂ * z j₂ + w j₁ * (v₁ - z j₁) + w j₂ * (v₂ - z j₂) by ring]

private lemma update_pair_mem_budgetPolytope [Fintype ι] [DecidableEq ι] {Γ : ℕ} {z : ι → ℝ}
    (hz : z ∈ Optimization.budgetPolytope ι (Γ : ℝ)) {j₁ j₂ : ι} (hne : j₁ ≠ j₂) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ z j₁) (hε2 : ε ≤ 1 - z j₂) :
    Function.update (Function.update z j₁ (z j₁ - ε)) j₂ (z j₂ + ε) ∈
      Optimization.budgetPolytope ι (Γ : ℝ) := by
  rw [Optimization.mem_budgetPolytope_iff] at hz ⊢; refine ⟨fun j ↦ ?_, ?_⟩
  · by_cases hj₂ : j = j₂
    · subst hj₂
      simp only [Function.update_self]
      exact ⟨by linarith [(hz.1 j).1], by linarith⟩
    · by_cases hj₁ : j = j₁
      · subst hj₁; simp only [Function.update_of_ne hj₂, Function.update_self]
        exact ⟨by linarith, by linarith [(hz.1 j).2]⟩
      · simp only [Function.update_of_ne hj₂, Function.update_of_ne hj₁]
        exact hz.1 j
  · have hsum := sum_mul_update_pair Finset.univ (fun _ ↦ (1 : ℝ)) z hne
      (Finset.mem_univ j₁) (Finset.mem_univ j₂) (z j₁ - ε) (z j₂ + ε)
    simp only [one_mul] at hsum; linarith [hz.2]

private lemma update_mem_of_unique_frac [Fintype ι] [DecidableEq ι] {Γ : ℕ} {z : ι → ℝ}
    (hz : z ∈ Optimization.budgetPolytope ι (Γ : ℝ)) {j₁ : ι} (hj₁ : 0 < z j₁)
    (hother : ∀ j ≠ j₁, z j = 0 ∨ z j = 1) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    Function.update z j₁ v ∈ Optimization.budgetPolytope ι (Γ : ℝ) := by
  let T : Finset ι := (Finset.univ.erase j₁).filter fun j ↦ z j = 1
  have hsum_other : ∑ j ∈ Finset.univ.erase j₁, z j = (T.card : ℝ) := by
    have hc : ∑ j ∈ Finset.univ.erase j₁, z j =
        ∑ j ∈ Finset.univ.erase j₁, (if j ∈ T then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rcases hother j (Finset.mem_erase.mp hj).1 with h | h <;> simp [T, hj, h]
    have hf : (Finset.univ.erase j₁).filter (· ∈ T) = T := by ext j; simp [T]
    rw [hc, Finset.sum_boole, hf]
  have hz_b := Optimization.mem_budgetPolytope_iff.mp hz
  have htot := Finset.add_sum_erase Finset.univ z (Finset.mem_univ j₁)
  have hlt_Γ : T.card < Γ := Nat.cast_lt.mp (show (T.card : ℝ) < Γ by linarith [hz_b.2])
  have hsucc : (T.card : ℝ) + 1 ≤ (Γ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt_Γ
  rw [Optimization.mem_budgetPolytope_iff]; refine ⟨fun j ↦ ?_, ?_⟩
  · by_cases hj : j = j₁
    · subst hj; simpa using hv
    · simpa [hj] using hz_b.1 j
  · have hs := sum_mul_update_mem Finset.univ (fun _ ↦ (1 : ℝ)) z (Finset.mem_univ j₁) v
    simp only [one_mul] at hs; linarith [hv.2]

private lemma support_subset_of_isMaxOn_combCost [Fintype ι] {cHat d : ι → ℝ} (hd : ∀ j, 0 < d j)
    {Γ : ℕ} {I : Finset ι} (hcard : Γ ≤ I.card)
    {z : ι → ℝ} (hz : z ∈ Optimization.budgetPolytope ι (Γ : ℝ))
    (hmax : IsMaxOn (combCost cHat d I) (Optimization.budgetPolytope ι (Γ : ℝ)) z) :
    Function.support z ⊆ (I : Set ι) := by
  classical
  intro j₀ hj₀; by_contra hj₀_not; rw [Finset.mem_coe] at hj₀_not
  have hj₀_pos := (mem_support_iff_pos_of_mem_budgetPolytope hz).mp hj₀
  have hz_b := Optimization.mem_budgetPolytope_iff.mp hz
  have hcompl : 0 < ∑ j ∈ Iᶜ, z j := Finset.sum_pos' (fun j _ ↦ (hz_b.1 j).1)
    ⟨j₀, Finset.mem_compl.mpr hj₀_not, hj₀_pos⟩
  have hex_lt : ∃ j₁ ∈ I, z j₁ < 1 := by
    by_contra! hall
    have hge : (I.card : ℝ) ≤ ∑ j ∈ I, z j := by simpa using Finset.sum_le_sum hall
    linarith [Finset.sum_add_sum_compl I z, hz_b.2, (Nat.cast_le.mpr hcard : (Γ : ℝ) ≤ I.card)]
  obtain ⟨j₁, hj₁_I, hj₁_lt⟩ := hex_lt
  let ε : ℝ := min (z j₀) (1 - z j₁)
  have hε : 0 < ε := lt_min hj₀_pos (sub_pos.mpr hj₁_lt)
  have hz'_mem := update_pair_mem_budgetPolytope hz (fun h : j₀ = j₁ ↦ hj₀_not (h ▸ hj₁_I))
    hε.le (min_le_left _ _) (min_le_right _ _)
  have h1 := sum_mul_update_mem I d (Function.update z j₀ (z j₀ - ε)) hj₁_I (z j₁ + ε)
  have h2 : ∑ i ∈ I.erase j₁, d i * Function.update z j₀ (z j₀ - ε) i =
      ∑ i ∈ I.erase j₁, d i * z i := Finset.sum_congr rfl fun i hi ↦ by
    rw [Function.update_of_ne (fun h : i = j₀ ↦ hj₀_not (h ▸ Finset.mem_of_mem_erase hi))]
  have hle := isMaxOn_iff.mp hmax _ hz'_mem
  rw [combCost_eq_nonRobustCost_add, combCost_eq_nonRobustCost_add] at hle
  linarith [Finset.add_sum_erase I (fun j ↦ d j * z j) hj₁_I, mul_pos (hd j₁) hε,
    show d j₁ * (z j₁ + ε) = d j₁ * z j₁ + d j₁ * ε by ring]

/-- Uniqueness of the worst-case realization on `Optimization.budgetPolytope ι (Γ : ℝ)` whenever
`Γ ≤ I.card`, `d > 0`, and `d` is injective on `I`. -/
theorem existsUnique_isMaxOn_combCost_of_injOn [Fintype ι] (cHat : ι → ℝ) {d : ι → ℝ}
    (hd : ∀ j, 0 < d j) {Γ : ℕ} {I : Finset ι} (hcard : Γ ≤ I.card)
    (hinj : Set.InjOn d (I : Set ι)) :
    ∃! zTilde, zTilde ∈ Optimization.budgetPolytope ι (Γ : ℝ) ∧
      IsMaxOn (combCost cHat d I) (Optimization.budgetPolytope ι (Γ : ℝ)) zTilde := by
  classical
  have hz01_of_max : ∀ w ∈ Optimization.budgetPolytope ι (Γ : ℝ),
      IsMaxOn (combCost cHat d I) (Optimization.budgetPolytope ι (Γ : ℝ)) w →
        ∀ j, w j = 0 ∨ w j = 1 := by
    intro w hw hw_max; by_contra! hnot
    obtain ⟨j₁, hj₁_ne0, hj₁_ne1⟩ := hnot
    have hw_b := Optimization.mem_budgetPolytope_iff.mp hw
    have hj₁_pos : 0 < w j₁ := lt_of_le_of_ne (hw_b.1 j₁).1 hj₁_ne0.symm
    have hj₁_lt1 : w j₁ < 1 := lt_of_le_of_ne (hw_b.1 j₁).2 hj₁_ne1
    have hsupp := support_subset_of_isMaxOn_combCost hd hcard hw hw_max
    have hj₁_I : j₁ ∈ I := Finset.mem_coe.mp (hsupp (Function.mem_support.mpr hj₁_ne0))
    by_cases hex2 : ∃ j₂ ≠ j₁, w j₂ ≠ 0 ∧ w j₂ ≠ 1
    · obtain ⟨j₂, hne₂₁, hj₂_ne0, hj₂_ne1⟩ := hex2
      have hj₂_pos : 0 < w j₂ := lt_of_le_of_ne (hw_b.1 j₂).1 hj₂_ne0.symm
      have hj₂_lt1 : w j₂ < 1 := lt_of_le_of_ne (hw_b.1 j₂).2 hj₂_ne1
      have hj₂_I : j₂ ∈ I := Finset.mem_coe.mp (hsupp (Function.mem_support.mpr hj₂_ne0))
      have hexch : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → 0 < w a → w b < 1 → d b ≤ d a := by
        intro a ha b hb hab hwa hwb; by_contra! hlt_d
        let ε : ℝ := min (w a) (1 - w b)
        have hε : 0 < ε := lt_min hwa (sub_pos.mpr hwb)
        have hle := isMaxOn_iff.mp hw_max _
          (update_pair_mem_budgetPolytope hw hab hε.le (min_le_left _ _) (min_le_right _ _))
        rw [combCost_eq_nonRobustCost_add, combCost_eq_nonRobustCost_add] at hle
        linarith [sum_mul_update_pair I d w hab ha hb (w a - ε) (w b + ε),
          mul_pos (sub_pos.mpr hlt_d) hε,
          show d a * (w a - ε - w a) + d b * (w b + ε - w b) = (d b - d a) * ε by ring]
      exact hne₂₁ (hinj (Finset.mem_coe.mpr hj₂_I) (Finset.mem_coe.mpr hj₁_I) (le_antisymm
        (hexch j₁ hj₁_I j₂ hj₂_I hne₂₁.symm hj₁_pos hj₂_lt1)
        (hexch j₂ hj₂_I j₁ hj₁_I hne₂₁ hj₂_pos hj₁_lt1)))
    · push Not at hex2
      have hother : ∀ j ≠ j₁, w j = 0 ∨ w j = 1 :=
        fun j hj ↦ or_iff_not_imp_left.mpr (hex2 j hj)
      have hw'_mem := update_mem_of_unique_frac hw hj₁_pos hother ⟨zero_le_one, le_rfl⟩
      have hle := isMaxOn_iff.mp hw_max _ hw'_mem
      rw [combCost_eq_nonRobustCost_add, combCost_eq_nonRobustCost_add] at hle
      linarith [sum_mul_update_mem I d w hj₁_I 1,
        Finset.add_sum_erase I (fun j ↦ d j * w j) hj₁_I, mul_pos (hd j₁) (sub_pos.mpr hj₁_lt1),
        show d j₁ * 1 - d j₁ * w j₁ = d j₁ * (1 - w j₁) by ring]
  obtain ⟨z₀, hz₀_mem, hz₀_max, _⟩ := exists_isMaxOn_combCost
    (Optimization.budgetPolytope_nonempty_iff.mpr (Nat.cast_nonneg Γ))
    (Optimization.isCompact_budgetPolytope (Γ : ℝ)) cHat d I
  refine ⟨z₀, ⟨hz₀_mem, hz₀_max⟩, ?_⟩
  rintro z ⟨hz_mem, hz_max⟩
  let m : ι → ℝ := (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z₀
  have hm_mem : m ∈ Optimization.budgetPolytope ι (Γ : ℝ) :=
    Optimization.convex_budgetPolytope (Γ : ℝ) hz_mem hz₀_mem (by norm_num) (by norm_num)
      (by norm_num)
  have hm_max : IsMaxOn (combCost cHat d I) (Optimization.budgetPolytope ι (Γ : ℝ)) m :=
    isMaxOn_iff.mpr fun y hy ↦ by
      have heq := combCost_affine cHat d I z z₀ (a := 1 / 2) (b := 1 / 2) (by norm_num)
      linarith [isMaxOn_iff.mp hz_max y hy, isMaxOn_iff.mp hz₀_max y hy]
  ext j
  rcases hz01_of_max z hz_mem hz_max j with hz_j | hz_j <;>
    rcases hz01_of_max z₀ hz₀_mem hz₀_max j with hz₀_j | hz₀_j <;>
    rcases hz01_of_max m hm_mem hm_max j with hm_j | hm_j <;>
    simp only [m, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz_j, hz₀_j] at hm_j ⊢ <;> norm_num at *

/-- Sufficient conditions guaranteeing `combReducedRobustMin < combRobustMin` across
`budgetThresholdInterval`. -/
theorem combReducedRobustMin_lt_combRobustMin [Fintype ι] {ℐ : Set (Finset ι)} {cHat d : ι → ℝ}
    (hd : ∀ j, 0 < d j) {Γ : ℕ} {I_RO : Finset ι} (hI_RO : I_RO ∈ ℐ)
    (hI_RO_opt : IsMinOn (combWorstCost cHat d (Optimization.budgetPolytope ι (Γ : ℝ))) ℐ I_RO)
    (hcond : (Γ ≤ I_RO.card ∧ ∃ IStar ∈ ℐ, IsMinOn (nonRobustCost cHat) ℐ IStar ∧
        Disjoint I_RO IStar) ∨
      (∃ zTilde ∈ Optimization.budgetPolytope ι (Γ : ℝ),
        IsMaxOn (combCost cHat d I_RO) (Optimization.budgetPolytope ι (Γ : ℝ)) zTilde ∧
        (∀ z ∈ Optimization.budgetPolytope ι (Γ : ℝ),
          IsMaxOn (combCost cHat d I_RO) (Optimization.budgetPolytope ι (Γ : ℝ)) z → z = zTilde) ∧
        ∃ IStar ∈ ℐ, IsMinOn (nonRobustCost cHat) ℐ IStar ∧
          Disjoint (Function.support zTilde) (IStar : Set ι))) :
    ∀ η ∈ budgetThresholdInterval ℐ cHat d Γ,
      combReducedRobustMin ℐ cHat d Γ η < combRobustMin ℐ cHat d Γ := by
  have hstrict : ∀ η ∈ budgetThresholdInterval ℐ cHat d Γ,
      combWorstCost cHat d (reducedBudgetSet ℐ cHat d Γ η) I_RO <
        combWorstCost cHat d (Optimization.budgetPolytope ι (Γ : ℝ)) I_RO := by
    rw [combWorstCost_reducedBudgetSet_lt_iff hd hI_RO]; intro z hz hz_max
    rcases hcond with ⟨hcard, IStar, hIStar, hIStar_min, hdisj⟩ |
        ⟨zTilde, _, _, huniq, IStar, hIStar, hIStar_min, hdisj⟩
    · exact ⟨IStar, hIStar, hIStar_min, (Finset.disjoint_coe.mpr hdisj).mono_left
        (support_subset_of_isMaxOn_combCost hd hcard hz hz_max)⟩
    · rw [huniq z hz hz_max]; exact ⟨IStar, hIStar, hIStar_min, hdisj⟩
  intro η hη
  have hRO :
      combRobustMin ℐ cHat d Γ =
        combWorstCost cHat d (Optimization.budgetPolytope ι (Γ : ℝ)) I_RO := by
    rw [combRobustMin_def]; exact isMinOn_sInf_image_eq hI_RO hI_RO_opt
  have hred : combReducedRobustMin ℐ cHat d Γ η ≤
      combWorstCost cHat d (reducedBudgetSet ℐ cHat d Γ η) I_RO := by
    rw [combReducedRobustMin_def]; exact csInf_image_finset_le _ hI_RO
  exact hred.trans_lt ((hstrict η hη).trans_eq hRO.symm)

/-- First sufficient condition for strict improvement: `Γ ≤ I_RO.card` and `Disjoint I_RO IStar`. -/
theorem combReducedRobustMin_lt_of_card_and_disjoint [Fintype ι] {ℐ : Set (Finset ι)}
    {cHat d : ι → ℝ} (hd : ∀ j, 0 < d j) {Γ : ℕ} {I_RO : Finset ι} (hI_RO : I_RO ∈ ℐ)
    (hI_RO_opt : IsMinOn (combWorstCost cHat d (Optimization.budgetPolytope ι (Γ : ℝ))) ℐ I_RO)
    (hcard : Γ ≤ I_RO.card) {IStar : Finset ι} (hIStar : IStar ∈ ℐ)
    (hIStar_opt : IsMinOn (nonRobustCost cHat) ℐ IStar) (hdisj : Disjoint I_RO IStar) :
    ∀ η ∈ budgetThresholdInterval ℐ cHat d Γ,
      combReducedRobustMin ℐ cHat d Γ η < combRobustMin ℐ cHat d Γ :=
  combReducedRobustMin_lt_combRobustMin hd hI_RO hI_RO_opt
    (Or.inl ⟨hcard, IStar, hIStar, hIStar_opt, hdisj⟩)

/-- Second sufficient condition for strict improvement: unique worst-case realization with
support disjoint from `IStar`. -/
theorem combReducedRobustMin_lt_of_unique_and_disjoint [Fintype ι] {ℐ : Set (Finset ι)}
    {cHat d : ι → ℝ} (hd : ∀ j, 0 < d j) {Γ : ℕ} {I_RO : Finset ι} (hI_RO : I_RO ∈ ℐ)
    (hI_RO_opt : IsMinOn (combWorstCost cHat d (Optimization.budgetPolytope ι (Γ : ℝ))) ℐ I_RO)
    {zTilde : ι → ℝ} (hzTilde : zTilde ∈ Optimization.budgetPolytope ι (Γ : ℝ))
    (hz_max : IsMaxOn (combCost cHat d I_RO) (Optimization.budgetPolytope ι (Γ : ℝ)) zTilde)
    (huniq : ∀ z ∈ Optimization.budgetPolytope ι (Γ : ℝ),
      IsMaxOn (combCost cHat d I_RO) (Optimization.budgetPolytope ι (Γ : ℝ)) z → z = zTilde)
    {IStar : Finset ι} (hIStar : IStar ∈ ℐ) (hIStar_opt : IsMinOn (nonRobustCost cHat) ℐ IStar)
    (hdisj : Disjoint (Function.support zTilde) (IStar : Set ι)) :
    ∀ η ∈ budgetThresholdInterval ℐ cHat d Γ,
      combReducedRobustMin ℐ cHat d Γ η < combRobustMin ℐ cHat d Γ :=
  combReducedRobustMin_lt_combRobustMin hd hI_RO hI_RO_opt
    (Or.inr ⟨zTilde, hzTilde, hz_max, huniq, IStar, hIStar, hIStar_opt, hdisj⟩)

/-- Under either sufficient condition on `I_RO`, every worst-case realization `zTilde` for `I_RO`
satisfies `combNominalMin ℐ cHat d zTilde = nonRobustMin ℐ cHat`. -/
theorem combNominalMin_eq_nonRobustMin_of_cond [Fintype ι] {ℐ : Set (Finset ι)} {cHat d : ι → ℝ}
    (hd : ∀ j, 0 < d j) {Γ : ℕ} {I_RO : Finset ι}
    (hcond : (Γ ≤ I_RO.card ∧ ∃ IStar ∈ ℐ, IsMinOn (nonRobustCost cHat) ℐ IStar ∧
        Disjoint I_RO IStar) ∨
      (∃ zHat ∈ Optimization.budgetPolytope ι (Γ : ℝ),
        IsMaxOn (combCost cHat d I_RO) (Optimization.budgetPolytope ι (Γ : ℝ)) zHat ∧
        (∀ z ∈ Optimization.budgetPolytope ι (Γ : ℝ),
          IsMaxOn (combCost cHat d I_RO) (Optimization.budgetPolytope ι (Γ : ℝ)) z → z = zHat) ∧
        ∃ IStar ∈ ℐ, IsMinOn (nonRobustCost cHat) ℐ IStar ∧
          Disjoint (Function.support zHat) (IStar : Set ι)))
    {zTilde : ι → ℝ} (hzTilde : zTilde ∈ Optimization.budgetPolytope ι (Γ : ℝ))
    (hz_max : IsMaxOn (combCost cHat d I_RO) (Optimization.budgetPolytope ι (Γ : ℝ)) zTilde) :
    combNominalMin ℐ cHat d zTilde = nonRobustMin ℐ cHat := by
  have hex : ∃ IStar ∈ ℐ, IsMinOn (nonRobustCost cHat) ℐ IStar ∧
      Disjoint (Function.support zTilde) (IStar : Set ι) := by
    rcases hcond with ⟨hcard, IStar, hIStar, hIStar_min, hdisj⟩ |
        ⟨_, _, _, huniq, IStar, hIStar, hIStar_min, hdisj⟩
    · exact ⟨IStar, hIStar, hIStar_min, (Finset.disjoint_coe.mpr hdisj).mono_left
        (support_subset_of_isMaxOn_combCost hd hcard hzTilde hz_max)⟩
    · rw [huniq zTilde hzTilde hz_max]; exact ⟨IStar, hIStar, hIStar_min, hdisj⟩
  obtain ⟨IStar, hIStar, hIStar_min, hdisj⟩ := hex
  have hIStar_eq : nonRobustMin ℐ cHat = nonRobustCost cHat IStar := by
    rw [nonRobustMin_def]; exact isMinOn_sInf_image_eq hIStar hIStar_min
  refine le_antisymm ?_ ?_
  · have hzero : ∑ j ∈ IStar, d j * zTilde j = 0 := Finset.sum_eq_zero fun j hj ↦ by
      rw [Function.notMem_support.mp
        (Set.disjoint_right.mp hdisj (Finset.mem_coe.mpr hj)), mul_zero]
    rw [combNominalMin_def, hIStar_eq]
    exact (csInf_image_finset_le _ hIStar).trans_eq
      (by rw [combCost_eq_nonRobustCost_add, hzero, add_zero])
  · rw [combNominalMin_def]; refine le_csInf ⟨_, IStar, hIStar, rfl⟩ ?_
    rintro _ ⟨I, hI, rfl⟩
    have hsum : 0 ≤ ∑ j ∈ I, d j * zTilde j := Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hd j).le ((Optimization.mem_budgetPolytope_iff.mp hzTilde).1 j).1
    change nonRobustMin ℐ cHat ≤ combCost cHat d I zTilde
    rw [combCost_eq_nonRobustCost_add, hIStar_eq]; linarith [isMinOn_iff.mp hIStar_min I hI]

end StructuralResults

section HittingSetBounds

/-- Family of near-optimal feasible subsets `{I ∈ ℐ | 0 < η - nonRobustCost cHat I}`. -/
def nearOptFamily {ι : Type*} (ℐ : Set (Finset ι)) (cHat : ι → ℝ) (η : ℝ) : Set (Finset ι) :=
  {I ∈ ℐ | 0 < η - nonRobustCost cHat I}

/-- Hitting-set number of `ℱ`: minimum cardinality of `T : Finset ι` hitting every `I ∈ ℱ`. -/
noncomputable def hittingSetNum {ι : Type*} (ℱ : Set (Finset ι)) : ℕ :=
  sInf {k : ℕ | ∃ T : Finset ι,
    Set.IsHittingSet ((fun I : Finset ι ↦ (I : Set ι)) '' ℱ) (T : Set ι) ∧ T.card = k}

variable {ι : Type*}

theorem nearOptFamily_def (ℐ : Set (Finset ι)) (cHat : ι → ℝ) (η : ℝ) :
    nearOptFamily ℐ cHat η = {I ∈ ℐ | 0 < η - nonRobustCost cHat I} := by rfl

@[simp, grind =] theorem mem_nearOptFamily_iff {ℐ : Set (Finset ι)} {cHat : ι → ℝ} {η : ℝ}
    {I : Finset ι} : I ∈ nearOptFamily ℐ cHat η ↔ I ∈ ℐ ∧ 0 < η - nonRobustCost cHat I := by rfl

/-- `nearOptFamily ℐ cHat η` is nonempty for every `η ∈ budgetThresholdInterval ℐ cHat d Γ`. -/
theorem nearOptFamily_nonempty [Fintype ι] {ℐ : Set (Finset ι)} (hℐ : ℐ.Nonempty)
    (cHat d : ι → ℝ) (Γ : ℕ) {η : ℝ} (hη : η ∈ budgetThresholdInterval ℐ cHat d Γ) :
    (nearOptFamily ℐ cHat η).Nonempty := by
  obtain ⟨IStar, hIStar, _, hIStar_eq⟩ := exists_isMinOn_finset_family hℐ (nonRobustCost cHat)
  refine ⟨IStar, mem_nearOptFamily_iff.mpr ⟨hIStar, ?_⟩⟩
  have hlt := (mem_budgetThresholdInterval_iff.mp hη).1
  rw [nonRobustMin_def, hIStar_eq] at hlt; linarith

/-- Reformulation of `reducedBudgetSet` using only constraints from `nearOptFamily ℐ cHat η`. -/
theorem reducedBudgetSet_eq_nearOptFamily [Fintype ι] (ℐ : Set (Finset ι)) {cHat d : ι → ℝ}
    (hd : ∀ j, 0 < d j) (Γ : ℕ) (η : ℝ) :
    reducedBudgetSet ℐ cHat d Γ η = {z ∈ Optimization.budgetPolytope ι (Γ : ℝ) |
      ∀ I ∈ nearOptFamily ℐ cHat η, η - nonRobustCost cHat I ≤ ∑ j ∈ I, d j * z j} := by
  ext z; simp only [mem_reducedBudgetSet_iff, Set.mem_ofPred_eq, and_congr_right_iff]; intro hz
  refine ⟨fun hall I hI ↦ ?_, fun hnear I hI ↦ ?_⟩
  · have hge := hall I (mem_nearOptFamily_iff.mp hI).1
    rw [combCost_eq_nonRobustCost_add] at hge; linarith
  · rw [combCost_eq_nonRobustCost_add]
    by_cases hpos : 0 < η - nonRobustCost cHat I
    · linarith [hnear I (mem_nearOptFamily_iff.mpr ⟨hI, hpos⟩)]
    · linarith [Finset.sum_nonneg fun j (_ : j ∈ I) ↦
        mul_nonneg (hd j).le ((Optimization.mem_budgetPolytope_iff.mp hz).1 j).1]

theorem hittingSetNum_def (ℱ : Set (Finset ι)) :
    hittingSetNum ℱ = sInf {k : ℕ | ∃ T : Finset ι,
      Set.IsHittingSet ((fun I : Finset ι ↦ (I : Set ι)) '' ℱ) (T : Set ι) ∧ T.card = k} := by rfl

/-- When `∅ ∉ ℱ`, `hittingSetNum ℱ` is attained by a finite hitting set `T : Finset ι`. -/
theorem exists_isHittingSet_card_eq_hittingSetNum [Finite ι] {ℱ : Set (Finset ι)}
    (hempty : ∅ ∉ ℱ) : ∃ T : Finset ι,
      Set.IsHittingSet ((fun I : Finset ι ↦ (I : Set ι)) '' ℱ) (T : Set ι) ∧
        T.card = hittingSetNum ℱ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hne : {k : ℕ | ∃ T : Finset ι,
      Set.IsHittingSet ((fun I : Finset ι ↦ (I : Set ι)) '' ℱ) (T : Set ι) ∧
        T.card = k}.Nonempty := by
    refine ⟨Fintype.card ι, Finset.univ, Set.isHittingSet_iff.mpr ?_, Finset.card_univ⟩
    rintro _ ⟨I, hI, rfl⟩
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr fun h ↦ hempty (h ▸ hI)
    exact ⟨j, Finset.mem_coe.mpr hj, Finset.mem_coe.mpr (Finset.mem_univ j)⟩
  rw [hittingSetNum_def]; exact Nat.sInf_mem hne

/-- Any hitting set `T : Finset ι` of `ℱ` satisfies `hittingSetNum ℱ ≤ T.card`. -/
theorem hittingSetNum_le_card {ℱ : Set (Finset ι)} {T : Finset ι}
    (hT : Set.IsHittingSet ((fun I : Finset ι ↦ (I : Set ι)) '' ℱ) (T : Set ι)) :
    hittingSetNum ℱ ≤ T.card := by rw [hittingSetNum_def]; exact Nat.sInf_le ⟨T, hT, rfl⟩

/-- When `∅ ∉ ℱ`, `(hittingSetNum ℱ : ℝ)` is the least value of `∑ j, z j` over `0-1` vectors
covering `ℱ`. -/
theorem isLeast_hittingSetNum_zero_one [Fintype ι] {ℱ : Set (Finset ι)} (hempty : ∅ ∉ ℱ) :
    IsLeast ((fun z : ι → ℝ ↦ ∑ j, z j) ''
      {z : ι → ℝ | (∀ j, Optimization.IsBinary (z j)) ∧ ∀ I ∈ ℱ, 1 ≤ ∑ j ∈ I, z j})
      (hittingSetNum ℱ : ℝ) := by
  classical
  obtain ⟨T₀, hT₀_hit, hT₀_card⟩ := exists_isHittingSet_card_eq_hittingSetNum hempty
  refine ⟨?_, ?_⟩
  · let z₀ : ι → ℝ := fun j ↦ if j ∈ T₀ then 1 else 0
    refine ⟨z₀, ⟨fun j ↦ Optimization.isBinary_ite (j ∈ T₀), fun I hI ↦ ?_⟩, ?_⟩
    · obtain ⟨j₀, hj₀_I, hj₀_T⟩ :=
        (Set.isHittingSet_iff.mp hT₀_hit) (I : Set ι) (Set.mem_image_of_mem _ hI)
      have hz₀_nn : ∀ j ∈ I, 0 ≤ z₀ j := fun j _ ↦ (Optimization.isBinary_ite (j ∈ T₀)).nonneg
      exact (show (1 : ℝ) = z₀ j₀ by simp [z₀, Finset.mem_coe.mp hj₀_T]).le.trans
        (Finset.single_le_sum hz₀_nn (Finset.mem_coe.mp hj₀_I))
    · change ∑ j, z₀ j = (hittingSetNum ℱ : ℝ); simp [z₀, hT₀_card]
  · rintro _ ⟨z, ⟨hz01, hz_cov⟩, rfl⟩
    let T : Finset ι := Finset.univ.filter fun j ↦ z j = 1
    have hT_hit : Set.IsHittingSet ((fun I : Finset ι ↦ (I : Set ι)) '' ℱ) (T : Set ι) := by
      rw [Set.isHittingSet_iff]; rintro _ ⟨I, hI, rfl⟩; by_contra hdisj
      have hz0 : ∑ j ∈ I, z j = 0 := Finset.sum_eq_zero fun j hj ↦
        (hz01 j).eq_zero_of_ne_one fun h1 ↦ hdisj ⟨j, Finset.mem_coe.mpr hj,
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩)⟩
      linarith [hz_cov I hI]
    have hsum : ∑ j, z j = (T.card : ℝ) := by
      rw [show z = fun j ↦ if j ∈ T then (1 : ℝ) else 0 from
        funext fun j ↦ by rcases hz01 j with h | h <;> simp [T, h]]; simp
    change (hittingSetNum ℱ : ℝ) ≤ ∑ j, z j
    rw [hsum]; exact Nat.cast_le.mpr (hittingSetNum_le_card hT_hit)

/-- Binary-program characterization of `hittingSetNum ℱ` when `∅ ∉ ℱ`. -/
theorem hittingSetNum_eq_sInf_zero_one [Fintype ι] {ℱ : Set (Finset ι)} (hempty : ∅ ∉ ℱ) :
    (hittingSetNum ℱ : ℝ) = sInf ((fun z : ι → ℝ ↦ ∑ j, z j) ''
      {z : ι → ℝ | (∀ j, Optimization.IsBinary (z j)) ∧ ∀ I ∈ ℱ, 1 ≤ ∑ j ∈ I, z j}) :=
  (isLeast_hittingSetNum_zero_one hempty).csInf_eq.symm

/-- Whenever `∅ ∉ ℐ`, `d > 0`, and `Γ < hittingSetNum (nearOptFamily ℐ cHat η)`,
`reducedBudgetSet` contains no `0-1` vectors. -/
theorem reducedBudgetSet_inter_zero_one_eq_empty [Fintype ι] {ℐ : Set (Finset ι)}
    (hempty : ∅ ∉ ℐ) {cHat d : ι → ℝ} (hd : ∀ j, 0 < d j) {Γ : ℕ} {η : ℝ}
    (hΓ_lt : Γ < hittingSetNum (nearOptFamily ℐ cHat η)) :
    reducedBudgetSet ℐ cHat d Γ η ∩ {z : ι → ℝ | ∀ j, Optimization.IsBinary (z j)} = ∅ := by
  rw [reducedBudgetSet_eq_nearOptFamily ℐ hd Γ η, Set.eq_empty_iff_forall_notMem]
  rintro z ⟨⟨hz_mem, hz_near⟩, hz01⟩
  have hcov : ∀ I ∈ nearOptFamily ℐ cHat η, 1 ≤ ∑ j ∈ I, z j := fun I hI ↦ by
    have hpos : 0 < ∑ j ∈ I, d j * z j :=
      (mem_nearOptFamily_iff.mp hI).2.trans_le (hz_near I hI)
    obtain ⟨j₀, hj₀_I, hj₀_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    have hz₁ : z j₀ = 1 := (hz01 j₀).eq_one_of_ne_zero fun h0 ↦ hj₀_pos (by simp [h0])
    exact hz₁.symm.le.trans (Finset.single_le_sum (fun j _ ↦ (hz01 j).nonneg) hj₀_I)
  have hle := (isLeast_hittingSetNum_zero_one
    (fun h ↦ hempty (mem_nearOptFamily_iff.mp h).1)).2 ⟨z, ⟨hz01, hcov⟩, rfl⟩
  linarith [(Optimization.mem_budgetPolytope_iff.mp hz_mem).2,
    (Nat.cast_lt.mpr hΓ_lt : (Γ : ℝ) < hittingSetNum (nearOptFamily ℐ cHat η))]

/-- Hitting-set sufficient condition for `combReducedRobustMin < combRobustMin`. -/
theorem combReducedRobustMin_lt_of_gt_hittingSetNum [Fintype ι] {ℐ : Set (Finset ι)}
    (hempty : ∅ ∉ ℐ) {cHat d : ι → ℝ} (hd : ∀ j, 0 < d j) {Γ : ℕ} {I_RO : Finset ι}
    (hI_RO : I_RO ∈ ℐ)
    (hI_RO_opt : IsMinOn (combWorstCost cHat d (Optimization.budgetPolytope ι (Γ : ℝ))) ℐ I_RO)
    (huniq : ∃! zTilde, zTilde ∈ Optimization.budgetPolytope ι (Γ : ℝ) ∧
      IsMaxOn (combCost cHat d I_RO) (Optimization.budgetPolytope ι (Γ : ℝ)) zTilde)
    {η : ℝ} (hη : η ∈ budgetThresholdInterval ℐ cHat d Γ)
    (hΓ_lt : Γ < hittingSetNum (nearOptFamily ℐ cHat η)) :
    combReducedRobustMin ℐ cHat d Γ η < combRobustMin ℐ cHat d Γ := by
  classical
  obtain ⟨zTilde, ⟨hz_mem, hz_max⟩, hz_uniq⟩ := huniq
  let a : ι → ℝ := fun j ↦ if j ∈ I_RO then d j else 0
  have hcomb_eq : ∀ z : ι → ℝ,
      combCost cHat d I_RO z = nonRobustCost cHat I_RO + ∑ j, a j * z j := fun z ↦ by
    rw [combCost_eq_nonRobustCost_add]
    congr 1
    have hite : (∑ j : ι, a j * z j) = ∑ j : ι, if j ∈ I_RO then d j * z j else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j ∈ I_RO <;> simp [a, hj]
    rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
  obtain ⟨δStar, hδStar_ext, hδStar_great⟩ :=
    Optimization.exists_mem_extremePoints_budgetPolytope_isGreatest (Nat.cast_nonneg Γ) a
  have hδStar_ext_int : δStar ∈ (Optimization.budgetPolytope ι ((Γ : ℤ) : ℝ)).extremePoints ℝ := by
    simpa only [Int.cast_natCast] using hδStar_ext
  obtain ⟨hδStar_bin, hδStar_sum⟩ :=
    Optimization.mem_extremePoints_budgetPolytope_iff_isBinary_of_int.mp hδStar_ext_int
  have hδStar_mem : δStar ∈ Optimization.budgetPolytope ι (Γ : ℝ) :=
    Optimization.mem_budgetPolytope_iff.mpr
      ⟨fun j ↦ ⟨(hδStar_bin j).nonneg, (hδStar_bin j).le_one⟩, by
        simpa only [Int.cast_natCast] using hδStar_sum⟩
  have hδStar_max :
      IsMaxOn (combCost cHat d I_RO) (Optimization.budgetPolytope ι (Γ : ℝ)) δStar :=
    isMaxOn_iff.mpr fun z hz ↦ by
      rw [hcomb_eq z, hcomb_eq δStar]
      exact add_le_add_right (hδStar_great.2 (Set.mem_image_of_mem _ hz)) _
  have hδStar_eq : δStar = zTilde := hz_uniq δStar ⟨hδStar_mem, hδStar_max⟩
  have hz01 : ∀ j, Optimization.IsBinary (zTilde j) := hδStar_eq ▸ hδStar_bin
  have hz_not : zTilde ∉ reducedBudgetSet ℐ cHat d Γ η := fun hz_red ↦ by
    have hmem : zTilde ∈
        reducedBudgetSet ℐ cHat d Γ η ∩ {z : ι → ℝ | ∀ j, Optimization.IsBinary (z j)} :=
      ⟨hz_red, hz01⟩
    rwa [reducedBudgetSet_inter_zero_one_eq_empty hempty hd hΓ_lt] at hmem
  obtain ⟨z₁, hz₁_red, _, hz₁_eq⟩ := exists_isMaxOn_combCost
    ((reducedBudgetSet_nonempty_iff ⟨I_RO, hI_RO⟩ cHat d Γ η).mpr
      (mem_budgetThresholdInterval_iff.mp hη).2)
    (isCompact_reducedBudgetSet ℐ cHat d Γ η) cHat d I_RO
  have hz₁_mem := (mem_reducedBudgetSet_iff.mp hz₁_red).1
  have hz₁_lt : combCost cHat d I_RO z₁ < combCost cHat d I_RO zTilde :=
    lt_of_le_of_ne (isMaxOn_iff.mp hz_max z₁ hz₁_mem) fun heq ↦ hz_not <|
      (hz_uniq z₁ ⟨hz₁_mem, isMaxOn_iff.mpr fun z hz ↦
        (isMaxOn_iff.mp hz_max z hz).trans_eq heq.symm⟩) ▸ hz₁_red
  have hRO :
      combRobustMin ℐ cHat d Γ =
        combWorstCost cHat d (Optimization.budgetPolytope ι (Γ : ℝ)) I_RO := by
    rw [combRobustMin_def]; exact isMinOn_sInf_image_eq hI_RO hI_RO_opt
  have hred : combReducedRobustMin ℐ cHat d Γ η ≤
      combWorstCost cHat d (reducedBudgetSet ℐ cHat d Γ η) I_RO := by
    rw [combReducedRobustMin_def]; exact csInf_image_finset_le _ hI_RO
  linarith [hz₁_eq, hz₁_lt, isMaxOn_combWorstCost_eq hz_mem hz_max, hRO, hred]

end HittingSetBounds

section Examples

/-- Concrete two-route instance on `Fin 2` (`Γ = 1`, `ℐ = {{0}, {1}}`) jointly satisfying all
standing assumptions, disjointness/uniqueness sufficient conditions, strict improvement across
`budgetThresholdInterval`, and equality of the worst-case nominal cost with `nonRobustMin`. -/
theorem disjoint_paths_budget_improvement_example :
    let ℐ : Set (Finset (Fin 2)) := {{0}, {1}}
    let cHat : Fin 2 → ℝ := ![1, 2]
    let d : Fin 2 → ℝ := ![5, 1]
    ℐ.Nonempty ∧ ∅ ∉ ℐ ∧ (∀ j, 0 ≤ cHat j) ∧ (∀ j, 0 < d j) ∧
    (budgetThresholdInterval ℐ cHat d 1).Nonempty ∧
    IsMinOn (combWorstCost cHat d (Optimization.budgetPolytope (Fin 2) 1)) ℐ {1} ∧
    IsMinOn (nonRobustCost cHat) ℐ {0} ∧ Disjoint ({1} : Finset (Fin 2)) {0} ∧
    (∀ η ∈ budgetThresholdInterval ℐ cHat d 1,
      combReducedRobustMin ℐ cHat d 1 η < combRobustMin ℐ cHat d 1) ∧
    (∀ zTilde ∈ Optimization.budgetPolytope (Fin 2) 1,
      IsMaxOn (combCost cHat d {1}) (Optimization.budgetPolytope (Fin 2) 1) zTilde →
      combNominalMin ℐ cHat d zTilde = nonRobustMin ℐ cHat) := by
  intro ℐ cHat d
  have hℐ : ℐ.Nonempty := ⟨{0}, by simp [ℐ]⟩
  have hempty : ∅ ∉ ℐ := by simp [ℐ]
  have hcHat : ∀ j, 0 ≤ cHat j := fun j ↦ by fin_cases j <;> norm_num [cHat]
  have hd : ∀ j, 0 < d j := fun j ↦ by fin_cases j <;> norm_num [d]
  have hIStar : IsMinOn (nonRobustCost cHat) ℐ {0} := by
    rw [isMinOn_iff]; rintro I (rfl | rfl) <;> norm_num [nonRobustCost_apply, cHat]
  have hw0 : combWorstCost cHat d (Optimization.budgetPolytope (Fin 2) 1) {0} = 6 := by
    have hz : (![1, 0] : Fin 2 → ℝ) ∈ Optimization.budgetPolytope (Fin 2) 1 :=
      Optimization.mem_budgetPolytope_iff.mpr
        ⟨fun j ↦ by fin_cases j <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
    have hmax : IsMaxOn (combCost cHat d {0}) (Optimization.budgetPolytope (Fin 2) 1) ![1, 0] :=
      isMaxOn_iff.mpr fun z hz' ↦ by
        simp only [combCost_apply, Finset.sum_singleton]; norm_num [cHat, d]
        linarith [((Optimization.mem_budgetPolytope_iff.mp hz').1 0).2]
    rw [isMaxOn_combWorstCost_eq hz hmax]; norm_num [combCost_apply, cHat, d]
  have hw1 : combWorstCost cHat d (Optimization.budgetPolytope (Fin 2) 1) {1} = 3 := by
    have hz : (![0, 1] : Fin 2 → ℝ) ∈ Optimization.budgetPolytope (Fin 2) 1 :=
      Optimization.mem_budgetPolytope_iff.mpr
        ⟨fun j ↦ by fin_cases j <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
    have hmax : IsMaxOn (combCost cHat d {1}) (Optimization.budgetPolytope (Fin 2) 1) ![0, 1] :=
      isMaxOn_iff.mpr fun z hz' ↦ by
        simp only [combCost_apply, Finset.sum_singleton]; norm_num [cHat, d]
        linarith [((Optimization.mem_budgetPolytope_iff.mp hz').1 1).2]
    rw [isMaxOn_combWorstCost_eq hz hmax]; norm_num [combCost_apply, cHat, d]
  have hIRO : IsMinOn (combWorstCost cHat d (Optimization.budgetPolytope (Fin 2) 1)) ℐ {1} := by
    rw [isMinOn_iff]; rintro I (rfl | rfl) <;> linarith
  have hdisj : Disjoint ({1} : Finset (Fin 2)) {0} := by decide
  exact ⟨hℐ, hempty, hcHat, hd, budgetThresholdInterval_nonempty hℐ hempty hd le_rfl, hIRO, hIStar,
    hdisj, combReducedRobustMin_lt_of_card_and_disjoint hd (by simp [ℐ]) (by simpa using hIRO)
      (by decide) (by simp [ℐ]) hIStar hdisj,
    fun zTilde hzTilde hz_max ↦ combNominalMin_eq_nonRobustMin_of_cond (Γ := 1) hd
      (Or.inl ⟨by decide, {0}, by simp [ℐ], hIStar, hdisj⟩) (by simpa using hzTilde)
      (by simpa using hz_max)⟩

/-- Concrete instance on `Fin 3` (`Γ = 1`, `ℐ = {{0, 1}, {1, 2}, {0, 2}}`, `cHat = ![1, 1, 2]`,
`d = ![10, 4, 2]`, `η = 4`) where every pair in `ℐ` intersects and the unique worst-case
realization of the unique robust optimal solution `{1, 2}` meets the unique non-robust optimal
solution `{0, 1}` (so disjointness conditions fail), yet
`hittingSetNum (nearOptFamily ℐ cHat 4) = 2 > 1` yields strict robust improvement. -/
theorem intersecting_triples_hittingSet_improvement_example :
    let ℐ : Set (Finset (Fin 3)) := {{0, 1}, {1, 2}, {0, 2}}
    let cHat : Fin 3 → ℝ := ![1, 1, 2]
    let d : Fin 3 → ℝ := ![10, 4, 2]
    ℐ.Nonempty ∧ ∅ ∉ ℐ ∧ (∀ j, 0 ≤ cHat j) ∧ (∀ j, 0 < d j) ∧
    (∀ I₁ ∈ ℐ, ∀ I₂ ∈ ℐ, ¬ Disjoint I₁ I₂) ∧
    (∀ I ∈ ℐ, IsMinOn (combWorstCost cHat d (Optimization.budgetPolytope (Fin 3) 1)) ℐ I ↔
      I = {1, 2}) ∧
    (¬ ∀ zTilde ∈ Optimization.budgetPolytope (Fin 3) 1,
      IsMaxOn (combCost cHat d {1, 2}) (Optimization.budgetPolytope (Fin 3) 1) zTilde →
      ∃ IStar ∈ ℐ, IsMinOn (nonRobustCost cHat) ℐ IStar ∧
        Disjoint (Function.support zTilde) (IStar : Set (Fin 3))) ∧
    (4 : ℝ) ∈ budgetThresholdInterval ℐ cHat d 1 ∧
    hittingSetNum (nearOptFamily ℐ cHat 4) = 2 ∧
    combReducedRobustMin ℐ cHat d 1 4 < combRobustMin ℐ cHat d 1 := by
  intro ℐ cHat d
  have hℐ : ℐ.Nonempty := ⟨{0, 1}, by simp [ℐ]⟩
  have hempty : ∅ ∉ ℐ := by
    rintro (h | h | h) <;> exact absurd (congrArg Finset.card h) (by decide)
  have hcHat : ∀ j, 0 ≤ cHat j := fun j ↦ by fin_cases j <;> norm_num [cHat]
  have hd : ∀ j, 0 < d j := fun j ↦ by fin_cases j <;> norm_num [d]
  have hndisj : ∀ I₁ ∈ ℐ, ∀ I₂ ∈ ℐ, ¬ Disjoint I₁ I₂ := by
    rintro I₁ (rfl | rfl | rfl) I₂ (rfl | rfl | rfl) <;> decide
  have hnr : nonRobustCost cHat {0, 1} = 2 ∧ nonRobustCost cHat {1, 2} = 3 ∧
      nonRobustCost cHat {0, 2} = 3 := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [nonRobustCost_apply, Finset.sum_pair (by decide)] <;>
      norm_num [cHat]
  have hIStar_iff : ∀ I ∈ ℐ, IsMinOn (nonRobustCost cHat) ℐ I ↔ I = {0, 1} := by
    rintro I (rfl | rfl | rfl)
    · exact ⟨fun _ ↦ rfl,
        fun _ ↦ isMinOn_iff.mpr fun I' hI' ↦ by rcases hI' with rfl | rfl | rfl <;> linarith⟩
    · exact ⟨fun hm ↦ by linarith [isMinOn_iff.mp hm {0, 1} (by simp [ℐ])],
        fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun hm ↦ by linarith [isMinOn_iff.mp hm {0, 1} (by simp [ℐ])],
        fun h ↦ absurd h (by decide)⟩
  have hz010 : (![0, 1, 0] : Fin 3 → ℝ) ∈ Optimization.budgetPolytope (Fin 3) 1 :=
    Optimization.mem_budgetPolytope_iff.mpr
      ⟨fun j ↦ by fin_cases j <;> norm_num, by norm_num [Fin.sum_univ_three]⟩
  have hmax12 :
      IsMaxOn (combCost cHat d {1, 2}) (Optimization.budgetPolytope (Fin 3) 1) ![0, 1, 0] := by
    rw [isMaxOn_iff]; intro z hz'
    obtain ⟨hz_b, hz_s⟩ := Optimization.mem_budgetPolytope_iff.mp hz'
    rw [Fin.sum_univ_three] at hz_s
    rw [combCost_apply, combCost_apply, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    norm_num [cHat, d]; linarith [(hz_b 0).1, (hz_b 1).1, (hz_b 2).1, hz_s]
  have hw12 : combWorstCost cHat d (Optimization.budgetPolytope (Fin 3) 1) {1, 2} = 7 := by
    rw [isMaxOn_combWorstCost_eq hz010 hmax12, combCost_apply, Finset.sum_pair (by decide)]
    norm_num [cHat, d]
  have hz100 : (![1, 0, 0] : Fin 3 → ℝ) ∈ Optimization.budgetPolytope (Fin 3) 1 :=
    Optimization.mem_budgetPolytope_iff.mpr
      ⟨fun j ↦ by fin_cases j <;> norm_num, by norm_num [Fin.sum_univ_three]⟩
  have hw01_ge : 12 ≤ combWorstCost cHat d (Optimization.budgetPolytope (Fin 3) 1) {0, 1} :=
    (le_of_eq (by rw [combCost_apply, Finset.sum_pair (by decide)]; norm_num [cHat, d])).trans
      (combCost_le_combWorstCost (Optimization.isCompact_budgetPolytope 1) cHat d {0, 1} hz100)
  have hw02_ge : 13 ≤ combWorstCost cHat d (Optimization.budgetPolytope (Fin 3) 1) {0, 2} :=
    (le_of_eq (by rw [combCost_apply, Finset.sum_pair (by decide)]; norm_num [cHat, d])).trans
      (combCost_le_combWorstCost (Optimization.isCompact_budgetPolytope 1) cHat d {0, 2} hz100)
  have hIRO_iff : ∀ I ∈ ℐ,
      IsMinOn (combWorstCost cHat d (Optimization.budgetPolytope (Fin 3) 1)) ℐ I ↔ I = {1, 2} := by
    rintro I (rfl | rfl | rfl)
    · exact ⟨fun hm ↦ by linarith [isMinOn_iff.mp hm {1, 2} (by simp [ℐ])],
        fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ rfl,
        fun _ ↦ isMinOn_iff.mpr fun I' hI' ↦ by rcases hI' with rfl | rfl | rfl <;> linarith⟩
    · exact ⟨fun hm ↦ by linarith [isMinOn_iff.mp hm {1, 2} (by simp [ℐ])],
        fun h ↦ absurd h (by decide)⟩
  have hfail : ¬ ∀ zTilde ∈ Optimization.budgetPolytope (Fin 3) 1,
      IsMaxOn (combCost cHat d {1, 2}) (Optimization.budgetPolytope (Fin 3) 1) zTilde →
      ∃ IStar ∈ ℐ, IsMinOn (nonRobustCost cHat) ℐ IStar ∧
        Disjoint (Function.support zTilde) (IStar : Set (Fin 3)) := fun hall ↦ by
    obtain ⟨IStar, hIS_m, hIS_min, hdisj⟩ := hall ![0, 1, 0] hz010 hmax12
    rw [(hIStar_iff IStar hIS_m).mp hIS_min] at hdisj
    exact Set.disjoint_left.mp hdisj
      (show (1 : Fin 3) ∈ Function.support ![0, 1, 0] by simp) (by simp)
  have h4_mem : (4 : ℝ) ∈ budgetThresholdInterval ℐ cHat d 1 := by
    rw [mem_budgetThresholdInterval_iff]
    have hnr_min : nonRobustMin ℐ cHat = 2 := by
      rw [nonRobustMin_def,
        isMinOn_sInf_image_eq (by simp [ℐ]) ((hIStar_iff {0, 1} (by simp [ℐ])).mpr rfl), hnr.1]
    have hz_half : (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) ∈ Optimization.budgetPolytope (Fin 3) 1 :=
      Optimization.mem_budgetPolytope_iff.mpr
        ⟨fun j ↦ by fin_cases j <;> norm_num, by norm_num [Fin.sum_univ_three]⟩
    have hnom_ge : (4 : ℝ) ≤ combNominalMin ℐ cHat d ![1 / 2, 1 / 2, 0] := by
      rw [combNominalMin_def]; refine le_csInf (hℐ.image _) ?_
      rintro _ ⟨I, rfl | rfl | rfl, rfl⟩ <;> change (4 : ℝ) ≤ combCost cHat d _ _ <;>
        rw [combCost_apply, Finset.sum_pair (by decide)] <;> norm_num [cHat, d]
    refine ⟨by linarith, hnom_ge.trans ?_⟩; rw [combMaxMinVal_def]
    exact le_csSup (bddAbove_combNominalMin_image hℐ cHat d 1)
      (Set.mem_image_of_mem _ (by simpa using hz_half))
  have hnear_eq : nearOptFamily ℐ cHat 4 = ℐ := by
    ext I; simp only [mem_nearOptFamily_iff, and_iff_left_iff_imp]
    rintro (rfl | rfl | rfl) <;> linarith
  have hhit_eq : hittingSetNum (nearOptFamily ℐ cHat 4) = 2 := by
    rw [hnear_eq]
    have hle2 : hittingSetNum ℐ ≤ 2 :=
      (hittingSetNum_le_card (T := {0, 1}) (Set.isHittingSet_iff.mpr fun _ hI ↦ by
        rcases hI with ⟨I, rfl | rfl | rfl, rfl⟩ <;>
          [exact ⟨0, by simp, by simp⟩; exact ⟨1, by simp, by simp⟩;
            exact ⟨0, by simp, by simp⟩])).trans_eq (by decide)
    obtain ⟨T, hT_hit, hT_card⟩ := exists_isHittingSet_card_eq_hittingSetNum hempty
    have hge2 : 2 ≤ T.card := by
      rw [Set.isHittingSet_iff] at hT_hit
      have hp : ∀ a b : Fin 3, {a, b} ∈ ℐ → a ∈ T ∨ b ∈ T := fun a b hab ↦ by
        obtain ⟨x, hxI, hxT⟩ := hT_hit _ (Set.mem_image_of_mem _ hab)
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hxI) with rfl | h
        · exact Or.inl (Finset.mem_coe.mp hxT)
        · exact Or.inr (Finset.mem_singleton.mp h ▸ Finset.mem_coe.mp hxT)
      have hs : ∀ a b : Fin 3, a ≠ b → a ∈ T → b ∈ T → 2 ≤ T.card := fun a b hab ha hb ↦
        (Finset.card_pair hab).symm.le.trans (Finset.card_le_card fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact ha
          · exact Finset.mem_singleton.mp hx' ▸ hb)
      rcases hp 0 1 (by simp [ℐ]) with h0 | h1
      · rcases hp 1 2 (by simp [ℐ]) with h1 | h2
        · exact hs 0 1 (by decide) h0 h1
        · exact hs 0 2 (by decide) h0 h2
      · rcases hp 0 2 (by simp [ℐ]) with h0 | h2
        · exact hs 0 1 (by decide) h0 h1
        · exact hs 1 2 (by decide) h1 h2
    omega
  have hinj_d : Set.InjOn d (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
    intro x hx y hy hxy
    rcases (by simpa using hx : x = 1 ∨ x = 2) with rfl | rfl <;>
      rcases (by simpa using hy : y = 1 ∨ y = 2) with rfl | rfl <;>
      [rfl; norm_num [d] at hxy; norm_num [d] at hxy; rfl]
  have huniq12 := existsUnique_isMaxOn_combCost_of_injOn cHat hd
    (show 1 ≤ ({1, 2} : Finset (Fin 3)).card by decide) hinj_d
  exact ⟨hℐ, hempty, hcHat, hd, hndisj, hIRO_iff, hfail, h4_mem, hhit_eq,
    combReducedRobustMin_lt_of_gt_hittingSetNum hempty hd (by simp [ℐ])
      (by simpa using (hIRO_iff {1, 2} (by simp [ℐ])).mpr rfl) huniq12 h4_mem (by omega)⟩

end Examples

end Papers.arxiv_2608_26051
