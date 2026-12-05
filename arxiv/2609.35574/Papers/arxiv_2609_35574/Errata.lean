module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Ford, "Quantitative Stability,
   Coercivity and Uniqueness of Optimal Transport Plans", arXiv:2609.35574,
   https://arxiv.org/abs/2609.35574. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35574.QuantitativeUniqueness
public import Papers.arxiv_2609_35574.PlanCoercivity
public import Papers.arxiv_2609_35574.MapAndPlanStability
public import Papers.arxiv_2609_35574.KantorovichStrongConvexity

import PaperLib.MeasureTheory.OptimalTransport.BrenierMcCann

/-!
# Boundary-Guard Counterexamples and Joint Planar-Disk Non-Vacuity

This module formalizes compiling counterexamples on $\mathbb{R}^2$ demonstrating the necessity
of the singleton-target boundary guards in Theorems 4.2 and 4.8 of `arXiv:2609.35574v1`, together
with a joint intended-domain non-vacuity instantiation on the planar unit disk, proved in Lean
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_35574.erratum_thm4_2_singleton_zero`: Counterexample to unguarded
  Theorem 4.2 at $\mathcal{Y} = \{0\}$.
- `Papers.arxiv_2609_35574.erratum_thm4_7_singleton_target`: Counterexample to Theorem 4.8's
  paper constant and intermediate pre-coercivity inequality on any singleton target
  $\mathcal{Y} = \{y_0\}$.
- `Papers.arxiv_2609_35574.nonvacuity_main_theorems_planarUnitDisk`: simultaneous non-vacuous
  instantiation of Theorems 2.2, 3.1, 3.3, 4.2, 4.4, 4.5, 4.6, 4.8, and A.1 on the planar unit
  disk with strictly positive constants.

## Source correspondence

- `arXiv:2609.35574v1`:
  - Theorem 4.2 (arbitrary marginal coercivity): `erratum_thm4_2_singleton_zero`.
  - Theorem 4.8 (bi-marginal stability of optimal plans): `erratum_thm4_7_singleton_target`.
  - Main theorems (Sections 2–4 and Appendix A): `nonvacuity_main_theorems_planarUnitDisk`.

See `Papers/arxiv_2609_35574/README.md` (`## Formalization Notes`) for full discussion of the
singleton-target boundary guards in Theorems 4.2 and 4.8.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology Gradient

namespace Papers.arxiv_2609_35574

/-! ### 1. Planar Unit Disk and Dirac Helpers -/

private lemma isSupportedProbOn_planarUnitDiskProb :
    IsSupportedProbOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      MeasureTheory.planarUnitDiskProb := by
  refine isSupportedProbOn_iff.mpr ⟨inferInstance, ?_⟩
  rw [MeasureTheory.planarUnitDiskProb_def, smul_apply,
    Measure.restrict_apply measurableSet_closedBall.compl, Set.compl_inter_self,
    measure_empty, smul_zero]

private lemma isUpperAhlforsMeasure_planarUnitDiskProb :
    IsUpperAhlforsMeasure 1 1 MeasureTheory.planarUnitDiskProb := by
  have hsupp := isSupportedProbOn_planarUnitDiskProb
  refine isUpperAhlforsMeasure_iff.mpr
    ⟨inferInstance, hsupp.hasFiniteMoment isBounded_closedBall 2, one_pos, one_pos, le_rfl,
      fun x {η} hη ↦ ?_⟩
  have hreg := (MeasureTheory.isUpperAhlforsRegularWith_iff.mp
    MeasureTheory.isUpperAhlforsRegularWith_planarUnitDiskProb).2 x hη
  refine (measure_mono Metric.ball_subset_closedBall).trans (hreg.trans_eq ?_)
  rw [ENNReal.coe_one, one_mul, one_mul, show ((2 : ℕ) : ℝ) - 1 + 1 = (2 : ℝ) by norm_num,
    ← ENNReal.ofReal_rpow_of_pos hη]

private lemma isSupportedProbOn_dirac {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) :
    IsSupportedProbOn S (Measure.dirac x) := by
  refine isSupportedProbOn_iff.mpr ⟨inferInstance, ?_⟩
  rw [Measure.dirac_apply' x hS.compl, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx)]

private lemma eq_prod_dirac_of_isCoupling {d : ℕ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ]
    {y₀ : EuclideanSpace ℝ (Fin d)}
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : TauCeti.IsCoupling γ ρ (Measure.dirac y₀)) :
    γ = ρ.prod (Measure.dirac y₀) := by
  have _ := hγ.isProbabilityMeasure
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  rw [Measure.prod_prod]
  have hnull : γ (A ×ˢ ({y₀}ᶜ : Set (EuclideanSpace ℝ (Fin d)))) = 0 := by
    refine measure_mono_null (t := Prod.snd ⁻¹' ({y₀}ᶜ : Set (EuclideanSpace ℝ (Fin d))))
      (fun _ hz ↦ hz.2) ?_
    rw [← Measure.snd_apply (measurableSet_singleton y₀).compl, hγ.snd_eq,
      Measure.dirac_apply' y₀ (measurableSet_singleton y₀).compl]
    simp
  by_cases hy : y₀ ∈ B
  · have hBc : γ (A ×ˢ Bᶜ) = 0 :=
      measure_mono_null (Set.prod_mono_right (Set.compl_subset_compl.mpr
        (Set.singleton_subset_iff.mpr hy))) hnull
    have huniv : γ (A ×ˢ Set.univ) = ρ A := by
      have hfst := hγ.fst_eq
      rw [← hfst, Measure.fst_apply hA]
      congr 1; ext z; simp
    have huni : A ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) = A ×ˢ B ∪ A ×ˢ Bᶜ := by
      ext z; by_cases hz : z.2 ∈ B <;> simp [hz]
    have hdisj : Disjoint (A ×ˢ B) (A ×ˢ Bᶜ) :=
      Set.disjoint_left.mpr fun z h1 h2 ↦ h2.2 h1.2
    have hsum : γ (A ×ˢ B) + γ (A ×ˢ Bᶜ) = ρ A := by
      rw [← measure_union hdisj (hA.prod hB.compl), ← huni, huniv]
    rw [hBc, add_zero] at hsum
    rw [hsum, Measure.dirac_apply' y₀ hB, Set.indicator_of_mem hy, Pi.one_apply, mul_one]
  · have hB0 : γ (A ×ˢ B) = 0 :=
      measure_mono_null (Set.prod_mono_right (Set.subset_compl_singleton_iff.mpr hy)) hnull
    rw [hB0, Measure.dirac_apply' y₀ hB, Set.indicator_of_notMem hy, mul_zero]

private lemma isQuadraticOptimalPlan_prod_dirac {d : ℕ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ]
    (y₀ : EuclideanSpace ℝ (Fin d)) :
    IsQuadraticOptimalPlan (ρ.prod (Measure.dirac y₀)) ρ (Measure.dirac y₀) := by
  obtain ⟨σ, hσ⟩ := exists_isQuadraticOptimalPlan ρ (Measure.dirac y₀)
  rwa [eq_prod_dirac_of_isCoupling hσ.isCoupling] at hσ

private lemma integral_inner_prod_dirac_zero {d : ℕ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))}
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : TauCeti.IsCoupling γ ρ (Measure.dirac (0 : EuclideanSpace ℝ (Fin d)))) :
    ∫ z, ⟪z.1, z.2⟫ ∂γ = 0 := by
  have h0 : ∀ᵐ y ∂(Measure.dirac (0 : EuclideanSpace ℝ (Fin d))), y = 0 := by
    rw [ae_iff]; simp
  have hae : ∀ᵐ z ∂γ, ⟪z.1, z.2⟫ = 0 := by
    filter_upwards [hγ.measurePreserving_snd.quasiMeasurePreserving.ae h0] with z hz
    simp [hz]
  exact integral_eq_zero_of_ae hae

private lemma planW_pos_planarUnitDisk_vs_dirac {q : ℝ} (hq : 1 ≤ q)
    {X Y : Set (EuclideanSpace ℝ (Fin 2))} (hX : Bornology.IsBounded X) (hY : Bornology.IsBounded Y)
    {γ₀ γ₁ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))}
    (hγ₀_supp : IsSupportedProbOn (X ×ˢ Y) γ₀) (hγ₁_supp : IsSupportedProbOn (X ×ˢ Y) γ₁)
    (hγ₀_fst : γ₀.fst = MeasureTheory.planarUnitDiskProb)
    {x₁ : EuclideanSpace ℝ (Fin 2)} (hγ₁_fst : γ₁.fst = Measure.dirac x₁) :
    0 < planW q γ₀ γ₁ := by
  have _ := hγ₀_supp.isProbabilityMeasure
  have _ := hγ₁_supp.isProbabilityMeasure
  refine lt_of_le_of_ne (planW_nonneg q γ₀ γ₁) fun h0 ↦ ?_
  let p := ENNReal.ofReal q
  let _ : Fact (1 ≤ p) := ⟨ENNReal.one_le_ofReal.mpr hq⟩
  have hp0 : p ≠ 0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hq)).ne'
  let e := MeasurableEquiv.toLp p (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
  have _ : IsProbabilityMeasure (γ₀.map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  have hfin := planWassersteinEDist_ne_top_of_isSupportedProbOn hq hX hY hX hY hγ₀_supp hγ₁_supp
  rw [planW_def] at h0
  change TauCeti.wassersteinEDist p (γ₀.map e) (γ₁.map e) ≠ ⊤ at hfin
  change 0 = (TauCeti.wassersteinEDist p (γ₀.map e) (γ₁.map e)).toReal at h0
  have hw0 : TauCeti.wassersteinEDist p (γ₀.map e) (γ₁.map e) = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp h0.symm).resolve_right hfin
  have heq_map : γ₀.map e = γ₁.map e := TauCeti.eq_of_wassersteinEDist_eq_zero hp0 _ _ hw0
  have heq : γ₀ = γ₁ := by
    have h := congrArg (Measure.map e.symm) heq_map
    simpa [e, Measure.map_map e.symm.measurable e.measurable] using h
  have hfst : MeasureTheory.planarUnitDiskProb = Measure.dirac x₁ :=
    hγ₀_fst.symm.trans ((congrArg Measure.fst heq).trans hγ₁_fst)
  have hle := isUpperAhlforsMeasure_planarUnitDiskProb.measure_closedBall_le x₁
    (by norm_num : (0 : ℝ) < 1 / 2)
  rw [hfst, Measure.dirac_apply' x₁ measurableSet_closedBall,
    Set.indicator_of_mem (Metric.mem_closedBall_self (by norm_num)), Pi.one_apply,
    one_mul, show ((2 : ℕ) : ℝ) - 1 + 1 = 2 by norm_num] at hle
  have h1 : (1 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 : ℝ) := ENNReal.one_le_ofReal.mp hle
  norm_num at h1

private lemma diam_closedBall_zero_one_fin2 :
    Metric.diam (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) = 2 := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    ⟨⟨EuclideanSpace.single 0 1, 0, fun h ↦ by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h⟩⟩
  rw [Metric.diam_closedBall_eq (0 : EuclideanSpace ℝ (Fin 2)) zero_le_one, mul_one]

/-! ### 2. Counterexamples to Unguarded Theorems 4.2 and 4.8 -/

/-- **Counterexample 1 (Theorem 4.2 at $\mathcal{Y} = \{0\}$).**
On $\mathbb{R}^2$ with $\mathcal{X} = \overline{B}_1(0)$ and $\mathcal{Y} = \{0\}$, all standing and
local hypotheses of Theorem 4.2 (arbitrary marginal coercivity) except $0 < R_{\mathcal{Y}}$ hold,
yet for every $q \ge 1$ and every $C \in \mathbb{R}$, the paper's constant and coercivity bracket
vanish while $W_q(\gamma_{\rho_0 \to \mu_0}, \gamma_1) > 0$, proved in Lean under standard Lean
axioms. -/
theorem erratum_thm4_2_singleton_zero :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let Y : Set (EuclideanSpace ℝ (Fin 2)) := {0}
    let ρ₀ : Measure (EuclideanSpace ℝ (Fin 2)) := MeasureTheory.planarUnitDiskProb
    let ρ₁ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac (EuclideanSpace.single 0 1)
    let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac 0
    let μ₁ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac 0
    let γ₁ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) := ρ₁.prod μ₁
    IsCompact X ∧ Convex ℝ X ∧ IsCompact Y ∧ Convex ℝ Y ∧
      setRadius Y = 0 ∧ Metric.diam Y = 0 ∧
      IsSupportedProbOn X ρ₀ ∧ IsUpperAhlforsMeasure 1 1 ρ₀ ∧
      IsSupportedProbOn Y μ₀ ∧ IsSupportedProbOn X ρ₁ ∧ IsSupportedProbOn Y μ₁ ∧
      TauCeti.IsCoupling γ₁ ρ₁ μ₁ ∧ IsQuadraticOptimalPlan γ₁ ρ₁ μ₁ ∧
      ∀ {q : ℝ}, 1 ≤ q → ∀ C : ℝ,
        arbMarginalCoercivityConst 2 1 1 q X Y = 0 ∧
        (|(∫ z, ⟪z.1, z.2⟫ ∂(optimalPlan ρ₀ μ₀)) - ∫ z, ⟪z.1, z.2⟫ ∂γ₁| +
          setRadius Y * marginalW 1 ρ₀ ρ₁ + setRadius X * marginalW 1 μ₀ μ₁) = 0 ∧
        0 < planW q (optimalPlan ρ₀ μ₀) γ₁ ∧
        ¬ (planW q (optimalPlan ρ₀ μ₀) γ₁ ≤
          C * (|(∫ z, ⟪z.1, z.2⟫ ∂(optimalPlan ρ₀ μ₀)) - ∫ z, ⟪z.1, z.2⟫ ∂γ₁| +
            setRadius Y * marginalW 1 ρ₀ ρ₁ + setRadius X * marginalW 1 μ₀ μ₁) ^
            (1 / (q * (1 + 1)))) := by
  intro X Y ρ₀ ρ₁ μ₀ μ₁ γ₁
  have hρ₀_supp : IsSupportedProbOn X ρ₀ := isSupportedProbOn_planarUnitDiskProb
  have hρ₀_reg : IsUpperAhlforsMeasure 1 1 ρ₀ := isUpperAhlforsMeasure_planarUnitDiskProb
  have hx₁_mem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ X := by
    simp [X, Metric.mem_closedBall, dist_zero_right]
  have hρ₁_supp : IsSupportedProbOn X ρ₁ :=
    isSupportedProbOn_dirac measurableSet_closedBall hx₁_mem
  have hμ₀_supp : IsSupportedProbOn Y μ₀ :=
    isSupportedProbOn_dirac (measurableSet_singleton 0) (Set.mem_singleton 0)
  have hRY : setRadius Y = 0 := by
    rw [setRadius_def, Set.image_singleton, norm_zero, csSup_singleton]
  have hDY : Metric.diam Y = 0 := Metric.diam_singleton
  have hγ₁_coup : TauCeti.IsCoupling γ₁ ρ₁ μ₁ := TauCeti.isCoupling_prod ρ₁ μ₁
  have hγ₁_opt : IsQuadraticOptimalPlan γ₁ ρ₁ μ₁ := isQuadraticOptimalPlan_prod_dirac 0
  refine ⟨isCompact_closedBall 0 1, convex_closedBall 0 1, isCompact_singleton,
    convex_singleton 0, hRY, hDY, hρ₀_supp, hρ₀_reg, hμ₀_supp, hρ₁_supp, hμ₀_supp,
    hγ₁_coup, hγ₁_opt, fun {q} hq C ↦ ?_⟩
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hC0 : arbMarginalCoercivityConst 2 1 1 q X Y = 0 := by
    rw [arbMarginalCoercivityConst_def, hRY, hDY,
      Real.zero_rpow (by norm_num : (-1 / (1 + 1 : ℝ)) ≠ 0),
      Real.zero_rpow (by linarith : q - 1 / (1 + 1 : ℝ) ≠ 0),
      mul_zero, zero_mul, zero_mul, add_zero, Real.zero_rpow (one_div_ne_zero hq_pos.ne')]
  have hγ₀_opt := isQuadraticOptimalPlan_optimalPlan ρ₀ μ₀
  have hγ₀_supp := hρ₀_supp.prod_of_isCoupling hγ₀_opt.isCoupling hμ₀_supp
  have hγ₁_supp := hρ₁_supp.prod_of_isCoupling hγ₁_coup hμ₀_supp
  have hbr : (|(∫ z, ⟪z.1, z.2⟫ ∂(optimalPlan ρ₀ μ₀)) - ∫ z, ⟪z.1, z.2⟫ ∂γ₁| +
      setRadius Y * marginalW 1 ρ₀ ρ₁ + setRadius X * marginalW 1 μ₀ μ₁) = 0 := by
    rw [integral_inner_prod_dirac_zero hγ₀_opt.isCoupling,
      integral_inner_prod_dirac_zero hγ₁_coup, hRY, marginalW_self]
    simp
  have hW_pos : 0 < planW q (optimalPlan ρ₀ μ₀) γ₁ :=
    planW_pos_planarUnitDisk_vs_dirac hq isBounded_closedBall Bornology.isBounded_singleton
      hγ₀_supp hγ₁_supp hγ₀_opt.isCoupling.fst_eq hγ₁_coup.fst_eq
  refine ⟨hC0, hbr, hW_pos, fun hle ↦ ?_⟩
  rw [hbr, Real.zero_rpow (one_div_ne_zero (by positivity)), mul_zero] at hle
  linarith

/-- **Counterexample 2 (Theorem 4.8 and its intermediate pre-coercivity inequality on singleton
$\mathcal{Y} = \{y_0\}$).**
For any $y_0 \in \mathbb{R}^2$, on $\mathcal{X} = \overline{B}_1(0)$ and $\mathcal{Y} = \{y_0\}$
($D_{\mathcal{Y}} = 0$), all hypotheses of Theorem 4.8 (bi-marginal stability of optimal plans)
except $0 < D_{\mathcal{Y}}$ hold, yet for every $q \ge 1$ and $M \in \mathbb{R}$, the paper
constant $C = \mathrm{planStabilityConst}\,2\,M\,1\,q\,\mathcal{X}\,\mathcal{Y}$ vanishes while
$W_q(\gamma_{\rho_0 \to \mu_0}, \gamma_1) > 0$. Moreover, after translating to
$0 \in \mathcal{X}' \cap \mathcal{Y}'$, the entire bracket in the intermediate pre-coercivity
inequality vanishes while $W_q(\gamma_0', \gamma_1') > 0$, disproving the inequality for every
constant $C \in \mathbb{R}$, proved under standard Lean axioms. -/
theorem erratum_thm4_7_singleton_target (y₀ : EuclideanSpace ℝ (Fin 2)) :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let Y : Set (EuclideanSpace ℝ (Fin 2)) := {y₀}
    let ρ₀ : Measure (EuclideanSpace ℝ (Fin 2)) := MeasureTheory.planarUnitDiskProb
    let ρ₁ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac (EuclideanSpace.single 0 1)
    let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac y₀
    let μ₁ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac y₀
    let γ₁ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) := ρ₁.prod μ₁
    let X' : Set (EuclideanSpace ℝ (Fin 2)) := (· + -(0 : EuclideanSpace ℝ (Fin 2))) '' X
    let Y' : Set (EuclideanSpace ℝ (Fin 2)) := (· + -y₀) '' Y
    let ρ₀' := ρ₀.map (· + -(0 : EuclideanSpace ℝ (Fin 2)))
    let ρ₁' := ρ₁.map (· + -(0 : EuclideanSpace ℝ (Fin 2)))
    let μ₀' := μ₀.map (· + -y₀)
    let μ₁' := μ₁.map (· + -y₀)
    let γ₀' := (optimalPlan ρ₀ μ₀).map (Prod.map (· + -(0 : EuclideanSpace ℝ (Fin 2))) (· + -y₀))
    let γ₁' := γ₁.map (Prod.map (· + -(0 : EuclideanSpace ℝ (Fin 2))) (· + -y₀))
    IsCompact X ∧ Convex ℝ X ∧ IsCompact Y ∧ Convex ℝ Y ∧ Metric.diam Y = 0 ∧
      IsSupportedProbOn X ρ₀ ∧ IsUpperAhlforsMeasure 1 1 ρ₀ ∧
      IsSupportedProbOn Y μ₀ ∧ IsSupportedProbOn X ρ₁ ∧ IsSupportedProbOn Y μ₁ ∧
      IsQuadraticOptimalPlan γ₁ ρ₁ μ₁ ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ X' ∩ Y' ∧
      IsQuadraticOptimalPlan γ₀' ρ₀' μ₀' ∧ IsQuadraticOptimalPlan γ₁' ρ₁' μ₁' ∧
      ∀ {q : ℝ}, 1 ≤ q → ∀ M : ℝ,
        planStabilityInnerConst 2 M 1 q X Y = 0 ∧
        planStabilityConst 2 M 1 q X Y = 0 ∧
        0 < planW q (optimalPlan ρ₀ μ₀) γ₁ ∧
        ¬ (planW q (optimalPlan ρ₀ μ₀) γ₁ ≤
          planStabilityConst 2 M 1 q X Y *
            (marginalW 1 ρ₀ ρ₁ + marginalW 1 μ₀ μ₁) ^ (1 / (q * (1 + 1)))) ∧
        (|(∫ z, ⟪z.1, z.2⟫ ∂γ₀') - ∫ z, ⟪z.1, z.2⟫ ∂γ₁'| +
          Metric.diam Y' * marginalW 1 ρ₀' ρ₁' + Metric.diam X' * marginalW 1 μ₀' μ₁') = 0 ∧
        0 < planW q γ₀' γ₁' ∧
        ∀ C : ℝ, ¬ (planW q γ₀' γ₁' ≤
          C * (|(∫ z, ⟪z.1, z.2⟫ ∂γ₀') - ∫ z, ⟪z.1, z.2⟫ ∂γ₁'| +
            Metric.diam Y' * marginalW 1 ρ₀' ρ₁' + Metric.diam X' * marginalW 1 μ₀' μ₁') ^
            (1 / (q * (1 + 1)))) := by
  intro X Y ρ₀ ρ₁ μ₀ μ₁ γ₁ X' Y' ρ₀' ρ₁' μ₀' μ₁' γ₀' γ₁'
  have hρ₀_supp : IsSupportedProbOn X ρ₀ := isSupportedProbOn_planarUnitDiskProb
  have hρ₀_reg : IsUpperAhlforsMeasure 1 1 ρ₀ := isUpperAhlforsMeasure_planarUnitDiskProb
  have hx₁_mem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ X := by
    simp [X, Metric.mem_closedBall, dist_zero_right]
  have hρ₁_supp : IsSupportedProbOn X ρ₁ :=
    isSupportedProbOn_dirac measurableSet_closedBall hx₁_mem
  have hμ₀_supp : IsSupportedProbOn Y μ₀ :=
    isSupportedProbOn_dirac (measurableSet_singleton y₀) (Set.mem_singleton y₀)
  have hDY : Metric.diam Y = 0 := Metric.diam_singleton
  have hγ₀_opt := isQuadraticOptimalPlan_optimalPlan ρ₀ μ₀
  have hγ₁_coup : TauCeti.IsCoupling γ₁ ρ₁ μ₁ := TauCeti.isCoupling_prod ρ₁ μ₁
  have hγ₁_opt : IsQuadraticOptimalPlan γ₁ ρ₁ μ₁ := isQuadraticOptimalPlan_prod_dirac y₀
  have hX'_eq : X' = X := by
    simp [X']
  have hY'_eq : Y' = {0} := by
    dsimp [Y', Y]; simp
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ X' ∩ Y' := by
    rw [hX'_eq, hY'_eq]
    exact ⟨Metric.mem_closedBall_self zero_le_one, Set.mem_singleton 0⟩
  have hρ₀'_eq : ρ₀' = ρ₀ := by simp [ρ₀']
  have hρ₁'_eq : ρ₁' = ρ₁ := by simp [ρ₁']
  have hμ₀'_eq : μ₀' = Measure.dirac 0 := by
    dsimp [μ₀', μ₀]
    rw [Measure.map_dirac' (measurable_id'.add_const (-y₀)) y₀, add_neg_cancel]
  have hμ₁'_eq : μ₁' = Measure.dirac 0 := hμ₀'_eq
  let e₀ : EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (Homeomorph.addRight (-(0 : EuclideanSpace ℝ (Fin 2)))).toMeasurableEquiv
  let e₁ : EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (Homeomorph.addRight (-y₀)).toMeasurableEquiv
  have hγ₀'_coup : TauCeti.IsCoupling γ₀' ρ₀' μ₀' :=
    (TauCeti.isCoupling_map_prodMap_iff e₀ e₁).mpr hγ₀_opt.isCoupling
  have hγ₁'_coup : TauCeti.IsCoupling γ₁' ρ₁' μ₁' :=
    (TauCeti.isCoupling_map_prodMap_iff e₀ e₁).mpr hγ₁_coup
  have hγ₀'_eq : γ₀' = ρ₀'.prod (Measure.dirac 0) := by
    rw [hμ₀'_eq] at hγ₀'_coup; exact eq_prod_dirac_of_isCoupling hγ₀'_coup
  have hγ₁'_eq : γ₁' = ρ₁'.prod (Measure.dirac 0) := by
    rw [hμ₁'_eq] at hγ₁'_coup; exact eq_prod_dirac_of_isCoupling hγ₁'_coup
  have hγ₀'_opt : IsQuadraticOptimalPlan γ₀' ρ₀' μ₀' := by
    rw [hγ₀'_eq, hμ₀'_eq]; exact isQuadraticOptimalPlan_prod_dirac 0
  have hγ₁'_opt : IsQuadraticOptimalPlan γ₁' ρ₁' μ₁' := by
    rw [hγ₁'_eq, hμ₁'_eq]; exact isQuadraticOptimalPlan_prod_dirac 0
  refine ⟨isCompact_closedBall 0 1, convex_closedBall 0 1, isCompact_singleton,
    convex_singleton y₀, hDY, hρ₀_supp, hρ₀_reg, hμ₀_supp, hρ₁_supp, hμ₀_supp,
    hγ₁_opt, h0_mem, hγ₀'_opt, hγ₁'_opt, fun {q} hq M ↦ ?_⟩
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hC'_0 : planStabilityInnerConst 2 M 1 q X Y = 0 := by
    rw [planStabilityInnerConst_def, hDY,
      Real.zero_rpow (by norm_num : (-1 / (1 + 1 : ℝ)) ≠ 0),
      Real.zero_rpow hq_pos.ne', zero_mul, mul_zero, zero_mul, add_zero,
      Real.zero_rpow (one_div_ne_zero hq_pos.ne')]
  have hC_0 : planStabilityConst 2 M 1 q X Y = 0 := by
    rw [planStabilityConst_def, hC'_0, mul_zero]
  have hγ₀_supp := hρ₀_supp.prod_of_isCoupling hγ₀_opt.isCoupling hμ₀_supp
  have hγ₁_supp := hρ₁_supp.prod_of_isCoupling hγ₁_coup hμ₀_supp
  have hW_pos : 0 < planW q (optimalPlan ρ₀ μ₀) γ₁ :=
    planW_pos_planarUnitDisk_vs_dirac hq isBounded_closedBall Bornology.isBounded_singleton
      hγ₀_supp hγ₁_supp hγ₀_opt.isCoupling.fst_eq hγ₁_coup.fst_eq
  have hW'_eq : planW q γ₀' γ₁' = planW q (optimalPlan ρ₀ μ₀) γ₁ :=
    planW_map_prodMap_add_right hq (optimalPlan ρ₀ μ₀) γ₁ (-0) (-y₀)
  have hbr' : (|(∫ z, ⟪z.1, z.2⟫ ∂γ₀') - ∫ z, ⟪z.1, z.2⟫ ∂γ₁'| +
      Metric.diam Y' * marginalW 1 ρ₀' ρ₁' + Metric.diam X' * marginalW 1 μ₀' μ₁') = 0 := by
    have hc₀ : TauCeti.IsCoupling γ₀' ρ₀' (Measure.dirac 0) := hμ₀'_eq ▸ hγ₀'_coup
    have hc₁ : TauCeti.IsCoupling γ₁' ρ₁' (Measure.dirac 0) := hμ₁'_eq ▸ hγ₁'_coup
    rw [integral_inner_prod_dirac_zero hc₀, integral_inner_prod_dirac_zero hc₁,
      hY'_eq, Metric.diam_singleton, hμ₀'_eq, hμ₁'_eq, marginalW_self]
    simp
  refine ⟨hC'_0, hC_0, hW_pos, fun hle ↦ ?_, hbr', hW'_eq.symm ▸ hW_pos, fun C hle' ↦ ?_⟩
  · rw [hC_0, zero_mul] at hle; linarith
  · rw [hbr', Real.zero_rpow (one_div_ne_zero (by positivity)), mul_zero, hW'_eq] at hle'
    linarith

/-! ### 3. Joint Intended-Domain Non-Vacuity Instantiation -/

/-- **Joint Intended-Domain Non-Vacuity on the Planar Unit Disk.**
On $\mathbb{R}^2$ with $\mathcal{X} = \mathcal{Y} = \overline{B}_1(0)$,
$\rho_0 = \mu_0 = \mathrm{planarUnitDiskProb}$ ($M = 1, \theta = 1$), $\rho_1 = \delta_0$,
$\mu_1 = \delta_{e_0 / 2}$, and $\gamma_1 = \rho_1 \otimes \mu_1$, all standing and local
hypotheses of Theorems 2.2, 3.1, 3.3, 4.2, 4.4, 4.5, 4.6, 4.8, and A.1 hold simultaneously
with strictly positive constants and verified inequality conclusions for every $q \ge 1$ and
$r \in [1, \infty]$, proved in Lean under standard Lean axioms. -/
theorem nonvacuity_main_theorems_planarUnitDisk {q : ℝ} (hq : 1 ≤ q) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let Y : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let ρ₀ : Measure (EuclideanSpace ℝ (Fin 2)) := MeasureTheory.planarUnitDiskProb
    let ρ₁ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac 0
    let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) := MeasureTheory.planarUnitDiskProb
    let μ₁ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      Measure.dirac (EuclideanSpace.single 0 (1 / 2))
    let γ₁ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) := ρ₁.prod μ₁
    IsCompact X ∧ Convex ℝ X ∧ IsCompact Y ∧ Convex ℝ Y ∧
      0 < Metric.diam X ∧ 0 < setRadius X ∧ 0 < Metric.diam Y ∧ 0 < setRadius Y ∧
      IsSupportedProbOn X ρ₀ ∧ IsUpperAhlforsMeasure 1 1 ρ₀ ∧
      IsSupportedProbOn X ρ₁ ∧ IsSupportedProbOn Y μ₀ ∧ IsSupportedProbOn Y μ₁ ∧
      TauCeti.IsCoupling γ₁ ρ₁ μ₁ ∧ IsQuadraticOptimalPlan γ₁ ρ₁ μ₁ ∧
      0 < quantUniqueConst 2 1 1 q r X Y ∧
      0 < uniformQuantUniqueConst 2 1 X Y ∧
      0 < sameSubgradConst 2 1 1 q r X Y ∧
      0 < arbMarginalCoercivityConst 2 1 1 q X Y ∧
      0 < roughCoercivityGapConst 2 1 1 q X Y ∧
      0 < roughCoercivityRegConst 2 1 1 q r X Y ∧
      0 < mapCoercivityConst 2 1 1 q X Y ∧
      0 < planStabilityInnerConst 2 1 1 q X Y ∧
      0 < planStabilityConst 2 1 1 q X Y ∧
      0 < kantorovichStrongConvConst 2 1 1 q X Y ∧
      0 < kantorovichStrongConvInvConst 2 1 1 q X Y ∧
      optimalPlanDiam q ρ₁ μ₁ ≤
        quantUniqueConst 2 1 1 q r X Y * marginalW r ρ₁ ρ₀ ^ planExp q r 1 ∧
      planW q (optimalPlan ρ₀ μ₀) γ₁ ≤ arbMarginalCoercivityConst 2 1 1 q X Y *
        (|(∫ z, ⟪z.1, z.2⟫ ∂(optimalPlan ρ₀ μ₀)) - ∫ z, ⟪z.1, z.2⟫ ∂γ₁| +
          setRadius Y * marginalW 1 ρ₀ ρ₁ + setRadius X * marginalW 1 μ₀ μ₁) ^
          (1 / (q * (1 + 1))) ∧
      planW q (optimalPlan ρ₀ μ₀) (ρ₀.prod μ₀) ≤ roughCoercivityGapConst 2 1 1 q X Y *
          ((∫ z, ‖z.1 - z.2‖ ^ 2 ∂(ρ₀.prod μ₀)) - marginalW 2 ρ₀ μ₀ ^ 2) ^
            (1 / (q * (1 + 1))) +
        roughCoercivityRegConst 2 1 1 q r X Y * marginalW r ρ₀ ρ₀ ^ planExp q r 1 ∧
      planW q (optimalPlan ρ₀ μ₀) γ₁ ≤ planStabilityConst 2 1 1 q X Y *
        (marginalW 1 ρ₀ ρ₁ + marginalW 1 μ₀ μ₁) ^ (1 / (q * (1 + 1))) ∧
      (∀ ψ : C(Y, ℝ),
        ∫ x, ‖∇ (dualConj ψ) x - optimalMap ρ₀ μ₀ x‖ ^ q ∂ρ₀ ≤
          mapCoercivityConst 2 1 1 q X Y *
            (semidualFunctional ρ₀ μ₀ ψ - semidualMin Y ρ₀ μ₀) ^ (1 / (1 + 1 : ℝ))) ∧
      (∀ ψ₀ ψ₁ : C(Y, ℝ),
        kantorovichStrongConvConst 2 1 1 q X Y *
            ((∫ x, ‖∇ (dualConj ψ₀) x - ∇ (dualConj ψ₁) x‖ ^ q ∂ρ₀) ^ (1 / q)) ^
              (q * (1 + 1) / 1) ≤
          jensenDivergence ρ₀ ψ₀ ψ₁) ∧
      ∃ φ₀ ψ₀ φ₁ ψ₁ : EuclideanSpace ℝ (Fin 2) → ℝ,
        IsRestrictedBrenierPair X Y ρ₀ μ₀ φ₀ ψ₀ ∧
        IsRestrictedBrenierPair X Y ρ₁ μ₁ φ₁ ψ₁ ∧
        ConvexOn ℝ Set.univ φ₀ ∧
        TauCeti.subgradientImage (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun z ↦ (φ₀ z : EReal)) Set.univ ⊆ Y ∧
        (∀ η : ℝ, 0 ≤ η → ∫ x, subgradOsc φ₀ η x ^ q ∂ρ₀ ≤
          quantRegConst 2 * 1 * (1 : ℝ) ^ ((2 : ℝ) - 1 + 1) * Metric.diam Y ^ q *
            (η / 1) ^ (1 : ℝ)) ∧
        ConvexOn ℝ Set.univ φ₁ ∧
        TauCeti.subgradientImage (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun z ↦ (φ₁ z : EReal)) Set.univ ⊆ Y ∧
        γ₁.support ⊆ {z | z.2 ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun u ↦ (φ₁ u : EReal)) z.1} ∧
        planW q (TauCeti.graphPlan (∇ φ₁) ρ₀) γ₁ ≤
          sameSubgradConst 2 1 1 q r X Y * marginalW r ρ₀ ρ₁ ^ planExp q r 1 ∧
        ∫ x, ‖∇ φ₀ x - ∇ φ₁ x‖ ^ q ∂ρ₀ ≤ mapCoercivityConst 2 1 1 q X Y *
          (Metric.diam Y * marginalW 1 ρ₀ ρ₁ + Metric.diam X * marginalW 1 μ₀ μ₁) ^
            (1 / (1 + 1 : ℝ)) := by
  intro X Y ρ₀ ρ₁ μ₀ μ₁ γ₁
  have hd : 2 ≤ 2 := le_rfl
  have hX_cpt : IsCompact X := isCompact_closedBall 0 1
  have hX_conv : Convex ℝ X := convex_closedBall 0 1
  have hY_cpt : IsCompact Y := hX_cpt
  have hY_conv : Convex ℝ Y := hX_conv
  have hDX : 0 < Metric.diam X := by rw [diam_closedBall_zero_one_fin2]; norm_num
  have hRX : 0 < setRadius X := by
    rw [setRadius_closedBall_zero one_le_two zero_le_one]; exact one_pos
  have hDY : 0 < Metric.diam Y := hDX
  have hRY : 0 < setRadius Y := hRX
  have hρ₀_supp : IsSupportedProbOn X ρ₀ := isSupportedProbOn_planarUnitDiskProb
  have hρ₀_reg : IsUpperAhlforsMeasure 1 1 ρ₀ := isUpperAhlforsMeasure_planarUnitDiskProb
  have hρ₁_supp : IsSupportedProbOn X ρ₁ :=
    isSupportedProbOn_dirac measurableSet_closedBall (Metric.mem_closedBall_self zero_le_one)
  have hμ₀_supp : IsSupportedProbOn Y μ₀ := hρ₀_supp
  have hy₁_mem : EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ) ∈ Y := by
    simp [Y, Metric.mem_closedBall, dist_zero_right]; norm_num
  have hμ₁_supp : IsSupportedProbOn Y μ₁ := isSupportedProbOn_dirac measurableSet_closedBall hy₁_mem
  have hγ₁_coup : TauCeti.IsCoupling γ₁ ρ₁ μ₁ := TauCeti.isCoupling_prod ρ₁ μ₁
  have hγ₁_opt : IsQuadraticOptimalPlan γ₁ ρ₁ μ₁ :=
    isQuadraticOptimalPlan_prod_dirac (EuclideanSpace.single 0 (1 / 2))
  have hquant_pos : 0 < quantUniqueConst 2 1 1 q r X Y :=
    quantUniqueConst_pos 2 one_pos 1 q r hDX hDY
  have hunif_pos : 0 < uniformQuantUniqueConst 2 1 X Y :=
    uniformQuantUniqueConst_pos 2 one_pos hDY
  have hsame_pos : 0 < sameSubgradConst 2 1 1 q r X Y :=
    sameSubgradConst_pos 2 one_pos 1 q r hDX Y
  have harb_pos : 0 < arbMarginalCoercivityConst 2 1 1 q X Y :=
    arbMarginalCoercivityConst_pos 2 zero_le_one 1 q hDX hRY
  have hrough_gap_pos : 0 < roughCoercivityGapConst 2 1 1 q X Y := by
    have _ := quantRegConst_nonneg 2
    rw [roughCoercivityGapConst_def]
    positivity
  have hrough_reg_pos : 0 < roughCoercivityRegConst 2 1 1 q r X Y :=
    roughCoercivityRegConst_pos 2 zero_le_one 1 q r hDX hDY
  have hmap_pos : 0 < mapCoercivityConst 2 1 1 q X Y :=
    mapCoercivityConst_pos 2 zero_le_one 1 q hDX hDY
  have hstab_in_pos : 0 < planStabilityInnerConst 2 1 1 q X Y :=
    planStabilityInnerConst_pos 2 zero_le_one 1 q hDX hDY
  have hstab_pos : 0 < planStabilityConst 2 1 1 q X Y :=
    planStabilityConst_pos 2 zero_le_one 1 q hDX hDY
  have hksc_pos : 0 < kantorovichStrongConvConst 2 1 1 q X Y :=
    kantorovichStrongConvConst_pos one_le_two one_pos one_pos hq hDX hDY
  have hksc_inv_pos : 0 < kantorovichStrongConvInvConst 2 1 1 q X Y :=
    kantorovichStrongConvInvConst_pos one_le_two one_pos one_pos hq hDX hDY
  have hthm31 := optimalPlanDiam_le_quantUnique hd hq hr hX_cpt hX_conv hY_cpt hY_conv
    hρ₀_supp hρ₀_reg hρ₁_supp hμ₁_supp
  have hthm42 := planW_optimalPlan_le_arbMarginalCoercivity hd hq hX_cpt hY_cpt hRY
    hρ₀_supp hρ₀_reg hμ₀_supp hρ₁_supp hμ₁_supp hγ₁_coup
  have hthm44 := planW_le_roughCoercivity hd hq hr hX_cpt hY_cpt hρ₀_supp hρ₀_reg
    hρ₀_supp hμ₀_supp (isQuadraticOptimalPlan_optimalPlan ρ₀ μ₀) (TauCeti.isCoupling_prod ρ₀ μ₀)
  have hthm47 := planW_optimalPlan_le_biMarginalStability hd hq hX_cpt hY_cpt hDY
    hρ₀_supp hρ₀_reg hρ₁_supp hμ₀_supp hμ₁_supp hγ₁_opt
  have hthm45 : ∀ ψ : C(Y, ℝ),
      ∫ x, ‖∇ (dualConj ψ) x - optimalMap ρ₀ μ₀ x‖ ^ q ∂ρ₀ ≤
        mapCoercivityConst 2 1 1 q X Y *
          (semidualFunctional ρ₀ μ₀ ψ - semidualMin Y ρ₀ μ₀) ^ (1 / (1 + 1 : ℝ)) :=
    fun ψ ↦ integral_norm_gradient_dualConj_sub_optimalMap_le hd hq hX_cpt hY_cpt
      hρ₀_supp hρ₀_reg hμ₀_supp ψ
  have hthmA1 : ∀ ψ₀ ψ₁ : C(Y, ℝ),
      kantorovichStrongConvConst 2 1 1 q X Y *
          ((∫ x, ‖∇ (dualConj ψ₀) x - ∇ (dualConj ψ₁) x‖ ^ q ∂ρ₀) ^ (1 / q)) ^
            (q * (1 + 1) / 1) ≤
        jensenDivergence ρ₀ ψ₀ ψ₁ :=
    fun ψ₀ ψ₁ ↦ kantorovichStrongConvConst_mul_rpow_le_jensenDivergence hd hq
      hX_cpt hX_conv hY_cpt hY_conv hρ₀_supp hρ₀_reg ψ₀ ψ₁
  obtain ⟨φ₀, ψ₀, hpair₀⟩ := exists_isRestrictedBrenierPair hX_cpt hY_cpt hρ₀_supp hμ₀_supp
  obtain ⟨φ₁, ψ₁, hpair₁⟩ := exists_isRestrictedBrenierPair hX_cpt hY_cpt hρ₁_supp hμ₁_supp
  have hφ₀_conv := hpair₀.convexOn_φ hX_cpt hY_cpt
  have hsub₀ := hpair₀.subgradientImage_φ_subset hX_cpt hY_cpt hμ₀_supp.nonempty hY_conv
  have hthm22 : ∀ η : ℝ, 0 ≤ η → ∫ x, subgradOsc φ₀ η x ^ q ∂ρ₀ ≤
      quantRegConst 2 * 1 * (1 : ℝ) ^ ((2 : ℝ) - 1 + 1) * Metric.diam Y ^ q *
        (η / 1) ^ (1 : ℝ) :=
    fun _ hη ↦ integral_subgradOsc_rpow_le_ball hd hφ₀_conv hY_cpt.isBounded hsub₀ one_pos
      hρ₀_supp hρ₀_reg hq hη
  have hφ₁_conv := hpair₁.convexOn_φ hX_cpt hY_cpt
  have hsub₁ := hpair₁.subgradientImage_φ_subset hX_cpt hY_cpt hμ₁_supp.nonempty hY_conv
  have hγ₁_sub :=
    (hpair₁.support_subset_subdifferential_of_isQuadraticOptimalPlan hX_cpt hY_cpt
      hρ₁_supp hμ₁_supp hγ₁_opt).2.1
  have hthm33 := planW_graphPlan_gradient_le_sameSubgrad_of_isCoupling hd hq hr hX_cpt hX_conv
    hY_cpt hY_conv hρ₀_supp hρ₀_reg hρ₁_supp hμ₁_supp hφ₁_conv hsub₁ hγ₁_coup hγ₁_sub
  have hthm46 := integral_norm_gradient_brenier_sub_le hd hq hX_cpt hY_cpt
    hρ₀_supp hρ₀_reg hρ₁_supp hμ₀_supp hμ₁_supp hpair₀ hpair₁
  exact ⟨hX_cpt, hX_conv, hY_cpt, hY_conv, hDX, hRX, hDY, hRY, hρ₀_supp, hρ₀_reg,
    hρ₁_supp, hμ₀_supp, hμ₁_supp, hγ₁_coup, hγ₁_opt,
    hquant_pos, hunif_pos, hsame_pos, harb_pos, hrough_gap_pos, hrough_reg_pos, hmap_pos,
    hstab_in_pos, hstab_pos, hksc_pos, hksc_inv_pos,
    hthm31, hthm42, hthm44, hthm47, hthm45, hthmA1,
    φ₀, ψ₀, φ₁, ψ₁, hpair₀, hpair₁, hφ₀_conv, hsub₀, hthm22,
    hφ₁_conv, hsub₁, hγ₁_sub, hthm33, hthm46⟩

end Papers.arxiv_2609_35574
