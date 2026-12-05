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

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Papers.arxiv_2609_35574.OptimalPlans

/-!
# Plan $q$-Wasserstein Distance and Optimal-Plan Set Diameter

This module defines the $q$-Wasserstein distance $W_q(\gamma_0, \gamma_1)$ on transport plans on
$\mathbb{R}^d \times \mathbb{R}^d$ equipped with the $\ell^q$ product norm via `WithLp`, establishes
its coupling characterization, triangle inequality, and Monge graph-plan $L^q(\rho)$ comparison, and
defines the optimal-plan set diameter $\mathrm{diam}_{W_q}\Gamma(\rho, \mu)$ together with
translation invariance of marginal and plan Wasserstein distances, proved in Lean under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2609_35574.planW`: $q$-Wasserstein distance on $\mathbb{R}^d \times \mathbb{R}^d$
  with the $\ell^q$ product norm, coupling upper/exact variational formulas, triangle inequality,
  and Monge graph-plan bound `planW_graphPlan_le`.
- `Papers.arxiv_2609_35574.optimalPlanDiam`: $W_q$-diameter $\mathrm{diam}_{W_q}\Gamma(\rho, \mu)$
  of the set of quadratic optimal plans.
- `Papers.arxiv_2609_35574.marginalW_map_add_right`,
  `Papers.arxiv_2609_35574.planW_map_prodMap_add_right`,
  `Papers.arxiv_2609_35574.isQuadraticOptimalPlan_map_add_right_iff`,
  `Papers.arxiv_2609_35574.optimalPlanDiam_map_add_right`: translation invariance of marginal/plan
  Wasserstein distances, quadratic optimality, and optimal-plan diameter.

## Source correspondence

- `body.tex` (`arXiv:2609.35574`):
  - `\label{intro: quadratic OT problem}`, `\label{rmk: uniformity of constant in q r theta}`:
    `planW`, `planW_graphPlan_le`, `optimalPlanDiam`, translation invariance.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2609_35574

/-! ### 1. Plan $q$-Wasserstein Distance on $\mathbb{R}^d \times \mathbb{R}^d$ with $\ell^q$ Norm -/

/-- The $q$-Wasserstein distance $W_q(\gamma_0, \gamma_1)$ between transport plans on
$\mathbb{R}^d \times \mathbb{R}^d$ equipped with the $\ell^q$ product norm
$\|(x, y)\|_q = (\|x\|^q + \|y\|^q)^{1/q}$. -/
def planW {d : ℕ} (q : ℝ)
    (γ₀ γ₁ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : ℝ :=
  (TauCeti.wassersteinEDist (ENNReal.ofReal q)
    (γ₀.map (WithLp.toLp (ENNReal.ofReal q)))
    (γ₁.map (WithLp.toLp (ENNReal.ofReal q)))).toReal

/-- Definitional unfolding of `planW`. -/
theorem planW_def {d : ℕ} (q : ℝ)
    (γ₀ γ₁ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    planW q γ₀ γ₁ =
      (TauCeti.wassersteinEDist (ENNReal.ofReal q)
        (γ₀.map (WithLp.toLp (ENNReal.ofReal q)))
        (γ₁.map (WithLp.toLp (ENNReal.ofReal q)))).toReal := by rfl

/-- Nonnegativity of `planW`. -/
theorem planW_nonneg {d : ℕ} (q : ℝ)
    (γ₀ γ₁ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    0 ≤ planW q γ₀ γ₁ := by
  exact ENNReal.toReal_nonneg

/-- Vanishing of `planW` on the diagonal ($q \ge 1$). -/
@[simp]
theorem planW_self {d : ℕ} {q : ℝ} (hq : 1 ≤ q)
    (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    planW q γ γ = 0 := by
  let _ : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq⟩
  simp [planW]

/-- Symmetry of `planW` ($q \ge 1$). -/
theorem planW_comm {d : ℕ} {q : ℝ} (hq : 1 ≤ q)
    (γ₀ γ₁ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    planW q γ₀ γ₁ = planW q γ₁ γ₀ := by
  let _ : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq⟩
  rw [planW, planW, TauCeti.wassersteinEDist_comm measurable_edist]

private lemma edist_toLp_rpow_eq {d : ℕ} {q : ℝ} (hq : 1 ≤ q)
    (z₀ z₁ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    edist (WithLp.toLp (ENNReal.ofReal q) z₀) (WithLp.toLp (ENNReal.ofReal q) z₁) ^ q =
      ENNReal.ofReal (‖z₀.1 - z₁.1‖ ^ q + ‖z₀.2 - z₁.2‖ ^ q) := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hto : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq_pos.le
  have hp_pos : 0 < (ENNReal.ofReal q).toReal := by rw [hto]; exact hq_pos
  rw [WithLp.prod_edist_eq_add hp_pos, hto, ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne',
    ENNReal.rpow_one, WithLp.toLp_fst, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.toLp_snd,
    edist_dist, dist_eq_norm, edist_dist, dist_eq_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le,
    ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)]

private lemma wassersteinEDist_toLp_rpow_eq_iInf {d : ℕ} {q : ℝ} (hq : 1 ≤ q)
    (γ₀ γ₁ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    TauCeti.wassersteinEDist (ENNReal.ofReal q)
        (γ₀.map (WithLp.toLp (ENNReal.ofReal q)))
        (γ₁.map (WithLp.toLp (ENNReal.ofReal q))) ^ q =
      ⨅ (π : Measure ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
        (_ : TauCeti.IsCoupling π γ₀ γ₁),
        ∫⁻ w, ENNReal.ofReal (‖w.1.1 - w.2.1‖ ^ q + ‖w.1.2 - w.2.2‖ ^ q) ∂π := by
  let p := ENNReal.ofReal q
  let _ : Fact (1 ≤ p) := ⟨ENNReal.one_le_ofReal.mpr hq⟩
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (ENNReal.one_le_ofReal.mpr hq)).ne'
  have hptop : p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hto : p.toReal = q := ENNReal.toReal_ofReal hq_pos.le
  change TauCeti.wassersteinEDist p (γ₀.map (WithLp.toLp p)) (γ₁.map (WithLp.toLp p)) ^ q = _
  rw [← hto, TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist hp0 hptop, hto]
  let e := MeasurableEquiv.toLp p (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
  have hmap_cost : ∀ π : Measure ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))),
      ∫⁻ z, edist z.1 z.2 ^ q ∂(π.map (Prod.map e e)) =
        ∫⁻ w, ENNReal.ofReal (‖w.1.1 - w.2.1‖ ^ q + ‖w.1.2 - w.2.2‖ ^ q) ∂π := fun π ↦ by
    rw [lintegral_map (measurable_edist.pow_const q) (e.measurable.prodMap e.measurable)]
    exact lintegral_congr fun w ↦ edist_toLp_rpow_eq hq w.1 w.2
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun π hπ ↦ ?_
    have hcoup : TauCeti.IsCoupling (π.map (Prod.map e e)) (γ₀.map e) (γ₁.map e) :=
      (TauCeti.isCoupling_map_prodMap_iff e e).mpr hπ
    exact (TauCeti.transportCost_le_lintegral hcoup _).trans_eq (hmap_cost π)
  · refine TauCeti.le_transportCost fun π' hπ' ↦ ?_
    let π := π'.map (Prod.map e.symm e.symm)
    have hπ_eq : π.map (Prod.map e e) = π' := by
      simp [π, Measure.map_map (e.measurable.prodMap e.measurable)
        (e.symm.measurable.prodMap e.symm.measurable), Prod.map_comp_map]
    have hπ : TauCeti.IsCoupling π γ₀ γ₁ := by
      rw [← TauCeti.isCoupling_map_prodMap_iff e e, hπ_eq]
      exact hπ'
    exact (iInf₂_le π hπ).trans_eq ((hmap_cost π).symm.trans (by rw [hπ_eq]))

/-- Any integrable coupling $\pi \in \Pi(\gamma_0, \gamma_1)$ gives a finite `planW` upper bound
$W_q(\gamma_0, \gamma_1)^q \le \int (\|x_0 - x_1\|^q + \|y_0 - y_1\|^q)\,d\pi$. -/
theorem planW_rpow_le_of_isCoupling {d : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {γ₀ γ₁ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {π : Measure ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))}
    (hπ : TauCeti.IsCoupling π γ₀ γ₁)
    (hint : Integrable (fun w ↦ ‖w.1.1 - w.2.1‖ ^ q + ‖w.1.2 - w.2.2‖ ^ q) π) :
    TauCeti.wassersteinEDist (ENNReal.ofReal q)
        (γ₀.map (WithLp.toLp (ENNReal.ofReal q)))
        (γ₁.map (WithLp.toLp (ENNReal.ofReal q))) ≠ ⊤ ∧
      planW q γ₀ γ₁ ^ q ≤ ∫ w, (‖w.1.1 - w.2.1‖ ^ q + ‖w.1.2 - w.2.2‖ ^ q) ∂π := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hle : TauCeti.wassersteinEDist (ENNReal.ofReal q)
      (γ₀.map (WithLp.toLp (ENNReal.ofReal q)))
      (γ₁.map (WithLp.toLp (ENNReal.ofReal q))) ^ q ≤
      ENNReal.ofReal (∫ w, (‖w.1.1 - w.2.1‖ ^ q + ‖w.1.2 - w.2.2‖ ^ q) ∂π) := by
    rw [wassersteinEDist_toLp_rpow_eq_iInf hq,
      ofReal_integral_eq_lintegral_ofReal hint
        (.of_forall fun w ↦ add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (Real.rpow_nonneg (norm_nonneg _) _))]
    exact iInf₂_le π hπ
  have hfin : TauCeti.wassersteinEDist (ENNReal.ofReal q)
      (γ₀.map (WithLp.toLp (ENNReal.ofReal q)))
      (γ₁.map (WithLp.toLp (ENNReal.ofReal q))) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos hq_pos] at hle
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)
  refine ⟨hfin, ?_⟩
  calc planW q γ₀ γ₁ ^ q
    _ = ((TauCeti.wassersteinEDist (ENNReal.ofReal q)
          (γ₀.map (WithLp.toLp (ENNReal.ofReal q)))
          (γ₁.map (WithLp.toLp (ENNReal.ofReal q)))) ^ q).toReal := by
        rw [planW, ENNReal.toReal_rpow]
    _ ≤ (ENNReal.ofReal (∫ w, (‖w.1.1 - w.2.1‖ ^ q + ‖w.1.2 - w.2.2‖ ^ q) ∂π)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = ∫ w, (‖w.1.1 - w.2.1‖ ^ q + ‖w.1.2 - w.2.2‖ ^ q) ∂π :=
        ENNReal.toReal_ofReal (integral_nonneg fun w ↦
          add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))

private lemma continuous_planCost {d : ℕ} {q : ℝ} (hq : 0 ≤ q) :
    Continuous (fun w :
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      ‖w.1.1 - w.2.1‖ ^ q + ‖w.1.2 - w.2.2‖ ^ q) :=
  ((continuous_fst.fst.sub continuous_snd.fst).norm.rpow_const fun _ ↦ Or.inr hq).add
    ((continuous_fst.snd.sub continuous_snd.snd).norm.rpow_const fun _ ↦ Or.inr hq)

/-- Finiteness of the extended plan Wasserstein distance for plans supported on bounded product
sets. -/
theorem planWassersteinEDist_ne_top_of_isSupportedProbOn {d : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {X₀ Y₀ X₁ Y₁ : Set (EuclideanSpace ℝ (Fin d))}
    (hX₀ : Bornology.IsBounded X₀) (hY₀ : Bornology.IsBounded Y₀)
    (hX₁ : Bornology.IsBounded X₁) (hY₁ : Bornology.IsBounded Y₁)
    {γ₀ γ₁ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ₀ : IsSupportedProbOn (X₀ ×ˢ Y₀) γ₀) (hγ₁ : IsSupportedProbOn (X₁ ×ˢ Y₁) γ₁) :
    TauCeti.wassersteinEDist (ENNReal.ofReal q)
      (γ₀.map (WithLp.toLp (ENNReal.ofReal q)))
      (γ₁.map (WithLp.toLp (ENNReal.ofReal q))) ≠ ⊤ := by
  have _ := hγ₀.isProbabilityMeasure
  have _ := hγ₁.isProbabilityMeasure
  have hprod := hγ₀.prod_of_isCoupling (TauCeti.isCoupling_prod γ₀ γ₁) hγ₁
  have hint : Integrable (fun w : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      ‖w.1.1 - w.2.1‖ ^ q + ‖w.1.2 - w.2.2‖ ^ q) (γ₀.prod γ₁) := by
    refine Integrable.of_bound (continuous_planCost (by linarith)).aestronglyMeasurable
      ((setRadius X₀ + setRadius X₁) ^ q + (setRadius Y₀ + setRadius Y₁) ^ q) ?_
    filter_upwards [hprod.ae_mem] with w ⟨⟨hx₀, hy₀⟩, ⟨hx₁, hy₁⟩⟩
    rw [Real.norm_of_nonneg (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _))]
    refine add_le_add
      (Real.rpow_le_rpow (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add (norm_le_setRadius hX₀ hx₀) (norm_le_setRadius hX₁ hx₁))) (by linarith))
      (Real.rpow_le_rpow (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add (norm_le_setRadius hY₀ hy₀) (norm_le_setRadius hY₁ hy₁))) (by linarith))
  exact (planW_rpow_le_of_isCoupling hq (TauCeti.isCoupling_prod γ₀ γ₁) hint).1

/-- Attainment and exact variational formula
$W_q(\gamma_0, \gamma_1)^q = \inf_{\pi \in \Pi(\gamma_0, \gamma_1)}
\int (\|x_0 - x_1\|^q + \|y_0 - y_1\|^q)\,d\pi$ for boundedly supported probability plans. -/
theorem planW_rpow_eq_sInf {d : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {X₀ Y₀ X₁ Y₁ : Set (EuclideanSpace ℝ (Fin d))}
    (hX₀ : Bornology.IsBounded X₀) (hY₀ : Bornology.IsBounded Y₀)
    (hX₁ : Bornology.IsBounded X₁) (hY₁ : Bornology.IsBounded Y₁)
    {γ₀ γ₁ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ₀ : IsSupportedProbOn (X₀ ×ˢ Y₀) γ₀) (hγ₁ : IsSupportedProbOn (X₁ ×ˢ Y₁) γ₁) :
    (∃ π₀, TauCeti.IsCoupling π₀ γ₀ γ₁ ∧
      ∫ w, (‖w.1.1 - w.2.1‖ ^ q + ‖w.1.2 - w.2.2‖ ^ q) ∂π₀ = planW q γ₀ γ₁ ^ q) ∧
    planW q γ₀ γ₁ ^ q =
      sInf ((fun π ↦ ∫ w, (‖w.1.1 - w.2.1‖ ^ q + ‖w.1.2 - w.2.2‖ ^ q) ∂π) ''
        {π | TauCeti.IsCoupling π γ₀ γ₁}) := by
  have _ := hγ₀.isProbabilityMeasure
  have _ := hγ₁.isProbabilityMeasure
  let p := ENNReal.ofReal q
  let _ : Fact (1 ≤ p) := ⟨ENNReal.one_le_ofReal.mpr hq⟩
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (ENNReal.one_le_ofReal.mpr hq)).ne'
  have hptop : p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hto : p.toReal = q := ENNReal.toReal_ofReal hq_pos.le
  have hfin := planWassersteinEDist_ne_top_of_isSupportedProbOn hq hX₀ hY₀ hX₁ hY₁ hγ₀ hγ₁
  have hint_all : ∀ π, TauCeti.IsCoupling π γ₀ γ₁ →
      Integrable (fun w ↦ ‖w.1.1 - w.2.1‖ ^ q + ‖w.1.2 - w.2.2‖ ^ q) π := by
    intro π hπ
    have _ := hπ.isProbabilityMeasure
    have hsupp := hγ₀.prod_of_isCoupling hπ hγ₁
    refine Integrable.of_bound (continuous_planCost hq_pos.le).aestronglyMeasurable
      ((setRadius X₀ + setRadius X₁) ^ q + (setRadius Y₀ + setRadius Y₁) ^ q) ?_
    filter_upwards [hsupp.ae_mem] with w ⟨⟨hx₀, hy₀⟩, ⟨hx₁, hy₁⟩⟩
    rw [Real.norm_of_nonneg (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _))]
    exact add_le_add
      (Real.rpow_le_rpow (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add (norm_le_setRadius hX₀ hx₀) (norm_le_setRadius hX₁ hx₁))) hq_pos.le)
      (Real.rpow_le_rpow (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add (norm_le_setRadius hY₀ hy₀) (norm_le_setRadius hY₁ hy₁))) hq_pos.le)
  let e := MeasurableEquiv.toLp p (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
  obtain ⟨π', hπ', hval⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist hp0 hptop
    (γ₀.map e) (γ₁.map e) ⟨(γ₀.map e).prod (γ₁.map e), TauCeti.isCoupling_prod _ _⟩
  let π₀ := π'.map (Prod.map e.symm e.symm)
  have hπ₀_eq : π₀.map (Prod.map e e) = π' := by
    simp [π₀, Measure.map_map (e.measurable.prodMap e.measurable)
      (e.symm.measurable.prodMap e.symm.measurable), Prod.map_comp_map]
  have hπ₀ : TauCeti.IsCoupling π₀ γ₀ γ₁ := by
    rw [← TauCeti.isCoupling_map_prodMap_iff e e, hπ₀_eq]
    exact hπ'
  have hlint₀ : ENNReal.ofReal (∫ w, (‖w.1.1 - w.2.1‖ ^ q + ‖w.1.2 - w.2.2‖ ^ q) ∂π₀) =
      ENNReal.ofReal (planW q γ₀ γ₁ ^ q) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hint_all π₀ hπ₀)
        (.of_forall fun w ↦ add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (Real.rpow_nonneg (norm_nonneg _) _))]
    calc ∫⁻ w, ENNReal.ofReal (‖w.1.1 - w.2.1‖ ^ q + ‖w.1.2 - w.2.2‖ ^ q) ∂π₀
      _ = ∫⁻ z, edist z.1 z.2 ^ q ∂(π₀.map (Prod.map e e)) := by
          rw [lintegral_map (measurable_edist.pow_const q) (e.measurable.prodMap e.measurable)]
          exact lintegral_congr fun w ↦ (edist_toLp_rpow_eq hq w.1 w.2).symm
      _ = eLpNorm (fun z ↦ edist z.1 z.2) p π' ^ q := by
          rw [hπ₀_eq, ← hto, TauCeti.eLpNorm_rpow_eq_lintegral hp0 hptop
            measurable_edist.aemeasurable, hto]
      _ = TauCeti.wassersteinEDist p (γ₀.map e) (γ₁.map e) ^ q := by rw [hval]
      _ = ENNReal.ofReal (planW q γ₀ γ₁ ^ q) := by
          change TauCeti.wassersteinEDist p (γ₀.map (WithLp.toLp p))
              (γ₁.map (WithLp.toLp p)) ^ q = ENNReal.ofReal (planW q γ₀ γ₁ ^ q)
          rw [← ENNReal.ofReal_toReal hfin,
            ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq_pos.le, planW]
  have heq₀ : ∫ w, (‖w.1.1 - w.2.1‖ ^ q + ‖w.1.2 - w.2.2‖ ^ q) ∂π₀ = planW q γ₀ γ₁ ^ q :=
    (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun w ↦ add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _))
      (Real.rpow_nonneg (planW_nonneg q γ₀ γ₁) _)).mp hlint₀
  refine ⟨⟨π₀, hπ₀, heq₀⟩, le_antisymm ?_ ?_⟩
  · refine le_csInf ⟨_, ⟨π₀, hπ₀, rfl⟩⟩ ?_
    rintro _ ⟨π, hπ, rfl⟩
    exact (planW_rpow_le_of_isCoupling hq hπ (hint_all π hπ)).2
  · rw [← heq₀]
    refine csInf_le ⟨0, ?_⟩ ⟨π₀, hπ₀, rfl⟩
    rintro _ ⟨π, -, rfl⟩
    exact integral_nonneg fun w ↦
      add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)

/-- Triangle inequality for `planW` ($q \ge 1$). -/
theorem planW_triangle {d : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {γ₀ γ₁ γ₂ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure γ₁]
    (h₁ : TauCeti.wassersteinEDist (ENNReal.ofReal q)
      (γ₀.map (WithLp.toLp (ENNReal.ofReal q)))
      (γ₁.map (WithLp.toLp (ENNReal.ofReal q))) ≠ ⊤)
    (h₂ : TauCeti.wassersteinEDist (ENNReal.ofReal q)
      (γ₁.map (WithLp.toLp (ENNReal.ofReal q)))
      (γ₂.map (WithLp.toLp (ENNReal.ofReal q))) ≠ ⊤) :
    planW q γ₀ γ₂ ≤ planW q γ₀ γ₁ + planW q γ₁ γ₂ := by
  let p := ENNReal.ofReal q
  let _ : Fact (1 ≤ p) := ⟨ENNReal.one_le_ofReal.mpr hq⟩
  have htri := TauCeti.wassersteinEDist_triangle measurable_edist (ENNReal.one_le_ofReal.mpr hq)
    (γ₀.map (WithLp.toLp p)) (γ₁.map (WithLp.toLp p)) (γ₂.map (WithLp.toLp p))
  rw [planW, planW, planW, ← ENNReal.toReal_add h₁ h₂]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩) htri

/-- Graph-plan comparison bound
$W_q((\mathrm{id}, T_0)_\#\rho, (\mathrm{id}, T_1)_\#\rho) \le \|T_0 - T_1\|_{L^q(\rho)}$. -/
theorem planW_graphPlan_le {d : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {ρ : Measure (EuclideanSpace ℝ (Fin d))}
    {T₀ T₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hT₀ : AEMeasurable T₀ ρ) (hT₁ : AEMeasurable T₁ ρ)
    (hint : Integrable (fun x ↦ ‖T₀ x - T₁ x‖ ^ q) ρ) :
    planW q (TauCeti.graphPlan T₀ ρ) (TauCeti.graphPlan T₁ ρ) ≤
      (∫ x, ‖T₀ x - T₁ x‖ ^ q ∂ρ) ^ (1 / q) := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  let f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    fun x ↦ (x, T₀ x)
  let f₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    fun x ↦ (x, T₁ x)
  have hf₀ : AEMeasurable f₀ ρ := aemeasurable_id.prodMk hT₀
  have hf₁ : AEMeasurable f₁ ρ := aemeasurable_id.prodMk hT₁
  let π := ρ.map fun x ↦ (f₀ x, f₁ x)
  have hπ : TauCeti.IsCoupling π (TauCeti.graphPlan T₀ ρ) (TauCeti.graphPlan T₁ ρ) :=
    TauCeti.isCoupling_map_prodMk_of_aemeasurable hf₀ hf₁
      (TauCeti.graphPlan_def T₀ ρ).symm (TauCeti.graphPlan_def T₁ ρ).symm
  have hcost_cont := continuous_planCost (d := d) hq_pos.le
  have hcomp_eq : (fun x ↦ ‖x - x‖ ^ q + ‖T₀ x - T₁ x‖ ^ q) = (fun x ↦ ‖T₀ x - T₁ x‖ ^ q) := by
    ext x
    simp [Real.zero_rpow hq_pos.ne']
  have hint_π : Integrable (fun w ↦ ‖w.1.1 - w.2.1‖ ^ q + ‖w.1.2 - w.2.2‖ ^ q) π := by
    rw [integrable_map_measure hcost_cont.aestronglyMeasurable (hf₀.prodMk hf₁)]
    change Integrable (fun x ↦ ‖x - x‖ ^ q + ‖T₀ x - T₁ x‖ ^ q) ρ
    rwa [hcomp_eq]
  have hle := (planW_rpow_le_of_isCoupling hq hπ hint_π).2
  rw [integral_map (hf₀.prodMk hf₁) hcost_cont.aestronglyMeasurable] at hle
  change planW q (TauCeti.graphPlan T₀ ρ) (TauCeti.graphPlan T₁ ρ) ^ q ≤
      ∫ x, (‖x - x‖ ^ q + ‖T₀ x - T₁ x‖ ^ q) ∂ρ at hle
  rw [hcomp_eq] at hle
  calc planW q (TauCeti.graphPlan T₀ ρ) (TauCeti.graphPlan T₁ ρ)
    _ = (planW q (TauCeti.graphPlan T₀ ρ) (TauCeti.graphPlan T₁ ρ) ^ q) ^ (1 / q) := by
        rw [← Real.rpow_mul (planW_nonneg _ _ _), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    _ ≤ (∫ x, ‖T₀ x - T₁ x‖ ^ q ∂ρ) ^ (1 / q) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (planW_nonneg _ _ _) _) hle (by positivity)

/-! ### 2. Optimal-Plan Set Diameter -/

/-- The $W_q$-diameter $\mathrm{diam}_{W_q}\Gamma(\rho, \mu) =
\sup_{\gamma_0, \gamma_1 \in \Gamma(\rho, \mu)} W_q(\gamma_0, \gamma_1)$ of the set of quadratic
optimal transport plans. -/
def optimalPlanDiam {d : ℕ} (q : ℝ)
    (ρ μ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sSup ((fun p : _ × _ ↦ planW q p.1 p.2) ''
    {p | IsQuadraticOptimalPlan p.1 ρ μ ∧ IsQuadraticOptimalPlan p.2 ρ μ})

/-- Definitional unfolding of `optimalPlanDiam`. -/
theorem optimalPlanDiam_def {d : ℕ} (q : ℝ)
    (ρ μ : Measure (EuclideanSpace ℝ (Fin d))) :
    optimalPlanDiam q ρ μ =
      sSup ((fun p : _ × _ ↦ planW q p.1 p.2) ''
        {p | IsQuadraticOptimalPlan p.1 ρ μ ∧ IsQuadraticOptimalPlan p.2 ρ μ}) := by rfl

/-- Nonnegativity of `optimalPlanDiam`. -/
theorem optimalPlanDiam_nonneg {d : ℕ} (q : ℝ)
    (ρ μ : Measure (EuclideanSpace ℝ (Fin d))) :
    0 ≤ optimalPlanDiam q ρ μ := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨p, -, rfl⟩
  exact planW_nonneg q p.1 p.2

/-- Least-upper-bound criterion for `optimalPlanDiam q ρ μ` when $\rho, \mu$ are probability
measures. -/
theorem optimalPlanDiam_le_of_forall {d : ℕ} {q : ℝ}
    {ρ μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    {B : ℝ}
    (hB : ∀ γ₀ γ₁, IsQuadraticOptimalPlan γ₀ ρ μ → IsQuadraticOptimalPlan γ₁ ρ μ →
      planW q γ₀ γ₁ ≤ B) :
    optimalPlanDiam q ρ μ ≤ B := by
  obtain ⟨γ, hγ⟩ := exists_isQuadraticOptimalPlan ρ μ
  refine csSup_le ⟨planW q γ γ, ⟨(γ, γ), ⟨hγ, hγ⟩, rfl⟩⟩ ?_
  rintro _ ⟨⟨γ₀, γ₁⟩, ⟨h₀, h₁⟩, rfl⟩
  exact hB γ₀ γ₁ h₀ h₁

/-- Every pair of optimal plans $\gamma_0, \gamma_1 \in \Gamma(\rho, \mu)$ between boundedly
supported probability measures satisfies
$W_q(\gamma_0, \gamma_1) \le \mathrm{diam}_{W_q}\Gamma(\rho, \mu)$. -/
theorem planW_le_optimalPlanDiam {d : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {X Y : Set (EuclideanSpace ℝ (Fin d))}
    (hX : Bornology.IsBounded X) (hY : Bornology.IsBounded Y)
    {ρ μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ : IsSupportedProbOn X ρ) (hμ : IsSupportedProbOn Y μ)
    {γ₀ γ₁ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (h₀ : IsQuadraticOptimalPlan γ₀ ρ μ) (h₁ : IsQuadraticOptimalPlan γ₁ ρ μ) :
    planW q γ₀ γ₁ ≤ optimalPlanDiam q ρ μ := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  refine le_csSup ?_ ⟨(γ₀, γ₁), ⟨h₀, h₁⟩, rfl⟩
  refine ⟨(Metric.diam X ^ q + Metric.diam Y ^ q) ^ (1 / q), ?_⟩
  rintro _ ⟨⟨σ₀, σ₁⟩, ⟨hs₀, hs₁⟩, rfl⟩
  have _ := hρ.isProbabilityMeasure
  have _ := hμ.isProbabilityMeasure
  have _ : IsProbabilityMeasure σ₀ := hs₀.isCoupling.isProbabilityMeasure
  have _ : IsProbabilityMeasure σ₁ := hs₁.isCoupling.isProbabilityMeasure
  have hs₀_supp := hρ.prod_of_isCoupling hs₀.isCoupling hμ
  have hs₁_supp := hρ.prod_of_isCoupling hs₁.isCoupling hμ
  have hprod_supp := hs₀_supp.prod_of_isCoupling (TauCeti.isCoupling_prod σ₀ σ₁) hs₁_supp
  have hint : Integrable (fun w ↦ ‖w.1.1 - w.2.1‖ ^ q + ‖w.1.2 - w.2.2‖ ^ q) (σ₀.prod σ₁) := by
    refine Integrable.of_bound (continuous_planCost hq_pos.le).aestronglyMeasurable
      (Metric.diam X ^ q + Metric.diam Y ^ q) ?_
    filter_upwards [hprod_supp.ae_mem] with w ⟨⟨hx₀, hy₀⟩, ⟨hx₁, hy₁⟩⟩
    rw [Real.norm_of_nonneg (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _))]
    exact add_le_add
      (Real.rpow_le_rpow (norm_nonneg _) (dist_eq_norm w.1.1 w.2.1 ▸
        Metric.dist_le_diam_of_mem hX hx₀ hx₁) hq_pos.le)
      (Real.rpow_le_rpow (norm_nonneg _) (dist_eq_norm w.1.2 w.2.2 ▸
        Metric.dist_le_diam_of_mem hY hy₀ hy₁) hq_pos.le)
  have hle := (planW_rpow_le_of_isCoupling hq (TauCeti.isCoupling_prod σ₀ σ₁) hint).2
  have hint_le : ∫ w, (‖w.1.1 - w.2.1‖ ^ q + ‖w.1.2 - w.2.2‖ ^ q) ∂(σ₀.prod σ₁) ≤
      Metric.diam X ^ q + Metric.diam Y ^ q := by
    calc ∫ w, (‖w.1.1 - w.2.1‖ ^ q + ‖w.1.2 - w.2.2‖ ^ q) ∂(σ₀.prod σ₁)
      _ ≤ ∫ _, (Metric.diam X ^ q + Metric.diam Y ^ q) ∂(σ₀.prod σ₁) := by
          refine integral_mono_ae hint (integrable_const _) ?_
          filter_upwards [hprod_supp.ae_mem] with w ⟨⟨hx₀, hy₀⟩, ⟨hx₁, hy₁⟩⟩
          exact add_le_add
            (Real.rpow_le_rpow (norm_nonneg _) (dist_eq_norm w.1.1 w.2.1 ▸
              Metric.dist_le_diam_of_mem hX hx₀ hx₁) hq_pos.le)
            (Real.rpow_le_rpow (norm_nonneg _) (dist_eq_norm w.1.2 w.2.2 ▸
              Metric.dist_le_diam_of_mem hY hy₀ hy₁) hq_pos.le)
      _ = Metric.diam X ^ q + Metric.diam Y ^ q := by simp
  calc planW q σ₀ σ₁
    _ = (planW q σ₀ σ₁ ^ q) ^ (1 / q) := by
        rw [← Real.rpow_mul (planW_nonneg _ _ _), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    _ ≤ (Metric.diam X ^ q + Metric.diam Y ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (planW_nonneg _ _ _) _) (hle.trans hint_le)
          (by positivity)

/-! ### 3. Translation Invariance -/

/-- Translation invariance of `marginalW` under `(· + c)`. -/
theorem marginalW_map_add_right {d : ℕ} (r : ℝ≥0∞)
    (ρ μ : Measure (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d)) :
    marginalW r (ρ.map (· + c)) (μ.map (· + c)) = marginalW r ρ μ := by
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    (Homeomorph.addRight c).toMeasurableEquiv
  have he_map : ∀ ν : Measure (EuclideanSpace ℝ (Fin d)), ν.map (· + c) = ν.map e := fun _ ↦ rfl
  have hcost : ∀ π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      eLpNorm (fun z ↦ edist z.1 z.2) r (π.map (Prod.map e e)) =
        eLpNorm (fun z ↦ edist z.1 z.2) r π := fun π ↦ by
    have hm : AEMeasurable (Prod.map e e) π := (e.measurable.prodMap e.measurable).aemeasurable
    rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable hm]
    refine eLpNorm_congr_ae (.of_forall fun z ↦ ?_)
    change edist (z.1 + c) (z.2 + c) = edist z.1 z.2
    simp [edist_dist, dist_eq_norm]
  suffices h : TauCeti.wassersteinEDist r (ρ.map e) (μ.map e) = TauCeti.wassersteinEDist r ρ μ by
    rw [marginalW_def, marginalW_def, he_map ρ, he_map μ, h]
  refine le_antisymm ?_ ?_
  · refine TauCeti.le_wassersteinEDist fun π hπ ↦ ?_
    have hcoup : TauCeti.IsCoupling (π.map (Prod.map e e)) (ρ.map e) (μ.map e) :=
      (TauCeti.isCoupling_map_prodMap_iff e e).mpr hπ
    exact (TauCeti.wassersteinEDist_le hcoup r).trans_eq (hcost π)
  · refine TauCeti.le_wassersteinEDist fun π' hπ' ↦ ?_
    let π := π'.map (Prod.map e.symm e.symm)
    have hπ_eq : π.map (Prod.map e e) = π' := by
      simp [π, Measure.map_map (e.measurable.prodMap e.measurable)
        (e.symm.measurable.prodMap e.symm.measurable), Prod.map_comp_map]
    have hπ : TauCeti.IsCoupling π ρ μ := by
      rw [← TauCeti.isCoupling_map_prodMap_iff e e, hπ_eq]
      exact hπ'
    exact (TauCeti.wassersteinEDist_le hπ r).trans_eq ((hcost π).symm.trans (by rw [hπ_eq]))

/-- Translation invariance of `planW` under `Prod.map (· + c₁) (· + c₂)`. -/
theorem planW_map_prodMap_add_right {d : ℕ} {q : ℝ} (hq : 1 ≤ q)
    (γ₀ γ₁ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (c₁ c₂ : EuclideanSpace ℝ (Fin d)) :
    planW q (γ₀.map (Prod.map (· + c₁) (· + c₂)))
      (γ₁.map (Prod.map (· + c₁) (· + c₂))) = planW q γ₀ γ₁ := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  let τ : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ≃ᵐ
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    ((Homeomorph.addRight c₁).prodCongr (Homeomorph.addRight c₂)).toMeasurableEquiv
  have hτ_map : ∀ γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      γ.map (Prod.map (· + c₁) (· + c₂)) = γ.map τ := fun _ ↦ rfl
  have hcost : ∀ π : Measure ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))),
      ∫⁻ w, ENNReal.ofReal (‖w.1.1 - w.2.1‖ ^ q + ‖w.1.2 - w.2.2‖ ^ q) ∂(π.map (Prod.map τ τ)) =
        ∫⁻ w, ENNReal.ofReal (‖w.1.1 - w.2.1‖ ^ q + ‖w.1.2 - w.2.2‖ ^ q) ∂π := fun π ↦ by
    rw [lintegral_map ((continuous_planCost hq_pos.le).measurable.ennreal_ofReal)
      (τ.measurable.prodMap τ.measurable)]
    refine lintegral_congr fun w ↦ ?_
    change ENNReal.ofReal (‖(w.1.1 + c₁) - (w.2.1 + c₁)‖ ^ q +
        ‖(w.1.2 + c₂) - (w.2.2 + c₂)‖ ^ q) = _
    simp
  let wL := TauCeti.wassersteinEDist (ENNReal.ofReal q)
    ((γ₀.map τ).map (WithLp.toLp (ENNReal.ofReal q)))
    ((γ₁.map τ).map (WithLp.toLp (ENNReal.ofReal q)))
  let wR := TauCeti.wassersteinEDist (ENNReal.ofReal q)
    (γ₀.map (WithLp.toLp (ENNReal.ofReal q)))
    (γ₁.map (WithLp.toLp (ENNReal.ofReal q)))
  have hrpow : wL ^ q = wR ^ q := by
    dsimp only [wL, wR]
    rw [wassersteinEDist_toLp_rpow_eq_iInf hq, wassersteinEDist_toLp_rpow_eq_iInf hq]
    refine le_antisymm ?_ ?_
    · refine le_iInf₂ fun π hπ ↦ ?_
      have hcoup : TauCeti.IsCoupling (π.map (Prod.map τ τ)) (γ₀.map τ) (γ₁.map τ) :=
        (TauCeti.isCoupling_map_prodMap_iff τ τ).mpr hπ
      exact (iInf₂_le (π.map (Prod.map τ τ)) hcoup).trans_eq (hcost π)
    · refine le_iInf₂ fun π' hπ' ↦ ?_
      let π := π'.map (Prod.map τ.symm τ.symm)
      have hπ_eq : π.map (Prod.map τ τ) = π' := by
        simp [π, Measure.map_map (τ.measurable.prodMap τ.measurable)
          (τ.symm.measurable.prodMap τ.symm.measurable), Prod.map_comp_map]
      have hπ : TauCeti.IsCoupling π γ₀ γ₁ := by
        rw [← TauCeti.isCoupling_map_prodMap_iff τ τ, hπ_eq]
        exact hπ'
      exact (iInf₂_le π hπ).trans_eq ((hcost π).symm.trans (by rw [hπ_eq]))
  have hinj : wL = wR := by
    calc wL = (wL ^ q) ^ (1 / q) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]
      _ = (wR ^ q) ^ (1 / q) := by rw [hrpow]
      _ = wR := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]
  rw [planW_def, planW_def, hτ_map γ₀, hτ_map γ₁]
  exact congrArg ENNReal.toReal hinj

/-- Diagonal translation `(x, y) ↦ (x + c, y + c)` preserves `IsQuadraticOptimalPlan`. -/
theorem isQuadraticOptimalPlan_map_add_right_iff {d : ℕ}
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {ρ μ : Measure (EuclideanSpace ℝ (Fin d))} (c : EuclideanSpace ℝ (Fin d)) :
    IsQuadraticOptimalPlan (γ.map (Prod.map (· + c) (· + c))) (ρ.map (· + c)) (μ.map (· + c)) ↔
      IsQuadraticOptimalPlan γ ρ μ := by
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    (Homeomorph.addRight c).toMeasurableEquiv
  have he : (· + c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = e := rfl
  have hcost_map : ∀ σ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) ∂(σ.map (Prod.map e e)) =
        ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) ∂σ := fun σ ↦ by
    rw [lintegral_map TauCeti.continuous_ofReal_norm_sub_sq_div_two.measurable
      (e.measurable.prodMap e.measurable)]
    refine lintegral_congr fun z ↦ ?_
    change ENNReal.ofReal (‖(z.1 + c) - (z.2 + c)‖ ^ 2 / 2) = _
    simp
  have htc : TauCeti.transportCost (fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        (ρ.map e) (μ.map e) =
      TauCeti.transportCost (fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) ρ μ := by
    refine le_antisymm ?_ ?_
    · refine TauCeti.le_transportCost fun σ hσ ↦ ?_
      have hc : TauCeti.IsCoupling (σ.map (Prod.map e e)) (ρ.map e) (μ.map e) :=
        (TauCeti.isCoupling_map_prodMap_iff e e).mpr hσ
      exact (TauCeti.transportCost_le_lintegral hc _).trans_eq (hcost_map σ)
    · refine TauCeti.le_transportCost fun σ' hσ' ↦ ?_
      let σ := σ'.map (Prod.map e.symm e.symm)
      have hσ_eq : σ.map (Prod.map e e) = σ' := by
        simp [σ, Measure.map_map (e.measurable.prodMap e.measurable)
          (e.symm.measurable.prodMap e.symm.measurable), Prod.map_comp_map]
      have hσ : TauCeti.IsCoupling σ ρ μ := by
        rw [← TauCeti.isCoupling_map_prodMap_iff e e, hσ_eq]
        exact hσ'
      exact (TauCeti.transportCost_le_lintegral hσ _).trans_eq
        ((hcost_map σ).symm.trans (by rw [hσ_eq]))
  rw [isQuadraticOptimalPlan_iff, isQuadraticOptimalPlan_iff, he]
  exact ⟨fun ⟨hc, hval⟩ ↦ ⟨(TauCeti.isCoupling_map_prodMap_iff e e).mp hc,
      (hcost_map γ).symm.trans (hval.trans htc)⟩,
    fun ⟨hc, hval⟩ ↦ ⟨(TauCeti.isCoupling_map_prodMap_iff e e).mpr hc,
      (hcost_map γ).trans (hval.trans htc.symm)⟩⟩

/-- Translation invariance of `optimalPlanDiam` under `(· + c)` ($q \ge 1$). -/
theorem optimalPlanDiam_map_add_right {d : ℕ} {q : ℝ} (hq : 1 ≤ q)
    (ρ μ : Measure (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d)) :
    optimalPlanDiam q (ρ.map (· + c)) (μ.map (· + c)) = optimalPlanDiam q ρ μ := by
  let τ : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ≃ᵐ
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    ((Homeomorph.addRight c).prodCongr (Homeomorph.addRight c)).toMeasurableEquiv
  have hτ_eq : (Prod.map (· + c) (· + c) :
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) = τ := rfl
  rw [optimalPlanDiam_def, optimalPlanDiam_def]
  congr 1
  ext v
  constructor
  · rintro ⟨⟨γ₀', γ₁'⟩, ⟨h₀', h₁'⟩, rfl⟩
    let γ₀ := γ₀'.map τ.symm
    let γ₁ := γ₁'.map τ.symm
    have hγ₀_eq : γ₀.map (Prod.map (· + c) (· + c)) = γ₀' := by
      simp [γ₀, hτ_eq, Measure.map_map τ.measurable τ.symm.measurable]
    have hγ₁_eq : γ₁.map (Prod.map (· + c) (· + c)) = γ₁' := by
      simp [γ₁, hτ_eq, Measure.map_map τ.measurable τ.symm.measurable]
    refine ⟨(γ₀, γ₁), ⟨(isQuadraticOptimalPlan_map_add_right_iff c).mp (hγ₀_eq.symm ▸ h₀'),
      (isQuadraticOptimalPlan_map_add_right_iff c).mp (hγ₁_eq.symm ▸ h₁')⟩, ?_⟩
    dsimp only
    rw [← hγ₀_eq, ← hγ₁_eq, planW_map_prodMap_add_right hq γ₀ γ₁ c c]
  · rintro ⟨⟨γ₀, γ₁⟩, ⟨h₀, h₁⟩, rfl⟩
    refine ⟨(γ₀.map (Prod.map (· + c) (· + c)), γ₁.map (Prod.map (· + c) (· + c))),
      ⟨(isQuadraticOptimalPlan_map_add_right_iff c).mpr h₀,
       (isQuadraticOptimalPlan_map_add_right_iff c).mpr h₁⟩, ?_⟩
    dsimp only
    exact planW_map_prodMap_add_right hq γ₀ γ₁ c c

end Papers.arxiv_2609_35574
