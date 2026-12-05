module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunyi (Mark) Ma, "A Short Proof of Optimal
   Regularity for minimizers of the Alt-Phillips Problem", arXiv:2607.08685,
   https://arxiv.org/abs/2607.08685. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FreeBoundary.Rescaling
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2607_08685.Defs
public import Papers.arxiv_2607_08685.HolderRegularity
public import TauCeti.Geometry.Manifold.Instances.OpenBall.Basic
public import TauCeti.Geometry.Manifold.Instances.OpenBall.Diffeomorph
public import TauCeti.MeasureTheory.Function.PreciseRepresentative

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Topology.MetricSpace.Holder

/-!
# Quantitative Positivity Bound for Perturbed Dirichlet Minimizers

Formalizes Lemma `lem:staying_away_from_zero` from Section 3 of
`main.tex` (`arXiv:2607.08685`) under standard Lean axioms.

When a local minimizer $u \in W^{1,2}(B_1)$ of the perturbed Dirichlet energy
$$\int_{B_1} \left(\|\nabla v(x)\|^2 + \delta F(x, v(x))\right) dx$$
is sufficiently $L^2$-close on $B_1$ to a positive constant $m_0 \in [c_0, C_0]$ and $\delta$ is
sufficiently small, the rescaled function $\tilde{u} = (u - m_0) / \varepsilon_*$ satisfies a
uniform $C^{0,1/2}(\overline{B_{1/2}})$ estimate, yielding continuity of the precise
representative $u^*$ on $B_{1/2}$ together with the quantitative two-sided bound
$$\frac{1}{4} c_0 \le u^*(x) \le 4 C_0 \qquad \text{for all } x \in B_{1/2}.$$

## Main declarations

All public declarations are in the `Papers.arxiv_2607_08685` namespace:

* `staying_away_from_zero`: quantitative interior continuity and two-sided positivity bounds on
  $B_{1/2}$ for perturbed Dirichlet minimizers $L^2$-close to $[c_0, C_0]$.

## Source correspondence

Corresponds to Lemma `lem:staying_away_from_zero` in Section 3 of
`main.tex` (`arXiv:2607.08685`).

-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TauCeti.MeasureTheory TauCeti.PDE PDE
open scoped NNReal Topology

namespace Papers.arxiv_2607_08685

/-! ### Private helpers for the staying-away-from-zero lemma -/

section StayingAwayHelpers

private lemma measurable_rescaledShiftPotential {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hF_meas : Measurable (Function.uncurry F))
    (m₀ ε : ℝ) :
    Measurable (Function.uncurry fun (x : EuclideanSpace ℝ (Fin d)) (z : ℝ) =>
      F x (m₀ + ε * z)) := by
  have hmap : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ => (p.1, m₀ + ε * p.2)) :=
    measurable_fst.prodMk (measurable_const.add (measurable_const.mul measurable_snd))
  exact hF_meas.comp hmap

private lemma rescaledShiftPotential_bound {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hF_bd : ∀ x z, 0 ≤ F x z ∧ F x z ≤ K * (1 + z ^ 2))
    {m₀ C₀ ε : ℝ} (hm₀0 : 0 ≤ m₀) (hm₀C : m₀ ≤ C₀) (hC₀ : 1 ≤ C₀)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x : EuclideanSpace ℝ (Fin d)) (z : ℝ) :
    0 ≤ F x (m₀ + ε * z) ∧ F x (m₀ + ε * z) ≤ K * (1 + 2 * C₀ ^ 2) * (1 + z ^ 2) := by
  refine ⟨(hF_bd x (m₀ + ε * z)).1, ?_⟩
  have hbase := (hF_bd x (m₀ + ε * z)).2
  have hm₀_sq : m₀ ^ 2 ≤ C₀ ^ 2 := by nlinarith
  have hε_sq : ε ^ 2 ≤ 1 := by nlinarith
  have hC₀_sq : 1 ≤ C₀ ^ 2 := by nlinarith
  have hcross : (m₀ + ε * z) ^ 2 ≤ 2 * m₀ ^ 2 + 2 * (ε * z) ^ 2 := by
    nlinarith [sq_nonneg (m₀ - ε * z)]
  have hprod : (ε * z) ^ 2 ≤ z ^ 2 := by
    calc (ε * z) ^ 2 = ε ^ 2 * z ^ 2 := by ring
      _ ≤ 1 * z ^ 2 := mul_le_mul_of_nonneg_right hε_sq (sq_nonneg z)
      _ = z ^ 2 := one_mul _
  have hz_term : 2 * z ^ 2 ≤ (1 + 2 * C₀ ^ 2) * z ^ 2 := by
    nlinarith [sq_nonneg z]
  have hquad : 1 + (m₀ + ε * z) ^ 2 ≤ (1 + 2 * C₀ ^ 2) * (1 + z ^ 2) := by
    linarith
  calc F x (m₀ + ε * z) ≤ K * (1 + (m₀ + ε * z) ^ 2) := hbase
    _ ≤ K * ((1 + 2 * C₀ ^ 2) * (1 + z ^ 2)) := mul_le_mul_of_nonneg_left hquad hK
    _ = K * (1 + 2 * C₀ ^ 2) * (1 + z ^ 2) := by ring

private lemma setAverage_rescaledShiftUnitBall_sq_le_one {d : ℕ}
    (u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2) {m₀ ε : ℝ} (hε : 0 < ε)
    (hball : dist (0 : EuclideanSpace ℝ (Fin d)) 0 + 1 ≤ 1)
    (hu_L2 : Real.sqrt (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      (W1p.value u x - m₀) ^ 2 ∂volume) ≤ ε) :
    (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      (W1p.value (rescaledUnitBallW1p u 0 1 one_pos hball ε⁻¹ m₀) x) ^ 2 ∂volume) ≤ 1 := by
  have havg_nonneg : 0 ≤ ⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      (W1p.value u x - m₀) ^ 2 ∂volume := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg)
      (setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _)
  have hsq_le : (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      (W1p.value u x - m₀) ^ 2 ∂volume) ≤ ε ^ 2 := by
    calc (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
          (W1p.value u x - m₀) ^ 2 ∂volume)
        = (Real.sqrt (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
            (W1p.value u x - m₀) ^ 2 ∂volume)) ^ 2 := (Real.sq_sqrt havg_nonneg).symm
      _ ≤ ε ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hu_L2 2
  have hae : (fun x => (W1p.value (rescaledUnitBallW1p u 0 1 one_pos hball ε⁻¹ m₀) x) ^ 2)
      =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
      fun x => (ε⁻¹) ^ 2 * (W1p.value u x - m₀) ^ 2 := by
    have hval : (W1p.value (rescaledUnitBallW1p u 0 1 one_pos hball ε⁻¹ m₀) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Metric.ball 0 1)]
        fun y => ε⁻¹ * (W1p.value u (0 + (1 : ℝ) • y) - m₀) := by
      simpa only [coe_unitBallOpens] using value_rescaledUnitBallW1p_ae u 0 one_pos hball ε⁻¹ m₀
    refine hval.mono fun x hx => ?_
    dsimp only at hx ⊢
    rw [zero_add, one_smul] at hx
    rw [hx, mul_pow]
  rw [average_congr hae]
  simp_rw [← smul_eq_mul (a := (ε⁻¹) ^ 2)]
  rw [average_const_smul, smul_eq_mul]
  calc (ε⁻¹) ^ 2 * ⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        (W1p.value u x - m₀) ^ 2 ∂volume
      ≤ (ε⁻¹) ^ 2 * ε ^ 2 := mul_le_mul_of_nonneg_left hsq_le (sq_nonneg _)
    _ = 1 := by field_simp [hε.ne']

private lemma isPerturbedDirichletMinimizer_rescaledShiftUnitBall {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hF_meas : Measurable (Function.uncurry F))
    (hF_bd : ∀ x z, 0 ≤ F x z ∧ F x z ≤ K * (1 + z ^ 2))
    {δ : ℝ} {u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2}
    (hu_min : IsPerturbedDirichletMinimizer F δ (unitBallOpens (EuclideanSpace ℝ (Fin d))) u)
    {m₀ C₀ ε : ℝ} (hm₀0 : 0 ≤ m₀) (hm₀C : m₀ ≤ C₀) (hC₀ : 1 ≤ C₀)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hball : dist (0 : EuclideanSpace ℝ (Fin d)) 0 + 1 ≤ 1) :
    IsPerturbedDirichletMinimizer (fun x z => F x (m₀ + ε * z)) (δ * ε⁻¹ ^ 2)
      (unitBallOpens (EuclideanSpace ℝ (Fin d)))
      (rescaledUnitBallW1p u 0 1 one_pos hball ε⁻¹ m₀) := by
  refine isPerturbedDirichletMinimizer_rescaledUnitBallW1p_of_bound
    one_pos hball (inv_pos.2 hε0) m₀ hF_meas hF_bd
    (measurable_rescaledShiftPotential hF_meas m₀ ε)
    (rescaledShiftPotential_bound hK hF_bd hm₀0 hm₀C hC₀ hε0.le hε1)
    (fun x z => ?_) hu_min
  rw [zero_add, one_smul, inv_inv, add_comm m₀ (ε * z)]
  ring

private lemma continuousOn_and_bounds_of_rescaledShiftUnitBall {d : ℕ}
    {u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2} {m₀ c₀ C₀ C₁ ε : ℝ}
    (hε : 0 < ε) (hc₀m₀ : c₀ ≤ m₀) (hm₀C₀ : m₀ ≤ C₀)
    (hC₁ε_low : C₁ * ε ≤ (3 / 4 : ℝ) * c₀) (hC₁ε_high : C₁ * ε ≤ 3 * C₀)
    (hball : dist (0 : EuclideanSpace ℝ (Fin d)) 0 + 1 ≤ 1)
    (hũ_linfty : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
      |preciseRepresentative volume
        (W1p.value (rescaledUnitBallW1p u 0 1 one_pos hball ε⁻¹ m₀)) x| ≤ C₁)
    (hũ_holder : HolderOnWith C₁.toNNReal ⟨1 / 2, by norm_num⟩
      (preciseRepresentative volume
        (W1p.value (rescaledUnitBallW1p u 0 1 one_pos hball ε⁻¹ m₀)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))) :
    ContinuousOn (preciseRepresentative volume (W1p.value u))
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ∧
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
        (1 / 4 : ℝ) * c₀ ≤ preciseRepresentative volume (W1p.value u) x ∧
          preciseRepresentative volume (W1p.value u) x ≤ 4 * C₀ := by
  set ũ := rescaledUnitBallW1p u 0 1 one_pos hball ε⁻¹ m₀
  have hũ_cont_cb : ContinuousOn (preciseRepresentative volume (W1p.value ũ))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) :=
    hũ_holder.continuousOn (Subtype.coe_lt_coe.1 (by norm_num))
  have hũ_cont : ContinuousOn (preciseRepresentative volume (W1p.value ũ))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) :=
    hũ_cont_cb.mono Metric.ball_subset_closedBall
  have hu_eq : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
      preciseRepresentative volume (W1p.value u) y =
        ε * preciseRepresentative volume (W1p.value ũ) y + m₀ := by
    intro y hy
    have hrec := (preciseRepresentative_rescaledUnitBallW1p_eq_of_continuousOn
      (inv_ne_zero hε.ne') (by norm_num : (1 / 2 : ℝ) ≤ 1) hũ_cont hy).2
    simpa only [zero_add, one_smul, inv_inv] using hrec
  have hcont_aff : ContinuousOn
      (fun y => ε * preciseRepresentative volume (W1p.value ũ) y + m₀)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) :=
    (continuousOn_const.mul hũ_cont).add continuousOn_const
  refine ⟨hcont_aff.congr fun y hy => hu_eq y hy, fun x hx => ?_⟩
  have hx_cb : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) :=
    Metric.ball_subset_closedBall hx
  have hũ_bounds : -C₁ ≤ preciseRepresentative volume (W1p.value ũ) x ∧
      preciseRepresentative volume (W1p.value ũ) x ≤ C₁ :=
    abs_le.1 (hũ_linfty x hx_cb)
  have hlow_scaled : -(C₁ * ε) ≤ ε * preciseRepresentative volume (W1p.value ũ) x := by
    nlinarith [hũ_bounds.1]
  have hhigh_scaled : ε * preciseRepresentative volume (W1p.value ũ) x ≤ C₁ * ε := by
    nlinarith [hũ_bounds.2]
  rw [hu_eq x hx]
  exact ⟨by linarith, by linarith⟩

end StayingAwayHelpers

/-! ### Main Theorem -/

/-- **Staying away from zero (`lem:staying_away_from_zero`).** Let `0 < c₀ ≤ 1 ≤ C₀` and `K ≥ 1`.
There exist universal constants `εStar ∈ (0, 1)` and `δStar ∈ (0, 1)` depending only on `d`, `c₀`,
`C₀`, and `K` such that for any measurable `F` with `0 ≤ F(x, z) ≤ K(1 + z²)`, any `δ ∈ (0, δStar]`,
and any local minimizer `u ∈ W^{1,2}(B_1)` of `perturbedDirichletEnergy F δ B_1` satisfying
`(⨍_{B_1} (u - m₀)²)^{1/2} ≤ εStar` for some `m₀ ∈ [c₀, C₀]`, the precise representative `u*` is
continuous on `B_{1/2}` and satisfies `(1 / 4) * c₀ ≤ u*(x) ≤ 4 * C₀` for all `x ∈ B_{1/2}`. -/
theorem staying_away_from_zero {d : ℕ} (hd : 0 < d) {c₀ C₀ : ℝ}
    (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (hC₀ : 1 ≤ C₀) {K : ℝ} (hK : 1 ≤ K) :
    ∃ εStar : ℝ, εStar ∈ Set.Ioo 0 1 ∧ ∃ δStar : ℝ, δStar ∈ Set.Ioo 0 1 ∧
      ∀ {F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}, Measurable (Function.uncurry F) →
        (∀ x z, 0 ≤ F x z ∧ F x z ≤ K * (1 + z ^ 2)) →
        ∀ {δ : ℝ}, δ ∈ Set.Ioc 0 δStar →
        ∀ {u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2} {m₀ : ℝ},
          Real.sqrt (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
            (W1p.value u x - m₀) ^ 2 ∂volume) ≤ εStar →
          m₀ ∈ Set.Icc c₀ C₀ →
          IsPerturbedDirichletMinimizer F δ (unitBallOpens (EuclideanSpace ℝ (Fin d))) u →
          ContinuousOn (preciseRepresentative volume (W1p.value u))
            (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ∧
          ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
            (1 / 4 : ℝ) * c₀ ≤ preciseRepresentative volume (W1p.value u) x ∧
              preciseRepresentative volume (W1p.value u) x ≤ 4 * C₀ := by
  set K' : ℝ := K * (1 + 2 * C₀ ^ 2)
  have hC₀_sq : 1 ≤ C₀ ^ 2 := by nlinarith
  have hK' : 1 ≤ K' := by
    dsimp only [K']
    nlinarith
  obtain ⟨δ₀, hδ₀, C₁, hC₁, hprop⟩ :=
    holder_proposition_norm hd (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hK'
  set εStar : ℝ := min (1 / 2) ((3 / 4 * c₀) / C₁)
  set δStar : ℝ := δ₀ * εStar ^ 2
  have hεStar_pos : 0 < εStar := lt_min (by norm_num) (div_pos (by positivity) hC₁)
  have hεStar_lt_one : εStar < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδStar_pos : 0 < δStar := mul_pos hδ₀.1 (sq_pos_of_pos hεStar_pos)
  have hδStar_lt_one : δStar < 1 := by
    have hε_sq : εStar ^ 2 ≤ 1 := by nlinarith
    calc δStar = δ₀ * εStar ^ 2 := rfl
      _ ≤ δ₀ * 1 := mul_le_mul_of_nonneg_left hε_sq hδ₀.1.le
      _ = δ₀ := mul_one _
      _ < 1 := hδ₀.2
  have hC₁ε_low : C₁ * εStar ≤ (3 / 4 : ℝ) * c₀ := by
    calc C₁ * εStar ≤ C₁ * ((3 / 4 * c₀) / C₁) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hC₁.le
      _ = (3 / 4 : ℝ) * c₀ := mul_div_cancel₀ _ hC₁.ne'
  have hC₁ε_high : C₁ * εStar ≤ 3 * C₀ := hC₁ε_low.trans (by linarith)
  refine ⟨εStar, ⟨hεStar_pos, hεStar_lt_one⟩, δStar, ⟨hδStar_pos, hδStar_lt_one⟩,
    fun {F} hF_meas hF_bd {δ} hδ {u} {m₀} hu_L2 hm₀ hu_min => ?_⟩
  have hm₀0 : 0 ≤ m₀ := hc₀.le.trans hm₀.1
  have hball : dist (0 : EuclideanSpace ℝ (Fin d)) 0 + 1 ≤ 1 := by simp
  set ũ := rescaledUnitBallW1p u 0 1 one_pos hball εStar⁻¹ m₀
  have hũ_L2 : (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      (W1p.value ũ x) ^ 2 ∂volume) ≤ 1 :=
    setAverage_rescaledShiftUnitBall_sq_le_one u hεStar_pos hball hu_L2
  have hũ_min := isPerturbedDirichletMinimizer_rescaledShiftUnitBall
    (zero_le_one.trans hK) hF_meas hF_bd hu_min hm₀0 hm₀.2 hC₀ hεStar_pos hεStar_lt_one.le hball
  have hμ_mem : δ * εStar⁻¹ ^ 2 ∈ Set.Ioc 0 δ₀ := by
    refine ⟨mul_pos hδ.1 (sq_pos_of_pos (inv_pos.2 hεStar_pos)), ?_⟩
    calc δ * εStar⁻¹ ^ 2 ≤ δStar * εStar⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_right hδ.2 (sq_nonneg _)
      _ = (δ₀ * εStar ^ 2) * εStar⁻¹ ^ 2 := rfl
      _ = δ₀ := by field_simp [hεStar_pos.ne']
  obtain ⟨hũ_linfty, hũ_holder, _, _⟩ := hprop
    (measurable_rescaledShiftPotential hF_meas m₀ εStar)
    (rescaledShiftPotential_bound (zero_le_one.trans hK) hF_bd hm₀0 hm₀.2 hC₀
      hεStar_pos.le hεStar_lt_one.le)
    hμ_mem hũ_L2 hũ_min
  exact continuousOn_and_bounds_of_rescaledShiftUnitBall hεStar_pos hm₀.1 hm₀.2
    hC₁ε_low hC₁ε_high hball hũ_linfty hũ_holder

end Papers.arxiv_2607_08685
