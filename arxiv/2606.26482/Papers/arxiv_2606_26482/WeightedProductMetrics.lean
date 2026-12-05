module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songyan Luo, Yunxin Zhang, "Minkowski-Type
   Wasserstein Metrics and Barycenters for Location-Scale Mixtures with Application to Domain
   Adaptation", arXiv:2606.26482v1, https://arxiv.org/abs/2606.26482. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26482.MixtureMetrics
public import Papers.arxiv_2606_26482.TwoMarginalEquivalence

import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Radial Density Integrals and Weighted $\varphi$-Product Metrics

This module formalizes the radial density normalization identity and the finite and countable
weighted $\varphi$-product metric constructions from Section 5.2 of Luo and Zhang
(*Minkowski-Type Wasserstein Metrics and Barycenters for Location-Scale Mixtures with Application
to Domain Adaptation*, `arXiv:2606.26482v1`), all proved under standard Lean axioms inside
`namespace Papers.«arxiv-2606.26482»`.

## Main declarations

- **Radial density integral identity** (`ex_article_my.tex`, lines 1025–1031):
  `Papers.«arxiv-2606.26482».integral_radial_sq_eq`.
- **Finite and countable weighted product metrics** (`ex_article_my.tex`, lines 1062–1083):
  `Papers.«arxiv-2606.26482».weightedPhiProductDist`,
  `Papers.«arxiv-2606.26482».weightedPhiProductMetricSpace`,
  `Papers.«arxiv-2606.26482».weightedPhiMetricSpace`,
  `Papers.«arxiv-2606.26482».weightedPhiWassersteinDist`,
  `Papers.«arxiv-2606.26482».weightedPhiAdmissibleMixtureDist`,
  `Papers.«arxiv-2606.26482».countableProductPhiEDist`,
  `Papers.«arxiv-2606.26482».countableProductPhiEMetric`,
  `Papers.«arxiv-2606.26482».countableProductPhiMetric`.

## Source correspondence

- `ex_article_my.tex` (`arXiv:2606.26482v1`), Section 5.2
  (lines 1024–1031, 1062–1083): radial density integral, product metric lemma (finite and
  countable), and the metric-space part of Theorem 5.6 (`\label{thm:W_phi general}`).

## Formalization notes

None in the radial integral or finite product metric. For the countable product ($n = +\infty$,
line 1063), `countableProductPhiEMetric` provides an unconditional `EMetricSpace` structure and
`countableProductPhiMetric` provides a finite `MetricSpace` under a uniform diameter bound.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_26482

open Filter Matrix MeasureTheory ProbabilityTheory Real Set TauCeti
open scoped ENNReal InnerProductSpace RealInnerProductSpace MatrixOrder NNReal Topology

/-! ### 1. Radial Density Integral Identity -/

section RadialIntegral

private lemma toSphere_real_univ_euclideanSpace (n : ℕ) (hn : 1 ≤ n) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ =
      2 * π ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hhalf_pos : (0 : ℝ) < (n : ℝ) / 2 := half_pos hn_pos
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  have hIoo : ∫ s in Ioo (0 : ℝ) 1, s ^ (n - 1) = (n : ℝ)⁻¹ := by
    rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow, zero_pow (by omega : n - 1 + 1 ≠ 0), one_pow, sub_zero, one_div]
    congr 1
    rw [Nat.cast_sub hn, Nat.cast_one]; ring
  have hball := TauCeti.integral_Ioo_pow_mul_toSphere_real_univ
    (E := EuclideanSpace ℝ (Fin n)) (μ := volume) (R := 1)
  rw [hfin, hIoo] at hball
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) =
      π ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1) := by
    rw [Measure.real, EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow,
      ← Real.rpow_natCast (π ^ (1 / 2 : ℝ)) n, ← Real.rpow_mul Real.pi_pos.le]
    ring_nf
  rw [hvol, Real.Gamma_add_one hhalf_pos.ne'] at hball
  have hG : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hhalf_pos).ne'
  have hmul := congrArg (fun x ↦ (n : ℝ) * x) hball
  rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul
  rw [hmul]
  field_simp [hn_pos.ne', hG]

private lemma integral_Ioi_sq_subst (n : ℕ) (hn : 1 ≤ n) (g : ℝ → ℝ) :
    ∫ t in Ioi (0 : ℝ), t ^ ((n : ℝ) / 2 - 1) * g t =
      2 * ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * g (r ^ 2) := by
  have himg : (fun r : ℝ ↦ r ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t; constructor
    · rintro ⟨r, hr, rfl⟩; exact sq_pos_of_pos hr
    · intro ht; exact ⟨√t, Real.sqrt_pos.mpr ht, Real.sq_sqrt ht.le⟩
  have hinj : InjOn (fun r : ℝ ↦ r ^ 2) (Ioi (0 : ℝ)) := fun x hx y hy hxy ↦ by
    nlinarith [mem_Ioi.mp hx, mem_Ioi.mp hy]
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun r : ℝ ↦ r ^ 2) (2 * r) (Ioi 0) r :=
    fun r _ ↦ (hasDerivAt_pow 2 r).hasDerivWithinAt.congr_deriv (by ring)
  conv_lhs => rw [← himg]
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul (F := ℝ)
      (measurableSet_Ioi (a := (0 : ℝ))) hderiv hinj,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun (measurableSet_Ioi (a := (0 : ℝ))) fun r hr ↦ ?_
  have hr_pos : 0 < r := hr
  rw [abs_of_pos (by positivity : 0 < 2 * r), smul_eq_mul,
    show r ^ 2 = r ^ (2 : ℝ) from (Real.rpow_two r).symm,
    ← Real.rpow_mul hr_pos.le]
  have hexp : 2 * ((n : ℝ) / 2 - 1) = ((n - 1 : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]; ring
  rw [hexp, Real.rpow_sub_one hr_pos.ne', Real.rpow_natCast]
  field_simp [hr_pos.ne']

/-- **Radial density integral identity** (`ex_article_my.tex`, lines 1025–1031): for any `n ≥ 1`
and integrable radial function `x ↦ g (‖x‖ ^ 2)` on `EuclideanSpace ℝ (Fin n)`,
`∫ x, g (‖x‖ ^ 2) = (π ^ (n / 2) / Γ(n / 2)) * ∫ t in Ioi 0, t ^ (n / 2 - 1) * g t`. -/
theorem integral_radial_sq_eq {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ}
    (hg : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ g (‖x‖ ^ 2)) volume) :
    ∫ x : EuclideanSpace ℝ (Fin n), g (‖x‖ ^ 2) =
      (π ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) *
        ∫ t in Ioi (0 : ℝ), t ^ ((n : ℝ) / 2 - 1) * g t := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hg, hfin]
  have hcongr : ∫ r in Ioi (0 : ℝ), r ^ (n - 1) •
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        g (‖r • (u : EuclideanSpace ℝ (Fin n))‖ ^ 2) ∂volume.toSphere =
      ∫ r in Ioi (0 : ℝ),
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ *
          (r ^ (n - 1) * g (r ^ 2)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hnorm : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖r • (u : EuclideanSpace ℝ (Fin n))‖ = r := fun u ↦ by
      rw [norm_smul, Real.norm_of_nonneg (mem_Ioi.mp hr).le, mem_sphere_zero_iff_norm.mp u.2,
        mul_one]
    simp_rw [hnorm, integral_const, smul_eq_mul]
    ring
  rw [hcongr, MeasureTheory.integral_const_mul, toSphere_real_univ_euclideanSpace n hn,
    integral_Ioi_sq_subst n hn g]
  ring

end RadialIntegral

/-! ### 2. Finite and Countable Weighted $\varphi$-Product Metrics -/

section ProductMetrics

private lemma phi_nonneg_of_nonneg {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ φ t :=
  hφ.bijOn.mapsTo (Set.mem_Ici.mpr ht)

/-- Weighted $\varphi$-product distance on a finite product `∀ i : ι, X i`:
`d_lam x y = φ⁻¹(∑ i, lam i * φ(dist (x i) (y i)))`. -/
def weightedPhiProductDist {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] (φ : ℝ → ℝ) (lam : ι → ℝ) (x y : ∀ i, X i) : ℝ :=
  Real.invNonneg φ (∑ i, lam i * φ (dist (x i) (y i)))

theorem weightedPhiProductDist_def {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] (φ : ℝ → ℝ) (lam : ι → ℝ) :
    weightedPhiProductDist φ lam = fun x y : ∀ i, X i ↦
      Real.invNonneg φ (∑ i, lam i * φ (dist (x i) (y i))) := by
  rfl

@[simp, grind =]
theorem weightedPhiProductDist_apply {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] (φ : ℝ → ℝ) (lam : ι → ℝ) (x y : ∀ i, X i) :
    weightedPhiProductDist φ lam x y =
      Real.invNonneg φ (∑ i, lam i * φ (dist (x i) (y i))) := by
  rfl

/-- **Finite product metric lemma** (`ex_article_my.tex`, lines 1062–1070): for `φ ∈ MI` and
`lam ∈ Δ_+^ι`, `weightedPhiProductDist φ lam` is a metric on `∀ i, X i` inducing the product
topology. -/
@[instance_reducible]
def weightedPhiProductMetricSpace {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MetricSpace (X i)] {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    {lam : ι → ℝ} (hlam : IsPosWeightVec lam) : MetricSpace (∀ i, X i) := by
  refine MetricSpace.ofDistTopology (weightedPhiProductDist φ lam)
    (fun x ↦ ?_) (fun x y ↦ ?_) (fun x y z ↦ ?_) (fun s ↦ ?_) (fun x y hxy ↦ ?_)
  · simp [weightedPhiProductDist_apply, hφ.map_zero, hφ.invNonneg_zero]
  · simp only [weightedPhiProductDist_apply, dist_comm]
  · simp only [weightedPhiProductDist_apply]
    have hsum_le : ∑ i, lam i * φ (dist (x i) (z i)) ≤
        ∑ i, lam i * φ (dist (x i) (y i) + dist (y i) (z i)) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (hφ.monotoneOn dist_nonneg (add_nonneg dist_nonneg dist_nonneg) (dist_triangle _ _ _))
        (hlam.pos i).le
    have hnn1 : 0 ≤ ∑ i, lam i * φ (dist (x i) (z i)) :=
      Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hlam.pos i).le (phi_nonneg_of_nonneg hφ dist_nonneg)
    have hnn2 : 0 ≤ ∑ i, lam i * φ (dist (x i) (y i) + dist (y i) (z i)) :=
      Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hlam.pos i).le
          (phi_nonneg_of_nonneg hφ (add_nonneg dist_nonneg dist_nonneg))
    exact (hφ.monotoneOn_invNonneg hnn1 hnn2 hsum_le).trans
      (hφ.invNonneg_sum_add_le hlam.isWeightVec (fun _ ↦ dist_nonneg) (fun _ ↦ dist_nonneg))
  · constructor
    · intro hs x hx
      have hmem : s ∈ 𝓝 x := hs.mem_nhds hx
      rw [nhds_pi, Filter.mem_pi'] at hmem
      rcases hmem with ⟨I, t, ht, hsub⟩
      have hball : ∀ i, ∃ δ > 0, Metric.ball (x i) δ ⊆ t i := fun i ↦
        Metric.mem_nhds_iff.mp (ht i)
      choose δ hδ_pos hδ_sub using hball
      by_cases hne : Nonempty ι
      · let c : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦ lam i * φ (δ i)
        have hc_pos : 0 < c := by
          rw [Finset.lt_inf'_iff]
          intro i _
          have hφ_pos : 0 < φ (δ i) := by
            rw [← hφ.map_zero]
            exact hφ.strictMonoOn le_rfl (hδ_pos i).le (hδ_pos i)
          exact mul_pos (hlam.pos i) hφ_pos
        refine ⟨Real.invNonneg φ c, Real.invNonneg_pos_of_pos hφ.bijOn hφ.strictMonoOn hc_pos,
          fun y hy ↦ hsub fun i _ ↦ hδ_sub i ?_⟩
        rw [Metric.mem_ball]
        rw [weightedPhiProductDist_apply] at hy
        have hlt_c : ∑ j, lam j * φ (dist (x j) (y j)) < c := by
          have hnn : 0 ≤ ∑ j, lam j * φ (dist (x j) (y j)) :=
            Finset.sum_nonneg fun j _ ↦
              mul_nonneg (hlam.pos j).le (phi_nonneg_of_nonneg hφ dist_nonneg)
          have h1 := hφ.strictMonoOn (Real.invNonneg_nonneg hφ.bijOn _)
            (Real.invNonneg_nonneg hφ.bijOn _) hy
          rwa [Real.apply_invNonneg hφ.bijOn hnn, Real.apply_invNonneg hφ.bijOn hc_pos.le] at h1
        have hterm : lam i * φ (dist (x i) (y i)) ≤ ∑ j, lam j * φ (dist (x j) (y j)) :=
          Finset.single_le_sum
            (fun j _ ↦ mul_nonneg (hlam.pos j).le (phi_nonneg_of_nonneg hφ dist_nonneg))
            (Finset.mem_univ i)
        have hci : c ≤ lam i * φ (δ i) := Finset.inf'_le _ (Finset.mem_univ i)
        have hlt_φ : φ (dist (y i) (x i)) < φ (δ i) := by
          rw [dist_comm]
          exact lt_of_mul_lt_mul_left (lt_of_le_of_lt hterm (lt_of_lt_of_le hlt_c hci))
            (hlam.pos i).le
        by_contra hge
        push Not at hge
        exact not_lt.mpr (hφ.monotoneOn (hδ_pos i).le dist_nonneg hge) hlt_φ
      · refine ⟨1, one_pos, fun y _ ↦ ?_⟩
        have hxy : y = x := funext fun i ↦ (hne ⟨i⟩).elim
        exact hxy ▸ hx
    · intro h
      rw [isOpen_iff_mem_nhds]
      intro x hx
      rcases h x hx with ⟨ε, hε, hball⟩
      have hcont : Continuous (fun y : ∀ i, X i ↦ weightedPhiProductDist φ lam x y) := by
        have hsum_cont : Continuous (fun y : ∀ i, X i ↦ ∑ i, lam i * φ (dist (x i) (y i))) := by
          refine continuous_finsetSum _ fun i _ ↦ continuous_const.mul ?_
          exact hφ.continuousOn_Ici.comp_continuous
            (continuous_const.dist (continuous_apply i)) (fun _ ↦ dist_nonneg)
        exact hφ.continuousOn_invNonneg_Ici.comp_continuous hsum_cont fun y ↦
          Finset.sum_nonneg fun i _ ↦
            mul_nonneg (hlam.pos i).le (phi_nonneg_of_nonneg hφ dist_nonneg)
      have hopen : IsOpen {y : ∀ i, X i | weightedPhiProductDist φ lam x y < ε} :=
        isOpen_lt hcont continuous_const
      refine Filter.mem_of_superset (hopen.mem_nhds ?_) fun y hy ↦ hball y hy
      simp [weightedPhiProductDist_apply, hφ.map_zero, hφ.invNonneg_zero, hε]
  · simp only [weightedPhiProductDist_apply] at hxy
    have hnn : 0 ≤ ∑ i, lam i * φ (dist (x i) (y i)) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam.pos i).le (phi_nonneg_of_nonneg hφ dist_nonneg)
    have hsum0 : ∑ i, lam i * φ (dist (x i) (y i)) = 0 := by
      have h1 := congrArg φ hxy
      rwa [Real.apply_invNonneg hφ.bijOn hnn, hφ.map_zero] at h1
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hlam.pos i).le (phi_nonneg_of_nonneg hφ dist_nonneg)] at hsum0
    funext i
    have hi := (mul_eq_zero.mp (hsum0 i (Finset.mem_univ i))).resolve_left (hlam.pos i).ne'
    have hd0 : dist (x i) (y i) = 0 :=
      hφ.strictMonoOn.injOn dist_nonneg le_rfl (hi.trans hφ.map_zero.symm)
    exact eq_of_dist_eq_zero hd0

/-- **Weighted $\varphi$-metric on `EuclideanSpace ℝ ι`** (`thm:W_phi general`, first part):
for `φ ∈ MI`, `lam ∈ Δ_+^ι`, and `∀ i, 0 < eta i`, `weightedPhiDist φ lam eta` is a `MetricSpace`
structure on `EuclideanSpace ℝ ι` whose induced topology is definitionally the standard Euclidean
topology. -/
@[instance_reducible]
def weightedPhiMetricSpace {ι : Type*} [Fintype ι] {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) {lam eta : ι → ℝ} (hlam : IsPosWeightVec lam)
    (heta : ∀ i, 0 < eta i) : MetricSpace (EuclideanSpace ℝ ι) := by
  have harg_nn (j : ι) (r : ℝ) : 0 ≤ eta j * |r| := mul_nonneg (heta j).le (abs_nonneg r)
  refine MetricSpace.ofDistTopology (weightedPhiDist φ lam eta)
    (fun x ↦ ?_) (fun x y ↦ ?_) (fun x y z ↦ ?_) (fun s ↦ ?_) (fun x y hxy ↦ ?_)
  · simp [weightedPhiDist_apply, hφ.map_zero, hφ.invNonneg_zero]
  · simp only [weightedPhiDist_apply, abs_sub_comm]
  · simp only [weightedPhiDist_apply]
    have hsum_le : ∑ j, lam j * φ (eta j * |x.ofLp j - z.ofLp j|) ≤
        ∑ j, lam j * φ (eta j * |x.ofLp j - y.ofLp j| + eta j * |y.ofLp j - z.ofLp j|) :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (hφ.monotoneOn (harg_nn j _) (add_nonneg (harg_nn j _) (harg_nn j _)) (by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (heta j).le))
        (hlam.pos j).le
    have hnn1 : 0 ≤ ∑ j, lam j * φ (eta j * |x.ofLp j - z.ofLp j|) :=
      Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hlam.pos j).le (phi_nonneg_of_nonneg hφ (harg_nn j _))
    have hnn2 : 0 ≤ ∑ j, lam j *
        φ (eta j * |x.ofLp j - y.ofLp j| + eta j * |y.ofLp j - z.ofLp j|) :=
      Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hlam.pos j).le
          (phi_nonneg_of_nonneg hφ (add_nonneg (harg_nn j _) (harg_nn j _)))
    exact (hφ.monotoneOn_invNonneg hnn1 hnn2 hsum_le).trans
      (hφ.invNonneg_sum_add_le hlam.isWeightVec (fun j ↦ harg_nn j _) (fun j ↦ harg_nn j _))
  · constructor
    · intro hs x hx
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hs x hx
      by_cases hne : Nonempty ι
      · have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
        have hr_div : 0 < r / √(Fintype.card ι : ℝ) := by positivity
        let c : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j ↦
          lam j * φ (eta j * (r / √(Fintype.card ι : ℝ)))
        have hc_pos : 0 < c := by
          rw [Finset.lt_inf'_iff]
          intro j _
          have harg : 0 < eta j * (r / √(Fintype.card ι : ℝ)) := mul_pos (heta j) hr_div
          have hφ_pos : 0 < φ (eta j * (r / √(Fintype.card ι : ℝ))) := by
            rw [← hφ.map_zero]
            exact hφ.strictMonoOn le_rfl harg.le harg
          exact mul_pos (hlam.pos j) hφ_pos
        refine ⟨Real.invNonneg φ c, Real.invNonneg_pos_of_pos hφ.bijOn hφ.strictMonoOn hc_pos,
          fun y hy ↦ hball ?_⟩
        rw [Metric.mem_ball, dist_eq_norm]
        rw [weightedPhiDist_apply] at hy
        have hlt_c : ∑ j, lam j * φ (eta j * |x.ofLp j - y.ofLp j|) < c := by
          have hnn : 0 ≤ ∑ j, lam j * φ (eta j * |x.ofLp j - y.ofLp j|) :=
            Finset.sum_nonneg fun j _ ↦
              mul_nonneg (hlam.pos j).le (phi_nonneg_of_nonneg hφ (harg_nn j _))
          have h1 := hφ.strictMonoOn (Real.invNonneg_nonneg hφ.bijOn _)
            (Real.invNonneg_nonneg hφ.bijOn _) hy
          rwa [Real.apply_invNonneg hφ.bijOn hnn, Real.apply_invNonneg hφ.bijOn hc_pos.le] at h1
        have hcoord : ∀ j : ι, |y.ofLp j - x.ofLp j| < r / √(Fintype.card ι : ℝ) := fun j ↦ by
          have hterm : lam j * φ (eta j * |x.ofLp j - y.ofLp j|) ≤
              ∑ k, lam k * φ (eta k * |x.ofLp k - y.ofLp k|) :=
            Finset.single_le_sum
              (f := fun k ↦ lam k * φ (eta k * |x.ofLp k - y.ofLp k|))
              (fun k _ ↦ mul_nonneg (hlam.pos k).le (phi_nonneg_of_nonneg hφ (harg_nn k _)))
              (Finset.mem_univ j)
          have hcj : c ≤ lam j * φ (eta j * (r / √(Fintype.card ι : ℝ))) :=
            Finset.inf'_le _ (Finset.mem_univ j)
          have hlt_φ : φ (eta j * |y.ofLp j - x.ofLp j|) <
              φ (eta j * (r / √(Fintype.card ι : ℝ))) := by
            rw [abs_sub_comm]
            exact lt_of_mul_lt_mul_left (lt_of_le_of_lt hterm (lt_of_lt_of_le hlt_c hcj))
              (hlam.pos j).le
          have hmul_lt : eta j * |y.ofLp j - x.ofLp j| < eta j * (r / √(Fintype.card ι : ℝ)) := by
            by_contra hge
            push Not at hge
            exact not_lt.mpr (hφ.monotoneOn (mul_pos (heta j) hr_div).le (harg_nn j _) hge) hlt_φ
          exact lt_of_mul_lt_mul_left hmul_lt (heta j).le
        have hsq : ‖y - x‖ ^ 2 < r ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ j : ι, ‖(y - x).ofLp j‖ ^ 2
              < ∑ _j : ι, (r / √(Fintype.card ι : ℝ)) ^ 2 := by
                refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ ?_
                have h1 : ‖(y - x).ofLp j‖ = |y.ofLp j - x.ofLp j| := rfl
                rw [h1]
                exact sq_lt_sq' (by linarith [abs_nonneg (y.ofLp j - x.ofLp j), hcoord j])
                  (hcoord j)
            _ = r ^ 2 := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_pow,
                  Real.sq_sqrt hcard.le]
                field_simp [hcard.ne']
        nlinarith [norm_nonneg (y - x)]
      · refine ⟨1, one_pos, fun y _ ↦ ?_⟩
        have hxy : y = x := by ext i; exact (hne ⟨i⟩).elim
        exact hxy ▸ hx
    · intro h
      rw [isOpen_iff_mem_nhds]
      intro x hx
      rcases h x hx with ⟨ε, hε, hball⟩
      have hcont : Continuous (fun y : EuclideanSpace ℝ ι ↦ weightedPhiDist φ lam eta x y) := by
        simp_rw [weightedPhiDist_apply]
        have hsum_cont : Continuous
            (fun y : EuclideanSpace ℝ ι ↦ ∑ j, lam j * φ (eta j * |x.ofLp j - y.ofLp j|)) := by
          refine continuous_finsetSum _ fun j _ ↦ continuous_const.mul ?_
          have hcoord : Continuous (fun y : EuclideanSpace ℝ ι ↦ eta j * |x.ofLp j - y.ofLp j|) :=
            continuous_const.mul ((continuous_const.sub (EuclideanSpace.proj j).continuous).abs)
          exact hφ.continuousOn_Ici.comp_continuous hcoord (fun _ ↦ harg_nn j _)
        exact hφ.continuousOn_invNonneg_Ici.comp_continuous hsum_cont fun y ↦
          Finset.sum_nonneg fun j _ ↦
            mul_nonneg (hlam.pos j).le (phi_nonneg_of_nonneg hφ (harg_nn j _))
      have hopen : IsOpen {y : EuclideanSpace ℝ ι | weightedPhiDist φ lam eta x y < ε} :=
        isOpen_lt hcont continuous_const
      refine Filter.mem_of_superset (hopen.mem_nhds ?_) fun y hy ↦ hball y hy
      simp [weightedPhiDist_apply, hφ.map_zero, hφ.invNonneg_zero, hε]
  · simp only [weightedPhiDist_apply] at hxy
    have hnn : 0 ≤ ∑ j, lam j * φ (eta j * |x.ofLp j - y.ofLp j|) :=
      Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hlam.pos j).le (phi_nonneg_of_nonneg hφ (harg_nn j _))
    have hsum0 : ∑ j, lam j * φ (eta j * |x.ofLp j - y.ofLp j|) = 0 := by
      have h1 := congrArg φ hxy
      rwa [Real.apply_invNonneg hφ.bijOn hnn, hφ.map_zero] at h1
    rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hlam.pos j).le (phi_nonneg_of_nonneg hφ (harg_nn j _))] at hsum0
    ext j
    have hj := (mul_eq_zero.mp (hsum0 j (Finset.mem_univ j))).resolve_left (hlam.pos j).ne'
    have harg0 : eta j * |x.ofLp j - y.ofLp j| = 0 :=
      hφ.strictMonoOn.injOn (harg_nn j _) le_rfl (hj.trans hφ.map_zero.symm)
    exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp harg0).resolve_left (heta j).ne'))

/-- The `dist` of `weightedPhiMetricSpace` is `weightedPhiDist φ lam eta`. -/
@[simp]
theorem weightedPhiMetricSpace_dist_eq {ι : Type*} [Fintype ι] {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) {lam eta : ι → ℝ} (hlam : IsPosWeightVec lam)
    (heta : ∀ i, 0 < eta i) (x y : EuclideanSpace ℝ ι) :
    @dist (EuclideanSpace ℝ ι) (weightedPhiMetricSpace hφ hlam heta).toDist x y =
      weightedPhiDist φ lam eta x y := by
  rfl

/-- `weightedPhiMetricSpace` induces the standard Euclidean topology on `EuclideanSpace ℝ ι`. -/
theorem weightedPhiMetricSpace_toTopologicalSpace {ι : Type*} [Fintype ι] {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) {lam eta : ι → ℝ} (hlam : IsPosWeightVec lam)
    (heta : ∀ i, 0 < eta i) :
    (weightedPhiMetricSpace hφ hlam heta).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (EuclideanSpace ℝ ι)) := by
  rfl

/-- The Borel σ-algebra of `weightedPhiMetricSpace` coincides with the standard one. -/
theorem weightedPhiMetricSpace_borelSpace {ι : Type*} [Fintype ι] {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) {lam eta : ι → ℝ} (hlam : IsPosWeightVec lam)
    (heta : ∀ i, 0 < eta i) :
    @BorelSpace (EuclideanSpace ℝ ι)
      (weightedPhiMetricSpace hφ hlam heta).toUniformSpace.toTopologicalSpace inferInstance := by
  exact inferInstance

/-- `weightedPhiMetricSpace` is Polish. -/
theorem weightedPhiMetricSpace_polishSpace {ι : Type*} [Fintype ι] {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) {lam eta : ι → ℝ} (hlam : IsPosWeightVec lam)
    (heta : ∀ i, 0 < eta i) :
    @PolishSpace (EuclideanSpace ℝ ι)
      (weightedPhiMetricSpace hφ hlam heta).toUniformSpace.toTopologicalSpace := by
  exact inferInstance

/-- `weightedPhiMetricSpace` is second countable. -/
theorem weightedPhiMetricSpace_secondCountableTopology {ι : Type*} [Fintype ι] {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) {lam eta : ι → ℝ} (hlam : IsPosWeightVec lam)
    (heta : ∀ i, 0 < eta i) :
    @SecondCountableTopology (EuclideanSpace ℝ ι)
      (weightedPhiMetricSpace hφ hlam heta).toUniformSpace.toTopologicalSpace := by
  exact inferInstance


/-- Weighted $\varphi$-Wasserstein distance
$W_\varphi^{\boldsymbol{\lambda}, \boldsymbol{\eta}}$ on `EuclideanSpace ℝ ι`. -/
def weightedPhiWassersteinDist {ι : Type*} [Fintype ι] {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) {lam eta : ι → ℝ} (hlam : IsPosWeightVec lam)
    (heta : ∀ i, 0 < eta i) (μ₀ μ₁ : Measure (EuclideanSpace ℝ ι)) : ℝ :=
  @phiWassersteinDist (EuclideanSpace ℝ ι) _
    (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace φ μ₀ μ₁

theorem weightedPhiWassersteinDist_def {ι : Type*} [Fintype ι] {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) {lam eta : ι → ℝ} (hlam : IsPosWeightVec lam)
    (heta : ∀ i, 0 < eta i) (μ₀ μ₁ : Measure (EuclideanSpace ℝ ι)) :
    weightedPhiWassersteinDist hφ hlam heta μ₀ μ₁ =
      @phiWassersteinDist (EuclideanSpace ℝ ι) _
        (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace φ μ₀ μ₁ := by
  rfl

/-- Weighted $\varphi$-admissible mixture distance
$\mathrm{MW}_{\mathcal{A}, \varphi}^{\boldsymbol{\lambda}, \boldsymbol{\eta}}$ on
`EuclideanSpace ℝ ι`. -/
def weightedPhiAdmissibleMixtureDist {ι : Type*} [Fintype ι] {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) {lam eta : ι → ℝ} (hlam : IsPosWeightVec lam)
    (heta : ∀ i, 0 < eta i) (A : Set (Measure (EuclideanSpace ℝ ι)))
    (ν₀ ν₁ : Measure (EuclideanSpace ℝ ι)) : ℝ :=
  @admissibleMixtureDist (EuclideanSpace ℝ ι) _
    (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace A φ ν₀ ν₁

theorem weightedPhiAdmissibleMixtureDist_def {ι : Type*} [Fintype ι] {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) {lam eta : ι → ℝ} (hlam : IsPosWeightVec lam)
    (heta : ∀ i, 0 < eta i) (A : Set (Measure (EuclideanSpace ℝ ι)))
    (ν₀ ν₁ : Measure (EuclideanSpace ℝ ι)) :
    weightedPhiAdmissibleMixtureDist hφ hlam heta A ν₀ ν₁ =
      @admissibleMixtureDist (EuclideanSpace ℝ ι) _
        (weightedPhiMetricSpace hφ hlam heta).toPseudoEMetricSpace A φ ν₀ ν₁ := by
  rfl

/-- Countable weighted $\varphi$-product extended distance on `∀ n : ℕ, X n`:
`φ⁻¹(∑' n, lam n * φ(edist (x n) (y n)))`. -/
def countableProductPhiEDist {X : ℕ → Type*} [∀ n, PseudoEMetricSpace (X n)]
    (φ : ℝ → ℝ) (lam : ℕ → ℝ) (x y : ∀ n, X n) : ℝ≥0∞ :=
  Real.invENNReal φ (∑' n : ℕ, ENNReal.ofReal (lam n) * Real.applyENNReal φ (edist (x n) (y n)))

theorem countableProductPhiEDist_def {X : ℕ → Type*} [∀ n, PseudoEMetricSpace (X n)]
    (φ : ℝ → ℝ) (lam : ℕ → ℝ) :
    countableProductPhiEDist φ lam = fun x y : ∀ n, X n ↦
      Real.invENNReal φ
        (∑' n : ℕ, ENNReal.ofReal (lam n) * Real.applyENNReal φ (edist (x n) (y n))) := by
  rfl

@[simp, grind =]
theorem countableProductPhiEDist_apply {X : ℕ → Type*} [∀ n, PseudoEMetricSpace (X n)]
    (φ : ℝ → ℝ) (lam : ℕ → ℝ) (x y : ∀ n, X n) :
    countableProductPhiEDist φ lam x y =
      Real.invENNReal φ
        (∑' n : ℕ, ENNReal.ofReal (lam n) * Real.applyENNReal φ (edist (x n) (y n))) := by
  rfl

/-- **Countable product extended metric** (`ex_article_my.tex`, lines 1062–1070, `n = +∞`):
for `φ ∈ MI` and strictly positive summable probability weights `lam : ℕ → ℝ`,
`countableProductPhiEDist φ lam` defines an `EMetricSpace` on `∀ n : ℕ, X n` unconditionally. -/
@[instance_reducible]
def countableProductPhiEMetric {X : ℕ → Type*} [∀ n, EMetricSpace (X n)]
    {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ) {lam : ℕ → ℝ}
    (hlam_pos : ∀ n, 0 < lam n) (hlam_sum : HasSum lam 1) : EMetricSpace (∀ n, X n) := by
  let ν : Measure ℕ := Measure.sum fun n ↦ ENNReal.ofReal (lam n) • Measure.dirac n
  have _ : IsProbabilityMeasure ν := ⟨by
    simp only [ν, Measure.sum_apply _ MeasurableSet.univ, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ (hlam_pos n).le) hlam_sum.summable,
      hlam_sum.tsum_eq, ENNReal.ofReal_one]⟩
  have hlint : ∀ f : ℕ → ℝ≥0∞, ∫⁻ n, f n ∂ν = ∑' n, ENNReal.ofReal (lam n) * f n := fun f ↦ by
    simp only [ν, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  exact
    { edist := countableProductPhiEDist φ lam
      edist_self := fun x ↦ by
        simp [countableProductPhiEDist_apply, Real.applyENNReal_zero hφ.bijOn hφ.strictMonoOn,
          Real.invENNReal_zero hφ.bijOn hφ.strictMonoOn]
      edist_comm := fun x y ↦ by simp only [countableProductPhiEDist_apply, edist_comm]
      edist_triangle := fun x y z ↦ by
        simp only [countableProductPhiEDist_apply]
        have hmono : ∑' n, ENNReal.ofReal (lam n) * Real.applyENNReal φ (edist (x n) (z n)) ≤
            ∑' n, ENNReal.ofReal (lam n) *
              Real.applyENNReal φ (edist (x n) (y n) + edist (y n) (z n)) :=
          tsum_le_tsum fun n ↦ mul_le_mul_of_nonneg_left
            (Real.monotone_applyENNReal hφ.strictMonoOn (edist_triangle _ _ _)) zero_le
        refine (Real.monotone_invENNReal hφ.bijOn hφ.strictMonoOn hmono).trans ?_
        have hmink := hφ.invENNReal_lintegral_add_le (μ := ν)
          (f₀ := fun n ↦ edist (x n) (y n)) (f₁ := fun n ↦ edist (y n) (z n))
          (Measurable.aemeasurable (measurable_of_countable _))
          (Measurable.aemeasurable (measurable_of_countable _))
        simpa only [hlint] using hmink
      eq_of_edist_eq_zero := fun {x y} hed ↦ by
        rw [countableProductPhiEDist_apply] at hed
        have hsum0 :
            ∑' n, ENNReal.ofReal (lam n) * Real.applyENNReal φ (edist (x n) (y n)) = 0 := by
          have h1 := congrArg (Real.applyENNReal φ) hed
          rwa [applyENNReal_invENNReal hφ,
            Real.applyENNReal_zero hφ.bijOn hφ.strictMonoOn] at h1
        rw [tsum_eq_zero_iff] at hsum0
        funext n
        have hterm := (mul_eq_zero.mp (hsum0 n)).resolve_left
          (ENNReal.ofReal_pos.mpr (hlam_pos n)).ne'
        have hed0 : edist (x n) (y n) = 0 := by
          have h2 := congrArg (Real.invENNReal φ) hterm
          rwa [show Real.invENNReal φ (Real.applyENNReal φ (edist (x n) (y n))) = edist (x n) (y n)
            from by
              by_cases ht : edist (x n) (y n) = ⊤
              · simp [ht]
              · rw [← ENNReal.ofReal_toReal ht,
                  Real.applyENNReal_ofReal φ ENNReal.toReal_nonneg,
                  Real.invENNReal_ofReal φ (phi_nonneg_of_nonneg hφ ENNReal.toReal_nonneg),
                  Real.invNonneg_apply_self hφ.bijOn hφ.strictMonoOn ENNReal.toReal_nonneg],
            Real.invENNReal_zero hφ.bijOn hφ.strictMonoOn] at h2
        exact eq_of_edist_eq_zero hed0 }

/-- Evaluation of `edist` in `countableProductPhiEMetric`. -/
@[simp]
theorem countableProductPhiEMetric_edist_eq {X : ℕ → Type*} [∀ n, EMetricSpace (X n)]
    {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ) {lam : ℕ → ℝ}
    (hlam_pos : ∀ n, 0 < lam n) (hlam_sum : HasSum lam 1) (x y : ∀ n, X n) :
    @EDist.edist (∀ n, X n) (countableProductPhiEMetric hφ hlam_pos hlam_sum).toEDist x y =
      countableProductPhiEDist φ lam x y := by
  rfl

/-- **Countable product finite metric under uniform coordinate bound**: when `dist (x n) (y n) ≤ M`
uniformly across coordinates `n : ℕ`, `countableProductPhiEMetric` is finite everywhere and yields
a genuine `MetricSpace (∀ n, X n)`. -/
@[instance_reducible]
def countableProductPhiMetric {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ) {lam : ℕ → ℝ}
    (hlam_pos : ∀ n, 0 < lam n) (hlam_sum : HasSum lam 1) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ (n : ℕ) (a b : X n), dist a b ≤ M) : MetricSpace (∀ n, X n) :=
  @EMetricSpace.toMetricSpace (∀ n, X n)
    (countableProductPhiEMetric hφ hlam_pos hlam_sum) fun x y ↦ by
      rw [countableProductPhiEMetric_edist_eq, countableProductPhiEDist_apply,
        ← lt_top_iff_ne_top, invENNReal_lt_top_iff]
      have hle : ∑' n, ENNReal.ofReal (lam n) * Real.applyENNReal φ (edist (x n) (y n)) ≤
          ENNReal.ofReal (φ M) := by
        calc ∑' n, ENNReal.ofReal (lam n) * Real.applyENNReal φ (edist (x n) (y n))
            ≤ ∑' n, ENNReal.ofReal (lam n) * ENNReal.ofReal (φ M) := by
              refine tsum_le_tsum fun n ↦ mul_le_mul_of_nonneg_left ?_ zero_le
              rw [edist_dist, Real.applyENNReal_ofReal φ dist_nonneg]
              exact ENNReal.ofReal_le_ofReal (hφ.monotoneOn dist_nonneg hM (hbd n _ _))
          _ = (∑' n, ENNReal.ofReal (lam n)) * ENNReal.ofReal (φ M) := ENNReal.tsum_mul_right
          _ = ENNReal.ofReal (φ M) := by
              rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ (hlam_pos n).le) hlam_sum.summable,
                hlam_sum.tsum_eq, ENNReal.ofReal_one, one_mul]
      exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

end ProductMetrics

end Papers.arxiv_2606_26482

end
