module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zavier Li, "Optimization Geometrodynamics:
   Variational Reduction and Interaction Curvature", arXiv:2607.06723,
   https://arxiv.org/abs/2607.06723. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.HessianComparison
public import Mathlib.Analysis.Convex.Strong
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean

import PaperLib.Geometry.Riemannian.SecondVariation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# Canonical Strongly-Convex Fiber Optimization Engine

This module formalizes Section 6.0 (Theorem 6, ) and its proof
in Appendix F.1 of *Optimization Geometrodynamics: Variational Reduction and Interaction Curvature*
(`arXiv:2607.06723`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
proving first-return sublevel invariance, global linear value/distance/gradient convergence rates,
sharp posterior distance and gap certificates, and the Euclidean-line sharpness witness.

## Main declarations

* `Papers.arxiv_2607_06723.firstReturnOneDimDescent`: 1D first-return sublevel Taylor descent
  principle reusable across abstract Riemannian fibers and concrete exact/inexact SPD action
  fibers.
* `Papers.arxiv_2607_06723.canonicalFiberSeq`,
  `Papers.arxiv_2607_06723.canonicalFiberEngine`,
  `Papers.arxiv_2607_06723.euclideanLine_sharpness_witness`: Theorem 6 canonical strongly-convex
  fiber engine and sharpness witness on the Euclidean line.

## Source correspondence

* `sections/05_certified_solver.tex` &
  `appendix/f_solver_recovery_proofs.tex`:
  : `firstReturnOneDimDescent`, `canonicalFiberSeq`,
  `canonicalFiberEngine`, `euclideanLine_sharpness_witness`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Metric Set Topology
open TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2607_06723

/-! ### Reusable 1D first-return sublevel descent principle -/

private lemma hasDerivAt_half_mul_sq (c s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (c / 2) * u ^ 2) (c * s) s := by
  convert (hasDerivAt_pow 2 s).const_mul (c / 2) using 1
  norm_num
  ring

/-- **1D first-return sublevel Taylor descent.** Suppose $\varphi : \mathbb{R} \to \mathbb{R}$ is
$C^2$ with $\varphi(0) \le B_0$, $\varphi'(0) \le -\alpha g^2$ ($\alpha > 0$, $g \ge 0$),
$g = 0 \implies \varphi(t) = \varphi(0)$ on $[0, \eta]$, and whenever $\varphi(u) \le B_0$ we have
$\varphi''(u) \le M g^2$ ($M > 0$) on $[0, \eta]$. If $0 \le \eta$ and $M \eta \le \alpha$, then
the entire segment $[0, \eta]$ stays in $\{t \mid \varphi(t) \le \varphi(0)\} \subseteq
\{t \mid \varphi(t) \le B_0\}$ and
$\varphi(\eta) \le \varphi(0) - \alpha g^2 \eta + \frac{1}{2} M g^2 \eta^2$. -/
theorem firstReturnOneDimDescent {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {B₀ α M g η : ℝ}
    (hB₀ : φ 0 ≤ B₀) (hα : 0 < α) (hM : 0 < M) (hg : 0 ≤ g) (hη0 : 0 ≤ η)
    (hη_le : M * η ≤ α) (hg_zero : g = 0 → ∀ t ∈ Icc (0 : ℝ) η, φ t = φ 0)
    (hd0 : deriv φ 0 ≤ -α * g ^ 2)
    (hd2 : ∀ u ∈ Icc (0 : ℝ) η, φ u ≤ B₀ → deriv (deriv φ) u ≤ M * g ^ 2) :
    (∀ t ∈ Icc (0 : ℝ) η, φ t ≤ φ 0) ∧
      φ η ≤ φ 0 - α * g ^ 2 * η + (M * g ^ 2 / 2) * η ^ 2 := by
  rcases eq_or_lt_of_le hg with rfl | hg_pos
  · refine ⟨fun t ht ↦ (hg_zero rfl t ht).le, ?_⟩
    rw [hg_zero rfl η ⟨hη0, le_rfl⟩]
    norm_num
  rcases eq_or_lt_of_le hη0 with rfl | hη_pos
  · refine ⟨fun t ht ↦ ?_, by norm_num⟩
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    rw [ht0]
  have hφ1 : ContDiff ℝ 1 (deriv φ) :=
    (by simpa only [one_add_one_eq_two] using hφ : ContDiff ℝ (1 + 1) φ).deriv'
  have htaylor {T : ℝ} (hT0 : 0 ≤ T) (hTη : T ≤ η) (hT_sub : ∀ u ∈ Icc (0 : ℝ) T, φ u ≤ B₀) :
      φ T ≤ φ 0 - α * g ^ 2 * T + (M * g ^ 2 / 2) * T ^ 2 := by
    have hd1_le (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
        deriv φ s ≤ -α * g ^ 2 + M * g ^ 2 * s := by
      have hint_bound : (∫ u in (0 : ℝ)..s, deriv (deriv φ) u) ≤
          ∫ _ in (0 : ℝ)..s, M * g ^ 2 := by
        refine intervalIntegral.integral_mono_on hs.1
          (hφ1.continuous_deriv_one.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) fun u hu ↦ ?_
        exact hd2 u ⟨hu.1, hu.2.trans (hs.2.trans hTη)⟩ (hT_sub u ⟨hu.1, hu.2.trans hs.2⟩)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
          (fun u _ ↦ (hφ.differentiable_deriv_two u).hasDerivAt)
          (hφ1.continuous_deriv_one.intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_bound
      linarith
    have hquad_deriv (s : ℝ) : HasDerivAt
        (fun u : ℝ ↦ -α * g ^ 2 * u + (M * g ^ 2 / 2) * u ^ 2)
        (-α * g ^ 2 + M * g ^ 2 * s) s := by
      have hlin : HasDerivAt (fun u : ℝ ↦ -α * g ^ 2 * u) (-α * g ^ 2) s := by
        convert (hasDerivAt_id s).const_mul (-α * g ^ 2) using 1 <;> simp
      exact hlin.add (hasDerivAt_half_mul_sq (M * g ^ 2) s)
    have hint2 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hT0
      ((hφ.continuous_deriv (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).intervalIntegrable (0 : ℝ) T)
      (Continuous.intervalIntegrable (by fun_prop) (0 : ℝ) T) hd1_le
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T)
          (fun s _ ↦ ((hφ.differentiable two_ne_zero) s).hasDerivAt)
          ((hφ.continuous_deriv (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).intervalIntegrable _ _),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T)
          (fun s _ ↦ hquad_deriv s)
          (Continuous.intervalIntegrable (by fun_prop) (0 : ℝ) T)] at hint2
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      sub_zero] at hint2
    linarith
  have hsub_all : ∀ t ∈ Icc (0 : ℝ) η, φ t ≤ φ 0 := by
    by_contra! hnot
    obtain ⟨t₁, ht₁_mem, ht₁_gt⟩ := hnot
    let E_set : Set ℝ := {t ∈ Icc (0 : ℝ) η | φ 0 < φ t}
    have hE_ne : E_set.Nonempty := ⟨t₁, ht₁_mem, ht₁_gt⟩
    have hE_bdd : BddBelow E_set := ⟨0, fun _ ht ↦ ht.1.1⟩
    set t_star : ℝ := sInf E_set
    have ht_star_nonneg : 0 ≤ t_star := le_csInf hE_ne fun _ ht ↦ ht.1.1
    have ht_star_le : t_star ≤ η := (csInf_le hE_bdd ⟨ht₁_mem, ht₁_gt⟩).trans ht₁_mem.2
    have ht_star_ge : φ 0 ≤ φ t_star := by
      by_contra! hlt
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp
        hφ.continuous.continuousAt (φ 0 - φ t_star) (sub_pos.mpr hlt)
      obtain ⟨t', ht'_mem, ht'_lt⟩ := exists_lt_of_csInf_lt hE_ne
        (lt_add_of_pos_right t_star hδ_pos)
      have hφ_close := hδ_ball (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hE_bdd ht'_mem))]
        linarith)
      rw [Real.dist_eq] at hφ_close
      linarith [(abs_lt.mp hφ_close).2, ht'_mem.2]
    have ht_star_pos : 0 < t_star := by
      have hsl := hasDerivAt_iff_tendsto_slope_zero.mp
        ((hφ.differentiable two_ne_zero) 0).hasDerivAt
      have hd0_neg : deriv φ 0 < 0 :=
        lt_of_le_of_lt hd0 (by nlinarith [mul_pos hα (sq_pos_of_pos hg_pos)])
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.nhdsWithin_basis_ball.mem_iff.mp
        (hsl (Iio_mem_nhds hd0_neg))
      refine (lt_min (half_pos hδ_pos) hη_pos).trans_le (le_csInf hE_ne fun t ht ↦ ?_)
      by_contra! hlt_c
      have ht_pos : 0 < t := lt_of_le_of_ne ht.1.1 fun h0 ↦ by subst h0; exact lt_irrefl _ ht.2
      have hsl_neg : t⁻¹ • (φ (0 + t) - φ 0) < 0 := hδ_ball ⟨by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        linarith [min_le_left (δ / 2) η], ht_pos.ne'⟩
      rw [zero_add, smul_eq_mul, ← div_eq_inv_mul, div_lt_iff₀ ht_pos, zero_mul, sub_lt_zero]
        at hsl_neg
      linarith [ht.2]
    have h_sub_t_star : ∀ u ∈ Icc (0 : ℝ) t_star, φ u ≤ B₀ := by
      intro u hu
      rcases eq_or_lt_of_le hu.2 with rfl | hu_lt
      · have hseq_tendsto : Tendsto (fun n : ℕ ↦ t_star * (1 - (1 : ℝ) / ((n : ℝ) + (2 : ℝ))))
            atTop (𝓝 t_star) := by
          have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + (2 : ℝ))) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using (tendsto_const_nhds (x := t_star)).mul
            ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv)
        refine (le_of_tendsto (hφ.continuous.continuousAt.tendsto.comp hseq_tendsto)
          (Eventually.of_forall fun n ↦ ?_)).trans hB₀
        have hfac_pos : 0 < 1 - (1 : ℝ) / ((n : ℝ) + (2 : ℝ)) := by
          rw [sub_pos, div_lt_one (by positivity)]
          linarith
        have hfac_lt : 1 - (1 : ℝ) / ((n : ℝ) + (2 : ℝ)) < 1 := by
          rw [sub_lt_self_iff]
          positivity
        by_contra! hgt
        exact not_lt_of_ge (csInf_le hE_bdd ⟨⟨mul_nonneg ht_star_nonneg hfac_pos.le,
          (mul_le_of_le_one_right ht_star_nonneg hfac_lt.le).trans ht_star_le⟩, hgt⟩)
          (mul_lt_of_lt_one_right ht_star_pos hfac_lt)
      · by_contra! hgt
        exact not_lt_of_ge
          (csInf_le hE_bdd ⟨⟨hu.1, hu_lt.le.trans ht_star_le⟩, by linarith⟩) hu_lt
    have htay := htaylor ht_star_nonneg ht_star_le h_sub_t_star
    have h1 : M * t_star ≤ α :=
      (mul_le_mul_of_nonneg_left ht_star_le hM.le).trans hη_le
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ g ^ 2 * t_star / 2)
    have h3 : 0 < α * (g ^ 2 * t_star / 2) := by positivity
    linarith
  exact ⟨hsub_all, htaylor hη0 le_rfl fun u hu ↦ (hsub_all u hu).trans hB₀⟩

/-! ### Canonical Strongly-Convex Fiber Optimization Engine (Theorem 6) -/

section CanonicalFiberEngine

private lemma sq_le_mul_pow_imp_le_sqrt_rpow {a b q : ℝ} {k : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) (h : a ^ 2 ≤ b * q ^ k) :
    a ≤ Real.sqrt b * q ^ ((k : ℝ) / 2) := by
  have hsqrt := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq ha, Real.sqrt_mul hb, Real.sqrt_eq_rpow (q ^ k),
    ← Real.rpow_natCast, ← Real.rpow_mul hq] at hsqrt
  simpa [div_eq_mul_inv] using hsqrt

section FiberManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (C : Type*) [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
  [RiemannianBundle (fun x : C ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : C ↦ TangentSpace I x)]

/-- The Riemannian gradient-descent sequence on a geodesically complete manifold `C` with step
size `L₀⁻¹`, defined by $x_{k+1} = \mathrm{Exp}_{x_k}(-L_0^{-1}\mathrm{grad} F(x_k))$
(eq. ). -/
def canonicalFiberSeq (F : C → ℝ) (L₀ : ℝ) (x₀ : C) : ℕ → C
  | 0 => x₀
  | k + 1 =>
    let xk := canonicalFiberSeq F L₀ x₀ k
    riemannianExp I C xk (-L₀⁻¹ • mgradient I F xk)

@[simp]
theorem canonicalFiberSeq_zero (F : C → ℝ) (L₀ : ℝ) (x₀ : C) :
    canonicalFiberSeq I C F L₀ x₀ 0 = x₀ := by
  rfl

@[simp]
theorem canonicalFiberSeq_succ (F : C → ℝ) (L₀ : ℝ) (x₀ : C) (k : ℕ) :
    canonicalFiberSeq I C F L₀ x₀ (k + 1) = riemannianExp I C (canonicalFiberSeq I C F L₀ x₀ k)
        (-L₀⁻¹ • mgradient I F (canonicalFiberSeq I C F L₀ x₀ k)) := by
  rfl

end FiberManifold

section FiberProofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {C : Type*} [MetricSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
  [RiemannianBundle (fun x : C ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : C ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ C]
  [RiemannianBundle (fun x : C ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : C ↦ TangentSpace I x)] in
private lemma cast_tangentSpace_heq {p q : C} (h : q = p) (v : TangentSpace I q) :
    HEq (h ▸ v : TangentSpace I p) v := by
  subst h
  rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ C]
  [RiemannianBundle (fun x : C ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : C ↦ TangentSpace I x)] in
private lemma mvfderiv_cast (F : C → ℝ) {q p : C} (hq : q = p) (v : TangentSpace I q) :
    mvfderiv I F q v = mvfderiv I F p (hq ▸ v) := by
  subst hq
  rfl

omit [I.Boundaryless] in
private lemma contDiff_two_comp_geodesic {f : C → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) {γ : ℝ → C}
    (hγ : IsGeodesicCurveOn I γ Set.univ) : ContDiff ℝ 2 (f ∘ γ) := by
  rw [← contMDiff_iff_contDiff]
  exact hf.comp fun _ ↦ (hγ.contMDiffOn.contMDiffAt Filter.univ_mem).of_le (by simp)

private lemma maximalGeodesic_smul_props (hExpNorm : ∀ p : C, IsNormalDomain I C p Set.univ)
    (p : C) (w : TangentSpace I p) :
    let γ : ℝ → C := fun t ↦ riemannianExp I C p (t • w)
    IsGeodesicCurveOn I γ Set.univ ∧ (∀ t : ℝ, ‖curveVelocity I γ t‖ = ‖w‖) ∧
      (∀ (h0 : γ 0 = p), (h0 ▸ curveVelocity I γ 0 : TangentSpace I p) = w) := by
  intro γ
  have hγ_eq : γ = maximalGeodesic I C p w := funext fun t ↦ riemannianExp_smul p w t
  have hint : geodesicInterval I C p w = Set.univ := by
    rw [geodesicInterval_eq_preimage_expDomain,
      Set.univ_subset_iff.mp (hExpNorm p).subset_expDomain, preimage_univ]
  have hfrom : IsGeodesicCurveOnFrom I γ Set.univ p w := by
    rw [hγ_eq, ← hint]
    exact isGeodesicCurveOnFrom_maximalGeodesic p w
  refine ⟨hfrom.isGeodesicCurveOn, fun t ↦ ?_, fun h0 ↦ ?_⟩
  · rw [hγ_eq, ← curveVelocityWithin_univ, ← hint]
    exact norm_curveVelocityWithin_maximalGeodesic (hint ▸ Set.mem_univ t)
  · have hvel := hfrom.velocity_heq
    rw [curveVelocityWithin_univ] at hvel
    exact eq_of_heq ((cast_tangentSpace_heq h0 _).trans hvel)

private lemma hasDerivAt_deriv_comp_riemannianExp_smul
    (hExpNorm : ∀ p : C, IsNormalDomain I C p Set.univ) {f : C → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (p : C) (w : TangentSpace I p) (t : ℝ) :
    let γ : ℝ → C := fun s ↦ riemannianExp I C p (s • w)
    HasDerivAt (deriv (f ∘ γ))
      (hessian I f (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) t := by
  intro γ
  obtain ⟨hγ_geo, _, _⟩ := maximalGeodesic_smul_props hExpNorm p w
  have hcomp_c2 := contDiff_two_comp_geodesic hf hγ_geo
  let γ_t : ℝ → C := γ ∘ fun s : ℝ ↦ 1 * s + t
  have hγ_t0 : γ_t 0 = γ t := by simp [γ_t]
  have hd2 := hasDerivAt_deriv_comp_geodesicOn_eq_hessian (hf.contMDiffAt (x := γ t))
    Filter.univ_mem (hγ_geo.comp_affine 1 t uniqueDiffOn_univ (mapsTo_univ _ _)) hγ_t0
  have hderiv_shift : deriv (deriv (f ∘ γ_t)) 0 = deriv (deriv (f ∘ γ)) t := by
    rw [show deriv (f ∘ γ_t) = fun s ↦ deriv (f ∘ γ) (1 * s + t) from funext fun s ↦ by
      simpa [γ_t, Function.comp_def] using (((hcomp_c2.differentiable two_ne_zero)
        (1 * s + t)).hasDerivAt.comp s (((hasDerivAt_id s).const_mul 1).add_const t)).deriv]
    simpa [Function.comp_def] using (((hcomp_c2.differentiable_deriv_two)
      (1 * (0 : ℝ) + t)).hasDerivAt.comp (0 : ℝ)
      (((hasDerivAt_id (0 : ℝ)).const_mul 1).add_const t)).deriv
  have haff : HasDerivAt (fun s : ℝ ↦ 1 * s + t) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 1).add_const t
  have hvel_shift : (hγ_t0 ▸ curveVelocity I γ_t 0 : TangentSpace I (γ t)) =
      curveVelocity I γ t := by
    have hvel := curveVelocity_comp haff
      ((hγ_geo.contMDiffOn.contMDiffAt Filter.univ_mem).mdifferentiableAt two_ne_zero)
    rw [one_smul, one_mul, zero_add] at hvel
    exact eq_of_heq ((cast_tangentSpace_heq hγ_t0 _).trans (heq_of_eq hvel))
  have hd2_self := ((hcomp_c2.differentiable_deriv_two) t).hasDerivAt
  rwa [← hderiv_shift, hd2.deriv, hvel_shift] at hd2_self

private lemma fiber_curve_deriv_props (hExpNorm : ∀ p : C, IsNormalDomain I C p Set.univ)
    {F : C → ℝ} (hF : ContMDiff I 𝓘(ℝ) 2 F) (p : C) (w : TangentSpace I p) :
    let φ : ℝ → ℝ := fun t ↦ F (riemannianExp I C p (t • w))
    ContDiff ℝ 2 φ ∧ deriv φ 0 = inner ℝ (mgradient I F p) w ∧ ∀ t : ℝ, HasDerivAt (deriv φ)
      (hessian I F (riemannianExp I C p (t • w))
        (curveVelocity I (fun s ↦ riemannianExp I C p (s • w)) t)
        (curveVelocity I (fun s ↦ riemannianExp I C p (s • w)) t)) t ∧
      ‖curveVelocity I (fun s ↦ riemannianExp I C p (s • w)) t‖ = ‖w‖ := by
  intro φ
  let γ : ℝ → C := fun t ↦ riemannianExp I C p (t • w)
  obtain ⟨hγ_geo, hγ_vel, hγ_vel0⟩ := maximalGeodesic_smul_props hExpNorm p w
  have hd0 : deriv φ 0 = inner ℝ (mgradient I F p) w := by
    have hγ0 : γ 0 = p := by simp [γ]
    have hmf := (hasDerivAt_comp_curve ((hF.contMDiffAt (x := γ 0)).mdifferentiableAt two_ne_zero)
      (hasMFDerivAt_curveVelocity ((hγ_geo.contMDiffOn.contMDiffAt
        Filter.univ_mem).mdifferentiableAt two_ne_zero))).deriv.symm
    rw [show φ = F ∘ γ from rfl, ← hmf, mvfderiv_cast F hγ0, hγ_vel0 hγ0, ← inner_mgradient]
  exact ⟨contDiff_two_comp_geodesic hF hγ_geo, hd0, fun t ↦
    ⟨hasDerivAt_deriv_comp_riemannianExp_smul hExpNorm hF p w t, hγ_vel t⟩⟩

private lemma fiber_descent_step (hExpNorm : ∀ p : C, IsNormalDomain I C p Set.univ)
    {F : C → ℝ} (hF : ContMDiff I 𝓘(ℝ) 2 F) {L₀ : ℝ} (hL₀ : 0 < L₀) (x₀ p : C)
    (hSmooth : ∀ x : C, F x ≤ F x₀ → ∀ v : TangentSpace I x, hessian I F x v v ≤ L₀ * ‖v‖ ^ 2)
    (hp : F p ≤ F x₀) :
    (∀ t ∈ Icc (0 : ℝ) L₀⁻¹, F (riemannianExp I C p (-t • mgradient I F p)) ≤ F p) ∧
      F (riemannianExp I C p (-L₀⁻¹ • mgradient I F p)) ≤
        F p - ‖mgradient I F p‖ ^ 2 / (2 * L₀) := by
  let w : TangentSpace I p := -mgradient I F p
  let g : ℝ := ‖mgradient I F p‖
  let φ : ℝ → ℝ := fun t ↦ F (riemannianExp I C p (t • w))
  have hφ_eq (t : ℝ) : F (riemannianExp I C p (-t • mgradient I F p)) = φ t := by
    dsimp [φ, w]
    rw [neg_smul, smul_neg]
  obtain ⟨hφ_c2, hd0, hd2_all⟩ := fiber_curve_deriv_props hExpNorm hF p w
  have hφ0 : φ 0 = F p := by simp [φ]
  have hd0_val : deriv φ 0 = -g ^ 2 := by
    rw [hd0]
    dsimp [w, g]
    rw [inner_neg_right, real_inner_self_eq_norm_sq]
  have hdesc := firstReturnOneDimDescent (φ := φ) hφ_c2 (B₀ := F x₀) (α := 1) (M := L₀) (g := g)
    (η := L₀⁻¹) (by rw [hφ0]; exact hp) zero_lt_one hL₀ (norm_nonneg _) (inv_pos.mpr hL₀).le
    (mul_inv_cancel₀ hL₀.ne').le
    (fun hg0 t _ ↦ by
      have hw0 : w = 0 := by dsimp [w]; rw [neg_eq_zero, ← norm_eq_zero]; exact hg0
      dsimp only [φ]; rw [hw0, smul_zero, zero_smul])
    (by linarith [hd0_val])
    (fun u _ hu_sub ↦ by
      rw [(hd2_all u).1.deriv]
      have hs_u := hSmooth _ hu_sub (curveVelocity I (fun r ↦ riemannianExp I C p (r • w)) u)
      rwa [(hd2_all u).2, norm_neg] at hs_u)
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · rw [hφ_eq, ← hφ0]
    exact hdesc.1 t ht
  · rw [hφ_eq L₀⁻¹]
    have htay := hdesc.2
    rw [show φ 0 - 1 * g ^ 2 * L₀⁻¹ + (L₀ * g ^ 2 / 2) * (L₀⁻¹) ^ 2 =
        F p - ‖mgradient I F p‖ ^ 2 / (2 * L₀) by
      rw [hφ0]; dsimp [g]; field_simp [hL₀.ne']; ring] at htay
    exact htay

/-- **Theorem 6.** On a geodesically complete
finite-dimensional Riemannian manifold `C` (such as a closed geodesically convex totally geodesic
submanifold of a Hadamard manifold), let `F : C → ℝ` be `C²` and `μ`-strongly geodesically convex
(`0 < μ`) with `hessian I F x v v ≤ L₀ * ‖v‖ ^ 2` (`μ ≤ L₀`) on `{x | F x ≤ F x₀}`. Then:
1. `F` has a unique global minimizer `x_star`;
2. Every complete negative-gradient geodesic segment stays in the current sublevel set
   `{x | F x ≤ F (x k)}` and satisfies the descent inequality
   `F x_{k+1} ≤ F x_k - ‖mgradient I F x_k‖ ^ 2 / (2 * L₀)`;
3. With contraction factor `q = 1 - μ / L₀`, objective gap, distance, and gradient norm decay at
   the linear rates `q ^ k` and `q ^ (k / 2 : ℝ)`;
4. At every `x : C`, the sharp posterior certificates `dist x x_star ≤ ‖mgradient I F x‖ / μ` and
   `0 ≤ F x - F x_star ≤ ‖mgradient I F x‖ ^ 2 / (2 * μ)` hold. -/
theorem canonicalFiberEngine [IsRiemannianManifold I C] [CompleteSpace C]
    (hExpNorm : ∀ p : C, IsNormalDomain I C p Set.univ) {F : C → ℝ} (hF : ContMDiff I 𝓘(ℝ) 2 F)
    {μ L₀ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L₀) (x₀ : C)
    (hConvex : ∀ (x : C) (w : TangentSpace I x),
      StrongConvexOn Set.univ (μ * ‖w‖ ^ 2) (fun t : ℝ ↦ F (riemannianExp I C x (t • w))))
    (hSmooth : ∀ x : C, F x ≤ F x₀ → ∀ v : TangentSpace I x, hessian I F x v v ≤ L₀ * ‖v‖ ^ 2) :
    let x := canonicalFiberSeq I C F L₀ x₀
    let q : ℝ := 1 - μ / L₀
    ∃ x_star : C, (∀ y : C, F x_star ≤ F y) ∧ (∀ y : C, F y ≤ F x_star → y = x_star) ∧
      (∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) L₀⁻¹,
        F (riemannianExp I C (x k) (-t • mgradient I F (x k))) ≤ F (x k)) ∧
      (∀ k : ℕ, F (x (k + 1)) ≤ F (x k) - ‖mgradient I F (x k)‖ ^ 2 / (2 * L₀)) ∧
      (∀ k : ℕ, F (x k) - F x_star ≤ q ^ k * (F x₀ - F x_star)) ∧
      (∀ k : ℕ, dist (x k) x_star ≤
        Real.sqrt (2 * (F x₀ - F x_star) / μ) * q ^ ((k : ℝ) / 2)) ∧
      (∀ k : ℕ, ‖mgradient I F (x k)‖ ≤
        Real.sqrt (2 * L₀ * (F x₀ - F x_star)) * q ^ ((k : ℝ) / 2)) ∧
      (∀ z : C, dist z x_star ≤ ‖mgradient I F z‖ / μ) ∧
      (∀ z : C, 0 ≤ F z - F x_star ∧ F z - F x_star ≤ ‖mgradient I F z‖ ^ 2 / (2 * μ)) := by
  intro x q
  have hL₀ := lt_of_lt_of_le hμ hμL
  have hq_nonneg : 0 ≤ q := by dsimp [q]; rw [sub_nonneg, div_le_one hL₀]; exact hμL
  have hFirstOrderTan (p : C) (w : TangentSpace I p) :
      F p + inner ℝ (mgradient I F p) w + (μ / 2) * ‖w‖ ^ 2 ≤ F (riemannianExp I C p w) := by
    let φ : ℝ → ℝ := fun t ↦ F (riemannianExp I C p (t • w))
    obtain ⟨hφ_c2, hd0, _⟩ := fiber_curve_deriv_props hExpNorm hF p w
    have hsl : Tendsto (fun t : ℝ ↦ (φ t - φ 0) / t) (𝓝[>] (0 : ℝ)) (𝓝 (deriv φ 0)) := by
      refine ((hasDerivAt_iff_tendsto_slope_zero.mp ((hφ_c2.differentiable two_ne_zero)
        0).hasDerivAt).mono_left
        (nhdsWithin_mono 0 fun _ (hx : _ ∈ Ioi _) ↦ ne_of_gt hx)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
      simp only [φ, zero_add, smul_eq_mul, div_eq_inv_mul]
    have hcont_lin : Continuous fun t : ℝ ↦ (μ * ‖w‖ ^ 2) / 2 * (1 - t) := by fun_prop
    have hlin_tendsto : Tendsto (fun t : ℝ ↦ (μ * ‖w‖ ^ 2) / 2 * (1 - t))
        (𝓝[>] (0 : ℝ)) (𝓝 ((μ * ‖w‖ ^ 2) / 2)) := by
      simpa using (hcont_lin.tendsto 0).mono_left nhdsWithin_le_nhds
    have hbound := le_of_tendsto (hsl.add hlin_tendsto) (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hsc := (hConvex p w).2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
        (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one, zero_sub, norm_neg, Real.norm_eq_abs,
        abs_one, one_pow] at hsc
      rw [← le_sub_iff_add_le, div_le_iff₀ ht.1]
      change (φ t - φ 0) ≤ (φ 1 - φ 0 - μ * ‖w‖ ^ 2 / 2 * (1 - t)) * t
      nlinarith only [ht.1, hsc])
    rw [hd0, show φ 0 = F p by simp [φ], show φ 1 = F (riemannianExp I C p w) by simp [φ]] at hbound
    linarith
  have hLowerQuad (p y : C) :
      F p - ‖mgradient I F p‖ * dist p y + (μ / 2) * dist p y ^ 2 ≤ F y := by
    set r : ℝ := dist p y + 1
    have hr : 0 < r := by dsimp [r]; linarith [dist_nonneg (x := p) (y := y)]
    have hBall := (hExpNorm p).ball (Set.subset_univ _) hr
    have hy_ball : y ∈ Metric.ball p r := by
      rw [Metric.mem_ball, dist_comm]; dsimp [r]; linarith
    have htan := hFirstOrderTan p (riemannianLog I C p (Metric.ball 0 r) y)
    rw [riemannianExp_riemannianLog (mem_image_riemannianExp_ball_of_mem_ball hBall hy_ball),
      norm_riemannianLog_eq_dist hBall hy_ball] at htan
    have habs := abs_real_inner_le_norm (mgradient I F p) (riemannianLog I C p (Metric.ball 0 r) y)
    rw [norm_riemannianLog_eq_dist hBall hy_ball] at habs
    linarith [(abs_le.mp habs).1]
  have _ : ProperSpace C := properSpace_of_completeSpace I
  set R₀ : ℝ := 2 * ‖mgradient I F x₀‖ / μ
  obtain ⟨x_star, hx_star_mem, hx_star_min⟩ := ((isCompact_closedBall x₀ R₀).of_isClosed_subset
      (isClosed_le hF.continuous continuous_const) (fun y (hy : F y ≤ F x₀) ↦ by
        rw [Metric.mem_closedBall, dist_comm]
        have hquad : (μ / 2) * dist x₀ y ^ 2 ≤ ‖mgradient I F x₀‖ * dist x₀ y := by
          linarith [hLowerQuad x₀ y]
        rcases eq_or_lt_of_le (dist_nonneg (x := x₀) (y := y)) with hd0 | hd_pos
        · rw [← hd0]; positivity
        · dsimp [R₀]; rw [le_div_iff₀ hμ]; nlinarith)).exists_isMinOn
      ⟨x₀, show F x₀ ≤ F x₀ from le_rfl⟩ hF.continuous.continuousOn
  have hx_star_glob : ∀ y : C, F x_star ≤ F y := fun y ↦
    if hy : F y ≤ F x₀ then hx_star_min hy else hx_star_mem.trans (le_of_not_ge hy)
  have hgrad_star : mgradient I F x_star = 0 := by
    refine @ext_inner_right ℝ (TangentSpace I x_star) _ _ _ _ _ fun w ↦ ?_
    rw [inner_zero_left]
    obtain ⟨hφ_c2, hd0, _⟩ := fiber_curve_deriv_props hExpNorm hF x_star w
    rw [← hd0]
    have hmin : IsMinOn (fun t : ℝ ↦ F (riemannianExp I C x_star (t • w))) Set.univ 0 :=
      fun t _ ↦ by simpa using hx_star_glob (riemannianExp I C x_star (t • w))
    exact (hmin.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero
      ((hφ_c2.differentiable two_ne_zero) 0).hasDerivAt
  have hQuadGrowth (y : C) : F x_star + (μ / 2) * dist x_star y ^ 2 ≤ F y := by
    have h := hLowerQuad x_star y
    rwa [hgrad_star, norm_zero, zero_mul, sub_zero] at h
  have hx_star_uniq : ∀ y : C, F y ≤ F x_star → y = x_star := fun y hy ↦ by
    have hd2 : dist x_star y ^ 2 ≤ 0 := by nlinarith [hQuadGrowth y]
    exact (dist_eq_zero.mp (by nlinarith [dist_nonneg (x := x_star) (y := y)])).symm
  have hPostBounds (z : C) : dist z x_star ≤ ‖mgradient I F z‖ / μ ∧
      0 ≤ F z - F x_star ∧ F z - F x_star ≤ ‖mgradient I F z‖ ^ 2 / (2 * μ) := by
    have hq := hQuadGrowth z
    rw [dist_comm x_star z] at hq
    have hlq := hLowerQuad z x_star
    refine ⟨?_, sub_nonneg.mpr (hx_star_glob z), ?_⟩
    · rcases eq_or_lt_of_le (dist_nonneg (x := z) (y := x_star)) with hd0 | hd_pos
      · rw [← hd0]; positivity
      · rw [le_div_iff₀ hμ]; nlinarith
    · have hsq : 0 ≤ (‖mgradient I F z‖ - μ * dist z x_star) ^ 2 := sq_nonneg _
      rw [le_div_iff₀ (by positivity)]
      nlinarith
  have hIter : ∀ k : ℕ, F (x k) ≤ F x₀ ∧
      (∀ t ∈ Icc (0 : ℝ) L₀⁻¹,
        F (riemannianExp I C (x k) (-t • mgradient I F (x k))) ≤ F (x k)) ∧
      F (x (k + 1)) ≤ F (x k) - ‖mgradient I F (x k)‖ ^ 2 / (2 * L₀) := by
    intro k
    induction k with
    | zero =>
      have hs := fiber_descent_step hExpNorm hF hL₀ x₀ x₀ hSmooth le_rfl
      exact ⟨le_rfl, hs.1, hs.2⟩
    | succ k ih =>
      have hk1_le : F (x (k + 1)) ≤ F x₀ := by
        have hnn : 0 ≤ ‖mgradient I F (x k)‖ ^ 2 / (2 * L₀) := by positivity
        linarith [ih.2.2, ih.1]
      have hs := fiber_descent_step hExpNorm hF hL₀ x₀ (x (k + 1)) hSmooth hk1_le
      exact ⟨hk1_le, hs.1, hs.2⟩
  have hGapRate : ∀ k : ℕ, F (x k) - F x_star ≤ q ^ k * (F x₀ - F x_star) := by
    intro k
    induction k with
    | zero => simp [x]
    | succ k ih =>
      have hpl : 2 * μ * (F (x k) - F x_star) ≤ ‖mgradient I F (x k)‖ ^ 2 := by
        have h := (hPostBounds (x k)).2.2
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * μ)] at h
        linarith only [h]
      have hstep_gap : F (x (k + 1)) - F x_star ≤ q * (F (x k) - F x_star) := by
        have h1 := (hIter k).2.2
        have h2 : (μ / L₀) * (F (x k) - F x_star) ≤ ‖mgradient I F (x k)‖ ^ 2 / (2 * L₀) := by
          rw [div_mul_eq_mul_div]
          exact (div_le_div_iff₀ hL₀ (by positivity : (0 : ℝ) < 2 * L₀)).mpr
            (by nlinarith only [hL₀, hpl])
        dsimp [q]
        linarith
      calc F (x (k + 1)) - F x_star ≤ q * (F (x k) - F x_star) := hstep_gap
        _ ≤ q * (q ^ k * (F x₀ - F x_star)) := mul_le_mul_of_nonneg_left ih hq_nonneg
        _ = q ^ (k + 1) * (F x₀ - F x_star) := by rw [pow_succ']; ring
  refine ⟨x_star, hx_star_glob, hx_star_uniq, fun k ↦ (hIter k).2.1, fun k ↦ (hIter k).2.2,
    hGapRate, fun k ↦ ?_, fun k ↦ ?_, fun z ↦ (hPostBounds z).1, fun z ↦ (hPostBounds z).2⟩
  · have hq_g := hQuadGrowth (x k)
    rw [dist_comm x_star (x k)] at hq_g
    refine sq_le_mul_pow_imp_le_sqrt_rpow dist_nonneg
      (div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr (hx_star_glob x₀))) hμ.le) hq_nonneg ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
    nlinarith [hGapRate k]
  · have hdesc := (hIter k).2.2
    have hnext_ge := hx_star_glob (x (k + 1))
    refine sq_le_mul_pow_imp_le_sqrt_rpow (norm_nonneg _)
      (mul_nonneg (mul_nonneg zero_le_two hL₀.le) (sub_nonneg.mpr (hx_star_glob x₀))) hq_nonneg ?_
    have h1 : ‖mgradient I F (x k)‖ ^ 2 / (2 * L₀) ≤ F (x k) - F x_star := by linarith
    rw [div_le_iff₀ (by positivity)] at h1
    nlinarith [hGapRate k]

end FiberProofs

/-- **Sharpness witness on the Euclidean line.** For
$F(x) = \frac{\mu}{2}\|x\|^2$ ($\mu > 0$) on `EuclideanSpace ℝ (Fin 1)`, both posterior
certificates in eq.  hold with exact equality at every
point $x$, and with $L_0 = \mu$ a single step of `canonicalFiberSeq` reaches the minimizer $0$. -/
theorem euclideanLine_sharpness_witness {μ : ℝ} (hμ : 0 < μ) :
    let V := EuclideanSpace ℝ (Fin 1)
    let F : V → ℝ := fun x ↦ (μ / 2) * ‖x‖ ^ 2
    (∀ x : V, dist x 0 = ‖mgradient 𝓘(ℝ, V) F x‖ / μ) ∧
      (∀ x : V, F x - F 0 = ‖mgradient 𝓘(ℝ, V) F x‖ ^ 2 / (2 * μ)) ∧
      (∀ x : V, canonicalFiberSeq 𝓘(ℝ, V) V F μ x 1 = 0) := by
  intro V F
  have hgrad (x : V) :
      mgradient 𝓘(ℝ, V) F x = (NormedSpace.fromTangentSpace x).symm (μ • x) := by
    refine @ext_inner_right ℝ (TangentSpace 𝓘(ℝ, V) x) _ _ _ _ _ fun v ↦ ?_
    rw [inner_mgradient, inner_tangentSpace_vectorSpace,
      (NormedSpace.fromTangentSpace x).apply_symm_apply]
    have hnorm_sq : HasFDerivAt (fun y : V ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
      convert HasFDerivAt.inner ℝ (hasFDerivAt_id x) (hasFDerivAt_id x) using 1
      · ext y; simp
      · ext u; simp [fderivInnerCLM_apply, real_inner_comm, two_smul]
    have hd : HasFDerivAt F (μ • innerSL ℝ x) x := by
      simpa [F, smul_smul, mul_div_cancel₀ _ (two_ne_zero' ℝ)] using hnorm_sq.const_mul (μ / 2)
    have hmf : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) F x v =
        fderiv ℝ F x (NormedSpace.fromTangentSpace x v) := by
      rw [mfderiv_eq_fderiv]; rfl
    change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) F x v = _
    rw [hmf, hd.fderiv]
    simp [real_inner_smul_left]
    rfl
  have hgrad_norm (x : V) : ‖mgradient 𝓘(ℝ, V) F x‖ = μ * ‖x‖ := by
    rw [hgrad, norm_tangentSpace_vectorSpace, (NormedSpace.fromTangentSpace x).apply_symm_apply,
      norm_smul, Real.norm_eq_abs, abs_of_pos hμ]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [dist_zero_right, hgrad_norm, mul_div_cancel_left₀ _ hμ.ne']
  · simp only [F, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero, hgrad_norm]
    field_simp [hμ.ne']
  · rw [canonicalFiberSeq_succ, canonicalFiberSeq_zero, riemannianExp_model_space, hgrad,
      map_smul, (NormedSpace.fromTangentSpace x).apply_symm_apply, smul_smul, neg_mul,
      inv_mul_cancel₀ hμ.ne', neg_one_smul, add_neg_cancel]

end CanonicalFiberEngine

end Papers.arxiv_2607_06723
