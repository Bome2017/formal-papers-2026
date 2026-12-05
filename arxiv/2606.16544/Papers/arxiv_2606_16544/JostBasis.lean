module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujin Guo, Yong Luo, Juncheng Wei,
   "Complete Classification and Nondegeneracy of $N$-Component Cubic Nonlinear Schrödinger
   System in ${\mathbb R}$", arXiv:2606.16544 (v1), https://arxiv.org/abs/2606.16544v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Half-Line Sobolev Membership and Jost Fundamental Solutions for Hyperbolic ODEs

This module provides the foundational half-line Sobolev membership predicates (`MemH1Left`,
`MemH1Right`) modeled on `TauCeti.W1p`, together with improper set-integral calculus and the
Volterra/reduction-of-order construction of Jost fundamental pairs `(\varphi, \psi)` for
$y'' - \eta^2 y = q(x) y$ with $q \in C(-\infty, R) \cap L^1(-\infty, R)$.

## Main declarations

* `Papers.arxiv_2606_16544.leftHalfLineOpens`, `Papers.arxiv_2606_16544.MemH1Left`,
  `Papers.arxiv_2606_16544.memH1Left_iff_memLp_of_contDiffOn`,
  `Papers.arxiv_2606_16544.memH1Left_of_memLp_univ`, `Papers.arxiv_2606_16544.memH1Left_mono`:
  half-line Sobolev space $H^1(-\infty, R)$ on `TauCeti.W1p` and its $C^1$ `MemLp` equivalence.
* `Papers.arxiv_2606_16544.rightHalfLineOpens`, `Papers.arxiv_2606_16544.MemH1Right`,
  `Papers.arxiv_2606_16544.memH1Right_iff_memLp_of_contDiffOn`,
  `Papers.arxiv_2606_16544.memH1Right_of_memLp_univ`, `Papers.arxiv_2606_16544.memH1Right_mono`:
  symmetric right half-line Sobolev space $H^1(R, \infty)$ on `TauCeti.W1p`.
* `Papers.arxiv_2606_16544.left_asymptotic_coeff_unique`: uniqueness of the leading
  exponential coefficient at $-\infty$.
* `Papers.arxiv_2606_16544.exists_fundamental_pair`: Jost fundamental pair $(\varphi, \psi)$
  on $(-\infty, R_0)$ with Wronskian $-2\eta$ and exact exponential asymptotics.

## Source correspondence

* `GLW-Classifycation-Nsystem-2026-06-14.tex`:
  half-line Sobolev space $H^1(-\infty, R)$ and Jost fundamental solution setup for
  `\label{lem:L1-asymptotic}` and `\label{lem:zero-left-principle}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_16544

open Asymptotics Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal Interval NNReal Topology

/-! ### Half-line Sobolev membership on `TauCeti.W1p` -/

/-- The open left half-line `(-∞, R)` as an element of `TopologicalSpace.Opens ℝ`. -/
def leftHalfLineOpens (R : ℝ) : TopologicalSpace.Opens ℝ :=
  ⟨Set.Iio R, isOpen_Iio⟩

/-- Definitional unfolding of `leftHalfLineOpens`. -/
theorem leftHalfLineOpens_def (R : ℝ) :
    leftHalfLineOpens R = ⟨Set.Iio R, isOpen_Iio⟩ := by
  rfl

/-- Coercion of `leftHalfLineOpens R` to `Set ℝ` is `Set.Iio R`. -/
@[simp, grind =]
theorem coe_leftHalfLineOpens (R : ℝ) :
    (leftHalfLineOpens R : Set ℝ) = Set.Iio R := by
  rfl

/-- Membership in `leftHalfLineOpens R` is strict inequality `< R`. -/
@[simp, grind =]
theorem mem_leftHalfLineOpens_iff {R x : ℝ} :
    x ∈ leftHalfLineOpens R ↔ x < R := by
  exact Iff.rfl

/-- Membership of a scalar function `y : ℝ → ℝ` in the first-order Sobolev space $H^1(-\infty, R)$,
modeled on `TauCeti.W1p` with exponent `2`. -/
def MemH1Left (R : ℝ) (y : ℝ → ℝ) : Prop :=
  ∃ w : TauCeti.W1p (volume : Measure ℝ) (leftHalfLineOpens R) 2,
    (TauCeti.W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict (Set.Iio R)] y

/-- Definitional unfolding of `MemH1Left`. -/
theorem memH1Left_def (R : ℝ) (y : ℝ → ℝ) :
    MemH1Left R y =
      ∃ w : TauCeti.W1p (volume : Measure ℝ) (leftHalfLineOpens R) 2,
        (TauCeti.W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict (Set.Iio R)] y := by
  rfl

/-- Characterization of `MemH1Left` as admitting an a.e.-equal `TauCeti.W1p` representative. -/
@[simp, grind =]
theorem memH1Left_iff {R : ℝ} {y : ℝ → ℝ} :
    MemH1Left R y ↔
      ∃ w : TauCeti.W1p (volume : Measure ℝ) (leftHalfLineOpens R) 2,
        (TauCeti.W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict (Set.Iio R)] y := by
  exact Iff.rfl

/-- Any function in `MemH1Left R y` belongs to `L²(-∞, R)`. -/
theorem memLp_of_memH1Left {R : ℝ} {y : ℝ → ℝ} (h : MemH1Left R y) :
    MemLp y 2 (volume.restrict (Set.Iio R)) := by
  rcases h with ⟨w, hw⟩
  exact (Lp.memLp (TauCeti.W1p.value w)).ae_eq hw

private lemma fderiv_eq_smulRight_deriv (u : ℝ → ℝ) (x : ℝ) :
    fderiv ℝ u x = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv u x) :=
  ContinuousLinearMap.ext_ring (by
    simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
    rfl)

private lemma memLp_fderiv_iff_memLp_deriv {u : ℝ → ℝ} {μ : Measure ℝ} {p : ℝ≥0∞} :
    MemLp (fderiv ℝ u) p μ ↔ MemLp (deriv u) p μ := by
  have hfn : fderiv ℝ u =
      fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv u x) := by
    ext x
    simp [fderiv_eq_smulRight_deriv]
  have heval : deriv u = fun x ↦ fderiv ℝ u x 1 := rfl
  constructor
  · intro h
    rw [heval]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp_memLp' h
  · intro h
    rw [hfn]
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).comp_memLp' h

private lemma exists_w1p_two_iff_memLp_of_convex (Ω : TopologicalSpace.Opens ℝ)
    (hconv : Convex ℝ (Ω : Set ℝ)) {y : ℝ → ℝ} (hy : ContDiffOn ℝ 1 y Ω) :
    (∃ w : TauCeti.W1p (volume : Measure ℝ) Ω 2,
        (TauCeti.W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict Ω] y) ↔
      MemLp y 2 (volume.restrict Ω) ∧ MemLp (deriv y) 2 (volume.restrict Ω) := by
  have hweak : TauCeti.HasWeakFDerivOn volume Ω y (fderiv ℝ y) :=
    (hy.locallyLipschitzOn hconv).hasWeakFDerivOn_fderiv
  constructor
  · rintro ⟨w, hw⟩
    have hae : fderiv ℝ y =ᵐ[volume.restrict Ω]
        fun x ↦ innerSL ℝ (TauCeti.W1p.gradient w x) :=
      hweak.ae_eq ((TauCeti.W1p.hasWeakFDerivOn w).congr_ae hw)
    have hgrad : MemLp (fun x ↦ innerSL ℝ (TauCeti.W1p.gradient w x)) 2 (volume.restrict Ω) :=
      (innerSL ℝ (E := ℝ)).comp_memLp' (Lp.memLp (TauCeti.W1p.gradient w))
    exact ⟨(Lp.memLp (TauCeti.W1p.value w)).ae_eq hw,
      memLp_fderiv_iff_memLp_deriv.mp (hgrad.ae_eq hae.symm)⟩
  · rintro ⟨hy2, hdy2⟩
    obtain ⟨w, hw_val, -⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
      (mu := volume) (Omega := Ω) (p := 2) hy2 (memLp_fderiv_iff_memLp_deriv.mpr hdy2) hweak
    exact ⟨w, hw_val⟩

/-- For $y \in C^1(-\infty, R)$, membership in $H^1(-\infty, R)$ is equivalent to `L²`
integrability of both $y$ and $y'$ on $(-\infty, R)$. -/
theorem memH1Left_iff_memLp_of_contDiffOn {R : ℝ} {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ 1 y (Set.Iio R)) :
    MemH1Left R y ↔
      MemLp y 2 (volume.restrict (Set.Iio R)) ∧
        MemLp (deriv y) 2 (volume.restrict (Set.Iio R)) :=
  exists_w1p_two_iff_memLp_of_convex (leftHalfLineOpens R) (convex_Iio R) hy

/-- Any globally $C^1$ function on $\mathbb{R}$ with $y, y' \in L^2(\mathbb{R})$ belongs to
$H^1(-\infty, R)$ for every $R \in \mathbb{R}$. -/
theorem memH1Left_of_memLp_univ {y : ℝ → ℝ} (hy : ContDiff ℝ 1 y)
    (hy2 : MemLp y 2 volume) (hdy2 : MemLp (deriv y) 2 volume) (R : ℝ) :
    MemH1Left R y :=
  (memH1Left_iff_memLp_of_contDiffOn hy.contDiffOn).mpr
    ⟨hy2.restrict (Set.Iio R), hdy2.restrict (Set.Iio R)⟩

/-- Monotonicity of $H^1(-\infty, R)$ membership with respect to the right endpoint $R$. -/
theorem memH1Left_mono {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ 1 y (Set.Iio R₂)) (h : MemH1Left R₂ y) :
    MemH1Left R₁ y := by
  obtain ⟨hy2, hdy2⟩ := (memH1Left_iff_memLp_of_contDiffOn hy).mp h
  have hsub : Set.Iio R₁ ⊆ Set.Iio R₂ := Set.Iio_subset_Iio hR
  exact (memH1Left_iff_memLp_of_contDiffOn (hy.mono hsub)).mpr
    ⟨hy2.mono_measure (Measure.restrict_mono hsub le_rfl),
      hdy2.mono_measure (Measure.restrict_mono hsub le_rfl)⟩

/-- The open right half-line `(R, ∞)` as an element of `TopologicalSpace.Opens ℝ`. -/
def rightHalfLineOpens (R : ℝ) : TopologicalSpace.Opens ℝ :=
  ⟨Set.Ioi R, isOpen_Ioi⟩

/-- Definitional unfolding of `rightHalfLineOpens`. -/
theorem rightHalfLineOpens_def (R : ℝ) :
    rightHalfLineOpens R = ⟨Set.Ioi R, isOpen_Ioi⟩ := by
  rfl

/-- Coercion of `rightHalfLineOpens R` to `Set ℝ` is `Set.Ioi R`. -/
@[simp, grind =]
theorem coe_rightHalfLineOpens (R : ℝ) :
    (rightHalfLineOpens R : Set ℝ) = Set.Ioi R := by
  rfl

/-- Membership in `rightHalfLineOpens R` is strict inequality `R < x`. -/
@[simp, grind =]
theorem mem_rightHalfLineOpens_iff {R x : ℝ} :
    x ∈ rightHalfLineOpens R ↔ R < x := by
  exact Iff.rfl

/-- Membership of a scalar function `y : ℝ → ℝ` in the first-order Sobolev space $H^1(R, \infty)$,
modeled on `TauCeti.W1p` with exponent `2`. -/
def MemH1Right (R : ℝ) (y : ℝ → ℝ) : Prop :=
  ∃ w : TauCeti.W1p (volume : Measure ℝ) (rightHalfLineOpens R) 2,
    (TauCeti.W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioi R)] y

/-- Definitional unfolding of `MemH1Right`. -/
theorem memH1Right_def (R : ℝ) (y : ℝ → ℝ) :
    MemH1Right R y =
      ∃ w : TauCeti.W1p (volume : Measure ℝ) (rightHalfLineOpens R) 2,
        (TauCeti.W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioi R)] y := by
  rfl

/-- Characterization of `MemH1Right` as admitting an a.e.-equal `TauCeti.W1p` representative. -/
@[simp, grind =]
theorem memH1Right_iff {R : ℝ} {y : ℝ → ℝ} :
    MemH1Right R y ↔
      ∃ w : TauCeti.W1p (volume : Measure ℝ) (rightHalfLineOpens R) 2,
        (TauCeti.W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioi R)] y := by
  exact Iff.rfl

/-- For $y \in C^1(R, \infty)$, membership in $H^1(R, \infty)$ is equivalent to `L²`
integrability of both $y$ and $y'$ on $(R, \infty)$. -/
theorem memH1Right_iff_memLp_of_contDiffOn {R : ℝ} {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ 1 y (Set.Ioi R)) :
    MemH1Right R y ↔
      MemLp y 2 (volume.restrict (Set.Ioi R)) ∧
        MemLp (deriv y) 2 (volume.restrict (Set.Ioi R)) :=
  exists_w1p_two_iff_memLp_of_convex (rightHalfLineOpens R) (convex_Ioi R) hy

/-- Any globally $C^1$ function on $\mathbb{R}$ with $y, y' \in L^2(\mathbb{R})$ belongs to
$H^1(R, \infty)$ for every $R \in \mathbb{R}$. -/
theorem memH1Right_of_memLp_univ {y : ℝ → ℝ} (hy : ContDiff ℝ 1 y)
    (hy2 : MemLp y 2 volume) (hdy2 : MemLp (deriv y) 2 volume) (R : ℝ) :
    MemH1Right R y :=
  (memH1Right_iff_memLp_of_contDiffOn hy.contDiffOn).mpr
    ⟨hy2.restrict (Set.Ioi R), hdy2.restrict (Set.Ioi R)⟩

/-- Monotonicity of $H^1(R, \infty)$ membership with respect to the left endpoint $R$. -/
theorem memH1Right_mono {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ 1 y (Set.Ioi R₁)) (h : MemH1Right R₁ y) :
    MemH1Right R₂ y := by
  obtain ⟨hy2, hdy2⟩ := (memH1Right_iff_memLp_of_contDiffOn hy).mp h
  have hsub : Set.Ioi R₂ ⊆ Set.Ioi R₁ := Set.Ioi_subset_Ioi hR
  exact (memH1Right_iff_memLp_of_contDiffOn (hy.mono hsub)).mpr
    ⟨hy2.mono_measure (Measure.restrict_mono hsub le_rfl),
      hdy2.mono_measure (Measure.restrict_mono hsub le_rfl)⟩

/-! ### Improper left-tail integrals and second-order ODE toolkit -/

private lemma setIntegral_Iic_eq_add_intervalIntegral {R₀ : ℝ} {G : ℝ → ℝ}
    (hG_int : IntegrableOn G (Set.Iic R₀) volume) {a x : ℝ}
    (ha : a ∈ Set.Iic R₀) (hx : x ∈ Set.Iic R₀) :
    ∫ s in Set.Iic x, G s = (∫ s in Set.Iic a, G s) + ∫ s in a..x, G s := by
  have step : ∀ {u v : ℝ}, u ≤ v → v ≤ R₀ →
      ∫ s in Set.Iic v, G s = (∫ s in Set.Iic u, G s) + ∫ s in u..v, G s := by
    intro u v huv hv
    have hunion : Set.Iic v = Set.Iic u ∪ Set.Ioc u v := (Iic_union_Ioc_eq_Iic huv).symm
    rw [hunion, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      (hG_int.mono_set (Iic_subset_Iic.mpr (huv.trans hv)))
      (hG_int.mono_set (Ioc_subset_Iic_self.trans (Iic_subset_Iic.mpr hv))),
      intervalIntegral.integral_of_le huv]
  rcases le_total a x with hax | hxa
  · exact step hax hx
  · have hrev := step hxa ha
    rw [intervalIntegral.integral_symm x a]
    linarith

/-- Continuity on $(-\infty, R_0]$ of the left-tail integral $x \mapsto \int_{(-\infty, x]} G$. -/
lemma continuousOn_setIntegral_Iic {R₀ : ℝ} {G : ℝ → ℝ}
    (hG_cont : ContinuousOn G (Set.Iic R₀)) (hG_int : IntegrableOn G (Set.Iic R₀) volume) :
    ContinuousOn (fun x ↦ ∫ s in Set.Iic x, G s) (Set.Iic R₀) := by
  intro x₀ hx₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hsub : Set.Icc (x₀ - 1) R₀ ⊆ Set.Iic R₀ := Icc_subset_Iic_self
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hG_cont.mono hsub)
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  refine ⟨min 1 (ε / (2 * M')), lt_min zero_lt_one (div_pos hε (by positivity)), ?_⟩
  intro x hx hdist
  have hx_lt1 : |x - x₀| < 1 := lt_of_lt_of_le (Real.dist_eq x x₀ ▸ hdist) (min_le_left _ _)
  have hx_lt2 : |x - x₀| < ε / (2 * M') :=
    lt_of_lt_of_le (Real.dist_eq x x₀ ▸ hdist) (min_le_right _ _)
  have hdiff : (∫ s in Set.Iic x, G s) - ∫ s in Set.Iic x₀, G s = ∫ s in x₀..x, G s := by
    rw [setIntegral_Iic_eq_add_intervalIntegral hG_int hx₀ hx]
    ring
  rw [Real.dist_eq, hdiff, ← Real.norm_eq_abs]
  have huIoc : Ι x₀ x ⊆ Set.Icc (x₀ - 1) R₀ := by
    intro s hs
    rcases mem_uIoc.mp hs with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
    · exact ⟨by linarith [abs_lt.mp hx_lt1], hs2.trans hx⟩
    · exact ⟨by linarith [abs_lt.mp hx_lt1], hs2.trans hx₀⟩
  have hle : ‖∫ s in x₀..x, G s‖ ≤ M' * |x - x₀| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
      (hM s (huIoc hs)).trans (le_max_left M 1)
  have hmul : M' * |x - x₀| < M' * (ε / (2 * M')) :=
    mul_lt_mul_of_pos_left hx_lt2 hM'_pos
  have half : M' * (ε / (2 * M')) = ε / 2 := by
    field_simp
  linarith

/-- Fundamental theorem of calculus for the left-tail integral $t \mapsto \int_{(-\infty, t]} G$
at any interior point $x < R_0$. -/
lemma hasDerivAt_setIntegral_Iic {R₀ : ℝ} {G : ℝ → ℝ}
    (hG_cont : ContinuousOn G (Set.Iic R₀)) (hG_int : IntegrableOn G (Set.Iic R₀) volume)
    {x : ℝ} (hx : x < R₀) :
    HasDerivAt (fun t ↦ ∫ s in Set.Iic t, G s) (G x) x := by
  have hx_le : x ∈ Set.Iic R₀ := hx.le
  have hev : (fun t ↦ ∫ s in Set.Iic t, G s) =ᶠ[𝓝 x]
      fun t ↦ (∫ s in Set.Iic x, G s) + ∫ s in x..t, G s := by
    filter_upwards [Iic_mem_nhds hx] with t ht
    exact setIntegral_Iic_eq_add_intervalIntegral hG_int hx_le ht
  have hcont_at : ContinuousAt G x := hG_cont.continuousAt (Iic_mem_nhds hx)
  have hmeas : StronglyMeasurableAtFilter G (𝓝 x) volume :=
    ⟨Set.Iio R₀, Iio_mem_nhds hx,
      (hG_cont.mono Iio_subset_Iic_self).aestronglyMeasurable measurableSet_Iio⟩
  have hd : HasDerivAt (fun t ↦ ∫ s in x..t, G s) (G x) x :=
    (intervalIntegral.integral_hasStrictDerivAt_right IntervalIntegrable.refl hmeas
      hcont_at).hasDerivAt
  exact (hd.const_add (∫ s in Set.Iic x, G s)).congr_of_eventuallyEq hev

private lemma tendsto_setIntegral_Iic_atBot {R₀ : ℝ} {G : ℝ → ℝ}
    (hG_int : IntegrableOn G (Set.Iic R₀) volume) :
    Tendsto (fun x ↦ ∫ s in Set.Iic x, G s) atBot (𝓝 0) := by
  let F : ℝ → ℝ → ℝ := fun x s ↦ (Set.Iic x).indicator G s
  have hconv :
      Tendsto (fun x ↦ ∫ s in Set.Iic R₀, F x s) atBot (𝓝 (∫ _ in Set.Iic R₀, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖G s‖) ?_ ?_ hG_int.norm ?_
    · exact Eventually.of_forall fun x ↦ hG_int.aestronglyMeasurable.indicator measurableSet_Iic
    · exact Eventually.of_forall fun x ↦ Eventually.of_forall fun s ↦
        norm_indicator_le_norm_self G s
    · refine Eventually.of_forall fun s ↦ ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_lt_atBot s] with x hxs
      have hnot : s ∉ Set.Iic x := not_le.mpr hxs
      simp [F, hnot]
  rw [integral_zero] at hconv
  refine hconv.congr' ?_
  filter_upwards [eventually_le_atBot R₀] with x hx
  have hinter : Set.Iic x ∩ Set.Iic R₀ = Set.Iic x := inter_eq_left.mpr (Iic_subset_Iic.mpr hx)
  simpa only [F, Measure.restrict_restrict measurableSet_Iic, hinter]
    using (integral_indicator measurableSet_Iic (f := G) (s := Set.Iic x)
      (μ := volume.restrict (Set.Iic R₀)))

/-- Exponential tail bound and integrability on $(-\infty, R_0]$ for functions bounded by
$M e^{\gamma s}$ with $\gamma > 0$. -/
lemma integrableOn_and_norm_setIntegral_Iic_le_of_exp_bound {R₀ γ M : ℝ}
    (hγ : 0 < γ) {G : ℝ → ℝ}
    (hG_cont : ContinuousOn G (Set.Iic R₀))
    (hG_bound : ∀ s ∈ Set.Iic R₀, ‖G s‖ ≤ M * Real.exp (γ * s)) :
    IntegrableOn G (Set.Iic R₀) volume ∧
      ∀ x ∈ Set.Iic R₀, ‖∫ s in Set.Iic x, G s‖ ≤ (M / γ) * Real.exp (γ * x) := by
  have hexp_int : ∀ c : ℝ, IntegrableOn (fun s ↦ M * Real.exp (γ * s)) (Set.Iic c) volume :=
    fun c ↦ (integrableOn_exp_mul_Iic hγ c).const_mul M
  have hG_int : IntegrableOn G (Set.Iic R₀) volume := by
    refine (hexp_int R₀).mono' (hG_cont.aestronglyMeasurable measurableSet_Iic) ?_
    rw [ae_restrict_iff' measurableSet_Iic]
    exact Eventually.of_forall hG_bound
  refine ⟨hG_int, fun x hx ↦ ?_⟩
  calc
    ‖∫ s in Set.Iic x, G s‖
      ≤ ∫ s in Set.Iic x, ‖G s‖ := norm_integral_le_integral_norm G
    _ ≤ ∫ s in Set.Iic x, M * Real.exp (γ * s) := by
        refine setIntegral_mono_on (hG_int.mono_set (Iic_subset_Iic.mpr hx)).norm (hexp_int x)
          measurableSet_Iic fun s hs ↦ hG_bound s (hs.trans hx)
    _ = M * ∫ s in Set.Iic x, Real.exp (γ * s) := integral_const_mul M _
    _ = M * (Real.exp (γ * x) / γ) := by rw [integral_exp_mul_Iic hγ x]
    _ = (M / γ) * Real.exp (γ * x) := by ring

/-- Identification of `iteratedDeriv 2 f x` on an open left ray $(-\infty, R)$ from pointwise
first and second `HasDerivAt` witnesses. -/
lemma iteratedDeriv_two_eq_of_hasDerivAt_on_Iio {R : ℝ} {f f' f'' : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Iio R, HasDerivAt f (f' t) t)
    {x : ℝ} (hx : x ∈ Set.Iio R) (hf' : HasDerivAt f' (f'' x) x) :
    iteratedDeriv 2 f x = f'' x := by
  have hev : deriv f =ᶠ[𝓝 x] f' := by
    filter_upwards [Iio_mem_nhds hx] with t ht
    exact (hf t ht).deriv
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact (hf'.congr_of_eventuallyEq hev).deriv

/-- Pointwise first and second `HasDerivAt` witnesses extracted from $C^2(-\infty, R)$
regularity. -/
lemma hasDerivAt_deriv_of_contDiffOn_two_Iio {R : ℝ} {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y (Set.Iio R)) {x : ℝ} (hx : x ∈ Set.Iio R) :
    HasDerivAt y (deriv y x) x ∧ HasDerivAt (deriv y) (iteratedDeriv 2 y x) x := by
  have hc2 : ContDiffAt ℝ 2 y x := (hy x hx).contDiffAt (Iio_mem_nhds hx)
  have hd1 : HasDerivAt y (deriv y x) x :=
    (hc2.of_le (by norm_num)).differentiableAt one_ne_zero |>.hasDerivAt
  have hc1_deriv : ContDiffOn ℝ 1 (deriv y) (Set.Iio R) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Iio).mp hy).2.2
  have hd2 : HasDerivAt (deriv y) (deriv (deriv y) x) x :=
    ((hc1_deriv x hx).contDiffAt (Iio_mem_nhds hx)).differentiableAt one_ne_zero |>.hasDerivAt
  have h2 : deriv (deriv y) x = iteratedDeriv 2 y x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2] at hd2
  exact ⟨hd1, hd2⟩

private lemma hasDerivAt_exp_const_mul (c x : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (c * t)) (c * Real.exp (c * x)) x :=
  ((Real.hasDerivAt_exp (c * x)).scomp x ((hasDerivAt_id x).const_mul c)).congr_deriv (by simp)

/-- $C^2(-\infty, R)$ regularity criterion from pointwise first and second `HasDerivAt` witnesses
with continuous second derivative. -/
lemma contDiffOn_two_of_hasDerivAt_on_Iio {R : ℝ} {f f' f'' : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Iio R, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Iio R, HasDerivAt f' (f'' x) x)
    (hf''_cont : ContinuousOn f'' (Set.Iio R)) :
    ContDiffOn ℝ 2 f (Set.Iio R) := by
  have hc1_f' : ContDiffOn ℝ 1 f' (Set.Iio R) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Iio]
    refine ⟨fun x hx ↦ (hf' x hx).differentiableAt.differentiableWithinAt, ⟨by simp, ?_⟩⟩
    rw [contDiffOn_zero]
    exact hf''_cont.congr fun x hx ↦ (hf' x hx).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl,
    contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Iio]
  refine ⟨fun x hx ↦ (hf x hx).differentiableAt.differentiableWithinAt, ⟨by simp, ?_⟩⟩
  exact hc1_f'.congr fun x hx ↦ (hf x hx).deriv

/-- Non-membership in $L^2(-\infty, R_0)$ of the growing exponential mode $x \mapsto e^{-\eta x}$
for $\eta > 0$. -/
lemma not_memLp_exp_neg_Iio {η R₀ : ℝ} (hη : 0 < η) :
    ¬ MemLp (fun x ↦ Real.exp (-η * x)) 2 (volume.restrict (Set.Iio R₀)) := by
  intro hmem
  have hint : IntegrableOn (fun x ↦ ‖Real.exp (-η * x)‖ ^ 2) (Set.Iio R₀) volume :=
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  let b : ℝ := min R₀ 0
  have hb_sub : Set.Iic (b - 1) ⊆ Set.Iio R₀ := fun x hx ↦
    lt_of_le_of_lt hx (by dsimp [b]; linarith [min_le_left R₀ 0])
  have hint_sub : IntegrableOn (fun x ↦ ‖Real.exp (-η * x)‖ ^ 2) (Set.Iic (b - 1)) volume :=
    hint.mono_set hb_sub
  have hge_one : ∀ x ∈ Set.Iic (b - 1), (1 : ℝ) ≤ ‖Real.exp (-η * x)‖ ^ 2 := by
    intro x hx
    have hx_nonpos : x ≤ 0 := le_trans hx (by dsimp [b]; linarith [min_le_right R₀ 0])
    have hnonneg : 0 ≤ -η * x := by nlinarith
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 : 1 ≤ Real.exp (-η * x) := Real.one_le_exp hnonneg
    nlinarith
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Iic (b - 1)) volume := by
    refine hint_sub.mono' aestronglyMeasurable_const ?_
    rw [ae_restrict_iff' measurableSet_Iic]
    exact Eventually.of_forall fun x hx ↦ by
      rw [Real.norm_of_nonneg zero_le_one]
      exact hge_one x hx
  have hfin : volume (Set.Iic (b - 1)) < ⊤ :=
    (integrableOn_const_iff).mp hconst |>.resolve_left (by simp)
  simp [Real.volume_Iic] at hfin

/-- $L^2(-\infty, R_0)$ integrability of the decaying exponential mode $x \mapsto e^{\eta x}$ for
$\eta > 0$. -/
lemma memLp_two_exp_pos_Iio {η R₀ : ℝ} (hη : 0 < η) :
    MemLp (fun x ↦ Real.exp (η * x)) 2 (volume.restrict (Set.Iio R₀)) := by
  have hmeas : AEStronglyMeasurable (fun x ↦ Real.exp (η * x)) (volume.restrict (Set.Iio R₀)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hint : IntegrableOn (fun x ↦ Real.exp ((2 * η) * x)) (Set.Iic R₀) volume :=
    integrableOn_exp_mul_Iic (by positivity) R₀
  refine (hint.mono_set Iio_subset_Iic_self).congr_fun (fun x _ ↦ ?_) measurableSet_Iio
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
  ring_nf

/-- Uniqueness of the leading exponential asymptotic coefficient at $-\infty$: if
$y(x) - a_1 e^{\eta x} = o(e^{\eta x})$ and $y(x) - a_2 e^{\eta x} = o(e^{\eta x})$ as
$x \to -\infty$, then $a_1 = a_2$. -/
theorem left_asymptotic_coeff_unique {η a₁ a₂ : ℝ} {y : ℝ → ℝ}
    (h₁ : (fun x ↦ y x - a₁ * Real.exp (η * x)) =o[atBot] fun x ↦ Real.exp (η * x))
    (h₂ : (fun x ↦ y x - a₂ * Real.exp (η * x)) =o[atBot] fun x ↦ Real.exp (η * x)) :
    a₁ = a₂ := by
  have hdiff : (fun x ↦ (a₂ - a₁) * Real.exp (η * x)) =o[atBot] fun x ↦ Real.exp (η * x) := by
    have hsub := h₁.sub h₂
    refine hsub.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
    ring
  by_contra hne
  have hpos : 0 < |a₂ - a₁| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hev := hdiff.def (half_pos hpos)
  rcases eventually_atBot.mp hev with ⟨x, hx⟩
  specialize hx x le_rfl
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] at hx
  have hexp_pos : 0 < Real.exp (η * x) := Real.exp_pos _
  nlinarith

private lemma is_const_on_Iio_of_hasDerivAt_zero {R : ℝ} {g : ℝ → ℝ}
    (hg : ∀ x ∈ Set.Iio R, HasDerivAt g 0 x) {x y : ℝ}
    (hx : x ∈ Set.Iio R) (hy : y ∈ Set.Iio R) :
    g x = g y :=
  (convex_Iio R).is_const_of_fderivWithin_eq_zero
    (fun t ht ↦ (hg t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      rw [fderivWithin_eq_fderiv (isOpen_Iio.uniqueDiffWithinAt ht) (hg t ht).differentiableAt,
        (hg t ht).hasFDerivAt.fderiv]
      ext
      simp)
    hx hy

/-- Constancy of the Wronskian $w_1 w_2' - w_1' w_2$ on $(-\infty, R_0)$ for two $C^2$ solutions
of the same scalar equation $w'' = Q(x) w$. -/
lemma wronskian_const_on_Iio {R₀ : ℝ} {Q w₁ w₂ : ℝ → ℝ}
    (hw₁ : ContDiffOn ℝ 2 w₁ (Set.Iio R₀))
    (hw₂ : ContDiffOn ℝ 2 w₂ (Set.Iio R₀))
    (hode₁ : ∀ x ∈ Set.Iio R₀, iteratedDeriv 2 w₁ x = Q x * w₁ x)
    (hode₂ : ∀ x ∈ Set.Iio R₀, iteratedDeriv 2 w₂ x = Q x * w₂ x)
    {x a : ℝ} (hx : x ∈ Set.Iio R₀) (ha : a ∈ Set.Iio R₀) :
    w₁ x * deriv w₂ x - deriv w₁ x * w₂ x = w₁ a * deriv w₂ a - deriv w₁ a * w₂ a := by
  refine is_const_on_Iio_of_hasDerivAt_zero
    (g := fun r ↦ w₁ r * deriv w₂ r - deriv w₁ r * w₂ r) (fun t ht ↦ ?_) hx ha
  obtain ⟨hd1, hd1'⟩ := hasDerivAt_deriv_of_contDiffOn_two_Iio hw₁ ht
  obtain ⟨hd2, hd2'⟩ := hasDerivAt_deriv_of_contDiffOn_two_Iio hw₂ ht
  rw [hode₁ t ht] at hd1'
  rw [hode₂ t ht] at hd2'
  exact ((hd1.mul hd2').sub (hd1'.mul hd2)).congr_deriv (by ring)

private lemma eq_zero_of_second_order_zero {a b C : ℝ} {y v v' : ℝ → ℝ}
    (hy : ∀ s ∈ Set.Icc a b, HasDerivWithinAt y (v s) (Set.Icc a b) s)
    (hv : ∀ s ∈ Set.Icc a b, HasDerivWithinAt v (v' s) (Set.Icc a b) s)
    (hv' : ∀ s ∈ Set.Icc a b, ‖v' s‖ ≤ C * ‖y s‖)
    (hya : y a = 0) (hva : v a = 0) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    y x = 0 := by
  let K : ℝ := 1 + |C|
  let g : ℝ → ℝ := fun s ↦ y s ^ 2 + v s ^ 2
  let E : ℝ → ℝ := fun s ↦ g s * Real.exp (-K * s)
  have hy_cont : ContinuousOn y (Set.Icc a b) := fun s hs ↦ (hy s hs).continuousWithinAt
  have hv_cont : ContinuousOn v (Set.Icc a b) := fun s hs ↦ (hv s hs).continuousWithinAt
  have hE_cont : ContinuousOn E (Set.Icc a b) :=
    ((hy_cont.pow 2).add (hv_cont.pow 2)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hg_deriv : ∀ s ∈ Set.Icc a b,
      HasDerivWithinAt g (2 * y s * v s + 2 * v s * v' s) (Set.Icc a b) s := by
    intro s hs
    have h1 : HasDerivWithinAt (fun t ↦ y t ^ 2) (2 * y s * v s) (Set.Icc a b) s :=
      ((hy s hs).pow 2).congr_deriv (by norm_num)
    have h2 : HasDerivWithinAt (fun t ↦ v t ^ 2) (2 * v s * v' s) (Set.Icc a b) s :=
      ((hv s hs).pow 2).congr_deriv (by norm_num)
    exact h1.add h2
  have hE_deriv : ∀ s ∈ Set.Icc a b,
      HasDerivWithinAt E ((2 * y s * v s + 2 * v s * v' s - K * g s) * Real.exp (-K * s))
        (Set.Icc a b) s := by
    intro s hs
    have hexp : HasDerivWithinAt (fun t ↦ Real.exp (-K * t)) (-K * Real.exp (-K * s))
        (Set.Icc a b) s :=
      (hasDerivAt_exp_const_mul (-K) s).hasDerivWithinAt
    exact ((hg_deriv s hs).mul hexp).congr_deriv (by ring)
  have hE_nonpos : ∀ s ∈ Set.Icc a b,
      (2 * y s * v s + 2 * v s * v' s - K * g s) * Real.exp (-K * s) ≤ 0 := by
    intro s hs
    have h1 : 2 * y s * v s ≤ y s ^ 2 + v s ^ 2 := by nlinarith [sq_nonneg (y s - v s)]
    have h2 : 2 * v s * v' s ≤ |C| * (y s ^ 2 + v s ^ 2) := by
      have hbd : |v' s| ≤ |C| * |y s| := by
        have h := hv' s hs
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
        exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg _))
      have hmul : 2 * v s * v' s ≤ 2 * |v s| * (|C| * |y s|) :=
        (le_abs_self _).trans (by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact mul_le_mul_of_nonneg_left hbd (by positivity))
      have hsq : 2 * |v s| * |y s| ≤ v s ^ 2 + y s ^ 2 := by
        nlinarith [sq_nonneg (|v s| - |y s|), sq_abs (v s), sq_abs (y s)]
      calc
        2 * v s * v' s ≤ |C| * (2 * |v s| * |y s|) := by linarith
        _ ≤ |C| * (v s ^ 2 + y s ^ 2) := mul_le_mul_of_nonneg_left hsq (abs_nonneg C)
        _ = |C| * (y s ^ 2 + v s ^ 2) := by ring
    have hle : 2 * y s * v s + 2 * v s * v' s - K * g s ≤ 0 := by
      dsimp [K, g]
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg hle (Real.exp_pos _).le
  have hanti : AntitoneOn E (Set.Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hE_cont
      (fun s hs ↦ (hE_deriv s (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ hE_nonpos s (interior_subset hs))
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hx.1.trans hx.2⟩
  have hEx_le : E x ≤ E a := hanti ha hx hx.1
  have hEa : E a = 0 := by simp [E, g, hya, hva]
  rw [hEa] at hEx_le
  have hEx_ge : 0 ≤ E x := mul_nonneg (by dsimp [g]; positivity) (Real.exp_pos _).le
  have hEx_zero : E x = 0 := le_antisymm hEx_le hEx_ge
  rcases mul_eq_zero.mp hEx_zero with hg0 | hexp0
  · have hysq : y x ^ 2 = 0 := by
      have : 0 ≤ v x ^ 2 := sq_nonneg _
      have : 0 ≤ y x ^ 2 := sq_nonneg _
      dsimp [g] at hg0
      linarith
    exact sq_eq_zero_iff.mp hysq
  · exact absurd hexp0 (Real.exp_pos _).ne'

/-- Propagation of vanishing from a sub-ray $(-\infty, R_0)$ to $(-\infty, R)$ for any $C^2$
solution of $y'' = Q(x) y$ with continuous potential $Q$. -/
lemma eq_zero_on_Iio_of_eq_zero_on_Iio_left {R₀ R : ℝ}
    {Q y : ℝ → ℝ} (hQ_cont : ContinuousOn Q (Set.Iio R))
    (hy_c2 : ContDiffOn ℝ 2 y (Set.Iio R))
    (hode : ∀ x ∈ Set.Iio R, iteratedDeriv 2 y x = Q x * y x)
    (hzero : ∀ x ∈ Set.Iio R₀, y x = 0) :
    ∀ x ∈ Set.Iio R, y x = 0 := by
  intro x₁ hx₁
  rcases lt_or_ge x₁ R₀ with hx₁_lt | hx₁_ge
  · exact hzero x₁ hx₁_lt
  · let a : ℝ := R₀ - 1
    have ha_lt_R₀ : a < R₀ := by dsimp [a]; linarith
    have ha_le_x₁ : a ≤ x₁ := ha_lt_R₀.le.trans hx₁_ge
    have hIcc_sub : Set.Icc a x₁ ⊆ Set.Iio R := fun s hs ↦ lt_of_le_of_lt hs.2 hx₁
    have hya : y a = 0 := hzero a ha_lt_R₀
    have hdya : deriv y a = 0 := by
      have hev : y =ᶠ[𝓝 a] 0 := by
        filter_upwards [Iio_mem_nhds ha_lt_R₀] with s hs
        exact hzero s hs
      rw [hev.deriv_eq, deriv_zero]
      rfl
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hQ_cont.mono hIcc_sub)
    exact eq_zero_of_second_order_zero
      (a := a) (b := x₁) (C := C) (y := y) (v := deriv y) (v' := iteratedDeriv 2 y)
      (fun s hs ↦ (hasDerivAt_deriv_of_contDiffOn_two_Iio hy_c2 (hIcc_sub hs)).1.hasDerivWithinAt)
      (fun s hs ↦ (hasDerivAt_deriv_of_contDiffOn_two_Iio hy_c2 (hIcc_sub hs)).2.hasDerivWithinAt)
      (fun s hs ↦ by
        rw [hode s (hIcc_sub hs), norm_mul]
        exact mul_le_mul_of_nonneg_right (hC s hs) (norm_nonneg _))
      hya hdya ⟨ha_le_x₁, le_rfl⟩

/-- Extraction of eventual $O(e^{\gamma x})$ and $L e^{\gamma x} + o(e^{\gamma x})$ bounds as
$x \to -\infty$ from the limit $\lim_{x \to -\infty} e^{-\gamma x} f(x) = L$. -/
lemma isBigO_and_isLittleO_of_tendsto_exp {γ L : ℝ} {f : ℝ → ℝ}
    (h : Tendsto (fun x ↦ Real.exp (-γ * x) * f x) atBot (𝓝 L)) :
    (∀ᶠ x in atBot, ‖f x‖ ≤ (|L| + 1) * Real.exp (γ * x)) ∧
      ((fun x ↦ f x - L * Real.exp (γ * x)) =o[atBot] fun x ↦ Real.exp (γ * x)) := by
  have hsub : Tendsto (fun x ↦ Real.exp (-γ * x) * f x - L) atBot (𝓝 0) := by
    simpa using h.sub_const L
  have hbd : ∀ᶠ x in atBot, ‖f x‖ ≤ (|L| + 1) * Real.exp (γ * x) := by
    filter_upwards [hsub.eventually (Metric.ball_mem_nhds 0 one_pos)] with x hx
    have hx' : ‖Real.exp (-γ * x) * f x - L‖ < 1 := by
      simpa [Real.dist_eq, Real.norm_eq_abs] using hx
    have h1 := norm_sub_norm_le (Real.exp (-γ * x) * f x) L
    rw [Real.norm_eq_abs L, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    have hc : Real.exp (γ * x) * Real.exp (-γ * x) = 1 := by rw [← Real.exp_add]; simp
    have hm := mul_le_mul_of_nonneg_left
      (show Real.exp (-γ * x) * ‖f x‖ ≤ |L| + 1 by linarith) (Real.exp_pos (γ * x)).le
    have hlhs : Real.exp (γ * x) * (Real.exp (-γ * x) * ‖f x‖) = ‖f x‖ := by
      rw [← mul_assoc, hc, one_mul]
    have hrhs : Real.exp (γ * x) * (|L| + 1) = (|L| + 1) * Real.exp (γ * x) := mul_comm _ _
    linarith
  refine ⟨hbd, isLittleO_iff.mpr fun c hc ↦ ?_⟩
  filter_upwards [hsub.eventually (Metric.ball_mem_nhds 0 hc)] with x hx
  have hx' : ‖Real.exp (-γ * x) * f x - L‖ < c := by
    simpa [Real.dist_eq, Real.norm_eq_abs] using hx
  have hid : f x - L * Real.exp (γ * x) =
      (Real.exp (-γ * x) * f x - L) * Real.exp (γ * x) := by
    have hc1 : Real.exp (-γ * x) * Real.exp (γ * x) = 1 := by rw [← Real.exp_add]; simp
    calc
      f x - L * Real.exp (γ * x)
        = (Real.exp (-γ * x) * Real.exp (γ * x)) * f x - L * Real.exp (γ * x) := by
          rw [hc1, one_mul]
      _ = (Real.exp (-γ * x) * f x - L) * Real.exp (γ * x) := by ring
  rw [hid, norm_mul]
  exact mul_le_mul_of_nonneg_right hx'.le (norm_nonneg _)

/-- Faster exponential decay $O(e^{(\eta + \sigma)x})$ ($\sigma > 0$) implies $o(e^{\eta x})$ as
$x \to -\infty$. -/
lemma isLittleO_exp_of_exp_add_pos_bound {η σ M : ℝ} (hσ : 0 < σ) {f : ℝ → ℝ}
    (hf : ∀ᶠ x in atBot, ‖f x‖ ≤ M * Real.exp ((η + σ) * x)) :
    f =o[atBot] fun x ↦ Real.exp (η * x) := by
  rw [isLittleO_iff]
  intro c hc
  have htend : Tendsto (fun x ↦ M * Real.exp (σ * x)) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hσ)).const_mul M
  filter_upwards [hf, htend.eventually (gt_mem_nhds hc)] with x hx hlt
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hsplit : M * Real.exp ((η + σ) * x) = (M * Real.exp (σ * x)) * Real.exp (η * x) := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  exact (hsplit ▸ hx).trans (mul_le_mul_of_nonneg_right hlt.le (Real.exp_pos _).le)

/-! ### Construction of Jost fundamental pairs on `(-∞, R₀)` -/

private lemma exists_decaying_fundamental_solution {η R : ℝ} (hη : 0 < η)
    {q : ℝ → ℝ} (hq_cont : ContinuousOn q (Set.Iio R))
    (hq_int : IntegrableOn q (Set.Iio R) volume) :
    ∃ R₀ < R, ∃ φ : ℝ → ℝ,
      ContDiffOn ℝ 2 φ (Set.Iio R₀) ∧
      (∀ x ∈ Set.Iio R₀, 0 < φ x) ∧
      (∀ x ∈ Set.Iio R₀, iteratedDeriv 2 φ x = (η ^ 2 + q x) * φ x) ∧
      Tendsto (fun x ↦ Real.exp (-η * x) * φ x) atBot (𝓝 1) ∧
      Tendsto (fun x ↦ Real.exp (-η * x) * deriv φ x) atBot (𝓝 η) := by
  let R₁ : ℝ := R - 1
  have hR₁_sub : Set.Iic R₁ ⊆ Set.Iio R := fun x hx ↦ lt_of_le_of_lt hx (by dsimp [R₁]; linarith)
  have hq_R₁ : IntegrableOn q (Set.Iic R₁) volume := hq_int.mono_set hR₁_sub
  have htail : Tendsto (fun x ↦ ∫ s in Set.Iic x, ‖q s‖) atBot (𝓝 0) :=
    tendsto_setIntegral_Iic_atBot hq_R₁.norm
  obtain ⟨R₀, hR₀_le, hR₀_small⟩ :
      ∃ R₀, R₀ ≤ R₁ ∧ ∫ s in Set.Iic R₀, ‖q s‖ < η := by
    have hev := (eventually_le_atBot R₁).and (htail.eventually (gt_mem_nhds hη))
    rcases eventually_atBot.mp hev with ⟨B, hB⟩
    exact ⟨B, (hB B le_rfl).1, (hB B le_rfl).2⟩
  have hR₀_lt_R : R₀ < R := lt_of_le_of_lt hR₀_le (by dsimp [R₁]; linarith)
  have hR₀_sub : Set.Iic R₀ ⊆ Set.Iio R := fun x hx ↦ lt_of_le_of_lt hx hR₀_lt_R
  have hq_cont₀ : ContinuousOn q (Set.Iic R₀) := hq_cont.mono hR₀_sub
  have hq_int₀ : IntegrableOn q (Set.Iic R₀) volume := hq_int.mono_set hR₀_sub
  let extU : (Set.Iic R₀ →ᵇ ℝ) → ℝ → ℝ := fun u s ↦ if hs : s ≤ R₀ then u ⟨s, hs⟩ else 0
  have hext_cont : ∀ u : Set.Iic R₀ →ᵇ ℝ, ContinuousOn (extU u) (Set.Iic R₀) := fun u ↦
    ((u.continuous.comp ((continuous_id.min (continuous_const : Continuous (fun _ ↦ R₀))).subtype_mk
      (fun s ↦ min_le_right s R₀))).continuousOn).congr
      fun s hs ↦ by have hs' : s ≤ R₀ := hs; simp [extU, hs']
  have hext_norm : ∀ (u : Set.Iic R₀ →ᵇ ℝ) (s : ℝ), ‖extU u s‖ ≤ ‖u‖ := fun u s ↦ by
    by_cases hs : s ≤ R₀
    · simp only [extU, hs, dite_true]; exact u.norm_coe_le_norm ⟨s, hs⟩
    · simp only [extU, hs, dite_false, norm_zero]; exact norm_nonneg u
  have hext_sub : ∀ (u₁ u₂ : Set.Iic R₀ →ᵇ ℝ) (s : ℝ),
      ‖extU u₁ s - extU u₂ s‖ ≤ dist u₁ u₂ := fun u₁ u₂ s ↦ by
    by_cases hs : s ≤ R₀
    · simp only [extU, hs, dite_true]; rw [dist_eq_norm]; exact (u₁ - u₂).norm_coe_le_norm ⟨s, hs⟩
    · simp only [extU, hs, dite_false, sub_self, norm_zero]; exact dist_nonneg
  have hG₁_int : ∀ u : Set.Iic R₀ →ᵇ ℝ,
      IntegrableOn (fun s ↦ q s * extU u s) (Set.Iic R₀) volume := fun u ↦ by
    refine (hq_int₀.norm.mul_const ‖u‖).mono'
      ((hq_cont₀.mul (hext_cont u)).aestronglyMeasurable measurableSet_Iic) ?_
    rw [ae_restrict_iff' measurableSet_Iic]
    exact Eventually.of_forall fun s _ ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hext_norm u s) (norm_nonneg _)
  have hG₂_int : ∀ u : Set.Iic R₀ →ᵇ ℝ,
      IntegrableOn (fun s ↦ Real.exp (2 * η * s) * (q s * extU u s)) (Set.Iic R₀) volume :=
    fun u ↦ by
      refine ((hG₁_int u).norm.const_mul (Real.exp (2 * η * R₀))).mono'
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          (hq_cont₀.mul (hext_cont u))).aestronglyMeasurable measurableSet_Iic) ?_
      rw [ae_restrict_iff' measurableSet_Iic]
      exact Eventually.of_forall fun s hs ↦ by
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by have : s ≤ R₀ := hs; nlinarith)) (norm_nonneg _)
  let raw : (Set.Iic R₀ →ᵇ ℝ) → ℝ → ℝ := fun u x ↦
    1 + (1 / (2 * η)) * ((∫ s in Set.Iic x, q s * extU u s) -
      Real.exp (-2 * η * x) * ∫ s in Set.Iic x, Real.exp (2 * η * s) * (q s * extU u s))
  have hraw_eq : ∀ (u : Set.Iic R₀ →ᵇ ℝ) {x : ℝ}, x ≤ R₀ →
      raw u x = 1 + (1 / (2 * η)) *
        ∫ s in Set.Iic x, (1 - Real.exp (-2 * η * (x - s))) * (q s * extU u s) := by
    intro u x hx
    have hsub := integral_sub ((hG₁_int u).mono_set (Iic_subset_Iic.mpr hx))
      (((hG₂_int u).mono_set (Iic_subset_Iic.mpr hx)).const_mul (Real.exp (-2 * η * x)))
    rw [integral_const_mul] at hsub
    dsimp [raw]; rw [← hsub]; congr 2
    refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
    have hexp : Real.exp (-2 * η * x) * Real.exp (2 * η * s) = Real.exp (-2 * η * (x - s)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      q s * extU u s - Real.exp (-2 * η * x) * (Real.exp (2 * η * s) * (q s * extU u s))
        = (1 - Real.exp (-2 * η * x) * Real.exp (2 * η * s)) * (q s * extU u s) := by ring
      _ = (1 - Real.exp (-2 * η * (x - s))) * (q s * extU u s) := by rw [hexp]
  have hkern_le : ∀ {s x : ℝ}, s ≤ x → ‖1 - Real.exp (-2 * η * (x - s))‖ ≤ 1 := by
    intro s x hsx
    have hle1 : Real.exp (-2 * η * (x - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hpos : 0 < Real.exp (-2 * η * (x - s)) := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
  have hraw_cont : ∀ u : Set.Iic R₀ →ᵇ ℝ, ContinuousOn (raw u) (Set.Iic R₀) := fun u ↦
    continuousOn_const.add (continuousOn_const.mul
      ((continuousOn_setIntegral_Iic (hq_cont₀.mul (hext_cont u)) (hG₁_int u)).sub
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          (continuousOn_setIntegral_Iic
            ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
              (hq_cont₀.mul (hext_cont u))) (hG₂_int u)))))
  have hkern_int_bound : ∀ {v : ℝ → ℝ} {M x : ℝ}, x ≤ R₀ →
      ContinuousOn v (Set.Iic R₀) → (∀ s, ‖v s‖ ≤ M) →
      IntegrableOn (fun s ↦ (1 - Real.exp (-2 * η * (x - s))) * (q s * v s)) (Set.Iic x) volume ∧
        ‖∫ s in Set.Iic x, (1 - Real.exp (-2 * η * (x - s))) * (q s * v s)‖ ≤
          (∫ s in Set.Iic x, ‖q s‖) * M := by
    intro v M x hx hv_cont hv_norm
    have hint_m : IntegrableOn (fun s ↦ ‖q s‖ * M) (Set.Iic x) volume :=
      (hq_int₀.mono_set (Iic_subset_Iic.mpr hx)).norm.mul_const M
    have hmeas : AEStronglyMeasurable
        (fun s ↦ (1 - Real.exp (-2 * η * (x - s))) * (q s * v s)) (volume.restrict (Set.Iic x)) :=
      ((continuousOn_const.sub (Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).continuousOn).mul
        ((hq_cont₀.mul hv_cont).mono (Iic_subset_Iic.mpr hx))).aestronglyMeasurable
        measurableSet_Iic
    have hpt : ∀ s ∈ Set.Iic x,
        ‖(1 - Real.exp (-2 * η * (x - s))) * (q s * v s)‖ ≤ ‖q s‖ * M := fun s hs ↦ by
      rw [norm_mul, norm_mul]
      exact (mul_le_of_le_one_left (by positivity) (hkern_le hs)).trans
        (mul_le_mul_of_nonneg_left (hv_norm s) (norm_nonneg _))
    have hint := hint_m.mono' hmeas ((ae_restrict_iff' measurableSet_Iic).mpr
      (Eventually.of_forall hpt))
    refine ⟨hint, (norm_integral_le_integral_norm _).trans ?_⟩
    exact (setIntegral_mono_on hint.norm hint_m measurableSet_Iic hpt).trans
      (integral_mul_const M _).le
  have hraw_bound : ∀ (u : Set.Iic R₀ →ᵇ ℝ) (x : Set.Iic R₀),
      ‖raw u x‖ ≤ 1 + (1 / 2) * ‖u‖ := by
    intro u x; rw [hraw_eq u x.2]
    have hle_x := (hkern_int_bound x.2 (hext_cont u) (hext_norm u)).2
    have hle_R₀ : (∫ s in Set.Iic x.1, ‖q s‖) * ‖u‖ ≤ (∫ s in Set.Iic R₀, ‖q s‖) * ‖u‖ :=
      mul_le_mul_of_nonneg_right
        (setIntegral_mono_set hq_int₀.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall fun _ hs ↦ hs.trans x.2)) (norm_nonneg u)
    calc
      ‖1 + (1 / (2 * η)) *
          ∫ s in Set.Iic x.1, (1 - Real.exp (-2 * η * (x.1 - s))) * (q s * extU u s)‖
        ≤ 1 + (1 / (2 * η)) *
            ‖∫ s in Set.Iic x.1, (1 - Real.exp (-2 * η * (x.1 - s))) * (q s * extU u s)‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [Real.norm_of_nonneg zero_le_one, norm_mul, Real.norm_of_nonneg (by positivity)]
      _ ≤ 1 + (1 / (2 * η)) * ((∫ s in Set.Iic R₀, ‖q s‖) * ‖u‖) := by
          gcongr; exact hle_x.trans hle_R₀
      _ ≤ 1 + (1 / (2 * η)) * (η * ‖u‖) := by gcongr
      _ = 1 + (1 / 2) * ‖u‖ := by field_simp
  let T : (Set.Iic R₀ →ᵇ ℝ) → (Set.Iic R₀ →ᵇ ℝ) := fun u ↦
    BoundedContinuousFunction.mkOfBound
      ⟨(Set.Iic R₀).domRestrict (raw u), (hraw_cont u).domRestrict⟩
      (2 * (1 + (1 / 2) * ‖u‖))
      (fun x y ↦ BoundedContinuousFunction.dist_le_two_norm' (hraw_bound u) x y)
  have hT_contract : ContractingWith (1 / 2 : ℝ≥0) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun x ↦ ?_
    change dist (raw u₁ x.1) (raw u₂ x.1) ≤ (1 / 2 : ℝ) * dist u₁ u₂
    rw [Real.dist_eq, ← Real.norm_eq_abs, hraw_eq u₁ x.2, hraw_eq u₂ x.2]
    have hi1 := (hkern_int_bound x.2 (hext_cont u₁) (hext_norm u₁)).1
    have hi2 := (hkern_int_bound x.2 (hext_cont u₂) (hext_norm u₂)).1
    have hdiff := hkern_int_bound x.2 ((hext_cont u₁).sub (hext_cont u₂)) (hext_sub u₁ u₂)
    have hlin : (1 + (1 / (2 * η)) *
          ∫ s in Set.Iic x.1, (1 - Real.exp (-2 * η * (x.1 - s))) * (q s * extU u₁ s)) -
        (1 + (1 / (2 * η)) *
          ∫ s in Set.Iic x.1, (1 - Real.exp (-2 * η * (x.1 - s))) * (q s * extU u₂ s)) =
        (1 / (2 * η)) * ∫ s in Set.Iic x.1,
          (1 - Real.exp (-2 * η * (x.1 - s))) * (q s * (extU u₁ s - extU u₂ s)) := by
      have hsub := integral_sub hi1 hi2
      calc
        _ = (1 / (2 * η)) * ((∫ s in Set.Iic x.1,
              (1 - Real.exp (-2 * η * (x.1 - s))) * (q s * extU u₁ s)) -
            ∫ s in Set.Iic x.1,
              (1 - Real.exp (-2 * η * (x.1 - s))) * (q s * extU u₂ s)) := by ring
        _ = (1 / (2 * η)) * ∫ s in Set.Iic x.1,
              ((1 - Real.exp (-2 * η * (x.1 - s))) * (q s * extU u₁ s) -
                (1 - Real.exp (-2 * η * (x.1 - s))) * (q s * extU u₂ s)) := by rw [← hsub]
        _ = _ := congr_arg _ (setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by ring)
    rw [hlin, norm_mul, Real.norm_of_nonneg (by positivity)]
    have hle_R₀ :
        (∫ s in Set.Iic x.1, ‖q s‖) * dist u₁ u₂ ≤ (∫ s in Set.Iic R₀, ‖q s‖) * dist u₁ u₂ :=
      mul_le_mul_of_nonneg_right
        (setIntegral_mono_set hq_int₀.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall fun _ hs ↦ hs.trans x.2)) dist_nonneg
    calc
      (1 / (2 * η)) * ‖∫ s in Set.Iic x.1,
          (1 - Real.exp (-2 * η * (x.1 - s))) * (q s * (extU u₁ s - extU u₂ s))‖
        ≤ (1 / (2 * η)) * ((∫ s in Set.Iic R₀, ‖q s‖) * dist u₁ u₂) := by
          gcongr; exact hdiff.2.trans hle_R₀
      _ ≤ (1 / (2 * η)) * (η * dist u₁ u₂) := by gcongr
      _ = (1 / 2) * dist u₁ u₂ := by field_simp
  have : Nonempty (Set.Iic R₀) := ⟨⟨R₀, le_rfl⟩⟩
  let u₀ : Set.Iic R₀ →ᵇ ℝ := ContractingWith.fixedPoint T hT_contract
  have hu₀_fp : T u₀ = u₀ := hT_contract.fixedPoint_isFixedPt
  let u : ℝ → ℝ := raw u₀
  have hu_eq_ext : ∀ x ∈ Set.Iic R₀, extU u₀ x = u x := fun x hx ↦ by
    have hx' : x ≤ R₀ := hx
    have hval : (T u₀) ⟨x, hx'⟩ = u₀ ⟨x, hx'⟩ := congr_arg (fun f ↦ f ⟨x, hx'⟩) hu₀_fp
    have hT_val : (T u₀) ⟨x, hx'⟩ = u x := rfl
    rw [hT_val] at hval; simp [extU, hx', hval.symm]
  let J₁ : ℝ → ℝ := fun x ↦ ∫ s in Set.Iic x, q s * extU u₀ s
  let J₂ : ℝ → ℝ := fun x ↦ ∫ s in Set.Iic x, Real.exp (2 * η * s) * (q s * extU u₀ s)
  let u' : ℝ → ℝ := fun x ↦ Real.exp (-2 * η * x) * J₂ x
  let u'' : ℝ → ℝ := fun x ↦ -2 * η * u' x + q x * u x
  have hJ₁_deriv : ∀ x ∈ Set.Iio R₀, HasDerivAt J₁ (q x * extU u₀ x) x :=
    fun x hx ↦ hasDerivAt_setIntegral_Iic (hq_cont₀.mul (hext_cont u₀)) (hG₁_int u₀) hx
  have hJ₂_deriv : ∀ x ∈ Set.Iio R₀,
      HasDerivAt J₂ (Real.exp (2 * η * x) * (q x * extU u₀ x)) x :=
    fun x hx ↦ hasDerivAt_setIntegral_Iic
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hq_cont₀.mul (hext_cont u₀))) (hG₂_int u₀) hx
  have hu_deriv : ∀ x ∈ Set.Iio R₀, HasDerivAt u (u' x) x := by
    intro x hx
    refine ((((hJ₁_deriv x hx).sub
      ((hasDerivAt_exp_const_mul (-2 * η) x).mul (hJ₂_deriv x hx))).const_mul
      (1 / (2 * η))).const_add 1).congr_deriv ?_
    have hexp_cancel : Real.exp (-2 * η * x) * Real.exp (2 * η * x) = 1 := by
      rw [← Real.exp_add]; simp
    dsimp [u']
    have hprod : Real.exp (-2 * η * x) * (Real.exp (2 * η * x) * (q x * extU u₀ x)) =
        q x * extU u₀ x := by
      rw [← mul_assoc, hexp_cancel, one_mul]
    rw [hprod]
    have := hη.ne'; field_simp; ring
  have hu'_deriv : ∀ x ∈ Set.Iio R₀, HasDerivAt u' (u'' x) x := by
    intro x hx
    refine ((hasDerivAt_exp_const_mul (-2 * η) x).mul (hJ₂_deriv x hx)).congr_deriv ?_
    have hexp_cancel : Real.exp (-2 * η * x) * Real.exp (2 * η * x) = 1 := by
      rw [← Real.exp_add]; simp
    dsimp [u'', u']; rw [← hu_eq_ext x hx.le]
    have hprod : Real.exp (-2 * η * x) * (Real.exp (2 * η * x) * (q x * extU u₀ x)) =
        q x * extU u₀ x := by
      rw [← mul_assoc, hexp_cancel, one_mul]
    rw [hprod]; ring
  have hu''_cont : ContinuousOn u'' (Set.Iio R₀) :=
    (continuousOn_const.mul (fun x hx ↦ (hu'_deriv x hx).continuousAt.continuousWithinAt)).add
      ((hq_cont₀.mono Iio_subset_Iic_self).mul ((hraw_cont u₀).mono Iio_subset_Iic_self))
  have hu_c2 : ContDiffOn ℝ 2 u (Set.Iio R₀) :=
    contDiffOn_two_of_hasDerivAt_on_Iio hu_deriv hu'_deriv hu''_cont
  have hu_tendsto : Tendsto u atBot (𝓝 1) := by
    have hsq : Tendsto (fun x ↦ (1 / (2 * η)) * ((∫ s in Set.Iic x, ‖q s‖) * ‖u₀‖))
        atBot (𝓝 0) := by
      simpa using ((tendsto_setIntegral_Iic_atBot hq_int₀.norm).mul_const ‖u₀‖).const_mul
        (1 / (2 * η))
    have hsub_zero : Tendsto (fun x ↦ u x - 1) atBot (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsq)
      filter_upwards [eventually_le_atBot R₀] with x hx
      rw [show u x - 1 = (1 / (2 * η)) *
          ∫ s in Set.Iic x, (1 - Real.exp (-2 * η * (x - s))) * (q s * extU u₀ s) by
        dsimp [u]; rw [hraw_eq u₀ hx]; ring, norm_mul, Real.norm_of_nonneg (by positivity)]
      gcongr; exact (hkern_int_bound hx (hext_cont u₀) (hext_norm u₀)).2
    simpa using hsub_zero.add_const 1
  have hu'_tendsto : Tendsto u' atBot (𝓝 0) := by
    have hsq : Tendsto (fun x ↦ (∫ s in Set.Iic x, ‖q s‖) * ‖u₀‖) atBot (𝓝 0) := by
      simpa using (tendsto_setIntegral_Iic_atBot hq_int₀.norm).mul_const ‖u₀‖
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsq)
    filter_upwards [eventually_le_atBot R₀] with x hx
    have hu'_eq : u' x = ∫ s in Set.Iic x, Real.exp (-2 * η * (x - s)) * (q s * extU u₀ s) := by
      dsimp [u', J₂]; rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hu'_eq]
    have hint_x : IntegrableOn (fun s ↦ ‖q s‖ * ‖u₀‖) (Set.Iic x) volume :=
      (hq_int₀.mono_set (Iic_subset_Iic.mpr hx)).norm.mul_const ‖u₀‖
    have hpt : ∀ s ∈ Set.Iic x,
        ‖Real.exp (-2 * η * (x - s)) * (q s * extU u₀ s)‖ ≤ ‖q s‖ * ‖u₀‖ := fun s hs ↦ by
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_of_le_one_left (by positivity)
        (Real.exp_le_one_iff.mpr (by have : s ≤ x := hs; nlinarith))).trans
        (mul_le_mul_of_nonneg_left (hext_norm u₀ s) (norm_nonneg _))
    have hint_e := hint_x.mono' (((Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub continuous_id))).continuousOn.mul
      ((hq_cont₀.mul (hext_cont u₀)).mono (Iic_subset_Iic.mpr hx))).aestronglyMeasurable
      measurableSet_Iic) ((ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall hpt))
    exact (norm_integral_le_integral_norm _).trans
      ((setIntegral_mono_on hint_e.norm hint_x measurableSet_Iic hpt).trans
        (integral_mul_const _ _).le)
  obtain ⟨R₂, hR₂_lt_R₀, hu_pos⟩ : ∃ R₂ < R₀, ∀ x ∈ Set.Iio R₂, 0 < u x := by
    rcases eventually_atBot.mp ((eventually_lt_atBot R₀).and
      (hu_tendsto.eventually (lt_mem_nhds zero_lt_one))) with ⟨B, hB⟩
    exact ⟨B, (hB B le_rfl).1, fun x hx ↦ (hB x hx.le).2⟩
  let φ : ℝ → ℝ := fun x ↦ Real.exp (η * x) * u x
  let φ' : ℝ → ℝ := fun x ↦ Real.exp (η * x) * (η * u x + u' x)
  have hφ_deriv : ∀ x ∈ Set.Iio R₀, HasDerivAt φ (φ' x) x := fun x hx ↦
    ((hasDerivAt_exp_const_mul η x).mul (hu_deriv x hx)).congr_deriv (by dsimp [φ']; ring)
  have hφ'_deriv : ∀ x ∈ Set.Iio R₀, HasDerivAt φ' ((η ^ 2 + q x) * φ x) x := fun x hx ↦
    ((hasDerivAt_exp_const_mul η x).mul
      (((hu_deriv x hx).const_mul η).add (hu'_deriv x hx))).congr_deriv (by dsimp [u'', φ]; ring)
  have hsub₂ : Set.Iio R₂ ⊆ Set.Iio R₀ := Iio_subset_Iio hR₂_lt_R₀.le
  refine ⟨R₂, hR₂_lt_R₀.trans hR₀_lt_R, φ,
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn.mul hu_c2).mono hsub₂,
    fun x hx ↦ mul_pos (Real.exp_pos _) (hu_pos x hx),
    fun x hx ↦ iteratedDeriv_two_eq_of_hasDerivAt_on_Iio
      (f'' := fun t ↦ (η ^ 2 + q t) * φ t) hφ_deriv (hsub₂ hx) (hφ'_deriv x (hsub₂ hx)),
    ?_, ?_⟩
  · refine hu_tendsto.congr' (Eventually.of_forall fun x ↦ ?_)
    dsimp [φ]; rw [← mul_assoc, ← Real.exp_add]; simp
  · have hlim : Tendsto (fun x ↦ η * u x + u' x) atBot (𝓝 η) := by
      simpa using (hu_tendsto.const_mul η).add hu'_tendsto
    refine hlim.congr' ?_
    filter_upwards [eventually_lt_atBot R₀] with x hx
    rw [(hφ_deriv x hx).deriv]; dsimp [φ']; rw [← mul_assoc, ← Real.exp_add]; simp

/-- Construction of a Jost fundamental pair $(\varphi, \psi)$ for $y'' = (\eta^2 + q(x)) y$ on
a sufficiently far left half-line $(-\infty, R_0)$, with Wronskian $\varphi \psi' - \varphi' \psi
= -2\eta$ and leading asymptotics $\varphi(x) \sim e^{\eta x}$, $\psi(x) \sim e^{-\eta x}$ as
$x \to -\infty$. -/
theorem exists_fundamental_pair {η R : ℝ} (hη : 0 < η)
    {q : ℝ → ℝ} (hq_cont : ContinuousOn q (Set.Iio R))
    (hq_int : IntegrableOn q (Set.Iio R) volume) :
    ∃ R₀ < R, ∃ φ ψ : ℝ → ℝ,
      ContDiffOn ℝ 2 φ (Set.Iio R₀) ∧
      ContDiffOn ℝ 2 ψ (Set.Iio R₀) ∧
      (∀ x ∈ Set.Iio R₀, iteratedDeriv 2 φ x = (η ^ 2 + q x) * φ x) ∧
      (∀ x ∈ Set.Iio R₀, iteratedDeriv 2 ψ x = (η ^ 2 + q x) * ψ x) ∧
      (∀ x ∈ Set.Iio R₀, φ x * deriv ψ x - deriv φ x * ψ x = -2 * η) ∧
      Tendsto (fun x ↦ Real.exp (-η * x) * φ x) atBot (𝓝 1) ∧
      Tendsto (fun x ↦ Real.exp (-η * x) * deriv φ x) atBot (𝓝 η) ∧
      Tendsto (fun x ↦ Real.exp (η * x) * ψ x) atBot (𝓝 1) ∧
      Tendsto (fun x ↦ Real.exp (η * x) * deriv ψ x) atBot (𝓝 (-η)) := by
  obtain ⟨R₁, hR₁_lt_R, φ, hφ_c2, hφ_pos, hφ_ode, hφ_lim, hdφ_lim⟩ :=
    exists_decaying_fundamental_solution hη hq_cont hq_int
  let R₀ : ℝ := R₁ - 1
  have hR₀_lt_R₁ : R₀ < R₁ := by dsimp [R₀]; linarith
  have hR₀_lt_R : R₀ < R := hR₀_lt_R₁.trans hR₁_lt_R
  have hsub : Set.Iio R₀ ⊆ Set.Iio R₁ := Iio_subset_Iio hR₀_lt_R₁.le
  let g : ℝ → ℝ := fun t ↦ (φ t ^ 2)⁻¹
  have hg_cont : ContinuousOn g (Set.Iio R₁) :=
    (hφ_c2.continuousOn.pow 2).inv₀ fun t ht ↦ pow_ne_zero 2 (hφ_pos t ht).ne'
  let K : ℝ → ℝ := fun x ↦ ∫ t in x..R₀, g t
  have hK_deriv : ∀ x ∈ Set.Iio R₁, HasDerivAt K (-g x) x := fun x hx ↦
    (intervalIntegral.integral_hasStrictDerivAt_left
      ((hg_cont.mono fun t (ht : t ∈ uIcc x R₀) ↦
        lt_of_le_of_lt ht.2 (max_lt hx hR₀_lt_R₁)).intervalIntegrable)
      ⟨Set.Iio R₁, Iio_mem_nhds hx, hg_cont.aestronglyMeasurable measurableSet_Iio⟩
      (hg_cont.continuousAt (Iio_mem_nhds hx))).hasDerivAt
  let ψ : ℝ → ℝ := fun x ↦ 2 * η * φ x * K x
  let ψ' : ℝ → ℝ := fun x ↦ 2 * η * deriv φ x * K x - 2 * η / φ x
  let ψ'' : ℝ → ℝ := fun x ↦ (η ^ 2 + q x) * ψ x
  have hψ_deriv : ∀ x ∈ Set.Iio R₁, HasDerivAt ψ (ψ' x) x := fun x hx ↦
    (((hasDerivAt_deriv_of_contDiffOn_two_Iio hφ_c2 hx).1.const_mul (2 * η)).mul
      (hK_deriv x hx)).congr_deriv (by have := (hφ_pos x hx).ne'; dsimp [ψ', g]; field_simp; ring)
  have hψ'_deriv : ∀ x ∈ Set.Iio R₁, HasDerivAt ψ' (ψ'' x) x := by
    intro x hx
    obtain ⟨hdφ, hdφ'⟩ := hasDerivAt_deriv_of_contDiffOn_two_Iio hφ_c2 hx
    rw [hφ_ode x hx] at hdφ'
    have hne : φ x ≠ 0 := (hφ_pos x hx).ne'
    have hdiv : HasDerivAt (fun t ↦ 2 * η / φ t) (-2 * η * deriv φ x / φ x ^ 2) x := by
      simpa [div_eq_mul_inv, mul_assoc] using (hdφ.inv hne).const_mul (2 * η)
    exact (((hdφ'.const_mul (2 * η)).mul (hK_deriv x hx)).sub hdiv).congr_deriv
      (by dsimp [ψ'', ψ, g]; field_simp; ring)
  have hψ_c2 : ContDiffOn ℝ 2 ψ (Set.Iio R₁) :=
    contDiffOn_two_of_hasDerivAt_on_Iio hψ_deriv hψ'_deriv
      ((continuousOn_const.add (hq_cont.mono (Iio_subset_Iio hR₁_lt_R.le))).mul
        fun x hx ↦ (hψ_deriv x hx).continuousAt.continuousWithinAt)
  have hexp_int_eval : ∀ a b : ℝ,
      ∫ t in a..b, Real.exp (-2 * η * t) =
        (1 / (2 * η)) * (Real.exp (-2 * η * a) - Real.exp (-2 * η * b)) := by
    intro a b
    have hd : ∀ t ∈ uIcc a b, HasDerivAt (fun s ↦ -(1 / (2 * η)) * Real.exp (-2 * η * s))
        (Real.exp (-2 * η * t)) t := fun t _ ↦
      ((hasDerivAt_exp_const_mul (-2 * η) t).const_mul (-(1 / (2 * η)))).congr_deriv
        (by have := hη.ne'; field_simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b)]
    ring
  have hK_lim : Tendsto (fun x ↦ 2 * η * Real.exp (2 * η * x) * K x) atBot (𝓝 1) := by
    have hg_asymp : Tendsto (fun t ↦ Real.exp (2 * η * t) * g t) atBot (𝓝 1) := by
      have hsq : Tendsto (fun t ↦ ((Real.exp (-η * t) * φ t) ^ 2)⁻¹) atBot (𝓝 ((1 ^ 2)⁻¹)) :=
        (hφ_lim.pow 2).inv₀ (by norm_num)
      rw [one_pow, inv_one] at hsq
      refine hsq.congr' (Eventually.of_forall fun t ↦ ?_)
      dsimp [g]; rw [mul_pow, mul_inv, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 2; ring
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ : ℝ := ε / 3
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨B, hB_le_R₀, hB_est⟩ :
        ∃ B ≤ R₀, ∀ t ≤ B, ‖Real.exp (2 * η * t) * g t - 1‖ ≤ δ := by
      rcases eventually_atBot.mp ((eventually_le_atBot R₀).and
        (hg_asymp.eventually (Metric.closedBall_mem_nhds 1 hδ_pos))) with ⟨B, hB⟩
      exact ⟨B, (hB B le_rfl).1, fun t ht ↦ by
        simpa [Real.dist_eq, Real.norm_eq_abs] using (hB t ht).2⟩
    have hexp_atBot : Tendsto (fun x ↦ Real.exp (2 * η * x)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by positivity))
    have ht1 : Tendsto (fun x ↦ Real.exp (2 * η * x) * Real.exp (-2 * η * B)) atBot (𝓝 0) := by
      simpa using hexp_atBot.mul_const (Real.exp (-2 * η * B))
    have ht2 : Tendsto (fun x ↦ 2 * η * Real.exp (2 * η * x) * ∫ t in B..R₀, g t) atBot (𝓝 0) := by
      simpa using (hexp_atBot.const_mul (2 * η)).mul_const (∫ t in B..R₀, g t)
    filter_upwards [eventually_le_atBot B, ht1.eventually (Metric.ball_mem_nhds 0 hδ_pos),
      ht2.eventually (Metric.ball_mem_nhds 0 hδ_pos)] with x hxB h1 h2
    rw [Real.dist_eq, ← Real.norm_eq_abs]
    have hg_int_xB : IntervalIntegrable g volume x B :=
      (hg_cont.mono fun t (ht : t ∈ uIcc x B) ↦ lt_of_le_of_lt ht.2
        (((max_le hxB le_rfl).trans hB_le_R₀).trans_lt hR₀_lt_R₁)).intervalIntegrable
    have hg_int_BR₀ : IntervalIntegrable g volume B R₀ :=
      (hg_cont.mono fun t (ht : t ∈ uIcc B R₀) ↦ lt_of_le_of_lt ht.2
        ((max_le hB_le_R₀ le_rfl).trans_lt hR₀_lt_R₁)).intervalIntegrable
    have hK_split : K x = (∫ t in x..B, g t) + ∫ t in B..R₀, g t :=
      (intervalIntegral.integral_add_adjacent_intervals hg_int_xB hg_int_BR₀).symm
    let r : ℝ → ℝ := fun t ↦ g t - Real.exp (-2 * η * t)
    have hexp_int_xB : IntervalIntegrable (fun t ↦ Real.exp (-2 * η * t)) volume x B :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable x B
    have hr_int_xB : IntervalIntegrable r volume x B := hg_int_xB.sub hexp_int_xB
    have hg_decomp : ∫ t in x..B, g t =
        (∫ t in x..B, Real.exp (-2 * η * t)) + ∫ t in x..B, r t := by
      rw [← intervalIntegral.integral_add hexp_int_xB hr_int_xB]
      exact intervalIntegral.integral_congr fun t _ ↦ by dsimp [r]; ring
    have hr_bound : ‖∫ t in x..B, r t‖ ≤ (δ / (2 * η)) * Real.exp (-2 * η * x) := by
      have hle1 : ‖∫ t in x..B, r t‖ ≤ ∫ t in x..B, δ * Real.exp (-2 * η * t) := by
        refine (intervalIntegral.norm_integral_le_integral_norm hxB).trans
          (intervalIntegral.integral_mono_on hxB hr_int_xB.norm (hexp_int_xB.const_mul δ)
            fun t ht ↦ ?_)
        have hc : Real.exp (2 * η * t) * Real.exp (-2 * η * t) = 1 := by rw [← Real.exp_add]; simp
        have hrel : r t = (Real.exp (2 * η * t) * g t - 1) * Real.exp (-2 * η * t) := by
          dsimp [r]; calc
            g t - Real.exp (-2 * η * t)
              = (Real.exp (2 * η * t) * Real.exp (-2 * η * t)) * g t - Real.exp (-2 * η * t) := by
                rw [hc, one_mul]
            _ = _ := by ring
        rw [hrel, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_right (hB_est t ht.2) (Real.exp_pos _).le
      rw [intervalIntegral.integral_const_mul, hexp_int_eval x B] at hle1
      have hpos_B : 0 ≤ δ * ((1 / (2 * η)) * Real.exp (-2 * η * B)) := by positivity
      linarith [show δ * ((1 / (2 * η)) * (Real.exp (-2 * η * x) - Real.exp (-2 * η * B))) =
        (δ / (2 * η)) * Real.exp (-2 * η * x) - δ * ((1 / (2 * η)) * Real.exp (-2 * η * B)) by ring]
    have halg : 2 * η * Real.exp (2 * η * x) * K x - 1 =
        -(Real.exp (2 * η * x) * Real.exp (-2 * η * B)) +
          2 * η * Real.exp (2 * η * x) * (∫ t in x..B, r t) +
          2 * η * Real.exp (2 * η * x) * ∫ t in B..R₀, g t := by
      have hc : Real.exp (2 * η * x) * Real.exp (-2 * η * x) = 1 := by rw [← Real.exp_add]; simp
      have hη_inv : (2 * η) * (1 / (2 * η)) = 1 := by have := hη.ne'; field_simp
      calc
        2 * η * Real.exp (2 * η * x) * K x - 1
          = Real.exp (2 * η * x) * (((2 * η) * (1 / (2 * η))) *
              (Real.exp (-2 * η * x) - Real.exp (-2 * η * B)) +
              2 * η * (∫ t in x..B, r t) + 2 * η * ∫ t in B..R₀, g t) - 1 := by
            rw [hK_split, hg_decomp, hexp_int_eval x B]; ring
        _ = (Real.exp (2 * η * x) * Real.exp (-2 * η * x) - 1) -
              Real.exp (2 * η * x) * Real.exp (-2 * η * B) +
              2 * η * Real.exp (2 * η * x) * (∫ t in x..B, r t) +
              2 * η * Real.exp (2 * η * x) * ∫ t in B..R₀, g t := by rw [hη_inv]; ring
        _ = _ := by rw [hc]; ring
    have hmid : ‖2 * η * Real.exp (2 * η * x) * ∫ t in x..B, r t‖ ≤ δ := by
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (Real.exp_pos _).le]
      calc
        2 * η * Real.exp (2 * η * x) * ‖∫ t in x..B, r t‖
          ≤ 2 * η * Real.exp (2 * η * x) * ((δ / (2 * η)) * Real.exp (-2 * η * x)) := by gcongr
        _ = δ * (Real.exp (2 * η * x) * Real.exp (-2 * η * x)) := by have := hη.ne'; field_simp
        _ = δ := by rw [← Real.exp_add]; simp
    have h1' : ‖Real.exp (2 * η * x) * Real.exp (-2 * η * B)‖ < δ := by
      simpa [Real.dist_eq, Real.norm_eq_abs] using h1
    have h2' : ‖2 * η * Real.exp (2 * η * x) * ∫ t in B..R₀, g t‖ < δ := by
      simpa [Real.dist_eq, Real.norm_eq_abs] using h2
    rw [halg]
    have htri := norm_add₃_le (a := -(Real.exp (2 * η * x) * Real.exp (-2 * η * B)))
      (b := 2 * η * Real.exp (2 * η * x) * (∫ t in x..B, r t))
      (c := 2 * η * Real.exp (2 * η * x) * ∫ t in B..R₀, g t)
    rw [norm_neg] at htri
    have hsum : ‖Real.exp (2 * η * x) * Real.exp (-2 * η * B)‖ +
        ‖2 * η * Real.exp (2 * η * x) * ∫ t in x..B, r t‖ +
        ‖2 * η * Real.exp (2 * η * x) * ∫ t in B..R₀, g t‖ < ε := by
      have : δ + δ + δ = ε := by dsimp [δ]; ring
      linarith
    exact htri.trans_lt hsum
  refine ⟨R₀, hR₀_lt_R, φ, ψ, hφ_c2.mono hsub, hψ_c2.mono hsub,
    fun x hx ↦ hφ_ode x (hsub hx),
    fun x hx ↦ iteratedDeriv_two_eq_of_hasDerivAt_on_Iio hψ_deriv (hsub hx)
      (hψ'_deriv x (hsub hx)),
    ?_, hφ_lim, hdφ_lim, ?_, ?_⟩
  · intro x hx
    rw [(hψ_deriv x (hsub hx)).deriv]; have := (hφ_pos x (hsub hx)).ne'; dsimp [ψ', ψ]
    field_simp; ring
  · have hmul := hφ_lim.mul hK_lim; rw [one_mul] at hmul
    refine hmul.congr' (Eventually.of_forall fun x ↦ ?_)
    dsimp [ψ]
    have hc : Real.exp (η * x) = Real.exp (-η * x) * Real.exp (2 * η * x) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      (Real.exp (-η * x) * φ x) * (2 * η * Real.exp (2 * η * x) * K x)
        = (Real.exp (-η * x) * Real.exp (2 * η * x)) * (2 * η * φ x * K x) := by ring
      _ = Real.exp (η * x) * (2 * η * φ x * K x) := by rw [← hc]
  · have hinv : Tendsto (fun x ↦ 2 * η * (Real.exp (-η * x) * φ x)⁻¹) atBot (𝓝 (2 * η)) := by
      simpa using (hφ_lim.inv₀ one_ne_zero).const_mul (2 * η)
    have hsub_lim : Tendsto
        (fun x ↦ (Real.exp (-η * x) * deriv φ x) * (2 * η * Real.exp (2 * η * x) * K x) -
          2 * η * (Real.exp (-η * x) * φ x)⁻¹) atBot (𝓝 (η * 1 - 2 * η)) :=
      (hdφ_lim.mul hK_lim).sub hinv
    rw [show η * 1 - 2 * η = -η by ring] at hsub_lim
    refine hsub_lim.congr' ?_
    filter_upwards [eventually_lt_atBot R₁] with x hx
    rw [(hψ_deriv x hx).deriv]; dsimp [ψ']
    have hc : Real.exp (η * x) = Real.exp (-η * x) * Real.exp (2 * η * x) := by
      rw [← Real.exp_add]; congr 1; ring
    have hc2 : (Real.exp (-η * x) * φ x)⁻¹ = Real.exp (η * x) / φ x := by
      rw [mul_inv, ← Real.exp_neg, div_eq_mul_inv]; congr 2; ring
    rw [hc2]
    calc
      (Real.exp (-η * x) * deriv φ x) * (2 * η * Real.exp (2 * η * x) * K x) -
          2 * η * (Real.exp (η * x) / φ x)
        = (Real.exp (-η * x) * Real.exp (2 * η * x)) * (2 * η * deriv φ x * K x) -
            Real.exp (η * x) * (2 * η / φ x) := by ring
      _ = Real.exp (η * x) * (2 * η * deriv φ x * K x - 2 * η / φ x) := by rw [← hc]; ring

end Papers.arxiv_2606_16544
