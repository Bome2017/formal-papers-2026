module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shijun Liao, "Spatial symmetry invariance
   of solution of Kolmogorov flow", arXiv:2603.04447 (v1), https://arxiv.org/abs/2603.04447,
   DOI: https://doi.org/10.1134/S0040577926080039. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_04447.PeriodicCalculus

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Periodic Harmonic Uniqueness and Involutive Symmetry Cancellation on the Torus

This module establishes Liouville-type uniqueness for $2\pi$-periodic harmonic functions on
$\mathbb{R}^2$ and $\mathbb{R}^3$ ($\Delta \varphi = 0 \implies \varphi = \mathrm{const}$) via
periodic integration by parts on $[0, 2\pi]^d$, together with the involutive symmetry cancellation
corollary: whenever $T^2 = \mathrm{id}$ modulo $2\pi\mathbb{Z}^d$ and $\Delta(\varphi \circ T) =
\Delta \varphi$, the constant difference vanishes automatically ($\varphi \circ T = \varphi$).

## Main declarations

* `intervalIntegral_deriv_sq_eq_neg_of_periodic`: 1D periodic integration by parts
  $\int_0^{2\pi} (g'(s))^2 \, ds = -\int_0^{2\pi} g(s) g''(s) \, ds$.
* `constant_of_laplacian_eq_zero_of_periodic2D`, `constant_of_laplacian_eq_zero_of_periodic3D`:
  Liouville uniqueness for $2\pi$-periodic $C^2$ harmonic functions in dimensions $2$ and $3$.
* `eq_comp_of_laplacian_sub_eq_zero_of_involutive2D`,
  `eq_comp_of_laplacian_sub_eq_zero_of_involutive3D`: elliptic uniqueness of involutive
  symmetries $\varphi(T x) = \varphi(x)$ from $\Delta(\varphi \circ T) = \Delta \varphi$.

## Source correspondence

* `symmetry-NS-8.tex` (`arXiv:2603.04447v1`):
  - Elliptic uniqueness step $\nabla^2 \delta = 0 \implies \delta = 0$ in 2D Lemma 2
    (`\label{symmetry:1}`, lines 256–259 and 303–306) and
    3D Appendix Lemma B (`\label{symmetry:n}`, lines 516–517 and 536).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_04447

open EuclideanSpace InnerProductSpace MeasureTheory Set
open scoped ContDiff Laplacian Topology

section PeriodicHarmonic

/-- One-dimensional periodic integration by parts: for a $2\pi$-periodic $C^2$ function
$g : \mathbb{R} \to \mathbb{R}$,
$\int_0^{2\pi} (g'(s))^2 \, ds = -\int_0^{2\pi} g(s) g''(s) \, ds$. -/
theorem intervalIntegral_deriv_sq_eq_neg_of_periodic {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hper : Function.Periodic g (2 * Real.pi)) :
    ∫ s in (0 : ℝ)..2 * Real.pi, (deriv g s) ^ 2 =
      - ∫ s in (0 : ℝ)..2 * Real.pi, g s * deriv (deriv g) s := by
  have hg1 : ContDiff ℝ 1 (deriv g) := hg.deriv'
  have hdiff_g : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hdiff_dg : Differentiable ℝ (deriv g) := hg1.differentiable one_ne_zero
  have hper_dg : Function.Periodic (deriv g) (2 * Real.pi) := fun s ↦ by
    have hcomp : (fun u ↦ g (u + 2 * Real.pi)) = g := funext fun u ↦ hper u
    simpa [hcomp] using (deriv_comp_add_const g (2 * Real.pi) s).symm
  have hderiv_prod : ∀ s ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun u ↦ g u * deriv g u)
        ((deriv g s) ^ 2 + g s * deriv (deriv g) s) s := fun s _ ↦ by
    have hmul := (hdiff_g s).hasDerivAt.fun_mul (hdiff_dg s).hasDerivAt
    convert hmul using 1
    ring
  have hint_prod : IntervalIntegrable
      (fun s ↦ (deriv g s) ^ 2 + g s * deriv (deriv g) s) volume 0 (2 * Real.pi) :=
    ((hg1.continuous.pow 2).add
      (hg.continuous.mul (hg1.continuous_deriv le_rfl))).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_prod hint_prod
  have hbdry : g (2 * Real.pi) * deriv g (2 * Real.pi) - g 0 * deriv g 0 = 0 := by
    have h1 : g (2 * Real.pi) = g 0 := by simpa using hper 0
    have h2 : deriv g (2 * Real.pi) = deriv g 0 := by simpa using hper_dg 0
    rw [h1, h2, sub_self]
  rw [hbdry] at hftc
  have hint1 : IntervalIntegrable (fun s ↦ (deriv g s) ^ 2) volume 0 (2 * Real.pi) :=
    (hg1.continuous.pow 2).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun s ↦ g s * deriv (deriv g) s) volume 0 (2 * Real.pi) :=
    (hg.continuous.mul (hg1.continuous_deriv le_rfl)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  linarith

private lemma line_slice_contDiff {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ContDiff ℝ 2 (fun s : ℝ ↦ φ (x + s • single i 1)) :=
  hφ.comp (contDiff_const.add (contDiff_id.smul contDiff_const))

private lemma line_slice_periodic {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hper : ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      φ (x + (2 * Real.pi) • single i 1) = φ x)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    Function.Periodic (fun s : ℝ ↦ φ (x + s • single i 1)) (2 * Real.pi) := fun s ↦ by
  dsimp only
  rw [add_smul, ← add_assoc, hper i]

private lemma line_slice_energy_identity {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 2 φ)
    (hper : ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      φ (x + (2 * Real.pi) • single i 1) = φ x)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ∫ s in (0 : ℝ)..2 * Real.pi, (partialCoord i φ (x + s • single i 1)) ^ 2 =
      - ∫ s in (0 : ℝ)..2 * Real.pi,
        φ (x + s • single i 1) * partialCoord2 i i φ (x + s • single i 1) := by
  have h0 := intervalIntegral_deriv_sq_eq_neg_of_periodic
    (line_slice_contDiff hφ x i) (line_slice_periodic hper x i)
  have hshift : ∀ s : ℝ, (fun r : ℝ ↦ φ (x + r • single i 1)) =
      fun r ↦ φ ((x + s • single i 1) + (r - s) • single i 1) := fun s ↦ funext fun r ↦ by
    rw [add_assoc, ← add_smul, add_sub_cancel]
  have h1 : ∀ s : ℝ, deriv (fun r : ℝ ↦ φ (x + r • single i 1)) s =
      partialCoord i φ (x + s • single i 1) := fun s ↦ by
    rw [hshift s, deriv_comp_sub_const (fun u ↦ φ ((x + s • single i 1) + u • single i 1)) s,
      sub_self, ← partialCoord_eq_deriv_add_single (hφ.differentiable (by norm_num) _) i]
  have h2 : ∀ s : ℝ, deriv (deriv (fun r : ℝ ↦ φ (x + r • single i 1))) s =
      partialCoord2 i i φ (x + s • single i 1) := fun s ↦ by
    have hderiv_shift : deriv (fun r : ℝ ↦ φ (x + r • single i 1)) =
        fun r ↦ deriv (fun u ↦ φ ((x + s • single i 1) + u • single i 1)) (r - s) :=
      funext fun r ↦ by
        rw [hshift s]
        exact deriv_comp_sub_const (fun u ↦ φ ((x + s • single i 1) + u • single i 1)) s r
    rw [hderiv_shift,
      deriv_comp_sub_const (deriv (fun u ↦ φ ((x + s • single i 1) + u • single i 1))) s,
      sub_self, ← partialCoord2_diag_eq_deriv_deriv hφ i]
  simp_rw [h1, h2] at h0
  exact h0

private noncomputable def mkVec2 (x₀ x₁ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x₀, x₁]

private lemma mkVec2_add_single_zero (x₀ x₁ s : ℝ) :
    mkVec2 x₀ x₁ + s • single 0 1 = mkVec2 (x₀ + s) x₁ := by
  ext i; fin_cases i <;> simp [mkVec2]

private lemma mkVec2_add_single_one (x₀ x₁ s : ℝ) :
    mkVec2 x₀ x₁ + s • single 1 1 = mkVec2 x₀ (x₁ + s) := by
  ext i; fin_cases i <;> simp [mkVec2]

private noncomputable def mkVec3 (x₀ x₁ x₂ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x₀, x₁, x₂]

private lemma mkVec3_add_single_zero (x₀ x₁ x₂ s : ℝ) :
    mkVec3 x₀ x₁ x₂ + s • single 0 1 = mkVec3 (x₀ + s) x₁ x₂ := by
  ext i; fin_cases i <;> simp [mkVec3]

private lemma mkVec3_add_single_one (x₀ x₁ x₂ s : ℝ) :
    mkVec3 x₀ x₁ x₂ + s • single 1 1 = mkVec3 x₀ (x₁ + s) x₂ := by
  ext i; fin_cases i <;> simp [mkVec3]

private lemma mkVec3_add_single_two (x₀ x₁ x₂ s : ℝ) :
    mkVec3 x₀ x₁ x₂ + s • single 2 1 = mkVec3 x₀ x₁ (x₂ + s) := by
  ext i; fin_cases i <;> simp [mkVec3]

private lemma continuous_mkVec2 : Continuous fun p : ℝ × ℝ ↦ mkVec2 p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

private lemma continuous_mkVec3 :
    Continuous fun p : ℝ × ℝ × ℝ ↦ mkVec3 p.1 p.2.1 p.2.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_fst.comp continuous_snd
  · exact continuous_snd.comp continuous_snd

private lemma zero_intervalIntegral_eq_zero_of_nonneg {f : ℝ → ℝ}
    (hf : Continuous f) (hnonneg : ∀ s, 0 ≤ f s)
    (hint : ∫ s in (0 : ℝ)..2 * Real.pi, f s = 0) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 2 * Real.pi) : f s = 0 := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [intervalIntegral.integral_of_le hpi] at hint
  have hae : f =ᵐ[volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall hnonneg) hf.integrableOn_Ioc).mp hint
  by_contra hne
  have hpos : 0 < f s := lt_of_le_of_ne (hnonneg s) (Ne.symm hne)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hf.continuousAt.eventually (lt_mem_nhds hpos))
  let m : ℝ := min (δ / 2) (Real.pi / 2)
  have hm_pos : 0 < m := lt_min (by linarith) (by positivity)
  have hm_lt_δ : m < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hm_le_pi : m ≤ Real.pi / 2 := min_le_right _ _
  have hex : ∃ y : ℝ, y ∈ Ioo (0 : ℝ) (2 * Real.pi) ∩ {z | 0 < f z} := by
    by_cases hs_mid : s ≤ Real.pi
    · refine ⟨s + m, ⟨by linarith, by linarith⟩, hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, show s + m - s = m by ring, abs_of_pos hm_pos]
      exact hm_lt_δ
    · refine ⟨s - m, ⟨by linarith, by linarith⟩, hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, show s - m - s = -m by ring, abs_neg, abs_of_pos hm_pos]
      exact hm_lt_δ
  obtain ⟨y, hy⟩ := hex
  have hopen : IsOpen (Ioo (0 : ℝ) (2 * Real.pi) ∩ {z | 0 < f z}) :=
    isOpen_Ioo.inter (isOpen_lt continuous_const hf)
  have hvol_pos : 0 < volume (Ioo (0 : ℝ) (2 * Real.pi) ∩ {z | 0 < f z}) :=
    hopen.measure_pos volume ⟨y, hy⟩
  have hae_meas : volume ({z : ℝ | f z ≠ 0} ∩ Ioc (0 : ℝ) (2 * Real.pi)) = 0 := by
    have h1 : (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) {z : ℝ | f z ≠ 0} = 0 := ae_iff.mp hae
    have hmeas : MeasurableSet {z : ℝ | f z ≠ 0} :=
      (hf.measurable (measurableSet_singleton 0)).compl
    rwa [Measure.restrict_apply hmeas] at h1
  have hsub : Ioo (0 : ℝ) (2 * Real.pi) ∩ {z | 0 < f z} ⊆
      {z : ℝ | f z ≠ 0} ∩ Ioc (0 : ℝ) (2 * Real.pi) := by
    intro u hu
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hu ⊢
    exact ⟨ne_of_gt hu.2, Ioo_subset_Ioc_self hu.1⟩
  have hvol_zero : volume (Ioo (0 : ℝ) (2 * Real.pi) ∩ {z | 0 < f z}) = 0 :=
    measure_mono_null hsub hae_meas
  exact (ne_of_gt hvol_pos) hvol_zero

private lemma periodic_reduce_to_Icc (x : ℝ) :
    ∃ (k : ℤ) (r : ℝ), 0 ≤ r ∧ r ≤ 2 * Real.pi ∧ x = r + k * (2 * Real.pi) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊x / (2 * Real.pi)⌋
  refine ⟨k, x - k * (2 * Real.pi), ?_, ?_, by ring⟩
  · have hk : (k : ℝ) ≤ x / (2 * Real.pi) := Int.floor_le (x / (2 * Real.pi))
    have := (le_div_iff₀ hpi).mp hk
    linarith
  · have hk : x / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one (x / (2 * Real.pi))
    have := (div_lt_iff₀ hpi).mp hk
    linarith

private lemma periodic_shift_int {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hper : ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      f (x + (2 * Real.pi) • single i 1) = f x)
    (i : Fin d) (k : ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    f (x + (k * (2 * Real.pi)) • single i 1) = f x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    have hstep : x + (((n : ℝ) + 1) * (2 * Real.pi)) • single i (1 : ℝ) =
        (x + ((n : ℝ) * (2 * Real.pi)) • single i 1) + (2 * Real.pi) • single i 1 := by
      rw [add_mul, one_mul, add_smul, add_assoc]
    rw [hstep, hper i, ih]
  | pred n ih =>
    push_cast at ih ⊢
    have hstep : x + (-(n : ℝ) * (2 * Real.pi)) • single i (1 : ℝ) =
        (x + ((-(n : ℝ) - 1) * (2 * Real.pi)) • single i 1) +
          (2 * Real.pi) • single i 1 := by
      have hscalar : -(n : ℝ) * (2 * Real.pi) =
          (-(n : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi := by ring
      rw [hscalar, add_smul, add_assoc]
    have h0 := hper i (x + ((-(n : ℝ) - 1) * (2 * Real.pi)) • single i 1)
    rw [← hstep, ih] at h0
    exact h0.symm

private lemma partialCoord_periodic {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Differentiable ℝ φ)
    (hper : ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      φ (x + (2 * Real.pi) • single i 1) = φ x)
    (j i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    partialCoord j φ (x + (2 * Real.pi) • single i 1) = partialCoord j φ x := by
  let v : EuclideanSpace ℝ (Fin d) := (2 * Real.pi) • single i 1
  have hshift : (fun y : EuclideanSpace ℝ (Fin d) ↦ φ (y + v)) = φ :=
    funext fun y ↦ hper i y
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ φ (y + v))
      (fderiv ℝ φ (x + v)) x :=
    (hφ (x + v)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const v)
  have hfd : fderiv ℝ φ (x + v) = fderiv ℝ φ x := by
    rw [← hcomp.fderiv, hshift]
  rw [partialCoord_apply, hfd, partialCoord_apply]

private lemma intervalIntegral_swap_continuous (f : ℝ → ℝ → ℝ)
    (hf : Continuous fun p : ℝ × ℝ ↦ f p.1 p.2) :
    (∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (0 : ℝ)..2 * Real.pi, f x y) =
      ∫ y in (0 : ℝ)..2 * Real.pi, ∫ x in (0 : ℝ)..2 * Real.pi, f x y := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  simp_rw [intervalIntegral.integral_of_le hpi]
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  have hfin : IsFiniteMeasure (μ.prod μ) := by infer_instance
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hf.continuousOn
  have hint : Integrable (Function.uncurry f) (μ.prod μ) := by
    refine Integrable.of_bound hf.aestronglyMeasurable C ?_
    have hae_x : ∀ᵐ x ∂μ, x ∈ Ioc (0 : ℝ) (2 * Real.pi) := ae_restrict_mem measurableSet_Ioc
    have hae_prod : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ),
        p ∈ Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Ioc (0 : ℝ) (2 * Real.pi) :=
      Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.prod measurableSet_Ioc) |>.mpr
        (hae_x.mono fun x hx ↦ hae_x.mono fun y hy ↦ ⟨hx, hy⟩)
    exact hae_prod.mono fun p hp ↦
      hC p (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self hp)
  exact MeasureTheory.integral_integral_swap hint

private lemma continuous_partialCoord_of_contDiff2 {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (i : Fin d) : Continuous (partialCoord i φ) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (m := 1) (by norm_num)
  exact (h1.clm_apply contDiff_const).continuous

private lemma continuous_partialCoord2_of_contDiff2 {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (i j : Fin d) : Continuous (partialCoord2 i j φ) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (m := 1) (by norm_num)
  have h2 : ContDiff ℝ 1 (partialCoord j φ) := h1.clm_apply contDiff_const
  have h3 : ContDiff ℝ 0 (fderiv ℝ (partialCoord j φ)) := h2.fderiv_right (m := 0) (by norm_num)
  exact (h3.clm_apply contDiff_const).continuous

/-- Liouville / harmonic uniqueness on the 2D periodic torus: any $C^2$ function on $\mathbb{R}^2$
that is $2\pi$-periodic in both coordinates and satisfies $\Delta \varphi = 0$ is constant. -/
theorem constant_of_laplacian_eq_zero_of_periodic2D {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiff ℝ 2 φ)
    (hper : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)),
      φ (x + (2 * Real.pi) • single i 1) = φ x)
    (hharm : ∀ x, Δ φ x = 0) :
    ∃ c : ℝ, ∀ x, φ x = c := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hpc_cont : ∀ i : Fin 2, Continuous (partialCoord i φ) :=
    continuous_partialCoord_of_contDiff2 hφ
  have hpc2_cont : ∀ i : Fin 2, Continuous (partialCoord2 i i φ) := fun i ↦
    continuous_partialCoord2_of_contDiff2 hφ i i
  let g : Fin 2 → ℝ → ℝ → ℝ := fun i x₀ x₁ ↦
    φ (mkVec2 x₀ x₁) * partialCoord2 i i φ (mkVec2 x₀ x₁)
  have hg_cont : ∀ i : Fin 2, Continuous fun p : ℝ × ℝ ↦ g i p.1 p.2 := fun i ↦
    (hφ.continuous.comp continuous_mkVec2).mul ((hpc2_cont i).comp continuous_mkVec2)
  let I0 : ℝ := ∫ x₁ in (0 : ℝ)..2 * Real.pi,
    ∫ x₀ in (0 : ℝ)..2 * Real.pi, (partialCoord 0 φ (mkVec2 x₀ x₁)) ^ 2
  let I1 : ℝ := ∫ x₀ in (0 : ℝ)..2 * Real.pi,
    ∫ x₁ in (0 : ℝ)..2 * Real.pi, (partialCoord 1 φ (mkVec2 x₀ x₁)) ^ 2
  have hI0 : I0 = - ∫ x₁ in (0 : ℝ)..2 * Real.pi, ∫ x₀ in (0 : ℝ)..2 * Real.pi, g 0 x₀ x₁ := by
    dsimp only [I0, g]
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x₁ _ ↦ ?_
    simpa [mkVec2_add_single_zero] using line_slice_energy_identity hφ hper (mkVec2 0 x₁) 0
  have hI1 : I1 = - ∫ x₁ in (0 : ℝ)..2 * Real.pi, ∫ x₀ in (0 : ℝ)..2 * Real.pi, g 1 x₀ x₁ := by
    have h1 : I1 = - ∫ x₀ in (0 : ℝ)..2 * Real.pi, ∫ x₁ in (0 : ℝ)..2 * Real.pi, g 1 x₀ x₁ := by
      dsimp only [I1, g]
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x₀ _ ↦ ?_
      simpa [mkVec2_add_single_one] using line_slice_energy_identity hφ hper (mkVec2 x₀ 0) 1
    rw [h1, intervalIntegral_swap_continuous (g 1) (hg_cont 1)]
  have hsum_zero : I0 + I1 = 0 := by
    rw [hI0, hI1]
    have hint_a : IntervalIntegrable (fun x₁ : ℝ ↦
        ∫ x₀ in (0 : ℝ)..2 * Real.pi, g 0 x₀ x₁) volume 0 (2 * Real.pi) :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x₁ x₀ ↦ g 0 x₀ x₁)
        ((hg_cont 0).comp (continuous_snd.prodMk continuous_fst))
        0 (2 * Real.pi)).intervalIntegrable _ _
    have hint_b : IntervalIntegrable (fun x₁ : ℝ ↦
        ∫ x₀ in (0 : ℝ)..2 * Real.pi, g 1 x₀ x₁) volume 0 (2 * Real.pi) :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x₁ x₀ ↦ g 1 x₀ x₁)
        ((hg_cont 1).comp (continuous_snd.prodMk continuous_fst))
        0 (2 * Real.pi)).intervalIntegrable _ _
    rw [← neg_add, ← intervalIntegral.integral_add hint_a hint_b]
    have hinner_zero : ∀ x₁ : ℝ,
        (∫ x₀ in (0 : ℝ)..2 * Real.pi, g 0 x₀ x₁) +
        (∫ x₀ in (0 : ℝ)..2 * Real.pi, g 1 x₀ x₁) = 0 := fun x₁ ↦ by
      have ha0 : IntervalIntegrable (fun x₀ : ℝ ↦ g 0 x₀ x₁) volume 0 (2 * Real.pi) :=
        ((hg_cont 0).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
      have hb0 : IntervalIntegrable (fun x₀ : ℝ ↦ g 1 x₀ x₁) volume 0 (2 * Real.pi) :=
        ((hg_cont 1).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
      rw [← intervalIntegral.integral_add ha0 hb0]
      have hpt : ∀ x₀ : ℝ, g 0 x₀ x₁ + g 1 x₀ x₁ = 0 := fun x₀ ↦ by
        have hlap := hharm (mkVec2 x₀ x₁)
        rw [laplacian_vec2_eq ((hφ.fderiv_right (m := 1) (by norm_num)).differentiable
          one_ne_zero _)] at hlap
        dsimp [g]
        calc φ (mkVec2 x₀ x₁) * partialCoord2 0 0 φ (mkVec2 x₀ x₁) +
              φ (mkVec2 x₀ x₁) * partialCoord2 1 1 φ (mkVec2 x₀ x₁)
            = φ (mkVec2 x₀ x₁) * (partialCoord2 0 0 φ (mkVec2 x₀ x₁) +
                partialCoord2 1 1 φ (mkVec2 x₀ x₁)) := by ring
          _ = φ (mkVec2 x₀ x₁) * 0 := by rw [hlap]
          _ = 0 := mul_zero _
      simp_rw [hpt, intervalIntegral.integral_zero]
    simp_rw [hinner_zero, intervalIntegral.integral_zero, neg_zero]
  have hI0_nonneg : 0 ≤ I0 :=
    intervalIntegral.integral_nonneg hpi fun _ _ ↦
      intervalIntegral.integral_nonneg hpi fun _ _ ↦ sq_nonneg _
  have hI1_nonneg : 0 ≤ I1 :=
    intervalIntegral.integral_nonneg hpi fun _ _ ↦
      intervalIntegral.integral_nonneg hpi fun _ _ ↦ sq_nonneg _
  have hI0_zero : I0 = 0 := by linarith
  have hI1_zero : I1 = 0 := by linarith
  have hpc0_box : ∀ r₀ r₁ : ℝ, 0 ≤ r₀ → r₀ ≤ 2 * Real.pi → 0 ≤ r₁ → r₁ ≤ 2 * Real.pi →
      partialCoord 0 φ (mkVec2 r₀ r₁) = 0 := by
    intro r₀ r₁ hr₀0 hr₀1 hr₁0 hr₁1
    have hout_cont : Continuous fun x₁ : ℝ ↦
        ∫ x₀ in (0 : ℝ)..2 * Real.pi, (partialCoord 0 φ (mkVec2 x₀ x₁)) ^ 2 :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x₁ x₀ ↦ (partialCoord 0 φ (mkVec2 x₀ x₁)) ^ 2)
        (by convert (((hpc_cont 0).comp (continuous_mkVec2.comp
          (continuous_snd.prodMk continuous_fst))).pow 2); ext p; rfl) 0 (2 * Real.pi)
    have hout_r₁ := zero_intervalIntegral_eq_zero_of_nonneg hout_cont (fun _ ↦
      intervalIntegral.integral_nonneg hpi fun _ _ ↦ sq_nonneg _) hI0_zero hr₁0 hr₁1
    have hin_cont : Continuous fun x₀ : ℝ ↦ (partialCoord 0 φ (mkVec2 x₀ r₁)) ^ 2 :=
      ((hpc_cont 0).comp (continuous_mkVec2.comp (continuous_id.prodMk continuous_const))).pow 2
    exact sq_eq_zero_iff.mp (zero_intervalIntegral_eq_zero_of_nonneg hin_cont
      (fun _ ↦ sq_nonneg _) hout_r₁ hr₀0 hr₀1)
  have hpc1_box : ∀ r₀ r₁ : ℝ, 0 ≤ r₀ → r₀ ≤ 2 * Real.pi → 0 ≤ r₁ → r₁ ≤ 2 * Real.pi →
      partialCoord 1 φ (mkVec2 r₀ r₁) = 0 := by
    intro r₀ r₁ hr₀0 hr₀1 hr₁0 hr₁1
    have hout_cont : Continuous fun x₀ : ℝ ↦
        ∫ x₁ in (0 : ℝ)..2 * Real.pi, (partialCoord 1 φ (mkVec2 x₀ x₁)) ^ 2 :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x₀ x₁ ↦ (partialCoord 1 φ (mkVec2 x₀ x₁)) ^ 2)
        (by convert (((hpc_cont 1).comp continuous_mkVec2).pow 2); ext p; rfl) 0 (2 * Real.pi)
    have hout_r₀ := zero_intervalIntegral_eq_zero_of_nonneg hout_cont (fun _ ↦
      intervalIntegral.integral_nonneg hpi fun _ _ ↦ sq_nonneg _) hI1_zero hr₀0 hr₀1
    have hin_cont : Continuous fun x₁ : ℝ ↦ (partialCoord 1 φ (mkVec2 r₀ x₁)) ^ 2 :=
      ((hpc_cont 1).comp (continuous_mkVec2.comp (continuous_const.prodMk continuous_id))).pow 2
    exact sq_eq_zero_iff.mp (zero_intervalIntegral_eq_zero_of_nonneg hin_cont
      (fun _ ↦ sq_nonneg _) hout_r₀ hr₁0 hr₁1)
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hpc_all : ∀ (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)), partialCoord j φ x = 0 := by
    intro j x
    obtain ⟨k₀, r₀, hr₀0, hr₀1, hx₀⟩ := periodic_reduce_to_Icc (x 0)
    obtain ⟨k₁, r₁, hr₁0, hr₁1, hx₁⟩ := periodic_reduce_to_Icc (x 1)
    have hx_eq : x = (mkVec2 r₀ r₁ + (k₀ * (2 * Real.pi)) • single 0 1) +
        (k₁ * (2 * Real.pi)) • single 1 1 := by
      ext i; fin_cases i <;> simp [mkVec2, hx₀, hx₁]
    rw [hx_eq, periodic_shift_int (partialCoord_periodic hφ_diff hper j) 1 k₁,
      periodic_shift_int (partialCoord_periodic hφ_diff hper j) 0 k₀]
    fin_cases j
    · exact hpc0_box r₀ r₁ hr₀0 hr₀1 hr₁0 hr₁1
    · exact hpc1_box r₀ r₁ hr₀0 hr₀1 hr₁0 hr₁1
  have hfderiv_zero : ∀ x : EuclideanSpace ℝ (Fin 2), fderiv ℝ φ x = 0 := fun x ↦ by
    ext v
    have hv : v = v 0 • single 0 (1 : ℝ) + v 1 • single 1 (1 : ℝ) := by
      ext i; fin_cases i <;> simp
    have h0 := hpc_all 0 x
    have h1 := hpc_all 1 x
    rw [partialCoord_apply] at h0 h1
    rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h0, h1]
    simp
  refine ⟨φ 0, fun x ↦ is_const_of_fderiv_eq_zero hφ_diff hfderiv_zero x 0⟩

private lemma vanishes_on_box3D_of_tripleIntegral_sq_eq_zero
    {h : ℝ → ℝ → ℝ → ℝ} (hc : Continuous fun p : ℝ × ℝ × ℝ ↦ h p.1 p.2.1 p.2.2)
    (hint : (∫ a in (0 : ℝ)..2 * Real.pi, ∫ b in (0 : ℝ)..2 * Real.pi,
      ∫ c in (0 : ℝ)..2 * Real.pi, (h c b a) ^ 2) = 0)
    {a b c : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 2 * Real.pi)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 2 * Real.pi)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 2 * Real.pi) :
    h c b a = 0 := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hc_sq : Continuous fun q : (ℝ × ℝ) × ℝ ↦ (h q.2 q.1.2 q.1.1) ^ 2 :=
    (hc.comp (continuous_snd.prodMk
      ((continuous_snd.comp continuous_fst).prodMk (continuous_fst.comp continuous_fst)))).pow 2
  have hmid : Continuous fun p : ℝ × ℝ ↦
      ∫ x in (0 : ℝ)..2 * Real.pi, (h x p.2 p.1) ^ 2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc_sq 0 (2 * Real.pi)
  have hout : Continuous fun x : ℝ ↦
      ∫ y in (0 : ℝ)..2 * Real.pi, ∫ z in (0 : ℝ)..2 * Real.pi, (h z y x) ^ 2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hmid 0 (2 * Real.pi)
  have h1 := zero_intervalIntegral_eq_zero_of_nonneg hout (fun _ ↦
    intervalIntegral.integral_nonneg hpi fun _ _ ↦
      intervalIntegral.integral_nonneg hpi fun _ _ ↦ sq_nonneg _) hint ha0 ha1
  have h2 := zero_intervalIntegral_eq_zero_of_nonneg
    (hmid.comp (continuous_const.prodMk continuous_id)) (fun _ ↦
      intervalIntegral.integral_nonneg hpi fun _ _ ↦ sq_nonneg _) h1 hb0 hb1
  have hin_cont : Continuous fun z : ℝ ↦ (h z b a) ^ 2 :=
    (hc.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).pow 2
  exact sq_eq_zero_iff.mp (zero_intervalIntegral_eq_zero_of_nonneg hin_cont
    (fun _ ↦ sq_nonneg _) h2 hc0 hc1)

/-- Liouville / harmonic uniqueness on the 3D periodic torus: any $C^2$ function on $\mathbb{R}^3$
that is $2\pi$-periodic in every coordinate and satisfies $\Delta \varphi = 0$ is constant. -/
theorem constant_of_laplacian_eq_zero_of_periodic3D {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hφ : ContDiff ℝ 2 φ)
    (hper : ∀ (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      φ (x + (2 * Real.pi) • single i 1) = φ x)
    (hharm : ∀ x, Δ φ x = 0) :
    ∃ c : ℝ, ∀ x, φ x = c := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hpc_cont : ∀ i : Fin 3, Continuous (partialCoord i φ) :=
    continuous_partialCoord_of_contDiff2 hφ
  have hpc2_cont : ∀ i : Fin 3, Continuous (partialCoord2 i i φ) := fun i ↦
    continuous_partialCoord2_of_contDiff2 hφ i i
  let g : Fin 3 → ℝ → ℝ → ℝ → ℝ := fun i x₀ x₁ x₂ ↦
    φ (mkVec3 x₀ x₁ x₂) * partialCoord2 i i φ (mkVec3 x₀ x₁ x₂)
  have hg_cont : ∀ i : Fin 3, Continuous fun p : ℝ × ℝ × ℝ ↦ g i p.1 p.2.1 p.2.2 := fun i ↦
    (hφ.continuous.comp continuous_mkVec3).mul ((hpc2_cont i).comp continuous_mkVec3)
  let E0 : ℝ := ∫ x₂ in (0 : ℝ)..2 * Real.pi, ∫ x₁ in (0 : ℝ)..2 * Real.pi,
    ∫ x₀ in (0 : ℝ)..2 * Real.pi, (partialCoord 0 φ (mkVec3 x₀ x₁ x₂)) ^ 2
  let E1 : ℝ := ∫ x₂ in (0 : ℝ)..2 * Real.pi, ∫ x₀ in (0 : ℝ)..2 * Real.pi,
    ∫ x₁ in (0 : ℝ)..2 * Real.pi, (partialCoord 1 φ (mkVec3 x₀ x₁ x₂)) ^ 2
  let E2 : ℝ := ∫ x₁ in (0 : ℝ)..2 * Real.pi, ∫ x₀ in (0 : ℝ)..2 * Real.pi,
    ∫ x₂ in (0 : ℝ)..2 * Real.pi, (partialCoord 2 φ (mkVec3 x₀ x₁ x₂)) ^ 2
  let M : Fin 3 → ℝ := fun i ↦ ∫ x₂ in (0 : ℝ)..2 * Real.pi, ∫ x₁ in (0 : ℝ)..2 * Real.pi,
    ∫ x₀ in (0 : ℝ)..2 * Real.pi, g i x₀ x₁ x₂
  have hE0 : E0 = - M 0 := by
    dsimp only [E0, M, g]
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x₂ _ ↦ ?_
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x₁ _ ↦ ?_
    simpa [mkVec3_add_single_zero] using line_slice_energy_identity hφ hper (mkVec3 0 x₁ x₂) 0
  have hE1 : E1 = - M 1 := by
    have h1 : E1 = - ∫ x₂ in (0 : ℝ)..2 * Real.pi, ∫ x₀ in (0 : ℝ)..2 * Real.pi,
        ∫ x₁ in (0 : ℝ)..2 * Real.pi, g 1 x₀ x₁ x₂ := by
      dsimp only [E1, g]
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x₂ _ ↦ ?_
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x₀ _ ↦ ?_
      simpa [mkVec3_add_single_one] using line_slice_energy_identity hφ hper (mkVec3 x₀ 0 x₂) 1
    rw [h1]
    dsimp only [M]
    congr 1
    refine intervalIntegral.integral_congr fun x₂ _ ↦ ?_
    exact intervalIntegral_swap_continuous (fun x₀ x₁ ↦ g 1 x₀ x₁ x₂)
      ((hg_cont 1).comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
  have hE2 : E2 = - M 2 := by
    have h1 : E2 = - ∫ x₁ in (0 : ℝ)..2 * Real.pi, ∫ x₀ in (0 : ℝ)..2 * Real.pi,
        ∫ x₂ in (0 : ℝ)..2 * Real.pi, g 2 x₀ x₁ x₂ := by
      dsimp only [E2, g]
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x₁ _ ↦ ?_
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x₀ _ ↦ ?_
      simpa [mkVec3_add_single_two] using line_slice_energy_identity hφ hper (mkVec3 x₀ x₁ 0) 2
    rw [h1]
    dsimp only [M]
    congr 1
    have hswap12 : (∫ x₁ in (0 : ℝ)..2 * Real.pi, ∫ x₀ in (0 : ℝ)..2 * Real.pi,
        ∫ x₂ in (0 : ℝ)..2 * Real.pi, g 2 x₀ x₁ x₂) =
        ∫ x₁ in (0 : ℝ)..2 * Real.pi, ∫ x₂ in (0 : ℝ)..2 * Real.pi,
        ∫ x₀ in (0 : ℝ)..2 * Real.pi, g 2 x₀ x₁ x₂ := by
      refine intervalIntegral.integral_congr fun x₁ _ ↦ ?_
      exact intervalIntegral_swap_continuous (fun x₀ x₂ ↦ g 2 x₀ x₁ x₂)
        ((hg_cont 2).comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
    rw [hswap12]
    have hc_outer : Continuous fun p : ℝ × ℝ ↦
        ∫ x₀ in (0 : ℝ)..2 * Real.pi, g 2 x₀ p.1 p.2 := by
      have hc_arg : Continuous fun q : (ℝ × ℝ) × ℝ ↦ g 2 q.2 q.1.1 q.1.2 :=
        (hg_cont 2).comp (continuous_snd.prodMk
          ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_fst)))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hc_arg 0 (2 * Real.pi)
    exact intervalIntegral_swap_continuous
      (fun x₁ x₂ ↦ ∫ x₀ in (0 : ℝ)..2 * Real.pi, g 2 x₀ x₁ x₂) hc_outer
  have hmid_cont : ∀ i : Fin 3, Continuous fun p : ℝ × ℝ ↦
      ∫ x₀ in (0 : ℝ)..2 * Real.pi, g i x₀ p.2 p.1 := fun i ↦ by
    have hc : Continuous fun q : (ℝ × ℝ) × ℝ ↦ g i q.2 q.1.2 q.1.1 :=
      (hg_cont i).comp (continuous_snd.prodMk
        ((continuous_snd.comp continuous_fst).prodMk (continuous_fst.comp continuous_fst)))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 (2 * Real.pi)
  have hsum_zero : E0 + E1 + E2 = 0 := by
    rw [hE0, hE1, hE2]
    have hout_int : ∀ i : Fin 3, IntervalIntegrable (fun x₂ : ℝ ↦
        ∫ x₁ in (0 : ℝ)..2 * Real.pi, ∫ x₀ in (0 : ℝ)..2 * Real.pi, g i x₀ x₁ x₂)
        volume 0 (2 * Real.pi) := fun i ↦
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (hmid_cont i) 0 (2 * Real.pi)).intervalIntegrable _ _
    dsimp [M]
    rw [← neg_add, ← intervalIntegral.integral_add (hout_int 0) (hout_int 1),
      ← neg_add, ← intervalIntegral.integral_add ((hout_int 0).add (hout_int 1)) (hout_int 2)]
    have houter_zero : ∀ x₂ : ℝ,
        ((∫ x₁ in (0 : ℝ)..2 * Real.pi, ∫ x₀ in (0 : ℝ)..2 * Real.pi, g 0 x₀ x₁ x₂) +
         (∫ x₁ in (0 : ℝ)..2 * Real.pi, ∫ x₀ in (0 : ℝ)..2 * Real.pi, g 1 x₀ x₁ x₂)) +
         (∫ x₁ in (0 : ℝ)..2 * Real.pi, ∫ x₀ in (0 : ℝ)..2 * Real.pi, g 2 x₀ x₁ x₂) = 0 :=
      fun x₂ ↦ by
        have hmid_int : ∀ i : Fin 3, IntervalIntegrable (fun x₁ : ℝ ↦
            ∫ x₀ in (0 : ℝ)..2 * Real.pi, g i x₀ x₁ x₂) volume 0 (2 * Real.pi) := fun i ↦
          ((hmid_cont i).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
        rw [← intervalIntegral.integral_add (hmid_int 0) (hmid_int 1),
          ← intervalIntegral.integral_add ((hmid_int 0).add (hmid_int 1)) (hmid_int 2)]
        have hmid_zero : ∀ x₁ : ℝ,
            ((∫ x₀ in (0 : ℝ)..2 * Real.pi, g 0 x₀ x₁ x₂) +
             (∫ x₀ in (0 : ℝ)..2 * Real.pi, g 1 x₀ x₁ x₂)) +
             (∫ x₀ in (0 : ℝ)..2 * Real.pi, g 2 x₀ x₁ x₂) = 0 := fun x₁ ↦ by
          have hin_int : ∀ i : Fin 3, IntervalIntegrable (fun x₀ : ℝ ↦ g i x₀ x₁ x₂)
              volume 0 (2 * Real.pi) := fun i ↦
            ((hg_cont i).comp (continuous_id.prodMk
              (continuous_const.prodMk continuous_const))).intervalIntegrable _ _
          rw [← intervalIntegral.integral_add (hin_int 0) (hin_int 1),
            ← intervalIntegral.integral_add ((hin_int 0).add (hin_int 1)) (hin_int 2)]
          have hpt : ∀ x₀ : ℝ, (g 0 x₀ x₁ x₂ + g 1 x₀ x₁ x₂) + g 2 x₀ x₁ x₂ = 0 := fun x₀ ↦ by
            have hlap := hharm (mkVec3 x₀ x₁ x₂)
            rw [laplacian_vec3_eq ((hφ.fderiv_right (m := 1) (by norm_num)).differentiable
              one_ne_zero _)] at hlap
            dsimp [g]
            calc (φ (mkVec3 x₀ x₁ x₂) * partialCoord2 0 0 φ (mkVec3 x₀ x₁ x₂) +
                  φ (mkVec3 x₀ x₁ x₂) * partialCoord2 1 1 φ (mkVec3 x₀ x₁ x₂)) +
                  φ (mkVec3 x₀ x₁ x₂) * partialCoord2 2 2 φ (mkVec3 x₀ x₁ x₂)
                = φ (mkVec3 x₀ x₁ x₂) * (partialCoord2 0 0 φ (mkVec3 x₀ x₁ x₂) +
                    partialCoord2 1 1 φ (mkVec3 x₀ x₁ x₂) +
                    partialCoord2 2 2 φ (mkVec3 x₀ x₁ x₂)) := by ring
              _ = φ (mkVec3 x₀ x₁ x₂) * 0 := by rw [hlap]
              _ = 0 := mul_zero _
          simp_rw [hpt, intervalIntegral.integral_zero]
        simp_rw [hmid_zero, intervalIntegral.integral_zero]
    simp_rw [houter_zero, intervalIntegral.integral_zero, neg_zero]
  have hE0_nonneg : 0 ≤ E0 :=
    intervalIntegral.integral_nonneg hpi fun _ _ ↦
      intervalIntegral.integral_nonneg hpi fun _ _ ↦
        intervalIntegral.integral_nonneg hpi fun _ _ ↦ sq_nonneg _
  have hE1_nonneg : 0 ≤ E1 :=
    intervalIntegral.integral_nonneg hpi fun _ _ ↦
      intervalIntegral.integral_nonneg hpi fun _ _ ↦
        intervalIntegral.integral_nonneg hpi fun _ _ ↦ sq_nonneg _
  have hE2_nonneg : 0 ≤ E2 :=
    intervalIntegral.integral_nonneg hpi fun _ _ ↦
      intervalIntegral.integral_nonneg hpi fun _ _ ↦
        intervalIntegral.integral_nonneg hpi fun _ _ ↦ sq_nonneg _
  have hE0_zero : E0 = 0 := by linarith
  have hE1_zero : E1 = 0 := by linarith
  have hE2_zero : E2 = 0 := by linarith
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hpc_all : ∀ (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)), partialCoord j φ x = 0 := by
    intro j x
    obtain ⟨k₀, r₀, hr₀0, hr₀1, hx₀⟩ := periodic_reduce_to_Icc (x 0)
    obtain ⟨k₁, r₁, hr₁0, hr₁1, hx₁⟩ := periodic_reduce_to_Icc (x 1)
    obtain ⟨k₂, r₂, hr₂0, hr₂1, hx₂⟩ := periodic_reduce_to_Icc (x 2)
    have hx_eq : x = ((mkVec3 r₀ r₁ r₂ + (k₀ * (2 * Real.pi)) • single 0 1) +
        (k₁ * (2 * Real.pi)) • single 1 1) + (k₂ * (2 * Real.pi)) • single 2 1 := by
      ext i; fin_cases i <;> simp [mkVec3, hx₀, hx₁, hx₂]
    rw [hx_eq, periodic_shift_int (partialCoord_periodic hφ_diff hper j) 2 k₂,
      periodic_shift_int (partialCoord_periodic hφ_diff hper j) 1 k₁,
      periodic_shift_int (partialCoord_periodic hφ_diff hper j) 0 k₀]
    fin_cases j
    · exact vanishes_on_box3D_of_tripleIntegral_sq_eq_zero
        (h := fun x₀ x₁ x₂ ↦ partialCoord 0 φ (mkVec3 x₀ x₁ x₂))
        ((hpc_cont 0).comp continuous_mkVec3) hE0_zero hr₂0 hr₂1 hr₁0 hr₁1 hr₀0 hr₀1
    · exact vanishes_on_box3D_of_tripleIntegral_sq_eq_zero
        (h := fun x₁ x₀ x₂ ↦ partialCoord 1 φ (mkVec3 x₀ x₁ x₂))
        ((hpc_cont 1).comp (continuous_mkVec3.comp
          ((continuous_fst.comp continuous_snd).prodMk
            (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))))
        hE1_zero hr₂0 hr₂1 hr₀0 hr₀1 hr₁0 hr₁1
    · exact vanishes_on_box3D_of_tripleIntegral_sq_eq_zero
        (h := fun x₂ x₀ x₁ ↦ partialCoord 2 φ (mkVec3 x₀ x₁ x₂))
        ((hpc_cont 2).comp (continuous_mkVec3.comp
          ((continuous_fst.comp continuous_snd).prodMk
            ((continuous_snd.comp continuous_snd).prodMk continuous_fst))))
        hE2_zero hr₁0 hr₁1 hr₀0 hr₀1 hr₂0 hr₂1
  have hfderiv_zero : ∀ x : EuclideanSpace ℝ (Fin 3), fderiv ℝ φ x = 0 := fun x ↦ by
    ext v
    have hv : v = v 0 • single 0 (1 : ℝ) + v 1 • single 1 (1 : ℝ) + v 2 • single 2 (1 : ℝ) := by
      ext i; fin_cases i <;> simp
    have h0 := hpc_all 0 x
    have h1 := hpc_all 1 x
    have h2 := hpc_all 2 x
    rw [partialCoord_apply] at h0 h1 h2
    rw [hv, map_add, map_add, map_smul, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, h0, h1, h2]
    simp
  refine ⟨φ 0, fun x ↦ is_const_of_fderiv_eq_zero hφ_diff hfderiv_zero x 0⟩

/-- Involutive periodic harmonic cancellation in 2D: if $\varphi$ and $\varphi \circ T$ are
$2\pi$-periodic $C^2$ functions with $\Delta(\varphi \circ T) = \Delta \varphi$ and
$\varphi(T(T x)) = \varphi(x)$, then $\varphi(T x) = \varphi(x)$ identically. -/
theorem eq_comp_of_laplacian_sub_eq_zero_of_involutive2D {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hφ : ContDiff ℝ 2 φ) (hφT : ContDiff ℝ 2 (fun x ↦ φ (T x)))
    (hper_φ : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)),
      φ (x + (2 * Real.pi) • single i 1) = φ x)
    (hper_T : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)),
      φ (T (x + (2 * Real.pi) • single i 1)) = φ (T x))
    (hinv : ∀ x, φ (T (T x)) = φ x)
    (hlap : ∀ x, Δ (fun y ↦ φ (T y)) x = Δ φ x) :
    ∀ x, φ (T x) = φ x := by
  let δ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ φ (T x) - φ x
  have hδ : ContDiff ℝ 2 δ := hφT.sub hφ
  have hper_δ : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)),
      δ (x + (2 * Real.pi) • single i 1) = δ x := fun i x ↦ by
    dsimp [δ]
    rw [hper_T i x, hper_φ i x]
  have hharm_δ : ∀ x, Δ δ x = 0 := fun x ↦ by
    have hd1 : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ φ (T y))) x :=
      (hφT.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    have hd2 : DifferentiableAt ℝ (fderiv ℝ φ) x :=
      (hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    have hsub : Δ δ x = Δ (fun y ↦ φ (T y)) x - Δ φ x := by
      rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL]
      have hf1 : fderiv ℝ δ = fderiv ℝ (fun y ↦ φ (T y)) - fderiv ℝ φ := funext fun y ↦
        fderiv_sub (hφT.differentiable (by norm_num) y) (hφ.differentiable (by norm_num) y)
      rw [hf1, fderiv_sub hd1 hd2, map_sub]
    rw [hsub, hlap x, sub_self]
  obtain ⟨c, hc⟩ := constant_of_laplacian_eq_zero_of_periodic2D hδ hper_δ hharm_δ
  have hc0 : c = 0 := by
    have h0 := hc 0
    have hT0 := hc (T 0)
    dsimp [δ] at h0 hT0
    rw [hinv 0] at hT0
    linarith
  intro x
  have hx := hc x
  dsimp [δ] at hx
  linarith

/-- Involutive periodic harmonic cancellation in 3D: if $\varphi$ and $\varphi \circ T$ are
$2\pi$-periodic $C^2$ functions with $\Delta(\varphi \circ T) = \Delta \varphi$ and
$\varphi(T(T x)) = \varphi(x)$, then $\varphi(T x) = \varphi(x)$ identically. -/
theorem eq_comp_of_laplacian_sub_eq_zero_of_involutive3D {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : ContDiff ℝ 2 φ) (hφT : ContDiff ℝ 2 (fun x ↦ φ (T x)))
    (hper_φ : ∀ (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      φ (x + (2 * Real.pi) • single i 1) = φ x)
    (hper_T : ∀ (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      φ (T (x + (2 * Real.pi) • single i 1)) = φ (T x))
    (hinv : ∀ x, φ (T (T x)) = φ x)
    (hlap : ∀ x, Δ (fun y ↦ φ (T y)) x = Δ φ x) :
    ∀ x, φ (T x) = φ x := by
  let δ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ φ (T x) - φ x
  have hδ : ContDiff ℝ 2 δ := hφT.sub hφ
  have hper_δ : ∀ (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      δ (x + (2 * Real.pi) • single i 1) = δ x := fun i x ↦ by
    dsimp [δ]
    rw [hper_T i x, hper_φ i x]
  have hharm_δ : ∀ x, Δ δ x = 0 := fun x ↦ by
    have hd1 : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ φ (T y))) x :=
      (hφT.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    have hd2 : DifferentiableAt ℝ (fderiv ℝ φ) x :=
      (hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    have hsub : Δ δ x = Δ (fun y ↦ φ (T y)) x - Δ φ x := by
      rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL]
      have hf1 : fderiv ℝ δ = fderiv ℝ (fun y ↦ φ (T y)) - fderiv ℝ φ := funext fun y ↦
        fderiv_sub (hφT.differentiable (by norm_num) y) (hφ.differentiable (by norm_num) y)
      rw [hf1, fderiv_sub hd1 hd2, map_sub]
    rw [hsub, hlap x, sub_self]
  obtain ⟨c, hc⟩ := constant_of_laplacian_eq_zero_of_periodic3D hδ hper_δ hharm_δ
  have hc0 : c = 0 := by
    have h0 := hc 0
    have hT0 := hc (T 0)
    dsimp [δ] at h0 hT0
    rw [hinv 0] at hT0
    linarith
  intro x
  have hx := hc x
  dsimp [δ] at hx
  linarith

end PeriodicHarmonic

end Papers.arxiv_2603_04447
