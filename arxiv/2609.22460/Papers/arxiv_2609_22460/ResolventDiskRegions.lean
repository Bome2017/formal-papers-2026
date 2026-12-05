module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Crouzeix, Anne Greenbaum, "Update
   to: Spectral sets: Numerical range and beyond", arXiv:2609.22460,
   https://arxiv.org/abs/2609.22460. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralConcentration
public import Papers.arxiv_2609_22460.KernelLowerBounds
public import Papers.arxiv_2609_22460.ModifiedDoubleLayerTheorem
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Resolvent Singular-Value Ratio Sublevel Sets and Resolvent-Disk Kernel Bounds

This module formalizes Section 4.5 (lines 383–418) of Michel Crouzeix and Anne Greenbaum,
*Update to: Spectral sets: Numerical range and beyond* (`arXiv:2609.22460`).

## Main declarations

- `Papers.arxiv_2609_22460.Matrix.resolventSingularValueRatioSet`,
  `Papers.arxiv_2609_22460.Matrix.resolventSingularValueRatioSet_def`, and
  `Papers.arxiv_2609_22460.Matrix.mem_resolventSingularValueRatioSet_iff_sub`: the sublevel
  set $S_\varepsilon(A) = \{z \in \mathbb{C} : \tau_2((A - z I)^{-1}) /
  \tau_1((A - z I)^{-1}) < \varepsilon\}$ for $n \ge 2$ and $\varepsilon \in (0, 1)$, defined via
  `Matrix.singularValuesFin`.
- `Papers.arxiv_2609_22460.ContinuousLinearMap.`
  `minSpectrumDoubleLayerKernel_eq_one_div_pi_mul_sInf_im_numericalRange`:
  $\lambda_{\min}(\sigma_0, A) = \pi^{-1} \inf \Im W(\sigma_0' (\sigma_0 I - A)^{-1})$.
- `Papers.arxiv_2609_22460.ContinuousLinearMap.`
  `le_minSpectrumDoubleLayerKernel_of_numericalRadius_le_half_norm_add`:
  lower bound $\lambda_{\min}(\sigma_0, A) \ge -\frac{1}{2\pi}\|(\sigma_0 I - A)^{-1}\| -
  \frac{1}{\pi}\delta$.
- `Papers.arxiv_2609_22460.Complex.RectifiableBoundaryDomain.`
  `two_sub_integral_minSpectrumDoubleLayerKernel_le` and
  `isKSpectralSet_closure_of_numericalRadius_resolvent_le_half_norm_add`:
  integrated bound $2 - \int_{\partial \omega} \lambda_{\min}(s)\,ds \le \rho$ and the resulting
  $\rho$-spectral set bound from `Theorem \ref{th}` when $\rho \ge 2$.
- `Papers.arxiv_2609_22460.LinearMap.numericalRadius_smul_le_of_rankOne_singularVector`,
  `Papers.arxiv_2609_22460.Matrix.numericalRadius_resolvent_smul_le_of_mem_`
  `resolventSingularValueRatioSet`,
  `Papers.arxiv_2609_22460.Matrix.le_minSpectrumDoubleLayerKernel_of_mem_`
  `resolventSingularValueRatioSet`, and
  `Papers.arxiv_2609_22460.Complex.RectifiableBoundaryDomain.`
  `isKSpectralSet_closure_of_resolventSingularValueRatioSet`: the Section 4.5 rank-1
  singular-vector disk approximation and the resulting spectral-set bound on domains bounded by
  $S_\varepsilon(A)$.

## Source correspondence

- `CR_GR_n5more.tex`, Section 4.5 (lines 383–418):
  - Singular values and sublevel set $S_\varepsilon(A)$ (lines 384–390):
    `Matrix.singularValuesFin`, `Matrix.singularValuesFin_neg`,
    `Matrix.resolventSingularValueRatioSet`, `Matrix.resolventSingularValueRatioSet_def`,
    `Matrix.mem_resolventSingularValueRatioSet_iff_sub`.
  - Rank-1 singular-vector disk approximation and $S_\varepsilon(A)$ bound (lines 390–401,
    409–416):
    `LinearMap.numericalRadius_smul_le_of_rankOne_singularVector`,
    `Matrix.numericalRadius_resolvent_smul_le_of_mem_resolventSingularValueRatioSet`,
    `Matrix.le_minSpectrumDoubleLayerKernel_of_mem_resolventSingularValueRatioSet`,
    `Complex.RectifiableBoundaryDomain.isKSpectralSet_closure_of_resolventSingularValueRatioSet`.
  - Exact formula for $\lambda_{\min}(\sigma_0, A)$ (lines 402–403):
    `ContinuousLinearMap.minSpectrumDoubleLayerKernel_eq_one_div_pi_mul_sInf_im_numericalRange`.
  - Resolvent-disk bound on $\lambda_{\min}$ (lines 404–408):
    `ContinuousLinearMap.le_minSpectrumDoubleLayerKernel_of_numericalRadius_le_half_norm_add`.
  - Integrated bound on $\rho$ and $K$-spectral set corollary (lines 409–416):
    `Complex.RectifiableBoundaryDomain.two_sub_integral_minSpectrumDoubleLayerKernel_le`,
    `Complex.RectifiableBoundaryDomain.`
    `isKSpectralSet_closure_of_numericalRadius_resolvent_le_half_norm_add`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Real InnerProductSpace
open Complex

namespace Papers.arxiv_2609_22460

section ResolventDiskRegions

private lemma ringInverse_neg {R : Type*} [Ring R] (a : R) :
    Ring.inverse (-a) = -Ring.inverse a := by
  have hunit_neg : ∀ x : R, IsUnit x → IsUnit (-x) := by
    rintro x ⟨u, rfl⟩
    exact ⟨⟨-u.val, -u.inv, by rw [neg_mul_neg, u.val_inv],
      by rw [neg_mul_neg, u.inv_val]⟩, rfl⟩
  by_cases hu : IsUnit a
  · obtain ⟨u, rfl⟩ := hu
    let v : Rˣ := ⟨-u.val, -u.inv, by rw [neg_mul_neg, u.val_inv],
      by rw [neg_mul_neg, u.inv_val]⟩
    change Ring.inverse (v : R) = -Ring.inverse (u : R)
    rw [Ring.inverse_unit, Ring.inverse_unit]
    rfl
  · have hnu : ¬ IsUnit (-a) := fun h ↦ hu (by simpa using hunit_neg (-a) h)
    rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ hnu, neg_zero]

/-- Negating a square complex matrix preserves `Matrix.singularValuesFin`. -/
theorem Matrix.singularValuesFin_neg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    (-M).singularValuesFin = M.singularValuesFin := by
  have h : -M = (-1 : ℂ) • M := by simp
  rw [h, Matrix.singularValuesFin_smul]
  ext i
  simp

/-- Sublevel set $S_\varepsilon(A) := \{z \in \mathbb{C} : \tau_2((A - z I)^{-1}) /
\tau_1((A - z I)^{-1}) < \varepsilon\}$ for an $n \times n$ complex matrix ($n \ge 2$) and
$\varepsilon \in (0, 1)$ (`CR_GR_n5more.tex`, lines 385–387). Since $-(A - z I) = z I - A$ and
negation preserves singular values, the ratio is identical for $(z I - A)^{-1}$ and
$(A - z I)^{-1}$. -/
@[expose] noncomputable def Matrix.resolventSingularValueRatioSet {n : ℕ}
    (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℂ) (ε : ℝ)
    (_hε : ε ∈ Set.Ioo (0 : ℝ) 1) : Set ℂ :=
  {z : ℂ | IsUnit (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) z - A) ∧
    (Ring.inverse (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) z - A)).singularValuesFin
        ⟨1, by simp only [Fintype.card_fin, min_self]; omega⟩ /
      (Ring.inverse (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) z - A)).singularValuesFin
        ⟨0, by simp only [Fintype.card_fin, min_self]; omega⟩ < ε}

/-- Definitional expansion of `Matrix.resolventSingularValueRatioSet`. -/
theorem Matrix.resolventSingularValueRatioSet_def {n : ℕ}
    (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℂ) (ε : ℝ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    Matrix.resolventSingularValueRatioSet hn A ε hε =
      {z : ℂ | IsUnit (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) z - A) ∧
        (Ring.inverse (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) z - A)).singularValuesFin
            ⟨1, by simp only [Fintype.card_fin, min_self]; omega⟩ /
          (Ring.inverse (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) z - A)).singularValuesFin
            ⟨0, by simp only [Fintype.card_fin, min_self]; omega⟩ < ε} := rfl

/-- Membership characterization of `Matrix.resolventSingularValueRatioSet` directly in terms of
$(A - z I)^{-1}$, matching line 386 of `CR_GR_n5more.tex`. -/
theorem Matrix.mem_resolventSingularValueRatioSet_iff_sub {n : ℕ}
    (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℂ) (ε : ℝ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (z : ℂ) :
    z ∈ Matrix.resolventSingularValueRatioSet hn A ε hε ↔
      IsUnit (A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) z) ∧
        (Ring.inverse (A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) z)).singularValuesFin
            ⟨1, by simp only [Fintype.card_fin, min_self]; omega⟩ /
          (Ring.inverse (A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) z)).singularValuesFin
            ⟨0, by simp only [Fintype.card_fin, min_self]; omega⟩ < ε := by
  have hneg : A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) z =
      -(algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) z - A) := by abel
  have hunit_neg : ∀ x : Matrix (Fin n) (Fin n) ℂ, IsUnit (-x) ↔ IsUnit x := fun x ↦
    ⟨fun ⟨u, hu⟩ ↦ ⟨⟨-u.val, -u.inv, by rw [neg_mul_neg, u.val_inv],
      by rw [neg_mul_neg, u.inv_val]⟩, by dsimp; rw [hu, neg_neg]⟩,
     fun ⟨u, hu⟩ ↦ ⟨⟨-u.val, -u.inv, by rw [neg_mul_neg, u.val_inv],
      by rw [neg_mul_neg, u.inv_val]⟩, by dsimp; rw [hu]⟩⟩
  rw [Matrix.resolventSingularValueRatioSet_def, Set.mem_ofPred_eq, hneg,
    hunit_neg, ringInverse_neg, Matrix.singularValuesFin_neg]

section DoubleLayerMinSpectrumIdentity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Self-adjointness of `M - (c : ℂ) • 1` when `M` is self-adjoint and `c : ℝ`. -/
private lemma isSelfAdjoint_sub_real_smul {M : H →L[ℂ] H} (hM : IsSelfAdjoint M) (c : ℝ) :
    IsSelfAdjoint (M - (c : ℂ) • (1 : H →L[ℂ] H)) := by
  rw [IsSelfAdjoint, star_sub, star_smul, Complex.star_def, Complex.conj_ofReal, star_one]
  exact congrArg (· - (c : ℂ) • (1 : H →L[ℂ] H)) hM

/-- Quadratic form criterion for `(M - (c : ℂ) • 1).IsPositive`. -/
private lemma isPositive_sub_real_smul_iff {M : H →L[ℂ] H} (hM : IsSelfAdjoint M) (c : ℝ) :
    (M - (c : ℂ) • (1 : H →L[ℂ] H)).IsPositive ↔
      ∀ x : H, c * ‖x‖ ^ 2 ≤ (⟪x, M x⟫_ℂ).re := by
  rw [ContinuousLinearMap.isPositive_def']
  refine ⟨fun ⟨_, hpos⟩ x ↦ ?_, fun hq ↦ ⟨isSelfAdjoint_sub_real_smul hM c, fun x ↦ ?_⟩⟩
  · have hx := hpos x
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply,
      smul_apply, one_apply_eq_self, inner_sub_left,
      inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
      ← ContinuousLinearMap.adjoint_inner_right, hM.adjoint_eq] at hx
    change 0 ≤ (⟪x, M x⟫_ℂ - (c : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)).re at hx
    rw [Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re] at hx
    linarith
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply,
      smul_apply, one_apply_eq_self, inner_sub_left,
      inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
      ← ContinuousLinearMap.adjoint_inner_right, hM.adjoint_eq]
    change 0 ≤ (⟪x, M x⟫_ℂ - (c : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)).re
    rw [Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re]
    linarith [hq x]

/-- For a self-adjoint operator `M` on a nontrivial Hilbert space, `c ≤ sInf (Re '' Sp(M))`
whenever `M - c I ≥ 0`. -/
private lemma le_sInf_re_spectrum_of_sub_isPositive [Nontrivial H]
    {M : H →L[ℂ] H} (hM : IsSelfAdjoint M) {c : ℝ}
    (hpos : (M - (c : ℂ) • (1 : H →L[ℂ] H)).IsPositive) :
    c ≤ sInf (Complex.re '' spectrum ℂ M) := by
  have hne : (Complex.re '' spectrum ℂ M).Nonempty := (spectrum.nonempty M).image _
  refine le_csInf hne ?_
  rintro _ ⟨μ, hμ_sp, rfl⟩
  have hμ_cl : μ ∈ closure M.numericalRange := M.spectrum_subset_closure_numericalRange hμ_sp
  have hcl_sub : closure M.numericalRange ⊆ {z : ℂ | c ≤ z.re} := by
    refine closure_minimal (fun z hz ↦ ?_) (isClosed_le continuous_const Complex.continuous_re)
    obtain ⟨u, hu, rfl⟩ := M.mem_numericalRange_iff.mp hz
    have hq := ((isPositive_sub_real_smul_iff hM c).mp hpos) u
    rw [hu, one_pow, mul_one] at hq
    exact hq
  exact hcl_sub hμ_cl

omit [CompleteSpace H] in
/-- Spectral shift `μ ∈ spectrum ℂ (M - (c : ℂ) • 1) → μ + (c : ℂ) ∈ spectrum ℂ M`. -/
private lemma add_ofReal_mem_spectrum_of_mem_spectrum_sub {M : H →L[ℂ] H} {c : ℝ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (M - (c : ℂ) • (1 : H →L[ℂ] H))) :
    μ + (c : ℂ) ∈ spectrum ℂ M := by
  rw [spectrum.mem_iff] at hμ ⊢
  have heq : algebraMap ℂ (H →L[ℂ] H) (μ + (c : ℂ)) - M =
      algebraMap ℂ (H →L[ℂ] H) μ - (M - (c : ℂ) • (1 : H →L[ℂ] H)) := by
    rw [map_add, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    abel
  rwa [heq]

/-- Spectral bound `|μ.re| ≤ ‖M‖` for `μ ∈ spectrum ℂ M`. -/
private lemma abs_re_le_opNorm_of_mem_spectrum {M : H →L[ℂ] H} {μ : ℂ} (hμ : μ ∈ spectrum ℂ M) :
    |μ.re| ≤ ‖M‖ :=
  (Complex.abs_re_le_norm μ).trans
    ((M.norm_le_numericalRadius_of_mem_spectrum hμ).trans M.numericalRadius_le_opNorm)

/-- Spectral lower bound `-‖M‖ ≤ r` for `r ∈ Complex.re '' spectrum ℂ M`. -/
private lemma bddBelow_re_spectrum (M : H →L[ℂ] H) :
    BddBelow (Complex.re '' spectrum ℂ M) := by
  refine ⟨-‖M‖, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (abs_le.mp (abs_re_le_opNorm_of_mem_spectrum hμ)).1

/-- Spectral norm bound `|sInf (Complex.re '' spectrum ℂ M)| ≤ ‖M‖` on `[CompleteSpace H]` and
`[Nontrivial H]`. -/
private lemma abs_sInf_re_spectrum_le_opNorm [Nontrivial H] (M : H →L[ℂ] H) :
    |sInf (Complex.re '' spectrum ℂ M)| ≤ ‖M‖ := by
  rw [abs_le]
  refine ⟨le_csInf ((spectrum.nonempty M).image _) ?_, ?_⟩
  · rintro _ ⟨μ, hμ, rfl⟩
    exact (abs_le.mp (abs_re_le_opNorm_of_mem_spectrum hμ)).1
  · obtain ⟨μ₀, hμ₀⟩ := spectrum.nonempty M
    exact (csInf_le (bddBelow_re_spectrum M) (mem_image_of_mem Complex.re hμ₀)).trans
      (abs_le.mp (abs_re_le_opNorm_of_mem_spectrum hμ₀)).2

/-- For any self-adjoint operator `M` on a nontrivial Hilbert space and any unit vector `u`,
`sInf (Complex.re '' spectrum ℂ M) ≤ (⟪u, M u⟫_ℂ).re`. -/
private lemma sInf_re_spectrum_le_re_inner [Nontrivial H] {M : H →L[ℂ] H}
    (hM : IsSelfAdjoint M) {u : H} (hu : ‖u‖ = 1) :
    sInf (Complex.re '' spectrum ℂ M) ≤ (⟪u, M u⟫_ℂ).re := by
  let m : ℝ := sInf (Complex.re '' spectrum ℂ M)
  let c : ℝ := (⟪u, M u⟫_ℂ).re
  by_contra hlt
  push Not at hlt
  have hcm : 0 < m - c := sub_pos.mpr hlt
  let T : H →L[ℂ] H := M - (c : ℂ) • (1 : H →L[ℂ] H)
  have hT : IsSelfAdjoint T := isSelfAdjoint_sub_real_smul hM c
  have hu_im : (⟪u, M u⟫_ℂ).im = 0 :=
    (ContinuousLinearMap.isSelfAdjoint_iff_im_eq_zero_on_numericalRange (T := M)).mp hM _
      (M.inner_apply_self_mem_numericalRange hu)
  have hu_inner_eq : ⟪u, M u⟫_ℂ = (c : ℂ) := Complex.ext rfl hu_im
  have hTu : ⟪u, T u⟫_ℂ = 0 := by
    dsimp only [T]
    rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hu, hu_inner_eq]
    push_cast; ring
  have hT_sp : ∀ μ ∈ spectrum ℂ T, μ.im = 0 ∧ m - c ≤ μ.re ∧ μ.re ≤ ‖T‖ := by
    intro μ hμ
    have him0 : μ.im = 0 := by
      have hcl_sub : closure T.numericalRange ⊆ {z : ℂ | z.im = 0} :=
        closure_minimal
          ((ContinuousLinearMap.isSelfAdjoint_iff_im_eq_zero_on_numericalRange (T := T)).mp hT)
          (isClosed_eq Complex.continuous_im continuous_const)
      exact hcl_sub (T.spectrum_subset_closure_numericalRange hμ)
    have hlo : m - c ≤ μ.re := by
      have hm_le := csInf_le (bddBelow_re_spectrum M)
        (mem_image_of_mem Complex.re (add_ofReal_mem_spectrum_of_mem_spectrum_sub hμ))
      rw [Complex.add_re, Complex.ofReal_re] at hm_le; linarith
    have hhi : μ.re ≤ ‖T‖ := (le_abs_self μ.re).trans (abs_re_le_opNorm_of_mem_spectrum hμ)
    exact ⟨him0, hlo, hhi⟩
  let S : H →L[ℂ] H := ((‖T‖ : ℝ) : ℂ) • (1 : H →L[ℂ] H) - T
  have hS : IsSelfAdjoint S := by
    rw [IsSelfAdjoint, star_sub, star_smul, Complex.star_def, Complex.conj_ofReal, star_one,
      hT.star_eq]
  have hSu : ⟪u, S u⟫_ℂ = (‖T‖ : ℂ) := by
    dsimp only [S]
    rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hu, hTu]
    push_cast; ring
  have hT_le_S : ‖T‖ ≤ ‖S‖ := by
    have hrad : ‖T‖ ≤ S.numericalRadius := by
      have hle := le_csSup S.bddAbove_norm_image_numericalRange
        (mem_image_of_mem norm (S.inner_apply_self_mem_numericalRange hu))
      rw [hSu, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg T)] at hle
      exact hle
    exact hrad.trans S.numericalRadius_le_opNorm
  have hbd_S : ∀ r ∈ spectrum ℝ S, |r| ≤ ‖T‖ - (m - c) := by
    intro r hr
    have hr_c : (r : ℂ) ∈ spectrum ℂ S := by
      intro hu_c; apply hr
      rw [spectrum.mem_resolventSet_iff, IsScalarTower.algebraMap_apply ℝ ℂ (H →L[ℂ] H)]
      exact hu_c
    have hdiff_sp : ((‖T‖ : ℝ) : ℂ) - (r : ℂ) ∈ spectrum ℂ T := by
      intro hu_diff; apply hr_c
      have hu_eq : algebraMap ℂ (H →L[ℂ] H) (r : ℂ) - S =
          -(algebraMap ℂ (H →L[ℂ] H) (((‖T‖ : ℝ) : ℂ) - (r : ℂ)) - T) := by
        dsimp only [S]
        rw [map_sub, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        abel
      rw [spectrum.mem_resolventSet_iff, hu_eq]
      exact (spectrum.mem_resolventSet_iff.mp hu_diff).neg
    obtain ⟨_, hlo_d, hhi_d⟩ := hT_sp _ hdiff_sp
    rw [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at hlo_d hhi_d
    rw [abs_of_nonneg (by linarith)]; linarith
  have hS_lt_T : ‖S‖ < ‖T‖ := by
    rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum S hS with hpos_mem | hneg_mem
    · have hle := hbd_S ‖S‖ hpos_mem; rw [abs_of_nonneg (norm_nonneg S)] at hle; linarith
    · have hle := hbd_S (-‖S‖) hneg_mem; rw [abs_neg, abs_of_nonneg (norm_nonneg S)] at hle
      linarith
  linarith

/-- Quadratic form identity for `A.operatorDoubleLayerKernel σ₀ (σ₀' / Complex.I)` in terms of
`Im ⟪x, (σ₀' • resolvent A σ₀) x⟫_ℂ`. -/
private lemma re_inner_doubleLayerKernel_eq_one_div_pi_mul_im
    (A : H →L[ℂ] H) {σ₀ : ℂ} (hσ₀ : σ₀ ∉ spectrum ℂ A) (σ₀' : ℂ) (x : H) :
    (⟪x, A.operatorDoubleLayerKernel σ₀ (σ₀' / Complex.I) x⟫_ℂ).re =
      Real.pi⁻¹ * (⟪x, (σ₀' • resolvent A σ₀) x⟫_ℂ).im := by
  have hres : σ₀ ∈ resolventSet ℂ A := spectrum.notMem_iff.mp hσ₀
  rw [A.re_inner_operatorDoubleLayerKernel_eq (σ₀' / Complex.I) hres x]
  let y : H := resolvent A σ₀ x
  have hxy : (σ₀ • (1 : H →L[ℂ] H) - A) y = x := by
    have hu : IsUnit (algebraMap ℂ (H →L[ℂ] H) σ₀ - A) := spectrum.mem_resolventSet_iff.mp hres
    have hmul : (algebraMap ℂ (H →L[ℂ] H) σ₀ - A) * resolvent A σ₀ = 1 :=
      Ring.mul_inverse_cancel _ hu
    have happ := congrArg (fun T : H →L[ℂ] H ↦ T x) hmul
    simpa [y, Algebra.algebraMap_eq_smul_one] using happ
  have hy_in : ⟪y, x⟫_ℂ = σ₀ * ⟪y, y⟫_ℂ - ⟪y, A y⟫_ℂ := by
    rw [← hxy, sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right]
  have hconj : star (σ₀ * ⟪y, y⟫_ℂ - ⟪y, A y⟫_ℂ) = ⟪x, y⟫_ℂ := by
    rw [← hy_in]; exact inner_conj_symm x y
  have hprod : (σ₀' / Complex.I) * star (σ₀ * ⟪y, y⟫_ℂ - ⟪y, A y⟫_ℂ) =
      -Complex.I * ⟪x, (σ₀' • resolvent A σ₀) x⟫_ℂ := by
    rw [hconj, smul_apply, inner_smul_right]
    change (σ₀' / Complex.I) * ⟪x, y⟫_ℂ = -Complex.I * (σ₀' * ⟪x, y⟫_ℂ)
    field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  rw [hprod, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg, one_div]

omit [CompleteSpace H] in
/-- Unit-vector scaling `⟪x, T x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) * ⟪u, T u⟫_ℂ` for `x ≠ 0`. -/
private lemma exists_unit_inner_apply_self {x : H} (hx : x ≠ 0) :
    ∃ u : H, ‖u‖ = 1 ∧ ∀ T : H →L[ℂ] H,
      ⟪x, T x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) * ⟪u, T u⟫_ℂ := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, ?_, fun T ↦ ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos),
      inv_mul_cancel₀ hx_pos.ne']
  · have hx_u : x = ((‖x‖ : ℝ) : ℂ) • (((‖x‖⁻¹ : ℝ) : ℂ) • x) := by
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hx_pos.ne', Complex.ofReal_one, one_smul]
    conv_lhs => rw [hx_u]
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    push_cast; ring

/-- **Section 4.5 (`CR_GR_n5more.tex`, lines 402–403)**: for `[Nontrivial H]` and
$\sigma_0 \notin \mathrm{Sp}(A)$, the smallest eigenvalue of $\mu(\sigma_0, A)$ with direction
$\sigma_0'$ equals $\pi^{-1} \inf \Im W(\sigma_0' (\sigma_0 I - A)^{-1})$. -/
theorem ContinuousLinearMap.minSpectrumDoubleLayerKernel_eq_one_div_pi_mul_sInf_im_numericalRange
    [Nontrivial H] (A : H →L[ℂ] H) {σ₀ : ℂ} (hσ₀ : σ₀ ∉ spectrum ℂ A) (σ₀' : ℂ) :
    ContinuousLinearMap.minSpectrumDoubleLayerKernel A σ₀ σ₀' =
      Real.pi⁻¹ * sInf (Complex.im '' (σ₀' • resolvent A σ₀).numericalRange) := by
  let M : H →L[ℂ] H := A.operatorDoubleLayerKernel σ₀ (σ₀' / Complex.I)
  have hM : IsSelfAdjoint M := A.isSelfAdjoint_operatorDoubleLayerKernel σ₀ (σ₀' / Complex.I)
  let B : H →L[ℂ] H := σ₀' • resolvent A σ₀
  have hB_ne : (Complex.im '' B.numericalRange).Nonempty := B.numericalRange_nonempty.image _
  have hB_bdd : BddBelow (Complex.im '' B.numericalRange) := by
    refine ⟨-‖B‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (abs_le.mp ((Complex.abs_im_le_norm z).trans
      (B.norm_le_opNorm_of_mem_numericalRange hz))).1
  rw [ContinuousLinearMap.minSpectrumDoubleLayerKernel_def A σ₀ σ₀']
  apply le_antisymm
  · rw [← div_le_iff₀' (inv_pos.mpr Real.pi_pos)]
    refine le_csInf hB_ne ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨u, hu, rfl⟩ := B.mem_numericalRange_iff.mp hz
    rw [div_le_iff₀' (inv_pos.mpr Real.pi_pos),
      ← re_inner_doubleLayerKernel_eq_one_div_pi_mul_im A hσ₀ σ₀' u]
    exact sInf_re_spectrum_le_re_inner hM hu
  · refine le_sInf_re_spectrum_of_sub_isPositive hM ?_
    rw [isPositive_sub_real_smul_iff hM]
    intro x
    rw [re_inner_doubleLayerKernel_eq_one_div_pi_mul_im A hσ₀ σ₀' x]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · obtain ⟨u, hu, hscale⟩ := exists_unit_inner_apply_self hx
      have him : (⟪x, B x⟫_ℂ).im = ‖x‖ ^ 2 * (⟪u, B u⟫_ℂ).im := by
        rw [hscale B, Complex.im_ofReal_mul]
      have hinf_le : sInf (Complex.im '' B.numericalRange) ≤ (⟪u, B u⟫_ℂ).im :=
        csInf_le hB_bdd (mem_image_of_mem Complex.im (B.inner_apply_self_mem_numericalRange hu))
      have h1 : sInf (Complex.im '' B.numericalRange) * ‖x‖ ^ 2 ≤
          (⟪u, B u⟫_ℂ).im * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hinf_le (sq_nonneg ‖x‖)
      have h2 : Real.pi⁻¹ * (sInf (Complex.im '' B.numericalRange) * ‖x‖ ^ 2) ≤
          Real.pi⁻¹ * ((⟪u, B u⟫_ℂ).im * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr Real.pi_pos.le)
      rw [him]
      dsimp only [B] at h2 ⊢
      linarith

/-- **Section 4.5 (Resolvent-disk lower bound on $\lambda_{\min}$, lines 404–408)**: if
$w(\sigma_0' (\sigma_0 I - A)^{-1}) \le \frac{1}{2} \|(\sigma_0 I - A)^{-1}\| + \delta$, then
$\lambda_{\min}(\sigma_0, A) \ge -\frac{1}{2\pi} \|(\sigma_0 I - A)^{-1}\| - \frac{1}{\pi} \delta$.
-/
theorem ContinuousLinearMap.le_minSpectrumDoubleLayerKernel_of_numericalRadius_le_half_norm_add
    [Nontrivial H] (A : H →L[ℂ] H) {σ₀ : ℂ} (hσ₀ : σ₀ ∉ spectrum ℂ A) (σ₀' : ℂ) {δ : ℝ}
    (hnum : (σ₀' • resolvent A σ₀).numericalRadius ≤ (1 / 2 : ℝ) * ‖resolvent A σ₀‖ + δ) :
    -(2 * Real.pi)⁻¹ * ‖resolvent A σ₀‖ - Real.pi⁻¹ * δ ≤
      ContinuousLinearMap.minSpectrumDoubleLayerKernel A σ₀ σ₀' := by
  rw [ContinuousLinearMap.minSpectrumDoubleLayerKernel_eq_one_div_pi_mul_sInf_im_numericalRange
    A hσ₀ σ₀']
  let B : H →L[ℂ] H := σ₀' • resolvent A σ₀
  have hB_ne : (Complex.im '' B.numericalRange).Nonempty := B.numericalRange_nonempty.image _
  have hneg_rad_le : -B.numericalRadius ≤ sInf (Complex.im '' B.numericalRange) := by
    refine le_csInf hB_ne ?_
    rintro _ ⟨z, hz, rfl⟩
    have him_le : -‖z‖ ≤ z.im := (abs_le.mp (Complex.abs_im_le_norm z)).1
    have hnorm_le : ‖z‖ ≤ B.numericalRadius :=
      le_csSup B.bddAbove_norm_image_numericalRange (mem_image_of_mem norm hz)
    linarith
  have hpi_inv_nn : 0 ≤ Real.pi⁻¹ := inv_nonneg.mpr Real.pi_pos.le
  have hmul : Real.pi⁻¹ * (-((1 / 2 : ℝ) * ‖resolvent A σ₀‖ + δ)) ≤
      Real.pi⁻¹ * sInf (Complex.im '' B.numericalRange) :=
    mul_le_mul_of_nonneg_left (by linarith [hnum, hneg_rad_le]) hpi_inv_nn
  have hsimp : Real.pi⁻¹ * (-((1 / 2 : ℝ) * ‖resolvent A σ₀‖ + δ)) =
      -(2 * Real.pi)⁻¹ * ‖resolvent A σ₀‖ - Real.pi⁻¹ * δ := by
    field_simp [Real.pi_ne_zero]; ring
  linarith

/-- 1-Lipschitz continuity of `M ↦ sInf (Complex.re '' spectrum ℂ M)` on self-adjoint operators
(`IsSelfAdjoint M₁`, `IsSelfAdjoint M₂`) when `[Nontrivial H]`. -/
private lemma dist_sInf_re_spectrum_le_norm_of_isSelfAdjoint [Nontrivial H]
    {M₁ M₂ : H →L[ℂ] H} (hM₁ : IsSelfAdjoint M₁) (hM₂ : IsSelfAdjoint M₂) :
    |sInf (Complex.re '' spectrum ℂ M₁) - sInf (Complex.re '' spectrum ℂ M₂)| ≤ ‖M₁ - M₂‖ := by
  have hstep : ∀ A B : H →L[ℂ] H, IsSelfAdjoint A → IsSelfAdjoint B →
      sInf (Complex.re '' spectrum ℂ A) - sInf (Complex.re '' spectrum ℂ B) ≤ ‖A - B‖ := by
    intro A B hA hB
    rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
    refine le_sInf_re_spectrum_of_sub_isPositive hB ?_
    rw [isPositive_sub_real_smul_iff hB]
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · obtain ⟨u, hu, hscale⟩ := exists_unit_inner_apply_self hx
      have hA_le : sInf (Complex.re '' spectrum ℂ A) ≤ (⟪u, A u⟫_ℂ).re :=
        sInf_re_spectrum_le_re_inner hA hu
      have hdiff_le : (⟪u, A u⟫_ℂ).re - (⟪u, B u⟫_ℂ).re ≤ ‖A - B‖ := by
        have hsub : (⟪u, A u⟫_ℂ).re - (⟪u, B u⟫_ℂ).re = (⟪u, (A - B) u⟫_ℂ).re := by
          rw [sub_apply, inner_sub_right, Complex.sub_re]
        rw [hsub]
        calc (⟪u, (A - B) u⟫_ℂ).re ≤ |(⟪u, (A - B) u⟫_ℂ).re| := le_abs_self _
          _ ≤ ‖⟪u, (A - B) u⟫_ℂ‖ := Complex.abs_re_le_norm _
          _ ≤ ‖u‖ * ‖(A - B) u‖ := norm_inner_le_norm _ _
          _ ≤ 1 * ‖A - B‖ := by
            have hop : ‖(A - B) u‖ ≤ ‖A - B‖ := by simpa [hu] using (A - B).le_opNorm u
            rw [hu]; linarith
          _ = ‖A - B‖ := one_mul _
      rw [hscale B, Complex.re_ofReal_mul]; nlinarith [sq_nonneg ‖x‖]
  rw [abs_le]
  refine ⟨?_, hstep M₁ M₂ hM₁ hM₂⟩
  have h21 := hstep M₂ M₁ hM₂ hM₁; rw [norm_sub_rev] at h21; linarith

/-- Strong measurability of `s ↦ minSpectrumDoubleLayerKernel A (D.param s) (deriv D.param s)` on
`D.paramDomain`. -/
private lemma aestronglyMeasurable_minSpectrumDoubleLayerKernel_param
    [Nontrivial H] {Ω : Set ℂ} (D : Complex.RectifiableBoundaryDomain Ω)
    {A : H →L[ℂ] H} (hA : spectrum ℂ A ⊆ Ω) :
    AEStronglyMeasurable
      (fun s ↦ ContinuousLinearMap.minSpectrumDoubleLayerKernel A (D.param s) (deriv D.param s))
      (volume.restrict D.paramDomain) := by
  let symPart : (H →L[ℂ] H) → H →L[ℂ] H := fun T ↦
    ((1 / 2 : ℝ) : ℂ) • (T + star T)
  have hsym_sa : ∀ T : H →L[ℂ] H, IsSelfAdjoint (symPart T) := fun T ↦ by
    dsimp only [symPart]
    rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, star_add,
      star_star, add_comm]
  let φ : (H →L[ℂ] H) → ℝ := fun T ↦ sInf (Complex.re '' spectrum ℂ (symPart T))
  have hφ_cont : Continuous φ := by
    refine Metric.continuous_iff.mpr fun T ε hε ↦ ⟨ε, hε, fun S hST ↦ ?_⟩
    rw [Real.dist_eq, dist_eq_norm] at *
    have hsym_le : ‖symPart S - symPart T‖ ≤ ‖S - T‖ := by
      have heq : symPart S - symPart T =
          ((1 / 2 : ℝ) : ℂ) • ((S - T) + (star S - star T)) := by
        dsimp only [symPart]; rw [← smul_sub]; congr 1; abel
      rw [heq, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      have htri : ‖(S - T) + (star S - star T)‖ ≤ ‖S - T‖ + ‖S - T‖ := by
        rw [← star_sub]
        exact (norm_add_le _ _).trans (by rw [norm_star])
      linarith
    exact (dist_sInf_re_spectrum_le_norm_of_isSelfAdjoint (hsym_sa S) (hsym_sa T)).trans_lt
      (hsym_le.trans_lt hST)
  let M_op : ℝ → H →L[ℂ] H := fun s ↦
    A.operatorDoubleLayerKernel (D.param s) (D.outwardNormal s)
  have hlam_eq :
      (fun s ↦ ContinuousLinearMap.minSpectrumDoubleLayerKernel A (D.param s) (deriv D.param s)) =
      φ ∘ M_op := by
    ext s
    have hsa_M : IsSelfAdjoint (M_op s) :=
      A.isSelfAdjoint_operatorDoubleLayerKernel (D.param s) (D.outwardNormal s)
    have hsym_eq : symPart (M_op s) = M_op s := by
      dsimp only [symPart]; rw [hsa_M.star_eq, ← two_smul ℂ (M_op s), smul_smul]; norm_num
    dsimp only [Function.comp_apply, φ]
    rw [hsym_eq,
      ContinuousLinearMap.minSpectrumDoubleLayerKernel_def A (D.param s) (deriv D.param s),
      ← D.outwardNormal_def]
  rw [hlam_eq]
  exact hφ_cont.comp_aestronglyMeasurable
    (D.integrableOn_operatorDoubleLayerKernel hA).aestronglyMeasurable

namespace Complex.RectifiableBoundaryDomain

/-- **Section 4.5 (Integrated resolvent-disk bound on $\rho$, lines 409–413)**: when
$w(\sigma'(s)(\sigma(s) I - A)^{-1}) \le \frac{1}{2}\|(\sigma(s) I - A)^{-1}\| + \delta(s)$ a.e.
on $\partial \omega$,
$2 - \int_{\partial \omega} \lambda_{\min}(s)\,ds \le
2 + \frac{1}{2\pi} \int_{\partial \omega} \|(\sigma(s) I - A)^{-1}\|\,ds +
\frac{1}{\pi} \int_{\partial \omega} \delta(s)\,ds$. -/
theorem two_sub_integral_minSpectrumDoubleLayerKernel_le
    {Ω : Set ℂ} (D : Complex.RectifiableBoundaryDomain Ω) [Nontrivial H]
    {A : H →L[ℂ] H} (hA : spectrum ℂ A ⊆ Ω) {δ : ℝ → ℝ}
    (hδ_int : IntegrableOn δ D.paramDomain volume)
    (hnum : ∀ᵐ s ∂volume.restrict D.paramDomain,
      (deriv D.param s • resolvent A (D.param s)).numericalRadius ≤
        (1 / 2 : ℝ) * ‖resolvent A (D.param s)‖ + δ s) :
    2 - (∫ s in D.paramDomain,
        ContinuousLinearMap.minSpectrumDoubleLayerKernel A (D.param s) (deriv D.param s)) ≤
      2 + (2 * Real.pi)⁻¹ * (∫ s in D.paramDomain, ‖resolvent A (D.param s)‖) +
        Real.pi⁻¹ * ∫ s in D.paramDomain, δ s := by
  let lam : ℝ → ℝ := fun s ↦
    ContinuousLinearMap.minSpectrumDoubleLayerKernel A (D.param s) (deriv D.param s)
  let rhs : ℝ → ℝ := fun s ↦
    -(2 * Real.pi)⁻¹ * ‖resolvent A (D.param s)‖ - Real.pi⁻¹ * δ s
  have hres_int : IntegrableOn (fun s ↦ ‖resolvent A (D.param s)‖) D.paramDomain volume :=
    (D.continuousOn_resolvent_param hA).norm.integrableOn_compact D.isCompact_paramDomain
  have hrhs_int : IntegrableOn rhs D.paramDomain volume :=
    (hres_int.const_mul (-(2 * Real.pi)⁻¹)).sub (hδ_int.const_mul Real.pi⁻¹)
  have hlam_meas : AEStronglyMeasurable lam (volume.restrict D.paramDomain) :=
    aestronglyMeasurable_minSpectrumDoubleLayerKernel_param D hA
  have hlam_int : IntegrableOn lam D.paramDomain volume := by
    refine (D.integrableOn_operatorDoubleLayerKernel hA).norm.mono hlam_meas
      (Eventually.of_forall fun s ↦ ?_)
    dsimp only [lam]
    rw [ContinuousLinearMap.minSpectrumDoubleLayerKernel_def A (D.param s) (deriv D.param s),
      ← D.outwardNormal_def, Real.norm_eq_abs, norm_norm]
    exact abs_sInf_re_spectrum_le_opNorm
      (A.operatorDoubleLayerKernel (D.param s) (D.outwardNormal s))
  have hae_le : ∀ᵐ s ∂volume.restrict D.paramDomain, rhs s ≤ lam s := by
    filter_upwards [ae_restrict_mem D.measurableSet_paramDomain, hnum] with s hs hnum_s
    have hs_not_sp : D.param s ∉ spectrum ℂ A := fun hmem ↦ D.param_notMem_domain hs (hA hmem)
    exact ContinuousLinearMap.le_minSpectrumDoubleLayerKernel_of_numericalRadius_le_half_norm_add
      A hs_not_sp (deriv D.param s) hnum_s
  have hint_le : ∫ s in D.paramDomain, rhs s ≤ ∫ s in D.paramDomain, lam s :=
    MeasureTheory.integral_mono_ae hrhs_int hlam_int hae_le
  have h1 : ∫ s in D.paramDomain, -(2 * Real.pi)⁻¹ * ‖resolvent A (D.param s)‖ =
      -(2 * Real.pi)⁻¹ * ∫ s in D.paramDomain, ‖resolvent A (D.param s)‖ :=
    MeasureTheory.integral_const_mul (-(2 * Real.pi)⁻¹) (fun s ↦ ‖resolvent A (D.param s)‖)
  have h2 : ∫ s in D.paramDomain, Real.pi⁻¹ * δ s =
      Real.pi⁻¹ * ∫ s in D.paramDomain, δ s :=
    MeasureTheory.integral_const_mul Real.pi⁻¹ δ
  have hrhs_eq : ∫ s in D.paramDomain, rhs s =
      (-(2 * Real.pi)⁻¹ * ∫ s in D.paramDomain, ‖resolvent A (D.param s)‖) -
        Real.pi⁻¹ * ∫ s in D.paramDomain, δ s := by
    dsimp only [rhs]
    rw [MeasureTheory.integral_sub (hres_int.const_mul (-(2 * Real.pi)⁻¹))
      (hδ_int.const_mul Real.pi⁻¹), h1, h2]
  calc 2 - ∫ s in D.paramDomain, lam s
      ≤ 2 - ∫ s in D.paramDomain, rhs s := sub_le_sub_left hint_le 2
    _ = 2 - ((-(2 * Real.pi)⁻¹ * ∫ s in D.paramDomain, ‖resolvent A (D.param s)‖) -
          Real.pi⁻¹ * ∫ s in D.paramDomain, δ s) := by rw [hrhs_eq]
    _ = 2 + (2 * Real.pi)⁻¹ * (∫ s in D.paramDomain, ‖resolvent A (D.param s)‖) +
          Real.pi⁻¹ * ∫ s in D.paramDomain, δ s := by ring

/-- **Section 4.5 (Spectral-set corollary for resolvent-disk regions, lines 409–416)**: if
$w(\sigma'(s)(\sigma(s) I - A)^{-1}) \le \frac{1}{2}\|(\sigma(s) I - A)^{-1}\| + \delta(s)$ a.e.
on $\partial \omega$ and
$\rho := 2 + \frac{1}{2\pi} \int_{\partial \omega} \|(\sigma(s) I - A)^{-1}\|\,ds +
\frac{1}{\pi} \int_{\partial \omega} \delta(s)\,ds \ge 2$, then $\overline{\Omega}$ is a
$\rho$-spectral set for $A$. -/
theorem isKSpectralSet_closure_of_numericalRadius_resolvent_le_half_norm_add
    {Ω : Set ℂ} (D : Complex.RectifiableBoundaryDomain Ω) [Nontrivial H]
    {A : H →L[ℂ] H} (hA : spectrum ℂ A ⊆ Ω) {δ : ℝ → ℝ}
    (hδ_int : IntegrableOn δ D.paramDomain volume)
    (hnum : ∀ᵐ s ∂volume.restrict D.paramDomain,
      (deriv D.param s • resolvent A (D.param s)).numericalRadius ≤
        (1 / 2 : ℝ) * ‖resolvent A (D.param s)‖ + δ s)
    (hρ_nonneg : 0 ≤ (2 * Real.pi)⁻¹ * (∫ s in D.paramDomain, ‖resolvent A (D.param s)‖) +
      Real.pi⁻¹ * ∫ s in D.paramDomain, δ s) :
    ContinuousLinearMap.IsKSpectralSet A (closure Ω)
      (2 + (2 * Real.pi)⁻¹ * (∫ s in D.paramDomain, ‖resolvent A (D.param s)‖) +
        Real.pi⁻¹ * ∫ s in D.paramDomain, δ s) := by
  classical
  let lamRaw : ℝ → ℝ := fun s ↦
    ContinuousLinearMap.minSpectrumDoubleLayerKernel A (D.param s) (deriv D.param s)
  let lam : ℝ → ℝ := fun s ↦ if ‖deriv D.param s‖ = 1 then lamRaw s else 0
  have hlam_ae : lam =ᵐ[volume.restrict D.paramDomain] lamRaw := by
    filter_upwards [D.ae_norm_deriv_eq_one] with s hder
    exact ite_eq_left_iff.mpr fun h ↦ absurd hder h
  have hlam_meas : AEStronglyMeasurable lam (volume.restrict D.paramDomain) :=
    (aestronglyMeasurable_minSpectrumDoubleLayerKernel_param D hA).congr hlam_ae.symm
  obtain ⟨M₀, hM₀⟩ := D.isCompact_paramDomain.exists_bound_of_continuousOn
    (D.continuousOn_resolvent_param hA).norm
  have hlam_bdd : ∃ M : ℝ, ∀ s ∈ D.paramDomain, |lam s| ≤ M := by
    refine ⟨Real.pi⁻¹ * max M₀ 0, fun s hs ↦ ?_⟩
    dsimp only [lam]
    split_ifs with hder
    · dsimp only [lamRaw]
      rw [ContinuousLinearMap.minSpectrumDoubleLayerKernel_def A (D.param s) (deriv D.param s),
        ← D.outwardNormal_def]
      let M : H →L[ℂ] H := A.operatorDoubleLayerKernel (D.param s) (D.outwardNormal s)
      have hM_le : ‖M‖ ≤ Real.pi⁻¹ * ‖resolvent A (D.param s)‖ := by
        dsimp only [M]
        rw [ContinuousLinearMap.operatorDoubleLayerKernel_def A (D.param s) (D.outwardNormal s),
          norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have hν_norm : ‖D.outwardNormal s‖ = 1 := by
          rw [D.outwardNormal_def, norm_div, hder, Complex.norm_I, div_one]
        have htri : ‖D.outwardNormal s • resolvent A (D.param s) +
            star (D.outwardNormal s) • (resolvent A (D.param s)).adjoint‖ ≤
            2 * ‖resolvent A (D.param s)‖ := by
          calc ‖D.outwardNormal s • resolvent A (D.param s) +
                star (D.outwardNormal s) • (resolvent A (D.param s)).adjoint‖
              ≤ ‖D.outwardNormal s • resolvent A (D.param s)‖ +
                  ‖star (D.outwardNormal s) • (resolvent A (D.param s)).adjoint‖ :=
                norm_add_le _ _
            _ = ‖D.outwardNormal s‖ * ‖resolvent A (D.param s)‖ +
                  ‖star (D.outwardNormal s)‖ * ‖(resolvent A (D.param s)).adjoint‖ := by
                rw [norm_smul, norm_smul]
            _ = 2 * ‖resolvent A (D.param s)‖ := by
                rw [norm_star, hν_norm, LinearIsometryEquiv.norm_map]; ring
        calc (2 * Real.pi)⁻¹ * ‖D.outwardNormal s • resolvent A (D.param s) +
              star (D.outwardNormal s) • (resolvent A (D.param s)).adjoint‖
            ≤ (2 * Real.pi)⁻¹ * (2 * ‖resolvent A (D.param s)‖) :=
              mul_le_mul_of_nonneg_left htri (by positivity)
          _ = Real.pi⁻¹ * ‖resolvent A (D.param s)‖ := by
              field_simp [Real.pi_ne_zero]
      have hres_le : ‖resolvent A (D.param s)‖ ≤ max M₀ 0 := by
        have h1 := hM₀ s hs
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
        exact h1.trans (le_max_left M₀ 0)
      exact (abs_sInf_re_spectrum_le_opNorm M).trans
        (hM_le.trans (mul_le_mul_of_nonneg_left hres_le (inv_nonneg.mpr Real.pi_pos.le)))
    · rw [abs_zero]
      exact mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (le_max_right M₀ 0)
  have hN : ∀ᵐ s ∂volume.restrict D.paramDomain,
      (D.modifiedDoubleLayerKernel A lam s).IsPositive := by
    filter_upwards [D.ae_norm_deriv_eq_one] with s hder
    have hlam_s : lam s = lamRaw s := ite_eq_left_iff.mpr fun h ↦ absurd hder h
    rw [D.modifiedDoubleLayerKernel_def, hlam_s]
    dsimp only [lamRaw]
    rw [ContinuousLinearMap.minSpectrumDoubleLayerKernel_def A (D.param s) (deriv D.param s),
      ← D.outwardNormal_def]
    let M : H →L[ℂ] H := A.operatorDoubleLayerKernel (D.param s) (D.outwardNormal s)
    have hM : IsSelfAdjoint M :=
      A.isSelfAdjoint_operatorDoubleLayerKernel (D.param s) (D.outwardNormal s)
    rw [isPositive_sub_real_smul_iff hM]
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · obtain ⟨u, hu, hscale⟩ := exists_unit_inner_apply_self hx
      rw [hscale M, Complex.re_ofReal_mul, mul_comm (‖x‖ ^ 2)]
      exact mul_le_mul_of_nonneg_right (sInf_re_spectrum_le_re_inner hM hu) (sq_nonneg ‖x‖)
  have hint_eq : ∫ s in D.paramDomain, lam s = ∫ s in D.paramDomain, lamRaw s :=
    integral_congr_ae hlam_ae
  let ρ₀ : ℝ := 2 - ∫ s in D.paramDomain, lamRaw s
  let ρ : ℝ := 2 + (2 * Real.pi)⁻¹ * (∫ s in D.paramDomain, ‖resolvent A (D.param s)‖) +
    Real.pi⁻¹ * ∫ s in D.paramDomain, δ s
  have hρ₀_le : ρ₀ ≤ ρ :=
    D.two_sub_integral_minSpectrumDoubleLayerKernel_le hA hδ_int hnum
  have hρ_ge2 : 2 ≤ ρ := by dsimp only [ρ]; linarith
  have hmax_le : max ρ₀ (1 + Real.sqrt (ρ₀ / 2)) ≤ ρ := by
    refine max_le hρ₀_le ?_
    have hsq1 : Real.sqrt (ρ₀ / 2) ≤ Real.sqrt (ρ / 2) :=
      Real.sqrt_le_sqrt (by linarith)
    have hsq2 : Real.sqrt (ρ / 2) ≤ ρ / 2 := by
      have hsq : Real.sqrt (ρ / 2) ^ 2 ≤ (ρ / 2) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]; nlinarith
      nlinarith [Real.sqrt_nonneg (ρ / 2)]
    linarith
  have hth := D.isKSpectralSet_closure_of_modifiedDoubleLayer_isPositive
    hA hlam_meas hlam_bdd hN
  rw [hint_eq] at hth
  exact hth.mono_const hmax_le

end Complex.RectifiableBoundaryDomain

end DoubleLayerMinSpectrumIdentity

section SingularVectorRankOneDisk

private lemma toEuclideanCLM_resolvent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    resolvent (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A) z =
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
        (Ring.inverse (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) z - A)) := by
  let e := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
  have hmap : algebraMap ℂ (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) z - e A =
      e (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) z - A) := by
    simp only [Algebra.algebraMap_eq_smul_one, map_sub, map_smul, map_one]
  rw [resolvent, hmap]
  by_cases hu : IsUnit (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) z - A)
  · obtain ⟨u, hu_eq⟩ := hu
    rw [← hu_eq, Ring.inverse_unit]
    let v : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))ˣ :=
      ⟨e u.val, e u.inv, by rw [← map_mul, u.val_inv, map_one],
        by rw [← map_mul, u.inv_val, map_one]⟩
    change Ring.inverse (v : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) =
      e (u⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).val
    rw [Ring.inverse_unit]
    rfl
  · have hneu : ¬ IsUnit (e (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) z - A)) := by
      intro ⟨v, hv⟩
      exact hu ⟨⟨e.symm v.val, e.symm v.inv, by rw [← map_mul, v.val_inv, map_one],
        by rw [← map_mul, v.inv_val, map_one]⟩,
        by dsimp; rw [hv, StarAlgEquiv.symm_apply_apply]⟩
    rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ hneu, map_zero]

private lemma toLinearMap_toEuclideanCLM {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M :
      EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
      EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) = M.toEuclideanLin :=
  LinearMap.ext fun x ↦ Matrix.toEuclideanCLM_apply M x

private lemma toContinuousLinearMap_toEuclideanLin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    M.toEuclideanLin.toContinuousLinearMap =
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M :=
  ContinuousLinearMap.ext fun x ↦ by
    change M.toEuclideanLin x = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M x
    exact (Matrix.toEuclideanCLM_apply M x).symm

open scoped Matrix.Norms.L2Operator in
private lemma norm_toEuclideanCLM_eq_singularValuesFin_zero {n : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M‖ =
      M.singularValuesFin ⟨0, by simp only [Fintype.card_fin, min_self]; exact hn⟩ := by
  rw [Matrix.l2_opNorm_toEuclideanCLM,
    Matrix.singularValuesFin_zero_eq_l2_opNorm
      (by simp only [Fintype.card_fin, min_self]; exact hn)]

private lemma mem_resolventSet_toEuclideanCLM_iff {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    z ∈ resolventSet ℂ (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A) ↔
      IsUnit (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) z - A) := by
  let e := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
  rw [spectrum.mem_resolventSet_iff]
  have hmap : algebraMap ℂ (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) z - e A =
      e (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) z - A) := by
    simp only [Algebra.algebraMap_eq_smul_one, map_sub, map_smul, map_one]
  rw [hmap]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨⟨e.symm v.val, e.symm v.inv, by rw [← map_mul, v.val_inv, map_one],
      by rw [← map_mul, v.inv_val, map_one]⟩,
      by dsimp; rw [hv, StarAlgEquiv.symm_apply_apply]⟩
  · rintro ⟨u, hu⟩
    exact ⟨⟨e u.val, e u.inv, by rw [← map_mul, u.val_inv, map_one],
      by rw [← map_mul, u.inv_val, map_one]⟩, by dsimp; rw [hu]⟩

private lemma rankOne_singularVector_disk_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v₀ w₀ u : E) (hv₀ : ‖v₀‖ = 1) (hw₀ : ‖w₀‖ ≤ 1)
    (hu : ‖u‖ = 1) :
    ‖⟪v₀, u⟫_ℂ * ⟪u, w₀⟫_ℂ - (1 / 2 : ℂ) * ⟪v₀, w₀⟫_ℂ‖ ≤ 1 / 2 := by
  let α : ℂ := ⟪v₀, u⟫_ℂ
  let β : ℂ := ⟪v₀, w₀⟫_ℂ
  let uPerp : E := u - α • v₀
  let wPerp : E := w₀ - β • v₀
  have hv₀_sq : ⟪v₀, v₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv₀]; push_cast; ring
  have hu_orth : ⟪v₀, uPerp⟫_ℂ = 0 := by
    dsimp only [uPerp, α]
    rw [inner_sub_right, inner_smul_right, hv₀_sq, mul_one, sub_self]
  have hw_orth : ⟪v₀, wPerp⟫_ℂ = 0 := by
    dsimp only [wPerp, β]
    rw [inner_sub_right, inner_smul_right, hv₀_sq, mul_one, sub_self]
  have hu_pyth : ‖α‖ ^ 2 + ‖uPerp‖ ^ 2 = 1 := by
    have hsplit : u = α • v₀ + uPerp := by dsimp only [uPerp]; abel
    have h1 : ‖α • v₀ + uPerp‖ ^ 2 = ‖α • v₀‖ ^ 2 + ‖uPerp‖ ^ 2 := by
      rw [norm_add_sq (𝕜 := ℂ), inner_smul_left, hu_orth, mul_zero, map_zero]
      ring
    rw [← hsplit, hu, one_pow, norm_smul, hv₀, mul_one] at h1
    exact h1.symm
  have hw_pyth : ‖β‖ ^ 2 + ‖wPerp‖ ^ 2 ≤ 1 := by
    have hsplit : w₀ = β • v₀ + wPerp := by dsimp only [wPerp]; abel
    have h1 : ‖β • v₀ + wPerp‖ ^ 2 = ‖β • v₀‖ ^ 2 + ‖wPerp‖ ^ 2 := by
      rw [norm_add_sq (𝕜 := ℂ), inner_smul_left, hw_orth, mul_zero, map_zero]
      ring
    rw [← hsplit, norm_smul, hv₀, mul_one] at h1
    have hw_sq : ‖w₀‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w₀]
    linarith
  have huw_eq : ⟪u, w₀⟫_ℂ = star α * β + ⟪uPerp, wPerp⟫_ℂ := by
    have hsu : u = α • v₀ + uPerp := by dsimp only [uPerp]; abel
    have hsw : w₀ = β • v₀ + wPerp := by dsimp only [wPerp]; abel
    conv_lhs => rw [hsu, hsw]
    have hu_orth' : ⟪uPerp, v₀⟫_ℂ = 0 := by
      rw [← inner_conj_symm, hu_orth, map_zero]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hv₀_sq,
      hw_orth, hu_orth', mul_one, mul_zero, add_zero, zero_add]
    simp [mul_comm]
  have hid : α * ⟪u, w₀⟫_ℂ - (1 / 2 : ℂ) * β =
      (((‖α‖ ^ 2 - 1 / 2 : ℝ) : ℂ)) * β + α * ⟪uPerp, wPerp⟫_ℂ := by
    rw [huw_eq, mul_add, ← mul_assoc]
    have hα_sq : α * star α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hα_sq]
    push_cast; ring
  rw [hid]
  have htri : ‖(((‖α‖ ^ 2 - 1 / 2 : ℝ) : ℂ)) * β + α * ⟪uPerp, wPerp⟫_ℂ‖ ≤
      |‖α‖ ^ 2 - 1 / 2| * ‖β‖ + ‖α‖ * ‖uPerp‖ * ‖wPerp‖ := by
    calc ‖(((‖α‖ ^ 2 - 1 / 2 : ℝ) : ℂ)) * β + α * ⟪uPerp, wPerp⟫_ℂ‖
        ≤ ‖(((‖α‖ ^ 2 - 1 / 2 : ℝ) : ℂ)) * β‖ + ‖α * ⟪uPerp, wPerp⟫_ℂ‖ := norm_add_le _ _
      _ = |‖α‖ ^ 2 - 1 / 2| * ‖β‖ + ‖α‖ * ‖⟪uPerp, wPerp⟫_ℂ‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |‖α‖ ^ 2 - 1 / 2| * ‖β‖ + ‖α‖ * (‖uPerp‖ * ‖wPerp‖) := by
          gcongr; exact norm_inner_le_norm uPerp wPerp
      _ = |‖α‖ ^ 2 - 1 / 2| * ‖β‖ + ‖α‖ * ‖uPerp‖ * ‖wPerp‖ := by ring
  have hcs_sq :
      (|‖α‖ ^ 2 - 1 / 2| * ‖β‖ + ‖α‖ * ‖uPerp‖ * ‖wPerp‖) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    have ha_sq : |‖α‖ ^ 2 - 1 / 2| ^ 2 = (‖α‖ ^ 2 - 1 / 2) ^ 2 := sq_abs _
    have hnorm_sum : (‖α‖ ^ 2 - 1 / 2) ^ 2 + (‖α‖ * ‖uPerp‖) ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      have huperp_sq : ‖uPerp‖ ^ 2 = 1 - ‖α‖ ^ 2 := by linarith
      calc (‖α‖ ^ 2 - 1 / 2) ^ 2 + (‖α‖ * ‖uPerp‖) ^ 2
          = (‖α‖ ^ 2 - 1 / 2) ^ 2 + ‖α‖ ^ 2 * ‖uPerp‖ ^ 2 := by ring
        _ = (‖α‖ ^ 2 - 1 / 2) ^ 2 + ‖α‖ ^ 2 * (1 - ‖α‖ ^ 2) := by rw [huperp_sq]
        _ = (1 / 2 : ℝ) ^ 2 := by ring
    have hcs : (|‖α‖ ^ 2 - 1 / 2| * ‖β‖ + (‖α‖ * ‖uPerp‖) * ‖wPerp‖) ^ 2 ≤
        (|‖α‖ ^ 2 - 1 / 2| ^ 2 + (‖α‖ * ‖uPerp‖) ^ 2) * (‖β‖ ^ 2 + ‖wPerp‖ ^ 2) := by
      nlinarith [sq_nonneg (|‖α‖ ^ 2 - 1 / 2| * ‖wPerp‖ - (‖α‖ * ‖uPerp‖) * ‖β‖)]
    rw [ha_sq, hnorm_sum] at hcs
    nlinarith [norm_nonneg β, norm_nonneg wPerp]
  have hcs_nonneg : 0 ≤ |‖α‖ ^ 2 - 1 / 2| * ‖β‖ + ‖α‖ * ‖uPerp‖ * ‖wPerp‖ := by positivity
  nlinarith

/-- **Section 4.5 (Rank-1 singular-vector disk approximation, `CR_GR_n5more.tex`, lines 390–399)**:
on any finite-dimensional complex inner product space $E$ with $\dim E \ge 2$, a linear operator
$T : E \to E$ has numerical radius close to the rank-1 disk centered at
$\frac{1}{2} \|T\| \langle v_0, w_0 \rangle$ of radius $\frac{1}{2} \|T\|$, yielding
$w(\sigma' T) \le \frac{1}{2} \|T\| + \bigl(\sigma_1(T) +
\frac{1}{2} \|T\| |\langle v_0, w_0 \rangle|\bigr)$ for every unit scalar $\sigma' \in \mathbb{C}$.
-/
theorem LinearMap.numericalRadius_smul_le_of_rankOne_singularVector
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (hdim : 2 ≤ Module.finrank ℂ E) (T : E →ₗ[ℂ] E) {σ' : ℂ} (hσ' : ‖σ'‖ = 1) :
    let i₀ : Fin (Module.finrank ℂ E) := ⟨0, by omega⟩
    (σ' • T.toContinuousLinearMap).numericalRadius ≤
      (1 / 2 : ℝ) * ‖T.toContinuousLinearMap‖ +
        (T.singularValues 1 +
          (1 / 2 : ℝ) * ‖T.toContinuousLinearMap‖ *
            ‖⟪T.rightSingularBasis i₀, T.leftSingularVector i₀⟫_ℂ‖) := by
  intro i₀
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  let B := σ' • T.toContinuousLinearMap
  refine csSup_le (B.numericalRange_nonempty.image norm) ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨u, hu, rfl⟩ := B.mem_numericalRange_iff.mp hz
  have hnorm_B : ‖⟪u, B u⟫_ℂ‖ = ‖⟪u, T u⟫_ℂ‖ := by
    dsimp only [B]
    rw [smul_apply, inner_smul_right, norm_mul, hσ', one_mul]
    rfl
  rw [hnorm_B]
  have hT_exp : ⟪u, T u⟫_ℂ = ∑ i : Fin (Module.finrank ℂ E),
      (T.singularValues i : ℂ) * ⟪T.rightSingularBasis i, u⟫_ℂ *
        ⟪u, T.leftSingularVector i⟫_ℂ := by
    conv_lhs => rw [T.apply_eq_sum_singularValues_smul u]
    simp only [inner_sum, inner_smul_right]
    exact Finset.sum_congr rfl fun i _ ↦ by ac_rfl
  rw [hT_exp, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  let v₀ := T.rightSingularBasis i₀
  let w₀ := T.leftSingularVector i₀
  have hσ₀ : T.singularValues i₀ = ‖T.toContinuousLinearMap‖ := by
    change T.singularValues 0 = ‖T.toContinuousLinearMap‖
    exact T.norm_toContinuousLinearMap_eq_singularValues_zero.symm
  let c₀ : ℂ := (1 / 2 : ℂ) * (‖T.toContinuousLinearMap‖ : ℂ) * ⟪v₀, w₀⟫_ℂ
  have hhead_split : (T.singularValues i₀ : ℂ) * ⟪v₀, u⟫_ℂ * ⟪u, w₀⟫_ℂ =
      ((T.singularValues i₀ : ℂ) * ⟪v₀, u⟫_ℂ * ⟪u, w₀⟫_ℂ - c₀) + c₀ := by ring
  have hhead_bd : ‖(T.singularValues i₀ : ℂ) * ⟪v₀, u⟫_ℂ * ⟪u, w₀⟫_ℂ - c₀‖ ≤
      (1 / 2 : ℝ) * ‖T.toContinuousLinearMap‖ := by
    have hfac : (T.singularValues i₀ : ℂ) * ⟪v₀, u⟫_ℂ * ⟪u, w₀⟫_ℂ - c₀ =
        (‖T.toContinuousLinearMap‖ : ℂ) * (⟪v₀, u⟫_ℂ * ⟪u, w₀⟫_ℂ - (1 / 2 : ℂ) * ⟪v₀, w₀⟫_ℂ) := by
      dsimp only [c₀]; rw [hσ₀]; ring
    rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have hd := rankOne_singularVector_disk_bound v₀ w₀ u
      (T.rightSingularBasis.norm_eq_one i₀) (T.norm_leftSingularVector_le_one i₀) hu
    nlinarith [norm_nonneg T.toContinuousLinearMap]
  have hc₀_bd : ‖c₀‖ = (1 / 2 : ℝ) * ‖T.toContinuousLinearMap‖ * ‖⟪v₀, w₀⟫_ℂ‖ := by
    dsimp only [c₀]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
  have htail_bd : ‖∑ k ∈ Finset.univ.erase i₀,
      (T.singularValues k : ℂ) * ⟪T.rightSingularBasis k, u⟫_ℂ *
        ⟪u, T.leftSingularVector k⟫_ℂ‖ ≤ T.singularValues 1 := by
    let s := Finset.univ.erase i₀
    calc ‖∑ k ∈ s, (T.singularValues k : ℂ) * ⟪T.rightSingularBasis k, u⟫_ℂ *
            ⟪u, T.leftSingularVector k⟫_ℂ‖
        ≤ ∑ k ∈ s, ‖(T.singularValues k : ℂ) * ⟪T.rightSingularBasis k, u⟫_ℂ *
            ⟪u, T.leftSingularVector k⟫_ℂ‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ s, T.singularValues 1 *
            (‖⟪T.rightSingularBasis k, u⟫_ℂ‖ * ‖⟪T.leftSingularVector k, u⟫_ℂ‖) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkne : (k : ℕ) ≠ 0 := by
            intro h0
            exact (Finset.mem_erase.mp hk).1 (Fin.ext h0)
          have h1k : 1 ≤ (k : ℕ) := Nat.one_le_iff_ne_zero.mpr hkne
          have hsv : T.singularValues k ≤ T.singularValues 1 := T.singularValues_antitone h1k
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (T.singularValues_nonneg _), norm_inner_symm u (T.leftSingularVector k),
            mul_assoc]
          exact mul_le_mul_of_nonneg_right hsv (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = T.singularValues 1 * ∑ k ∈ s,
            ‖⟪T.rightSingularBasis k, u⟫_ℂ‖ * ‖⟪T.leftSingularVector k, u⟫_ℂ‖ := by
          rw [← Finset.mul_sum]
      _ ≤ T.singularValues 1 * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (T.singularValues_nonneg 1)
          have h2 : 2 * ∑ k ∈ s,
              ‖⟪T.rightSingularBasis k, u⟫_ℂ‖ * ‖⟪T.leftSingularVector k, u⟫_ℂ‖ ≤
              (∑ k ∈ s, ‖⟪T.rightSingularBasis k, u⟫_ℂ‖ ^ 2) +
                (∑ k ∈ s, ‖⟪T.leftSingularVector k, u⟫_ℂ‖ ^ 2) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun k _ ↦ by
              nlinarith [sq_nonneg (‖⟪T.rightSingularBasis k, u⟫_ℂ‖ -
                ‖⟪T.leftSingularVector k, u⟫_ℂ‖)]
          have hs1 : ∑ k ∈ s, ‖⟪T.rightSingularBasis k, u⟫_ℂ‖ ^ 2 ≤ 1 := by
            have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k ↦
              ‖⟪T.rightSingularBasis k, u⟫_ℂ‖ ^ 2)
              (Finset.erase_subset i₀ Finset.univ) (fun _ _ _ ↦ sq_nonneg _)
            rw [T.rightSingularBasis.sum_sq_norm_inner_right u, hu, one_pow] at hle
            exact hle
          have hs2 : ∑ k ∈ s, ‖⟪T.leftSingularVector k, u⟫_ℂ‖ ^ 2 ≤ 1 := by
            have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k ↦
              ‖⟪T.leftSingularVector k, u⟫_ℂ‖ ^ 2)
              (Finset.erase_subset i₀ Finset.univ) (fun _ _ _ ↦ sq_nonneg _)
            have hb := T.sum_norm_inner_leftSingularVector_sq_le u
            rw [hu, one_pow] at hb
            exact hle.trans hb
          linarith
      _ = T.singularValues 1 := mul_one _
  have hcomb : ‖((T.singularValues i₀ : ℂ) * ⟪v₀, u⟫_ℂ * ⟪u, w₀⟫_ℂ) +
      ∑ k ∈ Finset.univ.erase i₀, (T.singularValues k : ℂ) *
        ⟪T.rightSingularBasis k, u⟫_ℂ * ⟪u, T.leftSingularVector k⟫_ℂ‖ ≤
      ‖(T.singularValues i₀ : ℂ) * ⟪v₀, u⟫_ℂ * ⟪u, w₀⟫_ℂ - c₀‖ + ‖c₀‖ +
        ‖∑ k ∈ Finset.univ.erase i₀, (T.singularValues k : ℂ) *
          ⟪T.rightSingularBasis k, u⟫_ℂ * ⟪u, T.leftSingularVector k⟫_ℂ‖ := by
    calc ‖((T.singularValues i₀ : ℂ) * ⟪v₀, u⟫_ℂ * ⟪u, w₀⟫_ℂ) +
          ∑ k ∈ Finset.univ.erase i₀, (T.singularValues k : ℂ) *
            ⟪T.rightSingularBasis k, u⟫_ℂ * ⟪u, T.leftSingularVector k⟫_ℂ‖
        ≤ ‖(T.singularValues i₀ : ℂ) * ⟪v₀, u⟫_ℂ * ⟪u, w₀⟫_ℂ‖ +
            ‖∑ k ∈ Finset.univ.erase i₀, (T.singularValues k : ℂ) *
              ⟪T.rightSingularBasis k, u⟫_ℂ * ⟪u, T.leftSingularVector k⟫_ℂ‖ := norm_add_le _ _
      _ ≤ (‖(T.singularValues i₀ : ℂ) * ⟪v₀, u⟫_ℂ * ⟪u, w₀⟫_ℂ - c₀‖ + ‖c₀‖) +
            ‖∑ k ∈ Finset.univ.erase i₀, (T.singularValues k : ℂ) *
              ⟪T.rightSingularBasis k, u⟫_ℂ * ⟪u, T.leftSingularVector k⟫_ℂ‖ := by
          gcongr
          exact (congrArg norm hhead_split).trans_le (norm_add_le _ _)
  linarith

/-- **Section 4.5 (Resolvent numerical-radius disk approximation on $S_\varepsilon(A)$, lines
390–408)**: for an $n \times n$ complex matrix $A$ ($n \ge 2$), $\varepsilon \in (0, 1)$,
$z \in S_\varepsilon(A)$, and unit scalar $\sigma' \in \mathbb{C}$ ($\|\sigma'\| = 1$),
letting $R_{\mathrm{mat}} = (z I - A)^{-1}$ with leading singular vectors $v_0, w_0$,
$w(\sigma' (z I - A)^{-1}) \le \frac{1}{2} \|(z I - A)^{-1}\| +
\|(z I - A)^{-1}\| \bigl(\varepsilon + \frac{1}{2} |\langle v_0, w_0 \rangle|\bigr)$. -/
theorem Matrix.numericalRadius_resolvent_smul_le_of_mem_resolventSingularValueRatioSet
    {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℂ) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ Matrix.resolventSingularValueRatioSet hn A ε hε)
    {σ' : ℂ} (hσ' : ‖σ'‖ = 1) :
    let R_mat := Ring.inverse (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) z - A);
    let R_clm := resolvent (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A) z;
    let i₀ : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin n))) :=
      ⟨0, by rw [finrank_euclideanSpace_fin]; omega⟩;
    (σ' • R_clm).numericalRadius ≤
      (1 / 2 : ℝ) * ‖R_clm‖ +
        ‖R_clm‖ * (ε + (1 / 2 : ℝ) *
          ‖⟪R_mat.toEuclideanLin.rightSingularBasis i₀,
            R_mat.toEuclideanLin.leftSingularVector i₀⟫_ℂ‖) := by
  intro R_mat R_clm i₀
  rw [Matrix.resolventSingularValueRatioSet_def, Set.mem_ofPred_eq] at hz
  obtain ⟨hu, hratio⟩ := hz
  have hn_pos : 0 < n := by omega
  have hR_clm_eq : R_clm = R_mat.toEuclideanLin.toContinuousLinearMap := by
    dsimp only [R_clm, R_mat]
    rw [toEuclideanCLM_resolvent, toContinuousLinearMap_toEuclideanLin]
  have hnorm_eq :
      R_mat.singularValuesFin ⟨0, by simp only [Fintype.card_fin, min_self]; omega⟩ = ‖R_clm‖ := by
    dsimp only [R_clm, R_mat]
    rw [toEuclideanCLM_resolvent, norm_toEuclideanCLM_eq_singularValuesFin_zero hn_pos]
  have hR_unit : IsUnit R_mat := hu.ringInverse
  have hR_ne0 : R_mat ≠ 0 := by
    intro h0
    have h10 : ((1 : Matrix (Fin n) (Fin n) ℂ) ⟨0, hn_pos⟩ ⟨0, hn_pos⟩) =
        ((0 : Matrix (Fin n) (Fin n) ℂ) ⟨0, hn_pos⟩ ⟨0, hn_pos⟩) := by
      obtain ⟨r, hr⟩ := hR_unit.exists_left_inv
      rw [h0, mul_zero] at hr
      exact congrFun (congrFun hr.symm ⟨0, hn_pos⟩) ⟨0, hn_pos⟩
    simp at h10
  have hσ₀_pos :
      0 < R_mat.singularValuesFin ⟨0, by simp only [Fintype.card_fin, min_self]; omega⟩ := by
    rw [hnorm_eq]
    refine norm_pos_iff.mpr fun hc ↦ hR_ne0 ?_
    have hc' : resolvent (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A) z = 0 := hc
    rw [← (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm_apply_apply R_mat,
      ← toEuclideanCLM_resolvent, hc', map_zero]
  have hσ₁_le : R_mat.toEuclideanLin.singularValues 1 ≤ ‖R_clm‖ * ε := by
    have h1 :
        R_mat.singularValuesFin ⟨1, by simp only [Fintype.card_fin, min_self]; omega⟩ <
          ε * R_mat.singularValuesFin ⟨0, by simp only [Fintype.card_fin, min_self]; omega⟩ :=
      (div_lt_iff₀ hσ₀_pos).mp hratio
    rw [Matrix.singularValuesFin_apply, Fin.val_mk, hnorm_eq] at h1
    exact h1.le.trans_eq (mul_comm _ _)
  have hdim : 2 ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; exact hn
  have hop := LinearMap.numericalRadius_smul_le_of_rankOne_singularVector hdim
    R_mat.toEuclideanLin hσ'
  rw [← hR_clm_eq] at hop
  change (σ' • R_clm).numericalRadius ≤
      (1 / 2 : ℝ) * ‖R_clm‖ +
        (R_mat.toEuclideanLin.singularValues 1 +
          (1 / 2 : ℝ) * ‖R_clm‖ *
            ‖⟪R_mat.toEuclideanLin.rightSingularBasis i₀,
              R_mat.toEuclideanLin.leftSingularVector i₀⟫_ℂ‖) at hop
  linarith

/-- **Section 4.5 (Kernel lower bound on $S_\varepsilon(A)$, lines 402–408)**: for an
$n \times n$ complex matrix $A$ ($n \ge 2$), $\varepsilon \in (0, 1)$, $z \in S_\varepsilon(A)$,
and unit tangent $\sigma' \in \mathbb{C}$ ($\|\sigma'\| = 1$),
$\lambda_{\min}(z, A) \ge -\frac{1}{2\pi} \|(z I - A)^{-1}\| -
\frac{1}{\pi} \|(z I - A)^{-1}\| \bigl(\varepsilon + \frac{1}{2} |\langle v_0, w_0 \rangle|\bigr)$.
-/
theorem Matrix.le_minSpectrumDoubleLayerKernel_of_mem_resolventSingularValueRatioSet
    {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℂ) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ Matrix.resolventSingularValueRatioSet hn A ε hε)
    {σ' : ℂ} (hσ' : ‖σ'‖ = 1) :
    let R_mat := Ring.inverse (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) z - A);
    let R_clm := resolvent (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A) z;
    let i₀ : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin n))) :=
      ⟨0, by rw [finrank_euclideanSpace_fin]; omega⟩;
    -(2 * Real.pi)⁻¹ * ‖R_clm‖ -
        Real.pi⁻¹ * (‖R_clm‖ * (ε + (1 / 2 : ℝ) *
          ‖⟪R_mat.toEuclideanLin.rightSingularBasis i₀,
            R_mat.toEuclideanLin.leftSingularVector i₀⟫_ℂ‖)) ≤
      ContinuousLinearMap.minSpectrumDoubleLayerKernel
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A) z σ' := by
  have hdim : 2 ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; exact hn
  have : Nontrivial (EuclideanSpace ℂ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  have hz_not : z ∉ spectrum ℂ (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A) := by
    rw [spectrum.notMem_iff, ← spectrum.mem_resolventSet_iff, mem_resolventSet_toEuclideanCLM_iff]
    exact hz.1
  exact ContinuousLinearMap.le_minSpectrumDoubleLayerKernel_of_numericalRadius_le_half_norm_add
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A) hz_not σ'
    (Matrix.numericalRadius_resolvent_smul_le_of_mem_resolventSingularValueRatioSet
      hn A hε hz hσ')

/-- **Section 4.5 (Spectral-set bound on $S_\varepsilon(A)$ regions, lines 409–416)**: for an
$n \times n$ complex matrix $A$ ($n \ge 2$) and a rectifiable boundary domain $\Omega$ containing
$\mathrm{Sp}(A)$, if $\sigma(s) \in S_\varepsilon(A)$ a.e. on $\partial\Omega$
($\varepsilon \in (0, 1)$) with leading singular-vector overlap bound
$|\langle v_0(s), w_0(s) \rangle| \le c$ a.e. ($c \ge 0$), then $\overline{\Omega}$ is a
$\rho$-spectral set for $A$ with
$\rho = 2 + \frac{1}{2\pi} \int_{\partial\Omega} \|(\sigma(s) I - A)^{-1}\|\,ds +
\frac{1}{\pi} \bigl(\varepsilon + \frac{c}{2}\bigr)
\int_{\partial\Omega} \|(\sigma(s) I - A)^{-1}\|\,ds$. -/
theorem Complex.RectifiableBoundaryDomain.isKSpectralSet_closure_of_resolventSingularValueRatioSet
    {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℂ) {Ω : Set ℂ}
    (D : Complex.RectifiableBoundaryDomain Ω)
    (hA : spectrum ℂ (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A) ⊆ Ω)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hSε : ∀ᵐ s ∂volume.restrict D.paramDomain,
      D.param s ∈ Matrix.resolventSingularValueRatioSet hn A ε hε)
    {c : ℝ} (hc : 0 ≤ c)
    (hcoh : ∀ᵐ s ∂volume.restrict D.paramDomain,
      let R_mat := Ring.inverse (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (D.param s) - A);
      let i₀ : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin n))) :=
        ⟨0, by rw [finrank_euclideanSpace_fin]; omega⟩;
      ‖⟪R_mat.toEuclideanLin.rightSingularBasis i₀,
        R_mat.toEuclideanLin.leftSingularVector i₀⟫_ℂ‖ ≤ c) :
    ContinuousLinearMap.IsKSpectralSet (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A)
      (closure Ω)
      (2 + (2 * Real.pi)⁻¹ *
          (∫ s in D.paramDomain,
            ‖resolvent (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A) (D.param s)‖) +
        Real.pi⁻¹ * ((ε + (1 / 2 : ℝ) * c) *
          (∫ s in D.paramDomain,
            ‖resolvent (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A) (D.param s)‖))) := by
  have hdim : 2 ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; exact hn
  have : Nontrivial (EuclideanSpace ℂ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  let A_clm := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A
  let δ : ℝ → ℝ := fun s ↦ (ε + (1 / 2 : ℝ) * c) * ‖resolvent A_clm (D.param s)‖
  have hres_int : IntegrableOn (fun s ↦ ‖resolvent A_clm (D.param s)‖) D.paramDomain volume :=
    (D.continuousOn_resolvent_param hA).norm.integrableOn_compact D.isCompact_paramDomain
  have hδ_int : IntegrableOn δ D.paramDomain volume := hres_int.const_mul (ε + (1 / 2 : ℝ) * c)
  have hnum : ∀ᵐ s ∂volume.restrict D.paramDomain,
      (deriv D.param s • resolvent A_clm (D.param s)).numericalRadius ≤
        (1 / 2 : ℝ) * ‖resolvent A_clm (D.param s)‖ + δ s := by
    filter_upwards [D.ae_norm_deriv_eq_one, hSε, hcoh] with s hder hs_mem hcoh_s
    have hbd := Matrix.numericalRadius_resolvent_smul_le_of_mem_resolventSingularValueRatioSet
      hn A hε hs_mem hder
    have hnonneg : 0 ≤ ‖resolvent A_clm (D.param s)‖ := norm_nonneg _
    have hinner_le :
        ‖resolvent A_clm (D.param s)‖ * (ε + (1 / 2 : ℝ) *
          ‖⟪(Ring.inverse (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)
              (D.param s) - A)).toEuclideanLin.rightSingularBasis
              ⟨0, by rw [finrank_euclideanSpace_fin]; omega⟩,
            (Ring.inverse (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)
              (D.param s) - A)).toEuclideanLin.leftSingularVector
              ⟨0, by rw [finrank_euclideanSpace_fin]; omega⟩⟫_ℂ‖) ≤
          δ s := by
      dsimp only [δ]
      rw [mul_comm (ε + (1 / 2 : ℝ) * c)]
      gcongr
    exact hbd.trans (add_le_add_right hinner_le _)
  have hint_δ : ∫ s in D.paramDomain, δ s =
      (ε + (1 / 2 : ℝ) * c) * ∫ s in D.paramDomain, ‖resolvent A_clm (D.param s)‖ :=
    MeasureTheory.integral_const_mul (ε + (1 / 2 : ℝ) * c) _
  have hint_nn : 0 ≤ ∫ s in D.paramDomain, ‖resolvent A_clm (D.param s)‖ :=
    MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _
  have hε_pos : 0 < ε := hε.1
  have hρ_nonneg : 0 ≤ (2 * Real.pi)⁻¹ * (∫ s in D.paramDomain, ‖resolvent A_clm (D.param s)‖) +
      Real.pi⁻¹ * ∫ s in D.paramDomain, δ s := by
    rw [hint_δ]
    positivity
  have hres := D.isKSpectralSet_closure_of_numericalRadius_resolvent_le_half_norm_add
    hA hδ_int hnum hρ_nonneg
  rwa [hint_δ] at hres

end SingularVectorRankOneDisk

end ResolventDiskRegions

end Papers.arxiv_2609_22460
