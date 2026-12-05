module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Basti, D. Ferretti, A. Teta, "A
   Zero-Range Model for the Efimov Effect in the Born-Oppenheimer Approximation",
   arXiv:2601.20762 (v1), https://arxiv.org/abs/2601.20762. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20762.EfimovQuantization
public import Papers.arxiv_2601_20762.RadialModeRegularity

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Born-Oppenheimer Eigenfunctions, Proposition 3.2, and Efimov Geometric Law

This module completes the formalization of Section 3 (*Slow Dynamics*, lines 888–914) and
Theorem 1.1 (`\label{th1}`, lines 541–549, 557–565) of G. Basti, D. Ferretti, and A. Teta,
*A Zero-Range Model for the Efimov Effect in the Born-Oppenheimer Approximation*
(`arXiv:2601.20762v1`):

1. **Global radial eigenfunctions and Proposition 3.2**:
   construction of the $C^1(\mathbb{R}) \cap C^2(\mathbb{R}_+)$ matched radial mode
   `radialEigenfunction` ($u_\lambda(r)$) and its $s$-wave quotient `radialSWaveFunction`
   ($\zeta_\lambda(r) = u_\lambda(r)/r$ on $\mathbb{R}_+$ with $\zeta_\lambda'(0^+) = 0$),
   $H^2(\mathbb{R}_+) \cap H^1_0(\mathbb{R}_+)$ Sobolev membership, Rayleigh lower bound
   $\min \mathcal{E} \le E_{\mathrm{BO}}$, 3D $H^2(\mathbb{R}^3)$ slow-Hamiltonian eigenpair
   lifting (`IsSlowHamiltonianEigenpair`), and the infinite strictly increasing sequence of
   negative eigenvalues $E_{\mathrm{BO};\,n} \to 0^-$ (`prop_eigenvaluesEigenfunctions`).
2. **Theorem 1.1 and intended-domain non-vacuity witness**: proof of Efimov's
   asymptotic geometric ratio law $\lim_{n \to \infty} E_{\mathrm{BO};\,n} /
   E_{\mathrm{BO};\,n+1} = e^{2\pi/\beta}$ (`theorem_efimov_geometric_law`), the combined
   Theorem 1.1 (`theorem_efimov_born_oppenheimer`), and an explicit non-vacuity witness
   (`exists_efimov_bo_witness`) constructing concrete mass parameters and a smooth compactly
   supported `ThreeBodyCutoff` satisfying all hypotheses jointly.

## Main declarations

* `radialEigenfunction`, `radialEigenfunction_zero`, `contDiff_one_radialEigenfunction`,
  `contDiffOn_two_radialEigenfunction_Ioc`, `contDiffOn_two_radialEigenfunction_Ioi`,
  `contDiffOn_two_radialEigenfunction`, `hasDerivAt_deriv_radialEigenfunction`,
  `exists_radialEigenfunction_ne_zero`, `exists_radialEigenfunction_wkp`,
  `radialEigenfunction_wkp_ne_zero`, `sInf_boEffectivePotential_le_of_vanishingDeterminant`:
  global $C^1(\mathbb{R}) \cap C^2(\mathbb{R}_+)$ radial eigenfunctions in
  $H^2(\mathbb{R}_+) \cap H^1_0(\mathbb{R}_+)$ and Rayleigh lower bound.
* `radialSWaveFunction`, `radialSWaveFunction_zero`, `radialSWaveFunction_of_pos`,
  `radialSWaveFunction_of_le_r₀`, `contDiffOn_two_radialSWaveFunction_Ioi`,
  `contDiffOn_two_radialSWaveFunction_Ici`, `derivWithin_radialSWaveFunction_zero`,
  `radialSWaveFunction_ode_zero`, `radialSWaveFunction_ode`, `exists_radialSWaveFunction_ne_zero`,
  `radialSWaveFunction_decay`, `exists_slowHamiltonianEigenpair_of_vanishingDeterminant`:
  global $C^2([0, \infty))$ radial $s$-wave mode and 3D `IsSlowHamiltonianEigenpair` bridge.
* `prop_eigenvaluesEigenfunctions`: Proposition 3.2 giving `IsRadialSWaveEigenpair`,
  `IsSWaveEigenpair`, and `IsSlowHamiltonianEigenpair`.
* `theorem_efimov_geometric_law`, `theorem_efimov_born_oppenheimer`,
  `exists_efimov_bo_witness`: Efimov's geometric scaling law `\eqref{lege}`, Theorem 1.1, and
  joint intended-domain non-vacuity witness.

## Source correspondence

* `Proceeding_28-1-2026.tex` (`arXiv:2601.20762v1`):
  - Proposition 3.2, `\label{pro:eigenvaluesEigenfunctions}` (lines 889–909):
    `radialEigenfunction`, `radialSWaveFunction`, `exists_radialEigenfunction_wkp`,
    `exists_slowHamiltonianEigenpair_of_vanishingDeterminant`, `prop_eigenvaluesEigenfunctions`.
  - Theorem 1.1, `\eqref{lege}` (lines 541–549, 557–565, 910–914):
    `theorem_efimov_geometric_law`, `theorem_efimov_born_oppenheimer`,
    `IsSlowHamiltonianEigenpair`.

## Formalization notes

None in this module (see FastDynamics.lean and EfimovQuantization.lean for formalization notes
on Theorem 1.1(i) and Eqs. \eqref{eq:homogeneousSolution}–\eqref{eq:toBeSolved2}).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal InnerProductSpace Matrix Matrix.Norms.Operator
  Real Topology

namespace Papers.arxiv_2601_20762

/-! ### Global Radial Eigenfunctions, Sobolev Regularity, and Proposition 3.2 -/

/-- Global matched radial mode
$u_\lambda(r) = \begin{cases} A w_\lambda(r), & r \le r_0, \\
B \sqrt{r}\,K_{i\beta}(\lambda r), & r > r_0 \end{cases}$
with inner amplitude $A = \mathrm{matching\_branchA}\;v\;r_0\;\beta\;\lambda\;B$
(Eq. `(3.6)`, lines 798–803, and lines 895–903). -/
def radialEigenfunction (v : ℝ → ℝ) (r₀ β lam B r : ℝ) : ℝ :=
  if r ≤ r₀ then matching_branchA v r₀ β lam B * innerSolution v r₀ lam r
  else B * Real.sqrt r * besselKImag β (lam * r)

/-- Unfolding formula for `radialEigenfunction` on the inner region $r \le r_0$. -/
theorem radialEigenfunction_of_le (v : ℝ → ℝ) (r₀ β lam B : ℝ) {r : ℝ} (hr : r ≤ r₀) :
    radialEigenfunction v r₀ β lam B r =
      matching_branchA v r₀ β lam B * innerSolution v r₀ lam r := by
  simp [radialEigenfunction, hr]

/-- Unfolding formula for `radialEigenfunction` on the exterior region $r > r_0$. -/
theorem radialEigenfunction_of_gt (v : ℝ → ℝ) (r₀ β lam B : ℝ) {r : ℝ} (hr : r₀ < r) :
    radialEigenfunction v r₀ β lam B r =
      B * Real.sqrt r * besselKImag β (lam * r) := by
  simp [radialEigenfunction, not_le.mpr hr]

/-- Boundary condition $u_\lambda(0) = 0$ at the origin whenever $r_0 \ge 0$. -/
@[simp]
theorem radialEigenfunction_zero (v : ℝ → ℝ) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (β lam B : ℝ) :
    radialEigenfunction v r₀ β lam B 0 = 0 := by
  simp [radialEigenfunction_of_le v r₀ β lam B hr₀]

private def radialEigenfunctionDeriv (v : ℝ → ℝ) (r₀ β lam B r : ℝ) : ℝ :=
  if r ≤ r₀ then matching_branchA v r₀ β lam B * innerSolutionDeriv v r₀ lam r
  else B * deriv (fun s ↦ Real.sqrt s * besselKImag β (lam * s)) r

private def radialEigenfunctionDeriv2 (v : ℝ → ℝ) (r₀ β lam B r : ℝ) : ℝ :=
  if r ≤ r₀ then matching_branchA v r₀ β lam B * ((v r + lam ^ 2) * innerSolution v r₀ lam r)
  else B * deriv (deriv (fun s ↦ Real.sqrt s * besselKImag β (lam * s))) r

private lemma continuous_clampedInnerGen' {v : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hv : ContinuousOn v (Icc 0 r₀)) (lam : ℝ) :
    Continuous (clampedInnerGen v r₀ lam) := by
  refine TauCeti.continuous_extendIcc_of_continuousOn (le_max_right r₀ 0) ?_
  rw [max_eq_left hr₀.le]
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> first | exact continuousOn_const | exact hv.add continuousOn_const

private lemma hasDerivAt_innerSolution_all {v : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hv : ContinuousOn v (Icc 0 r₀)) (lam r : ℝ) :
    HasDerivAt (innerSolution v r₀ lam) (innerSolutionDeriv v r₀ lam r) r := by
  have hd := TauCeti.hasDerivAt_linearPropagator_left (continuous_clampedInnerGen' hr₀ hv lam) r 0
  let L : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
    ⟨⟨⟨fun A ↦ A 0 1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
      (continuous_apply 1).comp (continuous_apply 0)⟩
  refine (L.hasFDerivAt.comp_hasDerivAt r hd).congr_deriv ?_
  change (TauCeti.extendIcc 0 (max r₀ 0) (le_max_right r₀ 0)
    (fun t ↦ !![0, 1; v t + lam ^ 2, 0]) r * innerPropagator v r₀ lam r) 0 1 =
    innerSolutionDeriv v r₀ lam r
  rw [innerSolutionDeriv_def, Matrix.mul_apply, Fin.sum_univ_two]
  simp [TauCeti.extendIcc_apply]

private lemma contDiffOn_two_exteriorMode (β : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ContDiffOn ℝ 2 (fun s ↦ Real.sqrt s * besselKImag β (lam * s)) (Ioi 0) :=
  ContDiffOn.mul (fun _ hs ↦ (Real.contDiffAt_sqrt (mem_Ioi.mp hs).ne').contDiffWithinAt)
    (((contDiffOn_besselKImag_Ioi β).of_le (by decide)).comp
      (contDiff_const.mul contDiff_id).contDiffOn fun _ hs ↦ mul_pos hlam (mem_Ioi.mp hs))

private lemma deriv_exteriorMode_eq (β : ℝ) {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    deriv (fun s ↦ Real.sqrt s * besselKImag β (lam * s)) r =
      1 / (2 * Real.sqrt r) * besselKImag β (lam * r) +
        lam * Real.sqrt r * deriv (besselKImag β) (lam * r) := by
  have hf : HasDerivAt (fun u ↦ besselKImag β (lam * u))
      (lam * deriv (besselKImag β) (lam * r)) r :=
    (((hasDerivAt_besselKImag β (mul_pos hlam hr)).differentiableAt.hasDerivAt).comp r
      ((hasDerivAt_id r).const_mul lam)).congr_deriv (by ring)
  have hd := ((Real.hasDerivAt_sqrt hr.ne').mul hf).deriv
  change deriv (fun s ↦ Real.sqrt s * besselKImag β (lam * s)) r = _ at hd
  rw [hd]; ring

private lemma radialEigenfunction_eq_on_Ici {v : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hv : ContinuousOn v (Icc 0 r₀)) {β lam B : ℝ}
    (hdet : vanishingDeterminantLHS v r₀ β lam = 0) {r : ℝ} (hr : r₀ ≤ r) :
    radialEigenfunction v r₀ β lam B r = B * Real.sqrt r * besselKImag β (lam * r) := by
  rcases eq_or_lt_of_le hr with rfl | hgt
  · rw [radialEigenfunction_of_le v r₀ β lam B le_rfl]
    have hsys := (matchingLinearSystem_of_vanishingDeterminant hr₀ hv β lam B hdet).1
    linarith [sub_eq_zero.mp hsys]
  · exact radialEigenfunction_of_gt v r₀ β lam B hgt

private lemma radialEigenfunctionDeriv_eq_on_Ici {v : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hv : ContinuousOn v (Icc 0 r₀)) {β lam B : ℝ}
    (hlam : 0 < lam) (hdet : vanishingDeterminantLHS v r₀ β lam = 0) {r : ℝ} (hr : r₀ ≤ r) :
    radialEigenfunctionDeriv v r₀ β lam B r =
      B * deriv (fun s ↦ Real.sqrt s * besselKImag β (lam * s)) r := by
  rcases eq_or_lt_of_le hr with rfl | hgt
  · simp only [radialEigenfunctionDeriv, le_rfl, ↓reduceIte]
    rw [deriv_exteriorMode_eq β hlam hr₀]
    have hsys := (matchingLinearSystem_of_vanishingDeterminant hr₀ hv β lam B hdet).2
    linarith [sub_eq_zero.mp hsys]
  · simp [radialEigenfunctionDeriv, not_le.mpr hgt]

private lemma hasDerivAt_radialEigenfunction {v : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hv : ContinuousOn v (Icc 0 r₀)) {β lam B : ℝ}
    (hlam : 0 < lam) (hdet : vanishingDeterminantLHS v r₀ β lam = 0) (r : ℝ) :
    HasDerivAt (radialEigenfunction v r₀ β lam B)
      (radialEigenfunctionDeriv v r₀ β lam B r) r := by
  rcases lt_trichotomy r r₀ with hlt | hr_eq | hgt
  · have hev : radialEigenfunction v r₀ β lam B =ᶠ[𝓝 r]
        fun t ↦ matching_branchA v r₀ β lam B * innerSolution v r₀ lam t :=
      Filter.eventuallyEq_of_mem (gt_mem_nhds hlt) fun _ ht ↦
        radialEigenfunction_of_le v r₀ β lam B ht.le
    simp only [radialEigenfunctionDeriv, hlt.le, ↓reduceIte]
    exact ((hasDerivAt_innerSolution_all hr₀ hv lam r).const_mul _).congr_of_eventuallyEq hev
  · rw [hr_eq]
    have hleft_eq : EqOn (radialEigenfunction v r₀ β lam B)
        (fun t ↦ matching_branchA v r₀ β lam B * innerSolution v r₀ lam t) (Iic r₀) :=
      fun _ ht ↦ radialEigenfunction_of_le v r₀ β lam B ht
    have hleft : HasDerivWithinAt (radialEigenfunction v r₀ β lam B)
        (radialEigenfunctionDeriv v r₀ β lam B r₀) (Iic r₀) r₀ := by
      simp only [radialEigenfunctionDeriv, le_rfl, ↓reduceIte]
      exact ((hasDerivAt_innerSolution_all hr₀ hv lam r₀).const_mul _).hasDerivWithinAt.congr
        hleft_eq (hleft_eq le_rfl)
    have hright_eq : EqOn (radialEigenfunction v r₀ β lam B)
        (fun t ↦ B * (Real.sqrt t * besselKImag β (lam * t))) (Ici r₀) := fun t ht ↦ by
      rw [radialEigenfunction_eq_on_Ici hr₀ hv hdet ht]; ring
    have hext_diff : DifferentiableAt ℝ (fun s ↦ Real.sqrt s * besselKImag β (lam * s)) r₀ :=
      ((contDiffOn_two_exteriorMode β hlam).differentiableOn (by norm_num)).differentiableAt
        (Ioi_mem_nhds hr₀)
    have hright : HasDerivWithinAt (radialEigenfunction v r₀ β lam B)
        (radialEigenfunctionDeriv v r₀ β lam B r₀) (Ici r₀) r₀ := by
      rw [radialEigenfunctionDeriv_eq_on_Ici hr₀ hv hlam hdet le_rfl]
      exact (hext_diff.hasDerivAt.const_mul B).hasDerivWithinAt.congr hright_eq (hright_eq le_rfl)
    have hunion := hleft.union hright
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · have hev : radialEigenfunction v r₀ β lam B =ᶠ[𝓝 r]
        fun t ↦ B * (Real.sqrt t * besselKImag β (lam * t)) :=
      Filter.eventuallyEq_of_mem (lt_mem_nhds hgt) fun t ht ↦ by
        rw [radialEigenfunction_of_gt v r₀ β lam B ht]; ring
    have hext_diff : DifferentiableAt ℝ
        (fun s ↦ Real.sqrt s * besselKImag β (lam * s)) r :=
      ((contDiffOn_two_exteriorMode β hlam).differentiableOn (by norm_num)).differentiableAt
        (Ioi_mem_nhds (lt_trans hr₀ hgt))
    simp only [radialEigenfunctionDeriv, not_le.mpr hgt, ↓reduceIte]
    exact (hext_diff.hasDerivAt.const_mul B).congr_of_eventuallyEq hev

/-- Global $C^1(\mathbb{R})$ regularity of `radialEigenfunction` across the matching radius
$r = r_0$ whenever `vanishingDeterminantLHS v r₀ β lam = 0`. -/
theorem contDiff_one_radialEigenfunction {v : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hv : ContinuousOn v (Icc 0 r₀)) {β lam : ℝ}
    (_hβ : 0 < β) (hlam : 0 < lam) (hdet : vanishingDeterminantLHS v r₀ β lam = 0) (B : ℝ) :
    ContDiff ℝ 1 (radialEigenfunction v r₀ β lam B) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r ↦ (hasDerivAt_radialEigenfunction hr₀ hv hlam hdet r).differentiableAt, ?_⟩
  have heq : deriv (radialEigenfunction v r₀ β lam B) = radialEigenfunctionDeriv v r₀ β lam B :=
    funext fun r ↦ (hasDerivAt_radialEigenfunction hr₀ hv hlam hdet r).deriv
  rw [heq]
  have hcont_in :
      Continuous (fun r ↦ matching_branchA v r₀ β lam B * innerSolutionDeriv v r₀ lam r) := by
    have hcont := TauCeti.continuous_linearPropagator (continuous_clampedInnerGen' hr₀ hv lam)
    exact continuous_const.mul
      (((continuous_apply 1).comp ((continuous_apply 1).comp hcont)).comp
        (continuous_id.prodMk continuous_const))
  have hcont_ext : ContinuousOn
      (fun r ↦ B * deriv (fun s ↦ Real.sqrt s * besselKImag β (lam * s)) r) (Ioi 0) :=
    continuousOn_const.mul
      ((contDiffOn_two_exteriorMode β hlam).deriv_of_isOpen isOpen_Ioi (m := 1)
        le_rfl).continuousOn
  rw [continuous_iff_continuousAt]
  intro r
  rcases lt_trichotomy r r₀ with hlt | hr_eq | hgt
  · exact hcont_in.continuousAt.congr
      (Filter.eventuallyEq_of_mem (gt_mem_nhds hlt) fun _ ht ↦
        by simp [radialEigenfunctionDeriv, ht.le])
  · rw [hr_eq]
    have h1 : ContinuousWithinAt (radialEigenfunctionDeriv v r₀ β lam B) (Iic r₀) r₀ :=
      hcont_in.continuousWithinAt.congr
        (fun _ ht ↦ by simp [radialEigenfunctionDeriv, mem_Iic.mp ht])
        (by simp [radialEigenfunctionDeriv])
    have h2 : ContinuousWithinAt (radialEigenfunctionDeriv v r₀ β lam B) (Ici r₀) r₀ :=
      ((hcont_ext r₀ hr₀).mono (Ici_subset_Ioi.mpr hr₀)).congr
        (fun _ ht ↦ radialEigenfunctionDeriv_eq_on_Ici hr₀ hv hlam hdet ht)
        (radialEigenfunctionDeriv_eq_on_Ici hr₀ hv hlam hdet le_rfl)
    have hu := h1.union h2
    rwa [Iic_union_Ici, continuousWithinAt_univ] at hu
  · exact ((hcont_ext r (lt_trans hr₀ hgt)).continuousAt (Ioi_mem_nhds (lt_trans hr₀ hgt))).congr
      (Filter.eventuallyEq_of_mem (lt_mem_nhds hgt) fun _ ht ↦
        by simp [radialEigenfunctionDeriv, not_le.mpr ht])

/-- Twice continuous differentiability of `radialEigenfunction` on $(0, r_0]$. -/
theorem contDiffOn_two_radialEigenfunction_Ioc {v : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hv : ContinuousOn v (Icc 0 r₀)) (β lam B : ℝ) :
    ContDiffOn ℝ 2 (radialEigenfunction v r₀ β lam B) (Ioc 0 r₀) :=
  (((contDiffOn_two_innerSolution hr₀ hv lam).const_smul
    (matching_branchA v r₀ β lam B)).mono Ioc_subset_Icc_self).congr fun _ hr ↦
    radialEigenfunction_of_le v r₀ β lam B hr.2

/-- Twice continuous differentiability of `radialEigenfunction` on $(r_0, \infty)$. -/
theorem contDiffOn_two_radialEigenfunction_Ioi {v : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (β : ℝ) {lam : ℝ} (hlam : 0 < lam) (B : ℝ) :
    ContDiffOn ℝ 2 (radialEigenfunction v r₀ β lam B) (Ioi r₀) := by
  refine (((contDiffOn_two_exteriorMode β hlam).const_smul B).mono
    (Ioi_subset_Ioi hr₀.le)).congr fun r hr ↦ ?_
  rw [radialEigenfunction_of_gt v r₀ β lam B hr]
  simp [smul_eq_mul, mul_assoc]

private lemma memLp_two_union {f : ℝ → ℝ} {s t : Set ℝ}
    (hs : MemLp f 2 (volume.restrict s)) (ht : MemLp f 2 (volume.restrict t)) :
    MemLp f 2 (volume.restrict (s ∪ t)) :=
  (memLp_two_iff_integrable_sq_norm
    ((hs.aestronglyMeasurable.add_measure ht.aestronglyMeasurable).mono_measure
      (Measure.restrict_union_le s t))).mpr
    ((((memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable).mp hs).add_measure
      ((memLp_two_iff_integrable_sq_norm ht.aestronglyMeasurable).mp ht)).mono_measure
      (Measure.restrict_union_le s t))

private lemma radialEigenfunction_memLp {v : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hv : ContinuousOn v (Icc 0 r₀)) {β lam : ℝ} (hlam : 0 < lam) (B : ℝ) :
    MemLp (radialEigenfunction v r₀ β lam B) 2 (volume.restrict (Ioi 0)) ∧
      MemLp (radialEigenfunctionDeriv v r₀ β lam B) 2 (volume.restrict (Ioi 0)) ∧
      MemLp (radialEigenfunctionDeriv2 v r₀ β lam B) 2 (volume.restrict (Ioi 0)) := by
  have hunion : Ioi (0 : ℝ) = Ioc 0 r₀ ∪ Ioi r₀ := (Ioc_union_Ioi_eq_Ioi hr₀.le).symm
  have hinner_cd := contDiffOn_two_innerSolution hr₀ hv lam
  set A := matching_branchA v r₀ β lam B
  have memIoc : ∀ (f g : ℝ → ℝ), ContinuousOn g (Icc 0 r₀) → (∀ r ∈ Ioc 0 r₀, f r = g r) →
      MemLp f 2 (volume.restrict (Ioc 0 r₀)) := fun f g hg heq ↦
    (hg.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self 2).ae_eq ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Eventually.of_forall fun r hr ↦ (heq r hr).symm))
  have memIoi : ∀ (f g : ℝ → ℝ), MemLp g 2 (volume.restrict (Ioi r₀)) → (∀ r ∈ Ioi r₀, f r = g r) →
      MemLp f 2 (volume.restrict (Ioi r₀)) := fun f g hg heq ↦
    hg.ae_eq ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun r hr ↦ (heq r hr).symm))
  have hcont1 : ContinuousOn (innerSolutionDeriv v r₀ lam) (Icc 0 r₀) :=
    fun _ hr ↦ (hasDerivAt_innerSolutionDeriv hr₀ hv lam hr).continuousAt.continuousWithinAt
  rw [hunion]
  refine ⟨memLp_two_union
      (memIoc _ _ ((continuousOn_const (c := A)).mul hinner_cd.continuousOn)
        fun _ hr ↦ radialEigenfunction_of_le v r₀ β lam B hr.2)
      (memIoi _ _ ((exterior_besselKImag_memLp_Ioi β hlam hr₀).const_mul B)
        fun r hr ↦ by rw [radialEigenfunction_of_gt v r₀ β lam B hr]; ring),
    memLp_two_union
      (memIoc _ _ ((continuousOn_const (c := A)).mul hcont1)
        fun _ hr ↦ by simp [radialEigenfunctionDeriv, A, hr.2])
      (memIoi _ _ ((deriv_exterior_besselKImag_memLp_Ioi β hlam hr₀).const_mul B)
        fun _ hr ↦ by simp [radialEigenfunctionDeriv, not_le.mpr hr]),
    memLp_two_union
      (memIoc _ _ ((continuousOn_const (c := A)).mul
          ((hv.add (continuousOn_const (c := lam ^ 2))).mul hinner_cd.continuousOn))
        fun _ hr ↦ by simp [radialEigenfunctionDeriv2, A, hr.2])
      (memIoi _ _ ((deriv_deriv_exterior_besselKImag_memLp_Ioi β hlam hr₀).const_mul B)
        fun _ hr ↦ by simp [radialEigenfunctionDeriv2, not_le.mpr hr])⟩

private lemma hasDerivAt_radialEigenfunctionDeriv_ne {v : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hv : ContinuousOn v (Icc 0 r₀)) {β lam : ℝ} (hlam : 0 < lam) (B : ℝ)
    {r : ℝ} (hr : r ∈ Ioi 0) (hne : r ≠ r₀) :
    HasDerivAt (radialEigenfunctionDeriv v r₀ β lam B)
      (radialEigenfunctionDeriv2 v r₀ β lam B r) r := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hev : radialEigenfunctionDeriv v r₀ β lam B =ᶠ[𝓝 r]
        fun t ↦ matching_branchA v r₀ β lam B * innerSolutionDeriv v r₀ lam t :=
      Filter.eventuallyEq_of_mem (gt_mem_nhds hlt) fun _ ht ↦
        by simp [radialEigenfunctionDeriv, ht.le]
    simp only [radialEigenfunctionDeriv2, hlt.le, ↓reduceIte]
    exact ((hasDerivAt_innerSolutionDeriv hr₀ hv lam
      ⟨(mem_Ioi.mp hr).le, hlt.le⟩).const_mul _).congr_of_eventuallyEq hev
  · have hev : radialEigenfunctionDeriv v r₀ β lam B =ᶠ[𝓝 r]
        fun t ↦ B * deriv (fun s ↦ Real.sqrt s * besselKImag β (lam * s)) t :=
      Filter.eventuallyEq_of_mem (lt_mem_nhds hgt) fun _ ht ↦
        by simp [radialEigenfunctionDeriv, not_le.mpr ht]
    have hcd1 :
        ContDiffOn ℝ 1 (deriv (fun s ↦ Real.sqrt s * besselKImag β (lam * s))) (Ioi 0) :=
      (contDiffOn_two_exteriorMode β hlam).deriv_of_isOpen isOpen_Ioi (m := 1) le_rfl
    have hdiff := (hcd1.differentiableOn one_ne_zero).differentiableAt (Ioi_mem_nhds hr)
    simp only [radialEigenfunctionDeriv2, not_le.mpr hgt, ↓reduceIte]
    exact (hdiff.hasDerivAt.const_mul B).congr_of_eventuallyEq hev

private lemma radialEigenfunctionDeriv_eq_add_intervalIntegral {v : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hv : ContinuousOn v (Icc 0 r₀)) {β lam : ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hdet : vanishingDeterminantLHS v r₀ β lam = 0) (B : ℝ)
    {b : ℝ} (hb : r₀ < b) :
    let u' := radialEigenfunctionDeriv v r₀ β lam B
    let u'' := radialEigenfunctionDeriv2 v r₀ β lam B
    LocallyIntegrableOn u'' (Ioo 0 b) ∧
      ∀ t ∈ Ioo 0 b, u' t = u' (r₀ / 2) + ∫ s in (r₀ / 2)..t, u'' s := by
  dsimp only
  set u' := radialEigenfunctionDeriv v r₀ β lam B
  set u'' := radialEigenfunctionDeriv2 v r₀ β lam B
  have hcont_u' : Continuous u' := by
    have h1 := contDiff_one_radialEigenfunction hr₀ hv hβ hlam hdet B
    have heq : deriv (radialEigenfunction v r₀ β lam B) = u' :=
      funext fun r ↦ (hasDerivAt_radialEigenfunction hr₀ hv hlam hdet r).deriv
    rw [← heq]; exact h1.continuous_deriv le_rfl
  set A := matching_branchA v r₀ β lam B
  have hcont_in : ContinuousOn u'' (Icc 0 r₀) :=
    ((continuousOn_const (c := A)).mul ((hv.add (continuousOn_const (c := lam ^ 2))).mul
      (contDiffOn_two_innerSolution hr₀ hv lam).continuousOn)).congr fun _ hr ↦
      by simp [u'', radialEigenfunctionDeriv2, A, hr.2]
  have hint_Ioc2 : IntegrableOn u'' (Ioc r₀ b) := by
    have hmem2 : MemLp u'' 2 (volume.restrict (Ioi 0)) :=
      (radialEigenfunction_memLp (β := β) hr₀ hv hlam B).2.2
    have hfin : IsFiniteMeasure (volume.restrict (Ioc r₀ b)) := ⟨by simp⟩
    exact (hmem2.mono_measure (Measure.restrict_mono
      (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hr₀.le)) le_rfl)).integrable one_le_two
  have hint_tot : IntegrableOn u'' (Ioc 0 b) := by
    rw [← Ioc_union_Ioc_eq_Ioc hr₀.le hb.le]
    exact (hcont_in.integrableOn_Icc.mono_set Ioc_subset_Icc_self).union hint_Ioc2
  refine ⟨(hint_tot.mono_set Ioo_subset_Ioc_self).locallyIntegrableOn, fun t ht ↦ ?_⟩
  have hint_ab : IntervalIntegrable u'' volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (lt_trans ht.1 ht.2).le).mpr hint_tot
  have hftc : ∀ x y : ℝ, 0 < x → x ≤ y → y < b → (∀ s ∈ Ioo x y, s ≠ r₀) →
      u' y - u' x = ∫ s in x..y, u'' s := by
    intro x y hx hxy hy hne
    have hsub : uIcc x y ⊆ uIcc 0 b := by
      rw [uIcc_of_le hxy, uIcc_of_le (lt_trans ht.1 ht.2).le]
      exact fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine (integral_eq_sub_of_hasDerivAt_of_le hxy hcont_u'.continuousOn
      (fun s hs ↦ hasDerivAt_radialEigenfunctionDeriv_ne hr₀ hv hlam B
        (lt_of_lt_of_le hx hs.1.le) (hne s hs)) (hint_ab.mono_set hsub)).symm
  have hm_pos : 0 < r₀ / 2 := half_pos hr₀
  have hm_lt : r₀ / 2 < r₀ := half_lt_self hr₀
  rcases le_total t (r₀ / 2) with hle_m | hge_m
  · have h1 := hftc t (r₀ / 2) ht.1 hle_m (lt_trans hm_lt hb) fun _ hs ↦ (lt_trans hs.2 hm_lt).ne
    rw [integral_symm]; linarith
  · rcases le_total t r₀ with hle_r₀ | hge_r₀
    · have h1 := hftc (r₀ / 2) t hm_pos hge_m (lt_of_le_of_lt hle_r₀ hb)
        fun _ hs ↦ (lt_of_lt_of_le hs.2 hle_r₀).ne
      linarith
    · have h1 := hftc (r₀ / 2) r₀ hm_pos hm_lt.le hb fun _ hs ↦ hs.2.ne
      have h2 := hftc r₀ t hr₀ hge_r₀ ht.2 fun _ hs ↦ hs.1.ne'
      have hsub1 : uIcc (r₀ / 2) r₀ ⊆ uIcc 0 b := by
        rw [uIcc_of_le hm_lt.le, uIcc_of_le (lt_trans ht.1 ht.2).le]
        exact fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hsub2 : uIcc r₀ t ⊆ uIcc 0 b := by
        rw [uIcc_of_le hge_r₀, uIcc_of_le (lt_trans ht.1 ht.2).le]
        exact fun s hs ↦ ⟨by linarith [hs.1, hr₀], by linarith [hs.2, ht.2]⟩
      have hadd := integral_add_adjacent_intervals
        (hint_ab.mono_set hsub1) (hint_ab.mono_set hsub2)
      linarith

private lemma hasWeakFDerivOn_radialEigenfunctionDeriv {v : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hv : ContinuousOn v (Icc 0 r₀)) {β lam : ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hdet : vanishingDeterminantLHS v r₀ β lam = 0) (B : ℝ) :
    TauCeti.HasWeakFDerivOn volume halfLineOpens
      (radialEigenfunctionDeriv v r₀ β lam B)
      (fun r ↦ ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (radialEigenfunctionDeriv2 v r₀ β lam B r)) := by
  set u' := radialEigenfunctionDeriv v r₀ β lam B
  set u'' := radialEigenfunctionDeriv2 v r₀ β lam B
  have hcont_u' : Continuous u' := by
    have h1 := contDiff_one_radialEigenfunction hr₀ hv hβ hlam hdet B
    have heq : deriv (radialEigenfunction v r₀ β lam B) = u' :=
      funext fun r ↦ (hasDerivAt_radialEigenfunction hr₀ hv hlam hdet r).deriv
    rw [← heq]; exact h1.continuous_deriv le_rfl
  have hu'_loc : LocallyIntegrableOn u' (halfLineOpens : Set ℝ) :=
    hcont_u'.continuousOn.locallyIntegrableOn measurableSet_Ioi
  have hu''_loc : LocallyIntegrableOn u'' (halfLineOpens : Set ℝ) := by
    change LocallyIntegrableOn u'' (Ioi 0) volume
    rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
    intro k hk hcomp
    rw [IntegrableOn, ← Measure.restrict_restrict_of_subset hk]
    exact (((radialEigenfunction_memLp (β := β) hr₀ hv hlam B).2.2).locallyIntegrable
      one_le_two).integrableOn_isCompact hcomp
  have hline : TauCeti.HasWeakLineDerivOn volume halfLineOpens u' u'' 1 := by
    rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance, hu'_loc, hu''_loc, fun φ ↦ ?_⟩
    obtain ⟨M, hM⟩ := φ.hasCompactSupport.bddAbove
    set b : ℝ := max (r₀ + 1) (M + 1)
    have hb_gt : r₀ < b := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have htsub : tsupport (φ : ℝ → ℝ) ⊆ Ioo 0 b := fun x hx ↦
      ⟨φ.tsupport_subset hx, lt_of_le_of_lt (hM hx)
        (lt_of_lt_of_le (lt_add_one M) (le_max_right _ _))⟩
    let V : Opens ℝ := ⟨Ioo 0 b, isOpen_Ioo⟩
    let φV : 𝓓(V, ℝ) := ⟨(φ : ℝ → ℝ), φ.contDiff, φ.hasCompactSupport, htsub⟩
    obtain ⟨hlocV, hftc⟩ :=
      radialEigenfunctionDeriv_eq_add_intervalIntegral hr₀ hv hβ hlam hdet B hb_gt
    have hw_prim : TauCeti.HasWeakLineDerivOn volume V
        (fun t ↦ u' (r₀ / 2) + ∫ s in (r₀ / 2)..t, u'' s) u'' 1 :=
      ((TauCeti.hasWeakLineDerivOn_const (u' (r₀ / 2))).add
        (TauCeti.hasWeakLineDerivOn_intervalIntegral hlocV
          ⟨half_pos hr₀, lt_trans (half_lt_self hr₀) hb_gt⟩)).congr_ae_deriv
        (Eventually.of_forall fun _ ↦ zero_add _)
    have hw_u' : TauCeti.HasWeakLineDerivOn volume V u' u'' 1 :=
      hw_prim.congr_ae ((ae_restrict_iff' measurableSet_Ioo).mpr
        (Eventually.of_forall fun t ht ↦ (hftc t ht).symm))
    exact hw_u'.integral_lineDeriv_smul_eq_neg_integral_smul φV
  refine (Module.Basis.singleton Unit ℝ).hasWeakFDerivOn_of_forall hu'_loc fun _ ↦ ?_
  simpa using hline

private lemma gradient_eq_of_hasDerivAt {g : ℝ → ℝ} {d x : ℝ} (hd : HasDerivAt g d x) :
    gradient g x = d := by
  apply (InnerProductSpace.toDual ℝ ℝ).injective
  refine ContinuousLinearMap.ext fun y ↦ ?_
  rw [gradient, LinearIsometryEquiv.apply_symm_apply, hd.hasFDerivAt.fderiv]
  simp [mul_comm]

/-- Existence of a Sobolev representative `uSob : TauCeti.Wkp volume halfLineOpens 2 2`
($H^2(\mathbb{R}_+) \cap H^1_0(\mathbb{R}_+)$) for `radialEigenfunction v r₀ β lam B` whenever
`vanishingDeterminantLHS v r₀ β lam =
  0` (Eq. `\eqref{eq:entireProblem}`, line 756, and lines 805–806). -/
theorem exists_radialEigenfunction_wkp {v : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hv : ContinuousOn v (Icc 0 r₀)) {β lam : ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hdet : vanishingDeterminantLHS v r₀ β lam = 0) (B : ℝ) :
    ∃ uSob : TauCeti.Wkp volume halfLineOpens 2 2,
      (TauCeti.Wkp.value 2 uSob : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
        radialEigenfunction v r₀ β lam B ∧
      TauCeti.Wkp.lowerOrder 1 uSob ∈ TauCeti.w1p0Submodule volume halfLineOpens 2 := by
  set u := radialEigenfunction v r₀ β lam B
  set u' := radialEigenfunctionDeriv v r₀ β lam B
  set u'' := radialEigenfunctionDeriv2 v r₀ β lam B
  obtain ⟨hu_mem, hu'_mem, hu''_mem⟩ := radialEigenfunction_memLp (β := β) hr₀ hv hlam B
  have hcd1 := contDiff_one_radialEigenfunction hr₀ hv hβ hlam hdet B
  have hcont_u : Continuous u := hcd1.continuous
  have hcont_u' : Continuous u' := by
    have heq : deriv u = u' :=
      funext fun r ↦ (hasDerivAt_radialEigenfunction hr₀ hv hlam hdet r).deriv
    rw [← heq]; exact hcd1.continuous_deriv le_rfl
  have hweak1 : TauCeti.HasWeakFDerivOn volume halfLineOpens
      (hu_mem.toLp u) (fun r ↦ innerSL ℝ ((hu'_mem.toLp u') r)) := by
    have hu_loc : LocallyIntegrableOn u (halfLineOpens : Set ℝ) :=
      hcont_u.continuousOn.locallyIntegrableOn measurableSet_Ioi
    have hline : TauCeti.HasWeakLineDerivOn volume halfLineOpens u u' 1 :=
      TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt hu_loc
        (hcont_u'.continuousOn.locallyIntegrableOn measurableSet_Ioi) fun r _ ↦ by
          have hd := (hasDerivAt_radialEigenfunction (B := B) hr₀ hv hlam hdet r).hasFDerivAt
          simpa using hd.hasLineDerivAt 1
    have hcl : TauCeti.HasWeakFDerivOn volume halfLineOpens u
        (fun r ↦ ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (u' r)) :=
      (Module.Basis.singleton Unit ℝ).hasWeakFDerivOn_of_forall hu_loc fun _ ↦ by simpa using hline
    refine (hcl.congr_ae hu_mem.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hu'_mem.coeFn_toLp] with r hr
    exact ContinuousLinearMap.ext fun x ↦ by
      have hr' : (hu'_mem.toLp u') r = u' r := hr
      simp [hr']
  let w1 : TauCeti.W1p volume halfLineOpens 2 :=
    TauCeti.W1p.mk (hu_mem.toLp u) (hu'_mem.toLp u') hweak1
  let w1' : TauCeti.Wkp volume halfLineOpens 2 1 := w1
  let U'' : ℝ → TauCeti.IteratedGradient ℝ 1 := fun r ↦
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (u'' r)
  have hU''_mem : MemLp U'' 2 (volume.restrict (Ioi 0)) := by
    have hmeas : AEStronglyMeasurable U'' (volume.restrict (Ioi 0)) :=
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ
        (ContinuousLinearMap.id ℝ ℝ)).continuous.comp_aestronglyMeasurable
        hu''_mem.aestronglyMeasurable
    refine hu''_mem.norm.mono' hmeas (Eventually.of_forall fun r ↦ ?_)
    refine ContinuousLinearMap.opNorm_le_bound (U'' r) (norm_nonneg (u'' r)) fun x ↦ ?_
    simp [U'', u'', mul_comm]
  have hw1_v : (TauCeti.W1p.value w1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] u :=
    (Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 (volume.restrict (Ioi 0)) ↦ (f : ℝ → ℝ))
      (TauCeti.W1p.value_mk _ _ hweak1))).trans hu_mem.coeFn_toLp
  have hw1_g : (TauCeti.W1p.gradient w1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] u' :=
    (Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 (volume.restrict (Ioi 0)) ↦ (f : ℝ → ℝ))
      (TauCeti.W1p.gradient_mk _ _ hweak1))).trans hu'_mem.coeFn_toLp
  have hweak2 : TauCeti.HasWeakFDerivOn volume halfLineOpens
      (TauCeti.Wkp.iteratedGradient 0 w1') (hU''_mem.toLp U'') := by
    have hg_eq : (TauCeti.Wkp.iteratedGradient 0 w1' : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] u' := by
      rw [TauCeti.Wkp.iteratedGradient_zero]; exact hw1_g
    exact ((hasWeakFDerivOn_radialEigenfunctionDeriv hr₀ hv hβ hlam hdet B).congr_ae
      hg_eq.symm).congr_ae_deriv hU''_mem.coeFn_toLp.symm
  let uSob : TauCeti.Wkp volume halfLineOpens 2 2 := TauCeti.Wkp.mk 0 w1' (hU''_mem.toLp U'') hweak2
  refine ⟨uSob, ?_, ?_⟩
  · dsimp [uSob]
    rw [TauCeti.Wkp.value_mk 0 w1' (hU''_mem.toLp U'') hweak2, TauCeti.Wkp.value_one]
    exact hw1_v
  change TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.mk 0 w1' (hU''_mem.toLp U'') hweak2) ∈ _
  rw [TauCeti.Wkp.lowerOrder_mk 0 w1' (hU''_mem.toLp U'') hweak2]
  let χ : ℝ → ℝ := fun r ↦ Real.smoothTransition (1 - r)
  have hχ_cd : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hχ_one : ∀ r ≤ 0, χ r = 1 := fun r hr ↦ Real.smoothTransition.one_of_one_le (by linarith)
  have hχ_zero : ∀ r ≥ 1, χ r = 0 := fun r hr ↦ Real.smoothTransition.zero_of_nonpos (by linarith)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hχ_cd.continuous_deriv (by decide)).continuousOn
  set M_χ : ℝ := max (max M₀ 1) 0
  have hM_χ_pos : 0 < M_χ :=
    lt_of_lt_of_le zero_lt_one ((le_max_right M₀ 1).trans (le_max_left _ 0))
  have hdχ_bound : ∀ r : ℝ, |deriv χ r| ≤ M_χ := by
    intro r
    rcases lt_or_ge r 0 with hlt | hge
    · have hev : χ =ᶠ[𝓝 r] fun _ ↦ (1 : ℝ) :=
        Filter.eventuallyEq_of_mem (gt_mem_nhds hlt) fun t ht ↦ hχ_one t ht.le
      rw [hev.deriv_eq, deriv_const', abs_zero]; exact hM_χ_pos.le
    · rcases le_or_gt r 1 with hle | hgt
      · exact (hM₀ r ⟨hge, hle⟩).trans ((le_max_left M₀ 1).trans (le_max_left _ 0))
      · have hev : χ =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) :=
          Filter.eventuallyEq_of_mem (lt_mem_nhds hgt) fun t ht ↦ hχ_zero t ht.le
        rw [hev.deriv_eq, deriv_const', abs_zero]; exact hM_χ_pos.le
  let ψ : ℕ → ℝ → ℝ := fun n r ↦ χ (r - ((n : ℝ) + 1))
  have hψ_cd : ∀ n, ContDiff ℝ ∞ (ψ n) := fun n ↦ hχ_cd.comp (contDiff_id.sub contDiff_const)
  have hψ_bound : ∀ n r, |ψ n r| ≤ M_χ := fun n r ↦ by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (Real.smoothTransition.le_one _).trans ((le_max_right M₀ 1).trans (le_max_left _ 0))
  have hdψ_has : ∀ n r, HasDerivAt (ψ n) (deriv χ (r - ((n : ℝ) + 1))) r := by
    intro n r
    have h1 : HasDerivAt (fun t : ℝ ↦ t - ((n : ℝ) + 1)) 1 r := by
      simpa using (hasDerivAt_id r).sub_const ((n : ℝ) + 1)
    exact (((hχ_cd.differentiable (by simp)) (r - ((n : ℝ) + 1))).hasDerivAt.comp r h1).congr_deriv
      (mul_one _)
  have hdψ_bound : ∀ n r, |deriv (ψ n) r| ≤ M_χ := fun n r ↦ by
    rw [(hdψ_has n r).deriv]; exact hdχ_bound _
  have hdψ_grad : ∀ n r, ‖gradient (ψ n) r‖ ≤ M_χ := fun n r ↦ by
    rw [gradient_eq_of_hasDerivAt (hdψ_has n r), Real.norm_eq_abs]; exact hdχ_bound _
  let w_cut : ℕ → TauCeti.W1p volume halfLineOpens 2 := fun n ↦
    TauCeti.W1p.contDiffSMul (ψ n) (hψ_cd n) hM_χ_pos.le
      (fun r _ ↦ hψ_bound n r) (fun r _ ↦ hdψ_grad n r) w1
  have hw_cut_mem : ∀ n : ℕ, w_cut n ∈ TauCeti.w1p0Submodule volume halfLineOpens 2 := by
    intro n
    set b : ℝ := (n : ℝ) + 3
    have hb_pos : 0 < b := by positivity
    let V : Opens ℝ := ⟨Ioo 0 b, isOpen_Ioo⟩
    have hV_le : V ≤ halfLineOpens := fun _ hx ↦ hx.1
    let r_n : TauCeti.W1p volume V 2 := TauCeti.W1p.restrictL hV_le (w_cut n)
    have hr_n_val : (TauCeti.W1p.value r_n : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 b)]
        fun r ↦ ψ n r * u r := by
      have hsmul := (TauCeti.W1p.value_contDiffSMul_ae (hψ_cd n) hM_χ_pos.le
        (fun r _ ↦ hψ_bound n r) (fun r _ ↦ hdψ_grad n r) w1).filter_mono
        (ae_mono (Measure.restrict_mono hV_le le_rfl))
      filter_upwards [TauCeti.W1p.value_restrictL_ae (mu := volume) (p := 2) hV_le (w_cut n),
        hsmul, hw1_v.filter_mono (ae_mono (Measure.restrict_mono hV_le le_rfl))] with r h1 h2 h3
      rw [h1, h2, h3, smul_eq_mul]
    have hr_n_mem : r_n ∈ TauCeti.w1p0Submodule volume V 2 := by
      refine TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure (by simp)
        (Metric.isBounded_Ioo 0 b) (g := fun r ↦ ψ n r * u r)
        (((hψ_cd n).continuous.mul hcont_u).continuousOn) (fun r hr ↦ ?_) hr_n_val
      simp only [V, Opens.coe_mk, frontier_Ioo hb_pos, mem_insert_iff, mem_singleton_iff] at hr
      rcases hr with rfl | rfl
      · simp [u, radialEigenfunction_zero v hr₀.le β lam B]
      · simp [ψ, hχ_zero _ (show 1 ≤ b - ((n : ℝ) + 1) by dsimp [b]; linarith)]
    let hext := TauCeti.W1p0.extendByZeroL hV_le ⟨r_n, hr_n_mem⟩
    have heq_ext : (hext : TauCeti.W1p volume halfLineOpens 2) = w_cut n := by
      refine TauCeti.W1p.ext_value (Lp.ext ?_)
      have hext_ae : (TauCeti.W1p.value (hext : TauCeti.W1p volume halfLineOpens 2) : ℝ → ℝ) =ᵐ[
          volume.restrict (Ioi 0)] (V : Set ℝ).indicator (TauCeti.W1p.value r_n : ℝ → ℝ) :=
        (Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 (volume.restrict (Ioi 0)) ↦
          (f : ℝ → ℝ)) (TauCeti.W1p0.value_extendByZeroL hV_le ⟨r_n, hr_n_mem⟩))).trans
            (TauCeti.coeFn_extendByZeroLpₗᵢ _ _ _ _)
      have hr_n_ae : ∀ᵐ r ∂volume.restrict (Ioi 0),
          r ∈ (V : Set ℝ) → TauCeti.W1p.value r_n r = ψ n r * u r :=
        ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioo).mp hr_n_val)
      have hsmul := TauCeti.W1p.value_contDiffSMul_ae (hψ_cd n) hM_χ_pos.le
        (fun r _ ↦ hψ_bound n r) (fun r _ ↦ hdψ_grad n r) w1
      filter_upwards [hext_ae, hr_n_ae, hsmul, hw1_v,
        ae_restrict_mem measurableSet_Ioi] with r h1 h2 h3 h4 hr_pos
      rw [h1, h3, h4, smul_eq_mul]
      by_cases hrV : r ∈ (V : Set ℝ)
      · rw [indicator_of_mem hrV, h2 hrV]
      · rw [indicator_of_notMem hrV]
        have hr_ge_b : b ≤ r := by by_contra hlt; push Not at hlt; exact hrV ⟨hr_pos, hlt⟩
        simp [ψ, hχ_zero _ (show 1 ≤ r - ((n : ℝ) + 1) by dsimp [b] at hr_ge_b; linarith)]
    exact heq_ext ▸ hext.2
  have hw_cut_tendsto : Tendsto w_cut atTop (𝓝 w1) := by
    rw [TauCeti.W1p.tendsto_iff_value_gradient]
    set Cnn : NNReal := ⟨M_χ + 1, by positivity⟩
    refine ⟨?_, ?_⟩
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      have hconv : Tendsto (fun n : ℕ ↦
          eLpNorm ((fun r ↦ ψ n r * u r) - u) 2 (volume.restrict (Ioi 0))) atTop (𝓝 0) := by
        refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := Cnn) (by simp)
          (Eventually.of_forall fun n ↦
            ((hψ_cd n).continuous.aestronglyMeasurable).mul hu_mem.aestronglyMeasurable)
          hu_mem (Eventually.of_forall fun n ↦ Eventually.of_forall fun r ↦ ?_)
          (Eventually.of_forall fun r ↦ ?_)
        · rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp [Cnn]; rw [show ψ n r * u r - u r = (ψ n r - 1) * u r by ring, abs_mul]
          exact mul_le_mul_of_nonneg_right
            ((abs_sub _ _).trans (add_le_add (hψ_bound n r) (by simp))) (abs_nonneg _)
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop (Nat.ceil r)] with n hn
          have hr_le : r ≤ (n : ℝ) + 1 :=
            (Nat.le_ceil r).trans (by exact_mod_cast Nat.le_succ_of_le hn)
          simp [ψ, hχ_one _ (show r - ((n : ℝ) + 1) ≤ 0 by linarith)]
      have hnorm_eq : ∀ n : ℕ, ‖TauCeti.W1p.value (w_cut n) - TauCeti.W1p.value w1‖ =
          (eLpNorm ((fun r ↦ ψ n r * u r) - u) 2 (volume.restrict (Ioi 0))).toReal := by
        intro n; rw [Lp.norm_def]; congr 1; refine eLpNorm_congr_ae ?_
        have hsmul := TauCeti.W1p.value_contDiffSMul_ae (hψ_cd n) hM_χ_pos.le
          (fun r _ ↦ hψ_bound n r) (fun r _ ↦ hdψ_grad n r) w1
        filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value (w_cut n)) (TauCeti.W1p.value w1),
          hsmul, hw1_v] with r hsub h1 h2
        rw [hsub, Pi.sub_apply, h1, h2, smul_eq_mul, Pi.sub_apply]
      simp_rw [hnorm_eq]
      simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      have hconv : Tendsto (fun n : ℕ ↦
          eLpNorm ((fun r ↦ ψ n r * u' r + u r * deriv (ψ n) r) - u') 2
            (volume.restrict (Ioi 0))) atTop (𝓝 0) := by
        refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := Cnn) (by simp)
          (Eventually.of_forall fun n ↦
            (((hψ_cd n).continuous.aestronglyMeasurable).mul hu'_mem.aestronglyMeasurable).add
              (hu_mem.aestronglyMeasurable.mul
                ((hψ_cd n).continuous_deriv (by decide)).aestronglyMeasurable))
          (hu'_mem.norm.add hu_mem.norm)
          (Eventually.of_forall fun n ↦ Eventually.of_forall fun r ↦ ?_)
          (Eventually.of_forall fun r ↦ ?_)
        · rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp [Cnn]
          rw [abs_of_nonneg (by positivity : 0 ≤ |u' r| + |u r|),
            show (ψ n r * u' r + u r * deriv (ψ n) r) - u' r =
              (ψ n r - 1) * u' r + u r * deriv (ψ n) r by ring]
          have h1 : |ψ n r - 1| ≤ M_χ + 1 :=
            (abs_sub _ _).trans (add_le_add (hψ_bound n r) (by simp))
          have h2 : |deriv (ψ n) r| ≤ M_χ + 1 := (hdψ_bound n r).trans (by linarith)
          calc |(ψ n r - 1) * u' r + u r * deriv (ψ n) r|
              ≤ |(ψ n r - 1) * u' r| + |u r * deriv (ψ n) r| := abs_add_le _ _
            _ = |ψ n r - 1| * |u' r| + |u r| * |deriv (ψ n) r| := by rw [abs_mul, abs_mul]
            _ ≤ (M_χ + 1) * |u' r| + |u r| * (M_χ + 1) := by gcongr
            _ = (M_χ + 1) * (|u' r| + |u r|) := by ring
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop (Nat.ceil r)] with n hn
          have hr_lt : r < (n : ℝ) + 1 := by
            have := Nat.le_ceil r; have : (Nat.ceil r : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith
          have hev_ψ : ψ n =ᶠ[𝓝 r] fun _ ↦ (1 : ℝ) :=
            Filter.eventuallyEq_of_mem (gt_mem_nhds hr_lt) fun t ht ↦
              hχ_one _ (by linarith [show t < (n : ℝ) + 1 from ht])
          simp [hev_ψ.self_of_nhds, hev_ψ.deriv_eq, deriv_const']
      have hnorm_eq : ∀ n : ℕ, ‖TauCeti.W1p.gradient (w_cut n) - TauCeti.W1p.gradient w1‖ =
          (eLpNorm ((fun r ↦ ψ n r * u' r + u r * deriv (ψ n) r) - u') 2
            (volume.restrict (Ioi 0))).toReal := by
        intro n; rw [Lp.norm_def]; congr 1; refine eLpNorm_congr_ae ?_
        have hsmul := TauCeti.W1p.gradient_contDiffSMul_ae (hψ_cd n) hM_χ_pos.le
          (fun r _ ↦ hψ_bound n r) (fun r _ ↦ hdψ_grad n r) w1
        filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient (w_cut n)) (TauCeti.W1p.gradient w1),
          hsmul, hw1_v, hw1_g] with r hsub h1 h2 h3
        rw [hsub, Pi.sub_apply, h1, h2, h3, gradient_eq_of_hasDerivAt (hdψ_has n r)]
        simp [smul_eq_mul, (hdψ_has n r).deriv]
      simp_rw [hnorm_eq]
      simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv
  exact (TauCeti.w1p0Submodule volume halfLineOpens 2).isClosed.mem_of_tendsto
    hw_cut_tendsto (Eventually.of_forall hw_cut_mem)

/-! ### Cross-$r_0$ $C^2(\mathbb{R}_+)$ Regularity, Non-Vanishing, and Rayleigh Bound -/

/-- Global $C^2(\mathbb{R}_+)$ regularity and full-$\mathbb{R}_+$ radial ODE
$u_\lambda''(r) = (v(r) + \lambda^2) u_\lambda(r)$ across $r = r_0$ whenever
`vanishingDeterminantLHS v c.r₀ (efimovExponent p) lam = 0`. -/
theorem contDiffOn_two_radialEigenfunction {p : MassParams} (hp : IsEfimovMassRegime p)
    (c : ThreeBodyCutoff) {lam : ℝ} (hlam : 0 < lam)
    (hdet : vanishingDeterminantLHS
      (fun r ↦ p.reducedMassY * boEffectivePotential p.reducedMassX c r)
      c.r₀ (efimovExponent p) lam = 0) (B : ℝ) :
    let v : ℝ → ℝ := fun r ↦ p.reducedMassY * boEffectivePotential p.reducedMassX c r
    ContDiffOn ℝ 2 (radialEigenfunction v c.r₀ (efimovExponent p) lam B) (Ioi 0) ∧
      ∀ r ∈ Ioi (0 : ℝ),
        deriv (deriv (radialEigenfunction v c.r₀ (efimovExponent p) lam B)) r =
          (v r + lam ^ 2) * radialEigenfunction v c.r₀ (efimovExponent p) lam B r := by
  intro v
  set β : ℝ := efimovExponent p
  set u : ℝ → ℝ := radialEigenfunction v c.r₀ β lam B
  set g : ℝ → ℝ := fun r ↦ (v r + lam ^ 2) * u r
  have hβ : 0 < β := efimovExponent_pos hp
  have hv_cont : Continuous v :=
    continuous_const.mul (continuous_boEffectivePotential p.reducedMassX_pos c)
  have hv : ContinuousOn v (Icc 0 c.r₀) := hv_cont.continuousOn
  have hu_cd1 : ContDiff ℝ 1 u := contDiff_one_radialEigenfunction c.hr₀ hv hβ hlam hdet B
  have hg_cont : ContinuousOn g (Ioi 0) :=
    ((hv_cont.add continuous_const).mul hu_cd1.continuous).continuousOn
  have hderiv_eq : deriv u = radialEigenfunctionDeriv v c.r₀ β lam B :=
    funext fun r ↦ (hasDerivAt_radialEigenfunction c.hr₀ hv hlam hdet r).deriv
  have hex_at : ∀ {r : ℝ}, c.r₀ ≤ r →
      HasDerivAt (fun t ↦ B * deriv (fun s ↦ Real.sqrt s * besselKImag β (lam * s)) t)
        (g r) r := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le c.hr₀ hr
    have hcd1 : ContDiffOn ℝ 1 (deriv (fun s ↦ Real.sqrt s * besselKImag β (lam * s))) (Ioi 0) :=
      (contDiffOn_two_exteriorMode β hlam).deriv_of_isOpen isOpen_Ioi (m := 1) le_rfl
    have hdiff : DifferentiableAt ℝ
        (deriv (fun s ↦ Real.sqrt s * besselKImag β (lam * s))) r :=
      (hcd1.differentiableOn one_ne_zero).differentiableAt (Ioi_mem_nhds hr_pos)
    have hode := exterior_besselKImag_ode β hlam hr_pos
    have hv_ext : v r = -(β ^ 2 + 1 / 4) / r ^ 2 := exterior_effective_potential_eq hp c hr
    have hu_eq : u r = B * Real.sqrt r * besselKImag β (lam * r) :=
      radialEigenfunction_eq_on_Ici c.hr₀ hv hdet hr
    refine (hdiff.hasDerivAt.const_mul B).congr_deriv ?_
    dsimp [g]; rw [hv_ext, hu_eq]; linear_combination B * hode
  refine contDiffOn_two_of_piecewise_hasDerivAt c.hr₀ hu_cd1 hg_cont ?_ ?_ ?_ ?_
  · intro r hr hlt
    have hev : deriv u =ᶠ[𝓝 r] fun t ↦
        matching_branchA v c.r₀ β lam B * innerSolutionDeriv v c.r₀ lam t :=
      Filter.eventuallyEq_of_mem (gt_mem_nhds hlt) fun _ ht ↦ by
        rw [hderiv_eq]; simp [radialEigenfunctionDeriv, ht.le]
    have hd := ((hasDerivAt_innerSolutionDeriv c.hr₀ hv lam
      ⟨(mem_Ioi.mp hr).le, hlt.le⟩).const_mul _).congr_of_eventuallyEq hev
    refine hd.congr_deriv ?_
    dsimp [g, u]; rw [radialEigenfunction_of_le v c.r₀ β lam B hlt.le]; ring
  · intro r _ hgt
    have hev : deriv u =ᶠ[𝓝 r] fun t ↦
        B * deriv (fun s ↦ Real.sqrt s * besselKImag β (lam * s)) t :=
      Filter.eventuallyEq_of_mem (lt_mem_nhds hgt) fun _ ht ↦ by
        rw [hderiv_eq]; simp [radialEigenfunctionDeriv, not_le.mpr ht]
    exact (hex_at hgt.le).congr_of_eventuallyEq hev
  · have heq : EqOn (deriv u)
        (fun t ↦ matching_branchA v c.r₀ β lam B * innerSolutionDeriv v c.r₀ lam t)
        (Iic c.r₀) := fun _ ht ↦ by rw [hderiv_eq]; simp [radialEigenfunctionDeriv, mem_Iic.mp ht]
    have hd := (hasDerivAt_innerSolutionDeriv c.hr₀ hv lam ⟨c.hr₀.le, le_rfl⟩).const_mul
      (matching_branchA v c.r₀ β lam B)
    have hd_eq : matching_branchA v c.r₀ β lam B *
        ((v c.r₀ + lam ^ 2) * innerSolution v c.r₀ lam c.r₀) = g c.r₀ := by
      dsimp [g, u]; rw [radialEigenfunction_of_le v c.r₀ β lam B le_rfl]; ring
    exact (hd.hasDerivWithinAt.congr heq (heq le_rfl)).congr_deriv hd_eq
  · have heq : EqOn (deriv u)
        (fun t ↦ B * deriv (fun s ↦ Real.sqrt s * besselKImag β (lam * s)) t) (Ici c.r₀) :=
      fun _ ht ↦ by rw [hderiv_eq]; exact radialEigenfunctionDeriv_eq_on_Ici c.hr₀ hv hlam hdet ht
    exact (hex_at le_rfl).hasDerivWithinAt.congr heq (heq le_rfl)

/-- Pointwise second-order `HasDerivAt` radial ODE
$u_\lambda''(r) = (v(r) + \lambda^2) u_\lambda(r)$ on all of $\mathbb{R}_+ = (0, \infty)$. -/
theorem hasDerivAt_deriv_radialEigenfunction {p : MassParams} (hp : IsEfimovMassRegime p)
    (c : ThreeBodyCutoff) {lam : ℝ} (hlam : 0 < lam)
    (hdet : vanishingDeterminantLHS
      (fun r ↦ p.reducedMassY * boEffectivePotential p.reducedMassX c r)
      c.r₀ (efimovExponent p) lam = 0) (B : ℝ) :
    let v : ℝ → ℝ := fun r ↦ p.reducedMassY * boEffectivePotential p.reducedMassX c r
    ∀ r ∈ Ioi (0 : ℝ),
      HasDerivAt (deriv (radialEigenfunction v c.r₀ (efimovExponent p) lam B))
        ((v r + lam ^ 2) * radialEigenfunction v c.r₀ (efimovExponent p) lam B r) r := by
  intro v r hr
  obtain ⟨hcd2, hode⟩ := contDiffOn_two_radialEigenfunction hp c hlam hdet B
  have hcd1 :
      ContDiffOn ℝ 1 (deriv (radialEigenfunction v c.r₀ (efimovExponent p) lam B)) (Ioi 0) :=
    hcd2.deriv_of_isOpen isOpen_Ioi (m := 1) le_rfl
  have hdiff : DifferentiableAt ℝ
      (deriv (radialEigenfunction v c.r₀ (efimovExponent p) lam B)) r :=
    (hcd1.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioi.mem_nhds hr)
  exact hdiff.hasDerivAt.congr_deriv (hode r hr)

/-- Non-vanishing witness for `radialEigenfunction` on $(0, \infty)$ whenever $r_0 > 0$,
$\lambda > 0$, and $B \neq 0$. -/
theorem exists_radialEigenfunction_ne_zero (v : ℝ → ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (β : ℝ) {lam B : ℝ} (hlam : 0 < lam) (hB : B ≠ 0) :
    ∃ r ∈ Ioi (0 : ℝ), radialEigenfunction v r₀ β lam B r ≠ 0 := by
  obtain ⟨Y, _, hY⟩ := exists_besselKImag_pos_of_large β
  let r : ℝ := max (r₀ + 1) (Y / lam)
  have hr_gt : r₀ < r := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hr_pos : 0 < r := lt_trans hr₀ hr_gt
  have hYr : Y ≤ lam * r := by
    have h1 := (div_le_iff₀ hlam).mp (le_max_right (r₀ + 1) (Y / lam))
    linarith
  refine ⟨r, hr_pos, ?_⟩
  rw [radialEigenfunction_of_gt v r₀ β lam B hr_gt]
  exact mul_ne_zero (mul_ne_zero hB (Real.sqrt_pos.mpr hr_pos).ne') (hY (lam * r) hYr).ne'

/-- Non-vanishing of the Sobolev representative `uSob : TauCeti.Wkp volume halfLineOpens 2 2`
representing `radialEigenfunction v r₀ β lam B` when $B \neq 0$. -/
theorem radialEigenfunction_wkp_ne_zero {v : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hv : ContinuousOn v (Icc 0 r₀)) {β lam B : ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hdet : vanishingDeterminantLHS v r₀ β lam = 0)
    (hB : B ≠ 0) {uSob : TauCeti.Wkp volume halfLineOpens 2 2}
    (hval : (TauCeti.Wkp.value 2 uSob : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
      radialEigenfunction v r₀ β lam B) :
    uSob ≠ 0 :=
  wkp_ne_zero_of_continuous_ne_zero
    (contDiff_one_radialEigenfunction hr₀ hv hβ hlam hdet B).continuous
    hval (exists_radialEigenfunction_ne_zero v hr₀ β hlam hB)

/-- Convergence `radialEigenfunction v r₀ β lam B r → 0` as $r \to \infty$ for $\lambda > 0$. -/
theorem tendsto_radialEigenfunction_atTop (v : ℝ → ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (β : ℝ) {lam : ℝ} (hlam : 0 < lam) (B : ℝ) :
    Tendsto (radialEigenfunction v r₀ β lam B) atTop (𝓝 0) := by
  have hexp : Tendsto
      (fun r : ℝ ↦ (|B| * Real.sqrt (Real.pi / (2 * lam))) * Real.exp (-lam * r))
      atTop (𝓝 0) := by
    have harg : Tendsto (fun r : ℝ ↦ -lam * r) atTop atBot := by
      have hm := tendsto_id.const_mul_atTop hlam
      exact (tendsto_neg_atTop_atBot.comp hm).congr fun r ↦ by dsimp; ring
    simpa using (Real.tendsto_exp_atBot.comp harg).const_mul _
  refine squeeze_zero_norm' ?_ hexp
  filter_upwards [eventually_gt_atTop r₀] with r hr
  have hr_pos : 0 < r := lt_trans hr₀ hr
  rw [Real.norm_eq_abs, radialEigenfunction_of_gt v r₀ β lam B hr, mul_assoc, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (exterior_besselKImag_decay β hlam hr_pos) (abs_nonneg B)

/-- Rayleigh lower bound $\inf_{[0,\infty)} \mathcal{E} \le -\lambda^2 / \mu$ for any solution
$\lambda > 0$ of the vanishing determinant equation with $B \neq 0$. -/
theorem sInf_boEffectivePotential_le_of_vanishingDeterminant {p : MassParams}
    (hp : IsEfimovMassRegime p) (c : ThreeBodyCutoff) {lam B : ℝ}
    (hlam : 0 < lam) (hB : B ≠ 0)
    (hdet : vanishingDeterminantLHS
      (fun r ↦ p.reducedMassY * boEffectivePotential p.reducedMassX c r)
      c.r₀ (efimovExponent p) lam = 0) :
    sInf (boEffectivePotential p.reducedMassX c '' Ici 0) ≤ -lam ^ 2 / p.reducedMassY := by
  set β : ℝ := efimovExponent p
  set v : ℝ → ℝ := fun r ↦ p.reducedMassY * boEffectivePotential p.reducedMassX c r
  have hv : ContinuousOn v (Icc 0 c.r₀) :=
    (continuous_const.mul (continuous_boEffectivePotential p.reducedMassX_pos c)).continuousOn
  exact sInf_le_of_radial_ode p.reducedMassY_pos hlam rfl
    (bddBelow_boEffectivePotential p.reducedMassX_pos c)
    (radialEigenfunction_zero v c.hr₀.le β lam B)
    (contDiff_one_radialEigenfunction c.hr₀ hv (efimovExponent_pos hp) hlam hdet B)
    (hasDerivAt_deriv_radialEigenfunction hp c hlam hdet B)
    (exists_radialEigenfunction_ne_zero v c.hr₀ β hlam hB)
    (tendsto_radialEigenfunction_atTop v c.hr₀ β hlam B)

/-! ### Global Radial $s$-Wave Function and 3D $H^2(\mathbb{R}^3)$ Eigenpairs -/

/-- Global radial $s$-wave eigenfunction $\zeta_\lambda(r) = u_\lambda(r) / r$ for $r > 0$,
extended continuously to $r \le 0$ by its Hadamard origin value
$\zeta_\lambda(0) = \mathrm{matching\_branchA}\;v\;r_0\;\beta\;\lambda\;B$. -/
def radialSWaveFunction (v : ℝ → ℝ) (r₀ β lam B r : ℝ) : ℝ :=
  if r ≤ 0 then matching_branchA v r₀ β lam B
  else radialEigenfunction v r₀ β lam B r / r

/-- Value of `radialSWaveFunction` at $r = 0$. -/
@[simp]
theorem radialSWaveFunction_zero (v : ℝ → ℝ) (r₀ β lam B : ℝ) :
    radialSWaveFunction v r₀ β lam B 0 = matching_branchA v r₀ β lam B := by
  simp [radialSWaveFunction]

/-- Unfolding formula for `radialSWaveFunction` at $r > 0$. -/
theorem radialSWaveFunction_of_pos (v : ℝ → ℝ) (r₀ β lam B : ℝ) {r : ℝ} (hr : 0 < r) :
    radialSWaveFunction v r₀ β lam B r = radialEigenfunction v r₀ β lam B r / r := by
  simp [radialSWaveFunction, not_le.mpr hr]

/-- Identification of `radialSWaveFunction` with `matching_branchA * innerSWaveMode` on
$[0, r_0]$. -/
theorem radialSWaveFunction_of_le_r₀ (v : ℝ → ℝ) (r₀ β lam B : ℝ) {r : ℝ}
    (hr : r ∈ Icc 0 r₀) :
    radialSWaveFunction v r₀ β lam B r =
      matching_branchA v r₀ β lam B * innerSWaveMode v r₀ lam r := by
  rcases eq_or_lt_of_le hr.1 with rfl | hpos
  · simp
  · rw [radialSWaveFunction_of_pos v r₀ β lam B hpos,
      radialEigenfunction_of_le v r₀ β lam B hr.2,
      innerSWaveMode_of_pos v r₀ lam hpos, mul_div_assoc]

/-- Twice continuous differentiability of `radialSWaveFunction` on $(0, \infty)$. -/
theorem contDiffOn_two_radialSWaveFunction_Ioi {p : MassParams} (hp : IsEfimovMassRegime p)
    (c : ThreeBodyCutoff) {lam : ℝ} (hlam : 0 < lam)
    (hdet : vanishingDeterminantLHS
      (fun r ↦ p.reducedMassY * boEffectivePotential p.reducedMassX c r)
      c.r₀ (efimovExponent p) lam = 0) (B : ℝ) :
    let v : ℝ → ℝ := fun r ↦ p.reducedMassY * boEffectivePotential p.reducedMassX c r
    ContDiffOn ℝ 2 (radialSWaveFunction v c.r₀ (efimovExponent p) lam B) (Ioi 0) := by
  intro v
  have hu := (contDiffOn_two_radialEigenfunction hp c hlam hdet B).1
  refine (hu.mul (contDiffOn_id.inv fun r hr ↦ (mem_Ioi.mp hr).ne')).congr fun r hr ↦ ?_
  rw [radialSWaveFunction_of_pos v c.r₀ (efimovExponent p) lam B (mem_Ioi.mp hr), div_eq_mul_inv]
  rfl

/-- Twice continuous differentiability of `radialSWaveFunction` on $[0, \infty)$ via Hadamard
origin smoothness on $[0, r_0)$ and $C^2((0, \infty))$ regularity. -/
theorem contDiffOn_two_radialSWaveFunction_Ici {p : MassParams} (hp : IsEfimovMassRegime p)
    (c : ThreeBodyCutoff) {lam : ℝ} (hlam : 0 < lam)
    (hdet : vanishingDeterminantLHS
      (fun r ↦ p.reducedMassY * boEffectivePotential p.reducedMassX c r)
      c.r₀ (efimovExponent p) lam = 0) (B : ℝ) :
    let v : ℝ → ℝ := fun r ↦ p.reducedMassY * boEffectivePotential p.reducedMassX c r
    ContDiffOn ℝ 2 (radialSWaveFunction v c.r₀ (efimovExponent p) lam B) (Ici 0) := by
  intro v r hr
  set β : ℝ := efimovExponent p
  set ζ := radialSWaveFunction v c.r₀ β lam B
  have hv1 : ContDiffOn ℝ 1 v (Icc 0 c.r₀) :=
    (contDiff_const.mul ((contDiff_boEffectivePotential p.reducedMassX_pos c).of_le
      (by norm_num))).contDiffOn
  rcases lt_or_ge r c.r₀ with hlt | hge
  · have hcd_in : ContDiffOn ℝ 2
        (fun t ↦ matching_branchA v c.r₀ β lam B * innerSWaveMode v c.r₀ lam t) (Icc 0 c.r₀) :=
      contDiffOn_const.mul (contDiffOn_two_innerSWaveMode c.hr₀ hv1 lam)
    have hcd_Ico : ContDiffOn ℝ 2 ζ (Ico 0 c.r₀) :=
      (hcd_in.mono Ico_subset_Icc_self).congr fun t ht ↦
        radialSWaveFunction_of_le_r₀ v c.r₀ β lam B ⟨ht.1, ht.2.le⟩
    have hmem : Iio c.r₀ ∈ 𝓝 r := Iio_mem_nhds hlt
    rw [← contDiffWithinAt_inter hmem]
    simpa [Ici_inter_Iio] using hcd_Ico r ⟨hr, hlt⟩
  · have hr_pos : 0 < r := lt_of_lt_of_le c.hr₀ hge
    exact ((contDiffOn_two_radialSWaveFunction_Ioi hp c hlam hdet B).contDiffAt
      (Ioi_mem_nhds hr_pos)).contDiffWithinAt

private lemma radialSWaveFunction_derivWithin_Ico {p : MassParams} (c : ThreeBodyCutoff)
    (lam B : ℝ) :
    let v : ℝ → ℝ := fun r ↦ p.reducedMassY * boEffectivePotential p.reducedMassX c r
    let β : ℝ := efimovExponent p
    let A : ℝ := matching_branchA v c.r₀ β lam B
    ∀ t ∈ Ico 0 c.r₀,
      derivWithin (radialSWaveFunction v c.r₀ β lam B) (Ici 0) t =
        A * derivWithin (innerSWaveMode v c.r₀ lam) (Ici 0) t := by
  intro v β A t ht
  set ζ := radialSWaveFunction v c.r₀ β lam B
  set g := innerSWaveMode v c.r₀ lam
  have hv1 : ContDiffOn ℝ 1 v (Icc 0 c.r₀) :=
    (contDiff_const.mul ((contDiff_boEffectivePotential p.reducedMassX_pos c).of_le
      (by norm_num))).contDiffOn
  have hg_Ico : ContDiffOn ℝ 2 g (Ico 0 c.r₀) :=
    (contDiffOn_two_innerSWaveMode c.hr₀ hv1 lam).mono Ico_subset_Icc_self
  have hg_diff : DifferentiableWithinAt ℝ g (Ici 0) t := by
    rw [← differentiableWithinAt_inter (Iio_mem_nhds ht.2)]
    simpa [Ici_inter_Iio] using (hg_Ico.differentiableOn (by norm_num)) t ht
  have hζ_ev : ζ =ᶠ[𝓝[Ici 0] t] fun s ↦ A * g s :=
    Filter.eventuallyEq_of_mem (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds ht.2))
      fun s hs ↦ radialSWaveFunction_of_le_r₀ v c.r₀ β lam B ⟨hs.1, hs.2.le⟩
  have hζ_at : ζ t = A * g t := radialSWaveFunction_of_le_r₀ v c.r₀ β lam B ⟨ht.1, ht.2.le⟩
  have hd := ((hg_diff.hasDerivWithinAt.const_mul A).congr_of_eventuallyEq hζ_ev hζ_at)
  exact hd.derivWithin (uniqueDiffOn_Ici 0 t ht.1)

/-- Vanishing right derivative $\zeta'(0^+) = 0$ for `radialSWaveFunction`. -/
theorem derivWithin_radialSWaveFunction_zero {p : MassParams} (c : ThreeBodyCutoff) (lam B : ℝ) :
    let v : ℝ → ℝ := fun r ↦ p.reducedMassY * boEffectivePotential p.reducedMassX c r
    derivWithin (radialSWaveFunction v c.r₀ (efimovExponent p) lam B) (Ici 0) 0 = 0 := by
  intro v
  have hv1 : ContDiffOn ℝ 1 v (Icc 0 c.r₀) :=
    (contDiff_const.mul ((contDiff_boEffectivePotential p.reducedMassX_pos c).of_le
      (by norm_num))).contDiffOn
  rw [radialSWaveFunction_derivWithin_Ico c lam B 0 ⟨le_rfl, c.hr₀⟩,
    derivWithin_innerSWaveMode_zero c.hr₀ hv1 lam, mul_zero]

/-- Radial $s$-wave differential equation at $r = 0$ via Hadamard second derivative
$\zeta''(0^+) = A (v(0) + \lambda^2)/3$. -/
theorem radialSWaveFunction_ode_zero {p : MassParams} (c : ThreeBodyCutoff) {lam : ℝ}
    (B : ℝ) {E_BO : ℝ} (hE : E_BO = -lam ^ 2 / p.reducedMassY) :
    let v : ℝ → ℝ := fun r ↦ p.reducedMassY * boEffectivePotential p.reducedMassX c r;
    -(p.reducedMassY)⁻¹ * (3 * derivWithin (fun t ↦ derivWithin
        (radialSWaveFunction v c.r₀ (efimovExponent p) lam B) (Ici 0) t) (Ici 0) 0) +
      boEffectivePotential p.reducedMassX c 0 *
        radialSWaveFunction v c.r₀ (efimovExponent p) lam B 0 =
      E_BO * radialSWaveFunction v c.r₀ (efimovExponent p) lam B 0 := by
  intro v
  set β : ℝ := efimovExponent p
  set ζ := radialSWaveFunction v c.r₀ β lam B
  set A : ℝ := matching_branchA v c.r₀ β lam B
  set g : ℝ → ℝ := innerSWaveMode v c.r₀ lam
  have hv1 : ContDiffOn ℝ 1 v (Icc 0 c.r₀) :=
    (contDiff_const.mul ((contDiff_boEffectivePotential p.reducedMassX_pos c).of_le
      (by norm_num))).contDiffOn
  have hg_Ico : ContDiffOn ℝ 2 g (Ico 0 c.r₀) :=
    (contDiffOn_two_innerSWaveMode c.hr₀ hv1 lam).mono Ico_subset_Icc_self
  have hg'_Ico : ContDiffOn ℝ 1 (derivWithin g (Ico 0 c.r₀)) (Ico 0 c.r₀) :=
    hg_Ico.derivWithin (uniqueDiffOn_Ico 0 c.r₀) (by norm_num)
  have hg'_diff : DifferentiableWithinAt ℝ (derivWithin g (Ici 0)) (Ici 0) 0 := by
    have hdiff_ico : DifferentiableWithinAt ℝ (derivWithin g (Ico 0 c.r₀)) (Ico 0 c.r₀) 0 :=
      (hg'_Ico.differentiableOn one_ne_zero) 0 ⟨le_rfl, c.hr₀⟩
    have hev_g' : derivWithin g (Ici 0) =ᶠ[𝓝[Ici 0] 0] derivWithin g (Ico 0 c.r₀) :=
      Filter.eventuallyEq_of_mem (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds c.hr₀)) fun t ht ↦ by
        rw [← Ici_inter_Iio, derivWithin_inter (Iio_mem_nhds ht.2)]
    have hdiff_ici : DifferentiableWithinAt ℝ (derivWithin g (Ico 0 c.r₀)) (Ici 0) 0 := by
      rw [← differentiableWithinAt_inter (Iio_mem_nhds c.hr₀)]
      simpa [Ici_inter_Iio] using hdiff_ico
    exact hdiff_ici.congr_of_eventuallyEq hev_g'
      (by rw [← Ici_inter_Iio, derivWithin_inter (Iio_mem_nhds c.hr₀)])
  have hev_d : (fun t ↦ derivWithin ζ (Ici 0) t) =ᶠ[𝓝[Ici 0] 0]
      fun t ↦ A * derivWithin g (Ici 0) t :=
    Filter.eventuallyEq_of_mem (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds c.hr₀))
      fun t ht ↦ radialSWaveFunction_derivWithin_Ico c lam B t ht
  have hd_at : derivWithin ζ (Ici 0) 0 = A * derivWithin g (Ici 0) 0 :=
    radialSWaveFunction_derivWithin_Ico c lam B 0 ⟨le_rfl, c.hr₀⟩
  have hdd : derivWithin (fun t ↦ derivWithin ζ (Ici 0) t) (Ici 0) 0 =
      A * ((v 0 + lam ^ 2) / 3) := by
    have hd2 :=
      ((hg'_diff.hasDerivWithinAt.const_mul A).congr_of_eventuallyEq hev_d hd_at).derivWithin
        (uniqueDiffWithinAt_Ici 0)
    rwa [derivWithin_derivWithin_innerSWaveMode_zero c.hr₀ hv1 lam] at hd2
  change -(p.reducedMassY)⁻¹ *
      (3 * derivWithin (fun t ↦ derivWithin ζ (Ici 0) t) (Ici 0) 0) +
      boEffectivePotential p.reducedMassX c 0 * ζ 0 = E_BO * ζ 0
  have hζ0 : ζ 0 = A := radialSWaveFunction_zero v c.r₀ β lam B
  rw [hdd, hζ0, hE]
  have hμ : p.reducedMassY ≠ 0 := p.reducedMassY_pos.ne'
  dsimp [v, A]; field_simp [hμ]; ring

/-- Radial $s$-wave ODE on all of $\mathbb{R}_+ = (0, \infty)$ for `radialSWaveFunction`. -/
theorem radialSWaveFunction_ode {p : MassParams} (hp : IsEfimovMassRegime p)
    (c : ThreeBodyCutoff) {lam : ℝ} (hlam : 0 < lam)
    (hdet : vanishingDeterminantLHS
      (fun r ↦ p.reducedMassY * boEffectivePotential p.reducedMassX c r)
      c.r₀ (efimovExponent p) lam = 0) (B : ℝ) {E_BO : ℝ}
    (hE : E_BO = -lam ^ 2 / p.reducedMassY) :
    let v : ℝ → ℝ := fun r ↦ p.reducedMassY * boEffectivePotential p.reducedMassX c r
    let ζ := radialSWaveFunction v c.r₀ (efimovExponent p) lam B
    ∀ r ∈ Ioi (0 : ℝ),
      -deriv (deriv ζ) r - (2 / r) * deriv ζ r + v r * ζ r = p.reducedMassY * E_BO * ζ r := by
  intro v ζ r hr
  have hμ : 0 < p.reducedMassY := p.reducedMassY_pos
  have hE_neg : E_BO < 0 := by
    rw [hE]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hlam)) hμ
  have hlam_eq : lam = Real.sqrt (-p.reducedMassY * E_BO) := by
    rw [hE, show -p.reducedMassY * (-lam ^ 2 / p.reducedMassY) = lam ^ 2 by field_simp [hμ.ne'],
      Real.sqrt_sq hlam.le]
  have hζ_at : ContDiffAt ℝ 2 ζ r :=
    (contDiffOn_two_radialSWaveFunction_Ioi hp c hlam hdet B).contDiffAt (Ioi_mem_nhds hr)
  rw [radial_sWave_ode_iff (mem_Ioi.mp hr) hμ hE_neg hlam_eq hζ_at]
  have hev : (fun t ↦ t * ζ t) =ᶠ[𝓝 r] radialEigenfunction v c.r₀ (efimovExponent p) lam B :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hr) fun t ht ↦ by
      dsimp [ζ]; rw [radialSWaveFunction_of_pos v c.r₀ (efimovExponent p) lam B ht,
        mul_div_cancel₀ _ (mem_Ioi.mp ht).ne']
  have hev0 : r * ζ r = radialEigenfunction v c.r₀ (efimovExponent p) lam B r := hev.self_of_nhds
  rw [hev.deriv.deriv_eq, hev0]
  exact sub_eq_zero.mpr ((contDiffOn_two_radialEigenfunction hp c hlam hdet B).2 r hr)

/-- Non-vanishing witness for `radialSWaveFunction` on $(0, \infty)$ when $B \neq 0$. -/
theorem exists_radialSWaveFunction_ne_zero (v : ℝ → ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (β : ℝ) {lam B : ℝ} (hlam : 0 < lam) (hB : B ≠ 0) :
    ∃ r ∈ Ioi (0 : ℝ), radialSWaveFunction v r₀ β lam B r ≠ 0 := by
  obtain ⟨r, hr, hu_ne⟩ := exists_radialEigenfunction_ne_zero v hr₀ β hlam hB
  refine ⟨r, hr, ?_⟩
  rw [radialSWaveFunction_of_pos v r₀ β lam B hr]
  exact div_ne_zero hu_ne (mem_Ioi.mp hr).ne'

/-- Exponential decay of `radialSWaveFunction` for $r > r_0$. -/
theorem radialSWaveFunction_decay (v : ℝ → ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (β : ℝ) {lam : ℝ} (hlam : 0 < lam) (B : ℝ) :
    ∀ r > r₀,
      |radialSWaveFunction v r₀ β lam B r| ≤
        (|B| * Real.sqrt (Real.pi / (2 * lam)) / r₀) * Real.exp (-lam * r) := by
  intro r hr
  have hr_pos : 0 < r := lt_trans hr₀ hr
  rw [radialSWaveFunction_of_pos v r₀ β lam B hr_pos,
    radialEigenfunction_of_gt v r₀ β lam B hr, abs_div, abs_of_pos hr_pos, mul_assoc, abs_mul]
  have hdec := exterior_besselKImag_decay β hlam hr_pos
  have hnum : |B| * |Real.sqrt r * besselKImag β (lam * r)| ≤
      |B| * (Real.sqrt (Real.pi / (2 * lam)) * Real.exp (-lam * r)) :=
    mul_le_mul_of_nonneg_left hdec (abs_nonneg B)
  calc |B| * |Real.sqrt r * besselKImag β (lam * r)| / r
      ≤ (|B| * (Real.sqrt (Real.pi / (2 * lam)) * Real.exp (-lam * r))) / r₀ :=
        div_le_div₀ (by positivity) hnum hr₀ hr.le
    _ = (|B| * Real.sqrt (Real.pi / (2 * lam)) / r₀) * Real.exp (-lam * r) := by ring

/-- Existence of a three-dimensional `H2R3` eigenpair `IsSlowHamiltonianEigenpair p c E_BO ψ`
for `E_BO = -lam ^ 2 / p.reducedMassY` whenever `vanishingDeterminantLHS` vanishes. -/
theorem exists_slowHamiltonianEigenpair_of_vanishingDeterminant {p : MassParams}
    (hp : IsEfimovMassRegime p) (c : ThreeBodyCutoff) {lam B : ℝ}
    (hlam : 0 < lam) (hB : B ≠ 0)
    (hdet : vanishingDeterminantLHS
      (fun r ↦ p.reducedMassY * boEffectivePotential p.reducedMassX c r)
      c.r₀ (efimovExponent p) lam = 0) :
    ∃ ψ : H2R3, IsSlowHamiltonianEigenpair p c (-lam ^ 2 / p.reducedMassY) ψ := by
  set β : ℝ := efimovExponent p
  set v : ℝ → ℝ := fun r ↦ p.reducedMassY * boEffectivePotential p.reducedMassX c r
  have hE : -lam ^ 2 / p.reducedMassY < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hlam)) p.reducedMassY_pos
  obtain ⟨ψ, hslow, _, _⟩ := exists_slowHamiltonianEigenpair_of_radialMode p c hE
    (contDiffOn_two_radialSWaveFunction_Ici hp c hlam hdet B)
    (derivWithin_radialSWaveFunction_zero c lam B)
    (exists_radialSWaveFunction_ne_zero v c.hr₀ β hlam hB)
    (radialSWaveFunction_ode hp c hlam hdet B rfl)
    (radialSWaveFunction_ode_zero c B rfl)
    c.hr₀ hlam (radialSWaveFunction_decay v c.hr₀ β hlam B)
  exact ⟨ψ, hslow⟩

/-! ### Theorem 1.1: Efimov Geometric Law, Proposition 3.2, and Non-Vacuity Witness -/

/-- **Efimov geometric ratio law** (Eq. `\eqref{lege}`, lines 560 and 912–913): for any sequence
of negative Born–Oppenheimer eigenvalues $E_{\mathrm{BO};\,n} = -\lambda_n^2 / \mu$ generated by
the asymptotic quantization sequence $\lambda_n = \lambda_n^0 e^{\eta_n / \beta}$ with
$\eta_n \to 0$,
$$\lim_{n \to \infty} \frac{E_{\mathrm{BO};\,n}}{E_{\mathrm{BO};\,n+1}} = e^{2\pi/\beta}.$$ -/
theorem theorem_efimov_geometric_law {p : MassParams} (hp : IsEfimovMassRegime p)
    {c : ThreeBodyCutoff} {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) :
    let β : ℝ := efimovExponent p
    let v : ℝ → ℝ := fun r ↦ p.reducedMassY * boEffectivePotential p.reducedMassX c r
    let E_BO : ℕ → ℝ := fun n ↦
      -(homogeneousQuantizationSol v c.r₀ β n * Real.exp (η n / β)) ^ 2 / p.reducedMassY
    Tendsto (fun n : ℕ ↦ E_BO n / E_BO (n + 1)) atTop
      (𝓝 (Real.exp (2 * Real.pi / efimovExponent p))) := by
  dsimp only
  set β : ℝ := efimovExponent p
  set v : ℝ → ℝ := fun r ↦ p.reducedMassY * boEffectivePotential p.reducedMassX c r
  have hβ : 0 < β := efimovExponent_pos hp
  have hr₀ : 0 < c.r₀ := c.hr₀
  have hμ : 0 < p.reducedMassY := p.reducedMassY_pos
  have hratio : ∀ n : ℕ,
      (-(homogeneousQuantizationSol v c.r₀ β n * Real.exp (η n / β)) ^ 2 / p.reducedMassY) /
        (-(homogeneousQuantizationSol v c.r₀ β (n + 1) * Real.exp (η (n + 1) / β)) ^ 2 /
          p.reducedMassY) =
      Real.exp ((2 * Real.pi + 2 * (η n - η (n + 1))) / β) := by
    intro n
    have hlam₀_pos := homogeneousQuantizationSol_pos v hr₀ β n
    have hstep : homogeneousQuantizationSol v c.r₀ β (n + 1) =
        homogeneousQuantizationSol v c.r₀ β n * Real.exp (-Real.pi / β) := by
      simp only [homogeneousQuantizationSol_def, mul_assoc, ← Real.exp_add]
      congr 2; push_cast; ring
    rw [hstep, div_div_div_cancel_right₀ hμ.ne', neg_div_neg_eq, ← div_pow]
    have hquot : (homogeneousQuantizationSol v c.r₀ β n * Real.exp (η n / β)) /
        (homogeneousQuantizationSol v c.r₀ β n * Real.exp (-Real.pi / β) *
          Real.exp (η (n + 1) / β)) =
        Real.exp ((Real.pi + (η n - η (n + 1))) / β) := by
      rw [mul_assoc, mul_div_mul_left _ _ hlam₀_pos.ne', ← Real.exp_add, ← Real.exp_sub]
      congr 1; ring
    rw [hquot, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  simp_rw [hratio]
  have hη_succ : Tendsto (fun n : ℕ ↦ η (n + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr hη
  have hsub : Tendsto (fun n : ℕ ↦ 2 * Real.pi + 2 * (η n - η (n + 1))) atTop
      (𝓝 (2 * Real.pi)) := by
    simpa using tendsto_const_nhds.add ((hη.sub hη_succ).const_mul 2)
  exact Real.continuous_exp.continuousAt.tendsto.comp (hsub.div_const β)

private theorem prop_eigenvaluesEigenfunctions_with_ratio {p : MassParams}
    (hp : IsEfimovMassRegime p) (c : ThreeBodyCutoff) :
    let β : ℝ := efimovExponent p
    let v : ℝ → ℝ := fun r ↦ p.reducedMassY * boEffectivePotential p.reducedMassX c r
    ∃ (n₀ : ℕ) (η E_BO : ℕ → ℝ) (ψ : ℕ → H2R3) (ζ u : ℕ → ℝ → ℝ)
      (uSob : ℕ → TauCeti.Wkp volume halfLineOpens 2 2) (B : ℕ → ℝ),
      (∀ n ≥ n₀, η n ∈ Ioo (-Real.pi / 2) (Real.pi / 2) ∧
        nonhomogeneousPhaseEq v c.r₀ β n (η n)) ∧
      Tendsto η atTop (𝓝 0) ∧
      (∀ n ≥ n₀, E_BO n = -(4 / (p.reducedMassY * c.r₀ ^ 2)) *
        Real.exp (2 / β * (efimovGammaPhase β - boundaryPhaseAngle v c.r₀ β + η n)) *
        Real.exp (-(2 * Real.pi / β) * n)) ∧
      (∀ n ≥ n₀, B n ≠ 0) ∧
      (∀ n ≥ n₀,
        u n = radialEigenfunction v c.r₀ β (Real.sqrt (-p.reducedMassY * E_BO n)) (B n)) ∧
      (∀ n ≥ n₀,
        ζ n = radialSWaveFunction v c.r₀ β (Real.sqrt (-p.reducedMassY * E_BO n)) (B n)) ∧
      (∀ n ≥ n₀, E_BO n < 0) ∧
      (∀ n ≥ n₀, E_BO n < E_BO (n + 1)) ∧
      (∀ n ≥ n₀,
        IsRadialSWaveEigenpair p c (Real.sqrt (-p.reducedMassY * E_BO n)) (u n) (uSob n)) ∧
      (∀ n ≥ n₀, IsSWaveEigenpair p c (E_BO n) (ζ n) (uSob n)) ∧
      (∀ n ≥ n₀, IsSlowHamiltonianEigenpair p c (E_BO n) (ψ n)) ∧
      Tendsto E_BO atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ E_BO n / E_BO (n + 1)) atTop
        (𝓝 (Real.exp (2 * Real.pi / efimovExponent p))) := by
  dsimp only
  set β : ℝ := efimovExponent p
  set r₀ : ℝ := c.r₀
  set v : ℝ → ℝ := fun r ↦ p.reducedMassY * boEffectivePotential p.reducedMassX c r
  have hβ : 0 < β := efimovExponent_pos hp
  have hr₀ : 0 < r₀ := c.hr₀
  have hv : ContinuousOn v (Icc 0 r₀) :=
    (continuous_const.mul (continuous_boEffectivePotential p.reducedMassX_pos c)).continuousOn
  obtain ⟨n₀, η, hη_Ioo, hη_eq, _, hη_tendsto, hlam_sol⟩ := prop_nonhomogeneousSolutions hβ hr₀ hv
  let lam : ℕ → ℝ := fun n ↦ homogeneousQuantizationSol v r₀ β n * Real.exp (η n / β)
  let E_BO : ℕ → ℝ := fun n ↦ -(lam n) ^ 2 / p.reducedMassY
  let B : ℕ → ℝ := fun _ ↦ 1
  have hμ : 0 < p.reducedMassY := p.reducedMassY_pos
  have hlam_pos : ∀ n ≥ n₀, 0 < lam n := fun n hn ↦ (hlam_sol n hn).1
  have hdet : ∀ n ≥ n₀, vanishingDeterminantLHS v r₀ β (lam n) = 0 := fun n hn ↦ (hlam_sol n hn).2
  have hE_neg : ∀ n ≥ n₀, E_BO n < 0 := fun n hn ↦
    div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos (hlam_pos n hn))) hμ
  have hsqrt_E : ∀ n ≥ n₀, Real.sqrt (-p.reducedMassY * E_BO n) = lam n := by
    intro n hn
    have hmul : -p.reducedMassY * E_BO n = (lam n) ^ 2 := by dsimp [E_BO]; field_simp [hμ.ne']
    rw [hmul, Real.sqrt_sq (hlam_pos n hn).le]
  have hE_formula : ∀ n ≥ n₀, E_BO n = -(4 / (p.reducedMassY * r₀ ^ 2)) *
      Real.exp (2 / β * (efimovGammaPhase β - boundaryPhaseAngle v r₀ β + η n)) *
      Real.exp (-(2 * Real.pi / β) * n) := by
    intro n _
    have hexp1 : (Real.exp ((efimovGammaPhase β - boundaryPhaseAngle v r₀ β) / β) *
        Real.exp (η n / β)) ^ 2 =
        Real.exp (2 / β * (efimovGammaPhase β - boundaryPhaseAngle v r₀ β + η n)) := by
      rw [← Real.exp_add, sq, ← Real.exp_add]; congr 1; ring
    have hexp2 : (Real.exp (-(n : ℝ) * Real.pi / β)) ^ 2 =
        Real.exp (-(2 * Real.pi / β) * n) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    dsimp [E_BO, lam]; rw [homogeneousQuantizationSol_def]
    calc -(2 / r₀ * Real.exp ((efimovGammaPhase β - boundaryPhaseAngle v r₀ β) / β) *
            Real.exp (-(n : ℝ) * Real.pi / β) * Real.exp (η n / β)) ^ 2 / p.reducedMassY
        = -((2 / r₀) ^ 2 / p.reducedMassY) *
            (Real.exp ((efimovGammaPhase β - boundaryPhaseAngle v r₀ β) / β) *
              Real.exp (η n / β)) ^ 2 *
            (Real.exp (-(n : ℝ) * Real.pi / β)) ^ 2 := by ring
      _ = -(4 / (p.reducedMassY * r₀ ^ 2)) *
            Real.exp (2 / β * (efimovGammaPhase β - boundaryPhaseAngle v r₀ β + η n)) *
            Real.exp (-(2 * Real.pi / β) * n) := by
          rw [hexp1, hexp2]; field_simp [hμ.ne', hr₀.ne']; ring
  have hE_mono : ∀ n ≥ n₀, E_BO n < E_BO (n + 1) := by
    intro n hn
    have hexp_lt : Real.exp ((η (n + 1) - η n - Real.pi) / β) < 1 := Real.exp_lt_one_iff.mpr
      (div_neg_of_neg_of_pos
        (by linarith [(hη_Ioo n hn).1, (hη_Ioo (n + 1) (Nat.le_succ_of_le hn)).2]) hβ)
    have hratio : lam (n + 1) = lam n * Real.exp ((η (n + 1) - η n - Real.pi) / β) := by
      simp only [lam, homogeneousQuantizationSol_def, mul_assoc, ← Real.exp_add]
      congr 2; push_cast; ring
    have hlam_lt : lam (n + 1) < lam n := by rw [hratio]; nlinarith [hlam_pos n hn]
    have hsq_lt : (lam (n + 1)) ^ 2 < (lam n) ^ 2 := by
      nlinarith [hlam_pos n hn, hlam_pos (n + 1) (Nat.le_succ_of_le hn)]
    dsimp [E_BO]; exact div_lt_div_of_pos_right (by linarith) hμ
  have hlam_tendsto : Tendsto lam atTop (𝓝 0) := by
    have hexp1 : Tendsto (fun n : ℕ ↦ Real.exp (η n / β)) atTop (𝓝 1) := by
      have hcomp :=
        Real.continuous_exp.continuousAt.tendsto.comp (by simpa using hη_tendsto.div_const β)
      rwa [Real.exp_zero] at hcomp
    simpa using (tendsto_homogeneousQuantizationSol_atTop v hr₀ hβ).mul hexp1
  have hE_tendsto : Tendsto E_BO atTop (𝓝 0) := by
    simpa using ((hlam_tendsto.pow 2).neg).div_const p.reducedMassY
  let u : ℕ → ℝ → ℝ := fun n r ↦ radialEigenfunction v r₀ β (lam n) (B n) r
  let ζ : ℕ → ℝ → ℝ := fun n r ↦ radialSWaveFunction v r₀ β (lam n) (B n) r
  have hwkp_ex : ∀ n : ℕ, ∃ w : TauCeti.Wkp volume halfLineOpens 2 2,
      n ≥ n₀ →
        (TauCeti.Wkp.value 2 w : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] u n ∧
        TauCeti.Wkp.lowerOrder 1 w ∈ TauCeti.w1p0Submodule volume halfLineOpens 2 := by
    intro n; by_cases hn : n ≥ n₀
    · obtain ⟨w, hw1, hw2⟩ :=
        exists_radialEigenfunction_wkp hr₀ hv hβ (hlam_pos n hn) (hdet n hn) (B n)
      exact ⟨w, fun _ ↦ ⟨hw1, hw2⟩⟩
    · exact ⟨0, fun h ↦ False.elim (hn h)⟩
  choose uSob huSob_spec using hwkp_ex
  have hslow_ex : ∀ n : ℕ, ∃ w : H2R3, n ≥ n₀ → IsSlowHamiltonianEigenpair p c (E_BO n) w := by
    intro n; by_cases hn : n ≥ n₀
    · obtain ⟨w, hw⟩ := exists_slowHamiltonianEigenpair_of_vanishingDeterminant hp c
        (hlam_pos n hn) one_ne_zero (hdet n hn)
      exact ⟨w, fun _ ↦ hw⟩
    · exact ⟨0, fun h ↦ False.elim (hn h)⟩
  choose ψ hψ_spec using hslow_ex
  refine ⟨n₀, η, E_BO, ψ, ζ, u, uSob, B,
    fun n hn ↦ ⟨hη_Ioo n hn, hη_eq n hn⟩, hη_tendsto, hE_formula,
    fun _ _ ↦ one_ne_zero,
    fun n hn ↦ by ext r; dsimp [u]; rw [hsqrt_E n hn],
    fun n hn ↦ by ext r; dsimp [ζ]; rw [hsqrt_E n hn],
    hE_neg, hE_mono, ?_, ?_, hψ_spec, hE_tendsto,
    theorem_efimov_geometric_law hp hη_tendsto⟩
  · intro n hn
    obtain ⟨hval, hlow⟩ := huSob_spec n hn
    obtain ⟨hcd2, hode⟩ := contDiffOn_two_radialEigenfunction hp c (hlam_pos n hn) (hdet n hn) (B n)
    rw [hsqrt_E n hn]
    exact ⟨hlam_pos n hn,
      radialEigenfunction_wkp_ne_zero hr₀ hv hβ (hlam_pos n hn) (hdet n hn) one_ne_zero hval,
      exists_radialEigenfunction_ne_zero v hr₀ β (hlam_pos n hn) one_ne_zero,
      radialEigenfunction_zero v hr₀.le β (lam n) (B n), hval, hlow,
      contDiff_one_radialEigenfunction hr₀ hv hβ (hlam_pos n hn) (hdet n hn) (B n),
      hcd2, fun r hr ↦ sub_eq_zero.mpr (hode r hr)⟩
  · intro n hn
    obtain ⟨hval, hlow⟩ := huSob_spec n hn
    have hval_ζ : (TauCeti.Wkp.value 2 (uSob n) : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
        fun r ↦ r * ζ n r := by
      filter_upwards [hval, ae_restrict_mem measurableSet_Ioi] with r hr hr_pos
      rw [hr]; dsimp [u, ζ]
      rw [radialSWaveFunction_of_pos v r₀ β (lam n) (B n) (mem_Ioi.mp hr_pos),
        mul_div_cancel₀ _ (mem_Ioi.mp hr_pos).ne']
    exact ⟨sInf_boEffectivePotential_le_of_vanishingDeterminant hp c
        (hlam_pos n hn) one_ne_zero (hdet n hn),
      hE_neg n hn,
      radialEigenfunction_wkp_ne_zero hr₀ hv hβ (hlam_pos n hn) (hdet n hn) one_ne_zero hval,
      exists_radialSWaveFunction_ne_zero v hr₀ β (hlam_pos n hn) one_ne_zero,
      hval_ζ, hlow,
      contDiffOn_two_radialSWaveFunction_Ioi hp c (hlam_pos n hn) (hdet n hn) (B n),
      radialSWaveFunction_ode hp c (hlam_pos n hn) (hdet n hn) (B n) rfl⟩

/-- **Proposition 3.2**: in the Efimov mass regime
`IsEfimovMassRegime p` with three-body cutoff `c`, the Born–Oppenheimer eigenvalue problem admits
an infinite strictly increasing sequence of negative eigenvalues $E_{\mathrm{BO};\,n} < 0$
accumulating at $0$, explicit phase shifts $\eta_n \to 0$, global matched radial eigenfunctions
$u_n \in H^2(\mathbb{R}_+) \cap H^1_0(\mathbb{R}_+)$, $s$-wave quotients
$\zeta_n(r) = u_n(r)/r$, and 3D eigenfunctions $\psi_n \in H^2(\mathbb{R}^3)$ solving
`IsSlowHamiltonianEigenpair`. -/
theorem prop_eigenvaluesEigenfunctions {p : MassParams} (hp : IsEfimovMassRegime p)
    (c : ThreeBodyCutoff) :
    let β : ℝ := efimovExponent p
    let v : ℝ → ℝ := fun r ↦ p.reducedMassY * boEffectivePotential p.reducedMassX c r
    ∃ (n₀ : ℕ) (η E_BO : ℕ → ℝ) (ψ : ℕ → H2R3) (ζ u : ℕ → ℝ → ℝ)
      (uSob : ℕ → TauCeti.Wkp volume halfLineOpens 2 2) (B : ℕ → ℝ),
      (∀ n ≥ n₀, η n ∈ Ioo (-Real.pi / 2) (Real.pi / 2) ∧
        nonhomogeneousPhaseEq v c.r₀ β n (η n)) ∧
      Tendsto η atTop (𝓝 0) ∧
      (∀ n ≥ n₀, E_BO n = -(4 / (p.reducedMassY * c.r₀ ^ 2)) *
        Real.exp (2 / β * (efimovGammaPhase β - boundaryPhaseAngle v c.r₀ β + η n)) *
        Real.exp (-(2 * Real.pi / β) * n)) ∧
      (∀ n ≥ n₀, B n ≠ 0) ∧
      (∀ n ≥ n₀,
        u n = radialEigenfunction v c.r₀ β (Real.sqrt (-p.reducedMassY * E_BO n)) (B n)) ∧
      (∀ n ≥ n₀,
        ζ n = radialSWaveFunction v c.r₀ β (Real.sqrt (-p.reducedMassY * E_BO n)) (B n)) ∧
      (∀ n ≥ n₀, E_BO n < 0) ∧
      (∀ n ≥ n₀, E_BO n < E_BO (n + 1)) ∧
      (∀ n ≥ n₀,
        IsRadialSWaveEigenpair p c (Real.sqrt (-p.reducedMassY * E_BO n)) (u n) (uSob n)) ∧
      (∀ n ≥ n₀, IsSWaveEigenpair p c (E_BO n) (ζ n) (uSob n)) ∧
      (∀ n ≥ n₀, IsSlowHamiltonianEigenpair p c (E_BO n) (ψ n)) ∧
      Tendsto E_BO atTop (𝓝 0) := by
  obtain ⟨n₀, η, E_BO, ψ, ζ, u, uSob, B, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _⟩ :=
    prop_eigenvaluesEigenfunctions_with_ratio hp c
  exact ⟨n₀, η, E_BO, ψ, ζ, u, uSob, B, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-- **Theorem 1.1**: for a three-body system with two identical bosons of mass $M$
and a third particle of mass $m$ in the Efimov mass regime $\frac{\mu}{\nu} W(1)^2 > \frac{1}{4}$
and any smooth compactly supported three-body regularizer `c`:
1. **(Fast dynamics)** For every $\vec{y} \neq \vec{0}$ with $\theta(\|\vec{y}\|) < 1$,
   $\mathcal{E}(\|\vec{y}\|) < 0$ is a negative eigenvalue of the fast one-body Hamiltonian
   $h(\vec{y})$ in $L^2(\mathbb{R}^3)$.
2. **(Slow dynamics and Efimov geometric law)** The three-dimensional Born–Oppenheimer slow
   Hamiltonian $h_{\mathcal{E}} = -\frac{1}{\mu}\Delta + \mathcal{E}(|\cdot|)$ in
   $H^2(\mathbb{R}^3)$ (along with the radial $s$-wave reductions in
   $H^2(\mathbb{R}_+) \cap H^1_0(\mathbb{R}_+)$) admits an infinite strictly increasing sequence of
   negative eigenvalues $E_{\mathrm{BO};\,n} < 0$ satisfying
   $\lim_{n \to \infty} E_{\mathrm{BO};\,n} = 0$ and
   $\lim_{n \to \infty} \frac{E_{\mathrm{BO};\,n}}{E_{\mathrm{BO};\,n+1}} = e^{2\pi/\beta}$. -/
theorem theorem_efimov_born_oppenheimer {p : MassParams} (hp : IsEfimovMassRegime p)
    (c : ThreeBodyCutoff) :
    (∀ {y : Vec3}, y ≠ 0 → c.θ ‖y‖ < 1 →
      boEffectivePotential p.reducedMassX c ‖y‖ < 0 ∧
        ∃ u : L2R3, u ≠ 0 ∧
          IsFastNegativeEigenpair p.reducedMassX c y
            (boEffectivePotential p.reducedMassX c ‖y‖) u) ∧
    (∃ (n₀ : ℕ) (E_BO : ℕ → ℝ) (ψ : ℕ → H2R3) (ζ u : ℕ → ℝ → ℝ)
      (uSob : ℕ → TauCeti.Wkp volume halfLineOpens 2 2),
      (∀ n ≥ n₀, E_BO n < 0) ∧
      (∀ n ≥ n₀, E_BO n < E_BO (n + 1)) ∧
      (∀ n ≥ n₀, IsSlowHamiltonianEigenpair p c (E_BO n) (ψ n)) ∧
      (∀ n ≥ n₀,
        IsRadialSWaveEigenpair p c (Real.sqrt (-p.reducedMassY * E_BO n)) (u n) (uSob n)) ∧
      (∀ n ≥ n₀, IsSWaveEigenpair p c (E_BO n) (ζ n) (uSob n)) ∧
      Tendsto E_BO atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ E_BO n / E_BO (n + 1)) atTop
        (𝓝 (Real.exp (2 * Real.pi / efimovExponent p)))) := by
  obtain ⟨n₀, _, E_BO, ψ, ζ, u, uSob, _, _, _, _, _, _, _, hE_neg, hE_mono, hrad, hsw, hslow,
    hE_lim, hratio⟩ := prop_eigenvaluesEigenfunctions_with_ratio hp c
  exact ⟨fun {_} hy hθ ↦ theorem_fast_eigenvalue p c hy hθ,
    ⟨n₀, E_BO, ψ, ζ, u, uSob, hE_neg, hE_mono, hslow, hrad, hsw, hE_lim, hratio⟩⟩

/-- Explicit non-vacuity witness for the Efimov mass regime (`M = 10, m = 1`, $\mu/\nu = 21/4$),
the smooth $C^\infty$ compactly supported cutoff `ThreeBodyCutoff` with profile
$\theta(r) = \mathrm{smoothTransition}(1 - r^2) < 1$ ($r > 0$) and radius $r_0 = 1$, and the full
conclusions of Theorem 1.1 (`theorem_efimov_born_oppenheimer`). -/
theorem exists_efimov_bo_witness :
    ∃ (p : MassParams) (c : ThreeBodyCutoff),
      IsEfimovMassRegime p ∧
      (∀ {y : Vec3}, y ≠ 0 →
        boEffectivePotential p.reducedMassX c ‖y‖ < 0 ∧
          ∃ u : L2R3, u ≠ 0 ∧
            IsFastNegativeEigenpair p.reducedMassX c y
              (boEffectivePotential p.reducedMassX c ‖y‖) u) ∧
      (∃ (n₀ : ℕ) (E_BO : ℕ → ℝ) (ψ : ℕ → H2R3) (ζ u : ℕ → ℝ → ℝ)
        (uSob : ℕ → TauCeti.Wkp volume halfLineOpens 2 2),
        (∀ n ≥ n₀, E_BO n < 0) ∧
        (∀ n ≥ n₀, E_BO n < E_BO (n + 1)) ∧
        (∀ n ≥ n₀, IsSlowHamiltonianEigenpair p c (E_BO n) (ψ n)) ∧
        (∀ n ≥ n₀,
          IsRadialSWaveEigenpair p c (Real.sqrt (-p.reducedMassY * E_BO n)) (u n) (uSob n)) ∧
        (∀ n ≥ n₀, IsSWaveEigenpair p c (E_BO n) (ζ n) (uSob n)) ∧
        Tendsto E_BO atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ ↦ E_BO n / E_BO (n + 1)) atTop
          (𝓝 (Real.exp (2 * Real.pi / efimovExponent p)))) := by
  let p : MassParams := ⟨10, 1, by norm_num, by norm_num⟩
  let c : ThreeBodyCutoff :=
    { θ := fun r ↦ Real.smoothTransition (1 - r ^ 2)
      r₀ := 1
      hr₀ := zero_lt_one
      smooth := Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))
      at_zero := by simp
      support_bound := fun r hr ↦ Real.smoothTransition.zero_of_nonpos (by nlinarith) }
  have hp : IsEfimovMassRegime p := by
    change 1 / 4 < p.reducedMassY / p.reducedMassX * (Real.lambertW 1) ^ 2
    rw [p.reducedMassY_div_reducedMassX]
    obtain ⟨hW_lo, _⟩ := lambertW_one_bounds
    dsimp [p]; nlinarith
  obtain ⟨h1, h2⟩ := theorem_efimov_born_oppenheimer hp c
  refine ⟨p, c, hp, fun {y} hy ↦ ?_, h2⟩
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hθ : c.θ ‖y‖ < 1 :=
    Real.smoothTransition.lt_one_of_lt_one (by nlinarith [sq_pos_of_pos hy_pos])
  exact h1 hy hθ

end Papers.arxiv_2601_20762

end
