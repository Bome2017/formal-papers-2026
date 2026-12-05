module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jleli, Bessem Samet, "On the
   Zero-Mass Problem of Bandle, Levine, and Zhang", arXiv:2609.22458,
   https://arxiv.org/abs/2609.22458. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ParabolicCapacity.CriticalCutoffs
public import PaperLib.Analysis.PDE.ParabolicCapacity.Estimate

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Perturbed Unit Test Functions, Disjoint-Support Splitting, and Zero-Mass Lower Bounds

Spatial perturbation and disjoint-support test-function machinery on a finite-dimensional real
inner product space `E` for the parabolic capacity proof of blow-up with zero-mass forcing
$\int_E w(x)\,dx = 0$:

1. **Perturbed unit test function** $H_\varepsilon(x) = 1 + \varepsilon \psi(x)$:
   uniform bounds $\tfrac{1}{2} \le H_\varepsilon(x) \le \tfrac{3}{2}$ for small $\varepsilon > 0$,
   smoothness, Laplacian $\Delta H_\varepsilon = \varepsilon \Delta \psi$, zero-mass pairing
   $\int_E w(x)\,H_\varepsilon(x)\,dx = \varepsilon \int_E w(x)\,\psi(x)\,dx$, and the
   $K_2(H_\varepsilon) \le 2^{p'-1} (\int_E |\Delta \psi|^{p'})\,\varepsilon^{p'}$ capacity error
   bound and finiteness.
2. **Disjoint-support perturbed cutoffs** $\phi = H_\varepsilon \theta$:
   additive decomposition $\phi = \theta + \varepsilon \psi$ and
   $\Delta \phi = \Delta \theta + \varepsilon \Delta \psi$ whenever $\theta = 1$ on an open set
   $U \supseteq \mathrm{tsupport}(\psi)$, disjointness of $\mathrm{tsupport}(\Delta \theta)$ from
   $\mathrm{tsupport}(\psi)$ and $\mathrm{tsupport}(\Delta \psi)$, exact splitting of the spatial
   capacity $K_2(\phi) = K_2(\theta) + K_2(H_\varepsilon)$, and $K_0$ mass bound
   $K_0(H \theta) \le \tfrac{3}{2} K_0(\theta)$.
3. **Forcing mass limit and uniform lower bound**:
   dominated convergence $\int_E w(x)\,\theta_R(x)\,dx \to 0$ and
   $\int_E w(x)\,\bar{\theta}_R(x)\,dx \to 0$ as $R \to \infty$ when $\int_E w(x)\,dx = 0$,
   yielding $\int_E w(x)\,\phi_R(x)\,dx \ge \tfrac{1}{2}\varepsilon A$ and
   $\int_E w(x)\,\bar{\phi}_R(x)\,dx \ge \tfrac{1}{2}\varepsilon A$ for all sufficiently large $R$.

## Main declarations

* `TauCeti.PDE.perturbedUnitTest`, `TauCeti.PDE.perturbedUnitTest_mem_Icc_of_bound`,
  `TauCeti.PDE.exists_perturbedUnitTest_mem_Icc`, `TauCeti.PDE.contDiff_perturbedUnitTest`,
  `TauCeti.PDE.laplacian_perturbedUnitTest`, `TauCeti.PDE.integral_mul_perturbedUnitTest_eq`,
  `TauCeti.PDE.spaceProfileCapK2_perturbedUnitTest_le`,
  `TauCeti.PDE.spaceProfileCapK2_perturbedUnitTest_lt_top`: perturbation $H_\varepsilon$ and its
  bounds, mass pairing, and capacity estimate.
* `TauCeti.PDE.perturbedCutoff`, `TauCeti.PDE.perturbedCutoff_nonneg`,
  `TauCeti.PDE.contDiff_perturbedCutoff`, `TauCeti.PDE.hasCompactSupport_perturbedCutoff`,
  `TauCeti.PDE.perturbedCutoff_eq_add`, `TauCeti.PDE.disjoint_tsupport_laplacian_left`,
  `TauCeti.PDE.disjoint_tsupport_laplacian`, `TauCeti.PDE.laplacian_perturbedCutoff_eq_add`,
  `TauCeti.PDE.capDensity_perturbedCutoff_eq_add`,
  `TauCeti.PDE.spaceProfileCapK2_perturbedCutoff_eq_add`,
  `TauCeti.PDE.integrable_perturbedCutoff`, `TauCeti.PDE.spaceProfileCapK0_perturbedCutoff_le`:
  product cutoff $H \theta$ and disjoint-support $K_0 / K_2$ splitting.
* `TauCeti.PDE.exists_tsupport_subset_ball`, `TauCeti.PDE.subcriticalRadialCutoff_eq_one_on_ball`,
  `TauCeti.PDE.criticalLogRadialCutoff_eq_one_on_ball_sqrt`,
  `TauCeti.PDE.tendsto_integral_mul_subcriticalRadialCutoff`,
  `TauCeti.PDE.tendsto_integral_mul_criticalLogRadialCutoff`,
  `TauCeti.PDE.exists_integral_mul_perturbedCutoff_subcritical_ge`,
  `TauCeti.PDE.exists_integral_mul_perturbedCutoff_critical_ge`:
  ball containment, dominated-convergence limits, and asymptotic lower bounds for the forcing
  pairing.

## Source correspondence

* `paper.tex` (Section 2, lines 464–913):
  * `\label{def-A}`, `\label{Heps-bounds}`: `TauCeti.PDE.perturbedUnitTest`,
    `TauCeti.PDE.perturbedUnitTest_mem_Icc_of_bound`,
    `TauCeti.PDE.exists_perturbedUnitTest_mem_Icc`.
  * `\label{weighted-mass}`: `TauCeti.PDE.integral_mul_perturbedUnitTest_eq`.
  * `\label{Heps-error}`: `TauCeti.PDE.laplacian_perturbedUnitTest`,
    `TauCeti.PDE.spaceProfileCapK2_perturbedUnitTest_le`,
    `TauCeti.PDE.spaceProfileCapK2_perturbedUnitTest_lt_top`.
  * `\label{supp-psi-ball}`, `\label{bar-theta-one}`:
    `TauCeti.PDE.exists_tsupport_subset_ball`,
    `TauCeti.PDE.subcriticalRadialCutoff_eq_one_on_ball`,
    `TauCeti.PDE.criticalLogRadialCutoff_eq_one_on_ball_sqrt`.
  * `\label{phiR-decomp}`, `\label{bar-phiR-decomp}`: `TauCeti.PDE.perturbedCutoff_eq_add`.
  * `\label{Delta-phiR}`, `\label{Delta-bar-phiR}`: `TauCeti.PDE.laplacian_perturbedCutoff_eq_add`.
  * `\label{disjoint-supports-psi}`, `\label{bar-disjoint-supports}`:
    `TauCeti.PDE.disjoint_tsupport_laplacian_left`, `TauCeti.PDE.disjoint_tsupport_laplacian`,
    `TauCeti.PDE.capDensity_perturbedCutoff_eq_add`.
  * `\label{phiR-int}`, `\label{bar-phiR-int}`: `TauCeti.PDE.spaceProfileCapK0_perturbedCutoff_le`.
  * `\label{phiR-est}`, `\label{bar-phiR-est}`:
    `TauCeti.PDE.spaceProfileCapK2_perturbedCutoff_eq_add`.
  * `\label{w-phiR-lower}`, `\label{w-bar-phiR-lower}`:
    `TauCeti.PDE.tendsto_integral_mul_subcriticalRadialCutoff`,
    `TauCeti.PDE.tendsto_integral_mul_criticalLogRadialCutoff`,
    `TauCeti.PDE.exists_integral_mul_perturbedCutoff_subcritical_ge`,
    `TauCeti.PDE.exists_integral_mul_perturbedCutoff_critical_ge`.

  Note: `subcriticalRadialCutoff` and `criticalLogRadialCutoff` parameterize the radial profile by
  $\|x\|^2 / R^2$ and $\|x\|^2$, respectively, matching $\theta_R(x) = 1$ on $B(0, R)$ and
  $\bar{\theta}_R(x) = 1$ on $B(0, \sqrt{R})$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Laplacian

namespace TauCeti.PDE

/-! ### 1. Perturbed Unit Test Function $H_\varepsilon$ -/

section PerturbedUnitBasic

variable {E : Type*}

/-- Perturbed constant test function $H_\varepsilon(x) = 1 + \varepsilon \psi(x)$. -/
def perturbedUnitTest (ε : ℝ) (ψ : E → ℝ) (x : E) : ℝ :=
  1 + ε * ψ x

theorem perturbedUnitTest_def (ε : ℝ) (ψ : E → ℝ) :
    perturbedUnitTest ε ψ = fun x ↦ 1 + ε * ψ x :=
  rfl

@[simp, grind =]
theorem perturbedUnitTest_apply (ε : ℝ) (ψ : E → ℝ) (x : E) :
    perturbedUnitTest ε ψ x = 1 + ε * ψ x :=
  rfl

/-- Pointwise bounds `1 / 2 ≤ H_ε x ≤ 3 / 2` whenever `|ε * ψ x| ≤ 1 / 2`. -/
theorem perturbedUnitTest_mem_Icc_of_bound {ε : ℝ} {ψ : E → ℝ} {x : E}
    (hbound : |ε * ψ x| ≤ 1 / 2) :
    1 / 2 ≤ perturbedUnitTest ε ψ x ∧ perturbedUnitTest ε ψ x ≤ 3 / 2 := by
  rw [perturbedUnitTest_apply]
  rw [abs_le] at hbound
  exact ⟨by linarith [hbound.1], by linarith [hbound.2]⟩

end PerturbedUnitBasic

section PerturbedUnitTop

variable {E : Type*} [TopologicalSpace E]

/-- For a continuous compactly supported function `ψ`, there exists `ε₀ > 0` such that
`1 / 2 ≤ perturbedUnitTest ε ψ x ≤ 3 / 2` uniformly in `x : E` for all `ε ∈ (0, ε₀]`. -/
theorem exists_perturbedUnitTest_mem_Icc {ψ : E → ℝ} (hψ_cont : Continuous ψ)
    (hψ_cs : HasCompactSupport ψ) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc 0 ε₀, ∀ x : E,
      1 / 2 ≤ perturbedUnitTest ε ψ x ∧ perturbedUnitTest ε ψ x ≤ 3 / 2 := by
  obtain ⟨C, hC⟩ := hψ_cont.bounded_above_of_compact_support hψ_cs
  refine ⟨1 / (2 * max C 1), by positivity, fun ε hε x ↦ ?_⟩
  have hM : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hψx : |ψ x| ≤ max C 1 := (Real.norm_eq_abs (ψ x) ▸ hC x).trans (le_max_left _ _)
  have hbd : |ε * ψ x| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hε.1]
    calc
      ε * |ψ x| ≤ (1 / (2 * max C 1)) * max C 1 :=
        mul_le_mul hε.2 hψx (abs_nonneg _) (by positivity)
      _ = 1 / 2 := by field_simp [hM.ne']
  exact perturbedUnitTest_mem_Icc_of_bound hbd

end PerturbedUnitTop

section PerturbedUnitNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `perturbedUnitTest ε ψ` inherits `ContDiff ℝ n` regularity from `ψ`. -/
theorem contDiff_perturbedUnitTest {n : WithTop ℕ∞} (ε : ℝ) {ψ : E → ℝ} (hψ : ContDiff ℝ n ψ) :
    ContDiff ℝ n (perturbedUnitTest ε ψ) :=
  contDiff_const.add (contDiff_const.mul hψ)

end PerturbedUnitNormed

section PerturbedUnitMeasure

variable {E : Type*} [TopologicalSpace E] [MeasureSpace E] [OpensMeasurableSpace E]

/-- Zero-mass weighted pairing identity: when `w` is integrable with `∫ x, w x = 0` and `ψ` is
continuous with compact support, `∫ x, w x * H_ε x = ε * ∫ x, w x * ψ x`. -/
theorem integral_mul_perturbedUnitTest_eq {w : E → ℝ} (hw_int : Integrable w)
    (hw_zero : ∫ x : E, w x = 0) (ε : ℝ) {ψ : E → ℝ} (hψ_cont : Continuous ψ)
    (hψ_cs : HasCompactSupport ψ) :
    ∫ x : E, w x * perturbedUnitTest ε ψ x = ε * ∫ x : E, w x * ψ x := by
  obtain ⟨C, hC⟩ := hψ_cont.bounded_above_of_compact_support hψ_cs
  have hwψ_int : Integrable (fun x : E ↦ w x * ψ x) :=
    hw_int.mul_bdd hψ_cont.aestronglyMeasurable (ae_of_all _ hC)
  have heq : (fun x : E ↦ w x * perturbedUnitTest ε ψ x) =
      fun x : E ↦ w x + ε * (w x * ψ x) := by
    ext x
    rw [perturbedUnitTest_apply]
    ring
  rw [heq, integral_add hw_int (hwψ_int.const_mul ε), hw_zero, zero_add, integral_const_mul]

end PerturbedUnitMeasure

section PerturbedUnitInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pointwise Laplacian of the perturbed unit test function:
`Δ (perturbedUnitTest ε ψ) x = ε * Δ ψ x`. -/
theorem laplacian_perturbedUnitTest (ε : ℝ) {ψ : E → ℝ} (x : E) (hψ : ContDiffAt ℝ 2 ψ x) :
    Δ (perturbedUnitTest ε ψ) x = ε * Δ ψ x := by
  have hfun : perturbedUnitTest ε ψ = (fun _ : E ↦ (1 : ℝ)) + (ε • ψ) := by
    ext y
    simp [perturbedUnitTest_apply, smul_eq_mul]
  have hsmul : ContDiffAt ℝ 2 (ε • ψ) x := by
    change ContDiffAt ℝ 2 (fun y : E ↦ ε • ψ y) x
    exact (contDiffAt_const (c := ε)).smul hψ
  rw [hfun, contDiffAt_const.laplacian_add hsmul, InnerProductSpace.laplacian_const,
    Pi.zero_apply, zero_add]
  simpa [smul_eq_mul] using InnerProductSpace.laplacian_smul ε hψ

variable [MeasurableSpace E] [BorelSpace E]

private lemma spaceProfileCapK2_perturbedUnitTest_le_abs {p : ℝ} (hp : 1 < p) (ε : ℝ)
    {ψ : E → ℝ} (hψ_cd : ContDiff ℝ 2 ψ) (hψ_cs : HasCompactSupport ψ)
    (hH : ∀ x : E, 1 / 2 ≤ perturbedUnitTest ε ψ x) :
    spaceProfileCapK2 p (perturbedUnitTest ε ψ) ≤
      ENNReal.ofReal (2 ^ (Real.conjExponent p - 1) *
        (∫ x : E, |Δ ψ x| ^ Real.conjExponent p) * |ε| ^ Real.conjExponent p) := by
  set q := Real.conjExponent p
  have hq1 : 1 < q := (Real.HolderConjugate.conjExponent hp).symm.lt
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hq_sub : 0 ≤ q - 1 := (sub_pos.mpr hq1).le
  have hhalf_inv : ((1 / 2 : ℝ) ^ (q - 1))⁻¹ = 2 ^ (q - 1) := by
    rw [one_div, Real.inv_rpow zero_le_two, inv_inv]
  have hpt : ∀ x : E,
      capDensity p (Δ (perturbedUnitTest ε ψ) x) (perturbedUnitTest ε ψ x) ≤
        ENNReal.ofReal (2 ^ (q - 1) * |ε| ^ q) * ENNReal.ofReal (|Δ ψ x| ^ q) := by
    intro x
    have hHx : 0 < perturbedUnitTest ε ψ x := lt_of_lt_of_le (by norm_num) (hH x)
    have hmul_eq : ENNReal.ofReal (2 ^ (q - 1) * |ε| ^ q) * ENNReal.ofReal (|Δ ψ x| ^ q) =
        ENNReal.ofReal (2 ^ (q - 1) * |ε| ^ q * |Δ ψ x| ^ q) :=
      (ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg zero_le_two _)
        (Real.rpow_nonneg (abs_nonneg ε) _))).symm
    rw [capDensity_of_pos hp hHx, laplacian_perturbedUnitTest ε x hψ_cd.contDiffAt, hmul_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow_den : (1 / 2 : ℝ) ^ (q - 1) ≤ (perturbedUnitTest ε ψ x) ^ (q - 1) :=
      Real.rpow_le_rpow (by norm_num) (hH x) hq_sub
    have hnum : |ε * Δ ψ x| ^ q = |ε| ^ q * |Δ ψ x| ^ q := by
      rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    calc
      |ε * Δ ψ x| ^ q / (perturbedUnitTest ε ψ x) ^ (q - 1)
        ≤ |ε * Δ ψ x| ^ q / (1 / 2 : ℝ) ^ (q - 1) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
            (Real.rpow_pos_of_pos (by norm_num) _) hpow_den
      _ = (|ε| ^ q * |Δ ψ x| ^ q) * ((1 / 2 : ℝ) ^ (q - 1))⁻¹ := by rw [hnum, div_eq_mul_inv]
      _ = 2 ^ (q - 1) * |ε| ^ q * |Δ ψ x| ^ q := by rw [hhalf_inv]; ring
  have hg_cont : Continuous (fun x : E ↦ |Δ ψ x| ^ q) :=
    hψ_cd.continuous_laplacian.abs.rpow_const fun _ ↦ Or.inr hq0.le
  have hg_cs : HasCompactSupport (fun x : E ↦ |Δ ψ x| ^ q) :=
    hψ_cs.laplacian.comp_left (g := fun t : ℝ ↦ |t| ^ q) (by simp [Real.zero_rpow hq0.ne'])
  have hg_int : Integrable (fun x : E ↦ |Δ ψ x| ^ q) :=
    hg_cont.integrable_of_hasCompactSupport hg_cs
  have hg_lint : ∫⁻ x : E, ENNReal.ofReal (|Δ ψ x| ^ q) =
      ENNReal.ofReal (∫ x : E, |Δ ψ x| ^ q) :=
    (ofReal_integral_eq_lintegral_ofReal hg_int
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).symm
  rw [spaceProfileCapK2_def]
  calc
    ∫⁻ x : E, capDensity p (Δ (perturbedUnitTest ε ψ) x) (perturbedUnitTest ε ψ x)
      ≤ ∫⁻ x : E, ENNReal.ofReal (2 ^ (q - 1) * |ε| ^ q) * ENNReal.ofReal (|Δ ψ x| ^ q) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (2 ^ (q - 1) * |ε| ^ q) * ∫⁻ x : E, ENNReal.ofReal (|Δ ψ x| ^ q) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (2 ^ (q - 1) * |ε| ^ q) * ENNReal.ofReal (∫ x : E, |Δ ψ x| ^ q) := by
        rw [hg_lint]
    _ = ENNReal.ofReal (2 ^ (q - 1) * (∫ x : E, |Δ ψ x| ^ q) * |ε| ^ q) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg zero_le_two _)
          (Real.rpow_nonneg (abs_nonneg ε) _))]
        congr 1
        ring

/-- Spatial capacity bound for the perturbed unit test function: when `1 < p`, `0 ≤ ε`,
`ψ ∈ C_c^2(E)`, and `1 / 2 ≤ H_ε`,
`K_2(H_ε) ≤ 2 ^ (p' - 1) * (∫ x, |Δ ψ x| ^ p') * ε ^ p'`. -/
theorem spaceProfileCapK2_perturbedUnitTest_le {p : ℝ} (hp : 1 < p) {ε : ℝ} (hε : 0 ≤ ε)
    {ψ : E → ℝ} (hψ_cd : ContDiff ℝ 2 ψ) (hψ_cs : HasCompactSupport ψ)
    (hH : ∀ x : E, 1 / 2 ≤ perturbedUnitTest ε ψ x) :
    spaceProfileCapK2 p (perturbedUnitTest ε ψ) ≤
      ENNReal.ofReal (2 ^ (Real.conjExponent p - 1) *
        (∫ x : E, |Δ ψ x| ^ Real.conjExponent p) * ε ^ Real.conjExponent p) := by
  simpa [abs_of_nonneg hε] using
    spaceProfileCapK2_perturbedUnitTest_le_abs hp ε hψ_cd hψ_cs hH

/-- Finiteness of `K_2(H_ε)` whenever `1 < p`, `ψ ∈ C_c^2(E)`, and `1 / 2 ≤ H_ε`. -/
theorem spaceProfileCapK2_perturbedUnitTest_lt_top {p : ℝ} (hp : 1 < p) {ε : ℝ} {ψ : E → ℝ}
    (hψ_cd : ContDiff ℝ 2 ψ) (hψ_cs : HasCompactSupport ψ)
    (hH : ∀ x : E, 1 / 2 ≤ perturbedUnitTest ε ψ x) :
    spaceProfileCapK2 p (perturbedUnitTest ε ψ) < ⊤ :=
  (spaceProfileCapK2_perturbedUnitTest_le_abs hp ε hψ_cd hψ_cs hH).trans_lt ENNReal.ofReal_lt_top

end PerturbedUnitInner

/-! ### 2. Perturbed Cutoffs and Disjoint-Support Splitting -/

section PerturbedCutoffBasic

variable {E : Type*}

/-- Product cutoff $\phi(x) = H(x)\,\theta(x)$. -/
def perturbedCutoff (H θ : E → ℝ) (x : E) : ℝ :=
  H x * θ x

theorem perturbedCutoff_def (H θ : E → ℝ) :
    perturbedCutoff H θ = fun x ↦ H x * θ x :=
  rfl

@[simp, grind =]
theorem perturbedCutoff_apply (H θ : E → ℝ) (x : E) :
    perturbedCutoff H θ x = H x * θ x :=
  rfl

/-- `perturbedCutoff H θ` is nonnegative when both `H` and `θ` are nonnegative. -/
theorem perturbedCutoff_nonneg {H θ : E → ℝ} (hH : ∀ x, 0 ≤ H x) (hθ : ∀ x, 0 ≤ θ x) (x : E) :
    0 ≤ perturbedCutoff H θ x :=
  mul_nonneg (hH x) (hθ x)

end PerturbedCutoffBasic

section PerturbedCutoffTop

variable {E : Type*} [TopologicalSpace E]

/-- `perturbedCutoff H θ` has compact support whenever `θ` has compact support. -/
theorem hasCompactSupport_perturbedCutoff (H : E → ℝ) {θ : E → ℝ} (hθ : HasCompactSupport θ) :
    HasCompactSupport (perturbedCutoff H θ) :=
  hθ.mul_left

/-- Additive decomposition `perturbedCutoff (perturbedUnitTest ε ψ) θ x = θ x + ε * ψ x` when
`θ = 1` on a set containing `tsupport ψ`. -/
theorem perturbedCutoff_eq_add (ε : ℝ) {ψ θ : E → ℝ} {U : Set E}
    (hψU : tsupport ψ ⊆ U) (hθU : ∀ x ∈ U, θ x = 1) (x : E) :
    perturbedCutoff (perturbedUnitTest ε ψ) θ x = θ x + ε * ψ x := by
  rw [perturbedCutoff_apply, perturbedUnitTest_apply]
  by_cases hx : x ∈ tsupport ψ
  · rw [hθU x (hψU hx), mul_one]
  · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, add_zero, one_mul, add_zero]

end PerturbedCutoffTop

section PerturbedCutoffNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `perturbedCutoff H θ` inherits `ContDiff ℝ n` regularity from `H` and `θ`. -/
theorem contDiff_perturbedCutoff {n : WithTop ℕ∞} {H θ : E → ℝ}
    (hH : ContDiff ℝ n H) (hθ : ContDiff ℝ n θ) :
    ContDiff ℝ n (perturbedCutoff H θ) :=
  hH.mul hθ

end PerturbedCutoffNormed

section PerturbedCutoffDisjointInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma laplacian_eq_zero_nhds_of_mem {θ : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hθU : ∀ x ∈ U, θ x = 1) {x : E} (hx : x ∈ U) :
    Δ θ =ᶠ[𝓝 x] 0 := by
  have hev : θ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hθU y hy
  have hΔ := InnerProductSpace.laplacian_congr_nhds hev
  simpa [InnerProductSpace.laplacian_const] using hΔ

/-- Disjointness of `tsupport (Δ θ)` and `tsupport ψ` when `θ = 1` on an open neighborhood `U`
of `tsupport ψ`. -/
theorem disjoint_tsupport_laplacian_left {ψ θ : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hψU : tsupport ψ ⊆ U) (hθU : ∀ x ∈ U, θ x = 1) :
    Disjoint (tsupport (Δ θ)) (tsupport ψ) := by
  refine Set.disjoint_left.mpr fun x hxΔ hxψ ↦ ?_
  have hnot : x ∉ tsupport (Δ θ) :=
    notMem_tsupport_iff_eventuallyEq.mpr (laplacian_eq_zero_nhds_of_mem hU hθU (hψU hxψ))
  exact hnot hxΔ

/-- Disjointness of `tsupport (Δ θ)` and `tsupport (Δ ψ)` when `θ = 1` on an open neighborhood `U`
of `tsupport ψ`. -/
theorem disjoint_tsupport_laplacian {ψ θ : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hψU : tsupport ψ ⊆ U) (hθU : ∀ x ∈ U, θ x = 1) :
    Disjoint (tsupport (Δ θ)) (tsupport (Δ ψ)) :=
  (disjoint_tsupport_laplacian_left hU hψU hθU).mono_right (TauCeti.tsupport_laplacian_subset ψ)

/-- Additive Laplacian splitting `Δ (H_ε * θ) x = Δ θ x + ε * Δ ψ x` when `θ = 1` on an open
set containing `tsupport ψ`. -/
theorem laplacian_perturbedCutoff_eq_add (ε : ℝ) {ψ θ : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hψU : tsupport ψ ⊆ U) (hθU : ∀ x ∈ U, θ x = 1)
    (x : E) (hψ : ContDiffAt ℝ 2 ψ x) :
    Δ (perturbedCutoff (perturbedUnitTest ε ψ) θ) x = Δ θ x + ε * Δ ψ x := by
  by_cases hx : x ∈ U
  · have hθ_zero : Δ θ x = 0 := (laplacian_eq_zero_nhds_of_mem hU hθU hx).eq_of_nhds
    have hphi_eq : perturbedCutoff (perturbedUnitTest ε ψ) θ =ᶠ[𝓝 x] perturbedUnitTest ε ψ := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [perturbedCutoff_apply, hθU y hy, mul_one]
    rw [(InnerProductSpace.laplacian_congr_nhds hphi_eq).eq_of_nhds,
      laplacian_perturbedUnitTest ε x hψ, hθ_zero, zero_add]
  · have hxψ : x ∉ tsupport ψ := fun hmem ↦ hx (hψU hmem)
    have hψ_ev : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxψ
    have hΔψ_zero : Δ ψ x = 0 := by
      have hΔ := InnerProductSpace.laplacian_congr_nhds hψ_ev
      simpa [Pi.zero_def, InnerProductSpace.laplacian_const] using hΔ.eq_of_nhds
    have hphi_eq : perturbedCutoff (perturbedUnitTest ε ψ) θ =ᶠ[𝓝 x] θ := by
      filter_upwards [hψ_ev] with y hy
      simp [perturbedCutoff_apply, perturbedUnitTest_apply, hy]
    rw [(InnerProductSpace.laplacian_congr_nhds hphi_eq).eq_of_nhds, hΔψ_zero, mul_zero, add_zero]

/-- Pointwise capacity density splitting for `H_ε * θ` when `θ = 1` on an open neighborhood `U`
of `tsupport ψ`. -/
theorem capDensity_perturbedCutoff_eq_add {p : ℝ} (hp : 1 < p) (ε : ℝ) {ψ θ : E → ℝ}
    {U : Set E} (hU : IsOpen U) (hψU : tsupport ψ ⊆ U) (hθU : ∀ x ∈ U, θ x = 1) (x : E) :
    capDensity p (Δ (perturbedCutoff (perturbedUnitTest ε ψ) θ) x)
        (perturbedCutoff (perturbedUnitTest ε ψ) θ x) =
      capDensity p (Δ θ x) (θ x) +
        capDensity p (Δ (perturbedUnitTest ε ψ) x) (perturbedUnitTest ε ψ x) := by
  by_cases hx : x ∈ U
  · have hθ_zero : Δ θ x = 0 := (laplacian_eq_zero_nhds_of_mem hU hθU hx).eq_of_nhds
    have hphi_eq : perturbedCutoff (perturbedUnitTest ε ψ) θ =ᶠ[𝓝 x] perturbedUnitTest ε ψ := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [perturbedCutoff_apply, hθU y hy, mul_one]
    rw [(InnerProductSpace.laplacian_congr_nhds hphi_eq).eq_of_nhds, hphi_eq.eq_of_nhds, hθ_zero,
      capDensity_zero_deriv p (θ x) (hp := hp), zero_add]
  · have hxψ : x ∉ tsupport ψ := fun hmem ↦ hx (hψU hmem)
    have hψ_ev : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxψ
    have hH_ev : perturbedUnitTest ε ψ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hψ_ev] with y hy
      simp [perturbedUnitTest_apply, hy]
    have hH_zero : Δ (perturbedUnitTest ε ψ) x = 0 := by
      have hΔ := InnerProductSpace.laplacian_congr_nhds hH_ev
      simpa [InnerProductSpace.laplacian_const] using hΔ.eq_of_nhds
    have hphi_eq : perturbedCutoff (perturbedUnitTest ε ψ) θ =ᶠ[𝓝 x] θ := by
      filter_upwards [hH_ev] with y hy
      rw [perturbedCutoff_apply, hy, one_mul]
    rw [(InnerProductSpace.laplacian_congr_nhds hphi_eq).eq_of_nhds, hphi_eq.eq_of_nhds,
      hH_zero, capDensity_zero_deriv p (perturbedUnitTest ε ψ x) (hp := hp), add_zero]

variable [MeasurableSpace E] [BorelSpace E]

/-- Spatial capacity splitting $K_2(H_\varepsilon \theta) = K_2(\theta) + K_2(H_\varepsilon)$
when `θ = 1` on an open set `U` containing `tsupport ψ` and `ψ ∈ C^2(E)`. -/
theorem spaceProfileCapK2_perturbedCutoff_eq_add {p : ℝ} (hp : 1 < p) (ε : ℝ)
    {ψ θ : E → ℝ} {U : Set E} (hU : IsOpen U) (hψU : tsupport ψ ⊆ U)
    (hθU : ∀ x ∈ U, θ x = 1) (hψ : ContDiff ℝ 2 ψ) :
    spaceProfileCapK2 p (perturbedCutoff (perturbedUnitTest ε ψ) θ) =
      spaceProfileCapK2 p θ + spaceProfileCapK2 p (perturbedUnitTest ε ψ) := by
  rw [spaceProfileCapK2_def, spaceProfileCapK2_def, spaceProfileCapK2_def]
  simp_rw [capDensity_perturbedCutoff_eq_add hp ε hU hψU hθU]
  have hH_cd : ContDiff ℝ 2 (perturbedUnitTest ε ψ) := contDiff_perturbedUnitTest ε hψ
  have hg_meas : Measurable fun x : E ↦
      capDensity p (Δ (perturbedUnitTest ε ψ) x) (perturbedUnitTest ε ψ x) :=
    TauCeti.PDE.measurable_capDensity hH_cd.continuous_laplacian hH_cd.continuous
  exact lintegral_add_right _ hg_meas

end PerturbedCutoffDisjointInner

section PerturbedCutoffMass

/-- Integrability of `perturbedCutoff H θ` when `H` is continuous and uniformly bounded and `θ`
is integrable. -/
theorem integrable_perturbedCutoff {E : Type*} [TopologicalSpace E] [MeasureSpace E]
    [OpensMeasurableSpace E] {H θ : E → ℝ} {C : ℝ} (hH_cont : Continuous H)
    (hH_bound : ∀ x, |H x| ≤ C) (hθ_int : Integrable θ) :
    Integrable (perturbedCutoff H θ) := by
  rw [perturbedCutoff_def]
  exact hθ_int.bdd_mul hH_cont.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hH_bound x)

/-- Upper bound on the spatial mass $K_0(H \theta) \le \frac{3}{2} K_0(\theta)$ when `H ≤ 3 / 2`,
`0 ≤ θ`, and `θ` is integrable. -/
theorem spaceProfileCapK0_perturbedCutoff_le {E : Type*} [MeasureSpace E] {H θ : E → ℝ}
    (hH : ∀ x, H x ≤ 3 / 2) (hθ_nn : ∀ x, 0 ≤ θ x) (hθ_int : Integrable θ) :
    spaceProfileCapK0 (perturbedCutoff H θ) ≤ (3 / 2) * spaceProfileCapK0 θ := by
  rw [spaceProfileCapK0_def, spaceProfileCapK0_def]
  by_cases hInt : Integrable (perturbedCutoff H θ)
  · rw [← integral_const_mul]
    exact integral_mono hInt (hθ_int.const_mul (3 / 2)) fun x ↦ by
      rw [perturbedCutoff_apply]
      exact mul_le_mul_of_nonneg_right (hH x) (hθ_nn x)
  · rw [integral_undef hInt]
    exact mul_nonneg (by norm_num) (integral_nonneg hθ_nn)

end PerturbedCutoffMass

/-! ### 3. Ball Containment, Forcing Mass Limit, and Lower Bound -/

section SupportBallsAndMassLimit

section BallContainment

variable {E : Type*} [NormedAddCommGroup E]

/-- Any compactly supported function `ψ` has topological support inside an open ball
`Metric.ball 0 R₀` for some `R₀ > 0`. -/
theorem exists_tsupport_subset_ball {ψ : E → ℝ} (hψ : HasCompactSupport ψ) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ tsupport ψ ⊆ Metric.ball (0 : E) R₀ := by
  obtain ⟨R, hR⟩ := hψ.isCompact.isBounded.subset_closedBall (0 : E)
  refine ⟨max R 0 + 1, by positivity, hR.trans (Metric.closedBall_subset_ball ?_)⟩
  linarith [le_max_left R 0]

/-- `subcriticalRadialCutoff ξ k R` equals `1` on `Metric.ball 0 R` when `0 < R` and
`ξ = 1` on `(-∞, 1]`. -/
theorem subcriticalRadialCutoff_eq_one_on_ball {ξ : ℝ → ℝ} (hξ_one : ∀ s ≤ 1, ξ s = 1)
    (k : ℕ) {R : ℝ} (hR : 0 < R) :
    ∀ x ∈ Metric.ball (0 : E) R, subcriticalRadialCutoff ξ k R x = 1 := fun _ hx ↦
  subcriticalRadialCutoff_eq_one_of_norm_le hξ_one k hR (mem_ball_zero_iff.mp hx).le

/-- `criticalLogRadialCutoff ζ k R` equals `1` on `Metric.ball 0 (Real.sqrt R)` when `0 < R`. -/
theorem criticalLogRadialCutoff_eq_one_on_ball_sqrt (ζ : ℝ → ℝ) (k : ℕ) {R : ℝ} (hR : 0 < R) :
    ∀ x ∈ Metric.ball (0 : E) (Real.sqrt R), criticalLogRadialCutoff ζ k R x = 1 := fun _ hx ↦
  criticalLogRadialCutoff_eq_one_of_norm_le_sqrt ζ k hR.le (mem_ball_zero_iff.mp hx).le

end BallContainment

section ForcingMassLimit

variable {E : Type*} [NormedAddCommGroup E] [MeasureSpace E] [OpensMeasurableSpace E]

private lemma integrable_mul_subcriticalRadialCutoff {w : E → ℝ} (hw_int : Integrable w)
    {ξ : ℝ → ℝ} (hξ_cont : Continuous ξ) (hξ_nn : ∀ s, 0 ≤ ξ s) (hξ_le : ∀ s, ξ s ≤ 1)
    (k : ℕ) (R : ℝ) :
    Integrable (fun x : E ↦ w x * subcriticalRadialCutoff ξ k R x) := by
  have hcont : Continuous (subcriticalRadialCutoff (E := E) ξ k R) := by
    have hfun : subcriticalRadialCutoff (E := E) ξ k R = fun x ↦ ξ (‖x‖ ^ 2 / R ^ 2) ^ k :=
      funext (subcriticalRadialCutoff_apply ξ k R)
    rw [hfun]
    exact (hξ_cont.comp ((continuous_norm.pow 2).div_const _)).pow k
  refine hw_int.mul_bdd (c := 1) hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (subcriticalRadialCutoff_nonneg hξ_nn k R x)]
  exact subcriticalRadialCutoff_le_one hξ_nn hξ_le k R x

private lemma measurable_criticalLogRadialCutoff {ζ : ℝ → ℝ} (hζ_cont : Continuous ζ)
    (k : ℕ) (R : ℝ) :
    Measurable (criticalLogRadialCutoff (E := E) ζ k R) := by
  have hfun : criticalLogRadialCutoff (E := E) ζ k R =
      fun x ↦ (if ‖x‖ ^ 2 ≤ R then 1 else ζ (Real.log (‖x‖ ^ 2) / Real.log R - 1)) ^ k := by
    ext x
    rw [criticalLogRadialCutoff_apply, logRadialProfile_def]
  rw [hfun]
  have hnorm2 : Measurable (fun x : E ↦ ‖x‖ ^ 2) := (continuous_norm.pow 2).measurable
  have hlog : Measurable (fun s : ℝ ↦ ζ (Real.log s / Real.log R - 1)) :=
    hζ_cont.measurable.comp ((Real.measurable_log.div_const _).sub_const _)
  exact ((Measurable.ite measurableSet_Iic measurable_const hlog).comp hnorm2).pow_const k

private lemma integrable_mul_criticalLogRadialCutoff {w : E → ℝ} (hw_int : Integrable w)
    {ζ : ℝ → ℝ} (hζ_cont : Continuous ζ) (hζ_nn : ∀ s, 0 ≤ ζ s) (hζ_le : ∀ s, ζ s ≤ 1)
    (k : ℕ) (R : ℝ) :
    Integrable (fun x : E ↦ w x * criticalLogRadialCutoff ζ k R x) := by
  refine hw_int.mul_bdd (c := 1)
    (measurable_criticalLogRadialCutoff hζ_cont k R).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (criticalLogRadialCutoff_nonneg hζ_nn k R x)]
  exact criticalLogRadialCutoff_le_one hζ_nn hζ_le k R x

/-- Dominated convergence for zero-mass forcing tested against `subcriticalRadialCutoff`:
`∫ x, w x * subcriticalRadialCutoff ξ k R x → 0` as `R → ∞`. -/
theorem tendsto_integral_mul_subcriticalRadialCutoff {w : E → ℝ} (hw_int : Integrable w)
    (hw_zero : ∫ x : E, w x = 0) {ξ : ℝ → ℝ} (hξ_cont : Continuous ξ)
    (hξ_nn : ∀ s, 0 ≤ ξ s) (hξ_le : ∀ s, ξ s ≤ 1) (hξ_one : ∀ s ≤ 1, ξ s = 1) (k : ℕ) :
    Tendsto (fun R : ℝ ↦ ∫ x : E, w x * subcriticalRadialCutoff ξ k R x) atTop (𝓝 0) := by
  have hmeas : ∀ᶠ R : ℝ in atTop,
      AEStronglyMeasurable (fun x : E ↦ w x * subcriticalRadialCutoff ξ k R x) volume :=
    Eventually.of_forall fun R ↦
      (integrable_mul_subcriticalRadialCutoff
        hw_int hξ_cont hξ_nn hξ_le k R).aestronglyMeasurable
  have hbound : ∀ᶠ R : ℝ in atTop,
      ∀ᵐ x : E ∂volume, ‖w x * subcriticalRadialCutoff ξ k R x‖ ≤ ‖w x‖ :=
    Eventually.of_forall fun R ↦ ae_of_all _ fun x ↦ by
      rw [norm_mul, Real.norm_of_nonneg (subcriticalRadialCutoff_nonneg hξ_nn k R x)]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (subcriticalRadialCutoff_le_one hξ_nn hξ_le k R x)
  have hlim : ∀ᵐ x : E ∂volume,
      Tendsto (fun R : ℝ ↦ w x * subcriticalRadialCutoff ξ k R x) atTop (𝓝 (w x)) := by
    refine ae_of_all _ fun x ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (max ‖x‖ 1)] with R hR
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hR)
    have hxR : ‖x‖ ≤ R := (le_max_left _ _).trans hR
    rw [subcriticalRadialCutoff_eq_one_of_norm_le hξ_one k hRpos hxR, mul_one]
  simpa [hw_zero] using
    tendsto_integral_filter_of_dominated_convergence (fun x : E ↦ ‖w x‖)
      hmeas hbound hw_int.norm hlim

/-- Dominated convergence for zero-mass forcing tested against `criticalLogRadialCutoff`:
`∫ x, w x * criticalLogRadialCutoff ζ k R x → 0` as `R → ∞`. -/
theorem tendsto_integral_mul_criticalLogRadialCutoff {w : E → ℝ} (hw_int : Integrable w)
    (hw_zero : ∫ x : E, w x = 0) {ζ : ℝ → ℝ} (hζ_cont : Continuous ζ)
    (hζ_nn : ∀ s, 0 ≤ ζ s) (hζ_le : ∀ s, ζ s ≤ 1) (k : ℕ) :
    Tendsto (fun R : ℝ ↦ ∫ x : E, w x * criticalLogRadialCutoff ζ k R x) atTop (𝓝 0) := by
  have hmeas : ∀ᶠ R : ℝ in atTop,
      AEStronglyMeasurable (fun x : E ↦ w x * criticalLogRadialCutoff ζ k R x) volume :=
    Eventually.of_forall fun R ↦
      (integrable_mul_criticalLogRadialCutoff hw_int hζ_cont hζ_nn hζ_le k R).aestronglyMeasurable
  have hbound : ∀ᶠ R : ℝ in atTop,
      ∀ᵐ x : E ∂volume, ‖w x * criticalLogRadialCutoff ζ k R x‖ ≤ ‖w x‖ :=
    Eventually.of_forall fun R ↦ ae_of_all _ fun x ↦ by
      rw [norm_mul, Real.norm_of_nonneg (criticalLogRadialCutoff_nonneg hζ_nn k R x)]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (criticalLogRadialCutoff_le_one hζ_nn hζ_le k R x)
  have hlim : ∀ᵐ x : E ∂volume,
      Tendsto (fun R : ℝ ↦ w x * criticalLogRadialCutoff ζ k R x) atTop (𝓝 (w x)) := by
    refine ae_of_all _ fun x ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (max (‖x‖ ^ 2) 1)] with R hR
    have hRnn : 0 ≤ R := zero_le_one.trans ((le_max_right _ _).trans hR)
    have hxR : ‖x‖ ≤ Real.sqrt R := Real.le_sqrt_of_sq_le ((le_max_left _ _).trans hR)
    rw [criticalLogRadialCutoff_eq_one_of_norm_le_sqrt ζ k hRnn hxR, mul_one]
  simpa [hw_zero] using tendsto_integral_filter_of_dominated_convergence (fun x : E ↦ ‖w x‖)
    hmeas hbound hw_int.norm hlim

private lemma exists_integral_mul_perturbedCutoff_ge_of_tendsto {w : E → ℝ}
    (hw_int : Integrable w) {ε : ℝ} (hε : 0 < ε) {ψ : E → ℝ} (hψ_cont : Continuous ψ)
    (hψ_cs : HasCompactSupport ψ) (hA : 0 < ∫ x : E, w x * ψ x) (θ : ℝ → E → ℝ)
    (hθ_int : ∀ R : ℝ, Integrable (fun x : E ↦ w x * θ R x))
    (hθ_lim : Tendsto (fun R : ℝ ↦ ∫ x : E, w x * θ R x) atTop (𝓝 0))
    (hθ_one : ∀ᶠ R : ℝ in atTop, ∀ x ∈ tsupport ψ, θ R x = 1) :
    ∃ R₁ : ℝ, ∀ R ≥ R₁,
      ε * (∫ x : E, w x * ψ x) / 2 ≤
        ∫ x : E, w x * perturbedCutoff (perturbedUnitTest ε ψ) (θ R) x := by
  obtain ⟨C, hC⟩ := hψ_cont.bounded_above_of_compact_support hψ_cs
  have hwψ_int : Integrable (fun x : E ↦ w x * ψ x) :=
    hw_int.mul_bdd hψ_cont.aestronglyMeasurable (ae_of_all _ hC)
  have hneg : -(ε * (∫ x : E, w x * ψ x) / 2) < 0 := neg_lt_zero.mpr (by positivity)
  have hlim_ev : ∀ᶠ R : ℝ in atTop, -(ε * (∫ x : E, w x * ψ x) / 2) ≤ ∫ x : E, w x * θ R x :=
    (hθ_lim.eventually (Ioi_mem_nhds hneg)).mono fun _ h ↦ h.le
  refine eventually_atTop.mp ((hθ_one.and hlim_ev).mono fun R ⟨hR_one, hR_int⟩ ↦ ?_)
  have heq : (fun x : E ↦ w x * perturbedCutoff (perturbedUnitTest ε ψ) (θ R) x) =
      fun x : E ↦ w x * θ R x + ε * (w x * ψ x) := by
    ext x
    rw [perturbedCutoff_eq_add ε (U := tsupport ψ) subset_rfl hR_one x]
    ring
  rw [heq, integral_add (hθ_int R) (hwψ_int.const_mul ε), integral_const_mul]
  linarith

/-- Uniform lower bound `ε * A / 2 ≤ ∫ x, w x * (H_ε * θ_R) x` for all sufficiently large `R`
in the subcritical radial cutoff case. -/
theorem exists_integral_mul_perturbedCutoff_subcritical_ge {w : E → ℝ} (hw_int : Integrable w)
    (hw_zero : ∫ x : E, w x = 0) {ε : ℝ} (hε : 0 < ε) {ψ : E → ℝ} (hψ_cont : Continuous ψ)
    (hψ_cs : HasCompactSupport ψ) (hA : 0 < ∫ x : E, w x * ψ x) {ξ : ℝ → ℝ}
    (hξ_cont : Continuous ξ) (hξ_nn : ∀ s, 0 ≤ ξ s) (hξ_le : ∀ s, ξ s ≤ 1)
    (hξ_one : ∀ s ≤ 1, ξ s = 1) (k : ℕ) :
    ∃ R₁ : ℝ, ∀ R ≥ R₁,
      ε * (∫ x : E, w x * ψ x) / 2 ≤
        ∫ x : E, w x *
          perturbedCutoff (perturbedUnitTest ε ψ) (subcriticalRadialCutoff ξ k R) x := by
  obtain ⟨R₀, hR₀, hsupp⟩ := exists_tsupport_subset_ball hψ_cs
  have hθ_one : ∀ᶠ R : ℝ in atTop,
      ∀ x ∈ tsupport ψ, subcriticalRadialCutoff (E := E) ξ k R x = 1 := by
    refine (eventually_ge_atTop R₀).mono fun R hR x hx ↦ ?_
    exact subcriticalRadialCutoff_eq_one_on_ball hξ_one k (hR₀.trans_le hR) x
      (Metric.ball_subset_ball hR (hsupp hx))
  exact exists_integral_mul_perturbedCutoff_ge_of_tendsto hw_int hε hψ_cont hψ_cs hA
    (subcriticalRadialCutoff ξ k)
    (integrable_mul_subcriticalRadialCutoff hw_int hξ_cont hξ_nn hξ_le k)
    (tendsto_integral_mul_subcriticalRadialCutoff hw_int hw_zero hξ_cont hξ_nn hξ_le hξ_one k)
    hθ_one

/-- Uniform lower bound `ε * A / 2 ≤ ∫ x, w x * (H_ε * θ̄_R) x` for all sufficiently large `R`
in the critical logarithmic radial cutoff case. -/
theorem exists_integral_mul_perturbedCutoff_critical_ge {w : E → ℝ} (hw_int : Integrable w)
    (hw_zero : ∫ x : E, w x = 0) {ε : ℝ} (hε : 0 < ε) {ψ : E → ℝ} (hψ_cont : Continuous ψ)
    (hψ_cs : HasCompactSupport ψ) (hA : 0 < ∫ x : E, w x * ψ x) {ζ : ℝ → ℝ}
    (hζ_cont : Continuous ζ) (hζ_nn : ∀ s, 0 ≤ ζ s) (hζ_le : ∀ s, ζ s ≤ 1) (k : ℕ) :
    ∃ R₁ : ℝ, ∀ R ≥ R₁,
      ε * (∫ x : E, w x * ψ x) / 2 ≤
        ∫ x : E, w x *
          perturbedCutoff (perturbedUnitTest ε ψ) (criticalLogRadialCutoff ζ k R) x := by
  obtain ⟨R₀, hR₀, hsupp⟩ := exists_tsupport_subset_ball hψ_cs
  have hθ_one : ∀ᶠ R : ℝ in atTop,
      ∀ x ∈ tsupport ψ, criticalLogRadialCutoff (E := E) ζ k R x = 1 := by
    refine (eventually_ge_atTop (max (R₀ ^ 2) 1)).mono fun R hR x hx ↦ ?_
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hR)
    have hsqrt : R₀ ≤ Real.sqrt R := Real.le_sqrt_of_sq_le ((le_max_left _ _).trans hR)
    exact criticalLogRadialCutoff_eq_one_on_ball_sqrt ζ k hRpos x
      (Metric.ball_subset_ball hsqrt (hsupp hx))
  exact exists_integral_mul_perturbedCutoff_ge_of_tendsto hw_int hε hψ_cont hψ_cs hA
    (criticalLogRadialCutoff ζ k)
    (integrable_mul_criticalLogRadialCutoff hw_int hζ_cont hζ_nn hζ_le k)
    (tendsto_integral_mul_criticalLogRadialCutoff hw_int hw_zero hζ_cont hζ_nn hζ_le k)
    hθ_one

end ForcingMassLimit

end SupportBallsAndMassLimit

end TauCeti.PDE
