module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chien V. Le and Kristof Cools,
   "Suppressing Low-Frequency Cancellation Errors in Far-Field Computation with the MFIE,
   Müller, and Multitrace Müller Integral Equations", arXiv:2608.08314 (v1),
   https://arxiv.org/abs/2608.08314. Original paper copyright (c) 2026 Chien V. Le and Kristof
   Cools, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.BoundaryElement.MaxwellPlaneWave
public import Papers.arxiv_2608_08314.ExcitationScaling

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Low-Frequency Far-Field Scaling and Cancellation Regimes

Formalization of the continuous far-field operators, phase bounds, low-frequency asymptotic
estimates (including the $0 = \mathcal{O}(\omega^\infty)$ vanishing-component convention from
Section I), and the dielectric harmonic-negligibility corollary (Section III.B) of Chien V. Le
and Kristof Cools, *Suppressing Low-Frequency Cancellation Errors in Far-Field Computation with the
MFIE, Müller, and Multitrace Müller Integral Equations* (`arXiv:2608.08314v1`).

## Main declarations

1. **Helmholtz current decomposition and solenoidal $L^1(\sigma)$ scaling**:
   * `Papers.arxiv_2608_08314.helmholtzCurrentSum`,
     `Papers.arxiv_2608_08314.helmholtzCurrentSum_def`,
     `Papers.arxiv_2608_08314.helmholtzCurrentSum_apply`,
     `Papers.arxiv_2608_08314.isBigO_l1Norm_add_of_zpow`.
2. **Unextracted and stabilized far-field operators, phase bounds, and asymptotics**:
   * `Papers.arxiv_2608_08314.farFieldPhase`, `Papers.arxiv_2608_08314.farFieldPhase_def`,
     `Papers.arxiv_2608_08314.farFieldPhase_zero`,
     `Papers.arxiv_2608_08314.extractedFarFieldPhase`,
     `Papers.arxiv_2608_08314.extractedFarFieldPhase_def`,
     `Papers.arxiv_2608_08314.extractedFarFieldPhase_zero`,
     `Papers.arxiv_2608_08314.farFieldPhase_sub_one`,
     `Papers.arxiv_2608_08314.unextractedFarField`,
     `Papers.arxiv_2608_08314.unextractedFarField_def`,
     `Papers.arxiv_2608_08314.stabilizedFarField`,
     `Papers.arxiv_2608_08314.stabilizedFarField_def`.
   * `Papers.arxiv_2608_08314.norm_farFieldPhase`,
     `Papers.arxiv_2608_08314.norm_extractedFarFieldPhase_le_mul`,
     `Papers.arxiv_2608_08314.norm_extractedFarFieldPhase_le`,
     `Papers.arxiv_2608_08314.isBigO_farFieldPhase`,
     `Papers.arxiv_2608_08314.isBigO_extractedFarFieldPhase`,
     `Papers.arxiv_2608_08314.stabilizedFarField_eq_unextractedFarField`,
     `Papers.arxiv_2608_08314.norm_nonSolenoidalFarField_le`,
     `Papers.arxiv_2608_08314.norm_extractedSolenoidalFarField_le`.
   * `Papers.arxiv_2608_08314.isBigO_nonSolenoidalFarField`,
     `Papers.arxiv_2608_08314.isBigO_extractedSolenoidalFarField`,
     `Papers.arxiv_2608_08314.isBigO_stabilizedFarField`,
     `Papers.arxiv_2608_08314.isLittleO_dielectricHarmonicFarField`,
     `Papers.arxiv_2608_08314.isBigO_dielectricNonSolenoidalAndLoopFarField`.
3. **Extended `WithTop ℤ` far-field scaling under vanishing components**:
   * `Papers.arxiv_2608_08314.hasComponentOrder_nonSolenoidalFarField`,
     `Papers.arxiv_2608_08314.hasComponentOrder_extractedSolenoidalFarField`,
     `Papers.arxiv_2608_08314.hasComponentOrder_stabilizedFarField`.

## Source correspondence

* `arXiv_qHP_MFIE_Mueller.tex`:
  * Section I,  (line 49): `helmholtzCurrentSum`,
    `isBigO_l1Norm_add_of_zpow`.
  * Section I,  and lines 53–58, 80–95: `farFieldPhase`,
    `extractedFarFieldPhase`, `unextractedFarField`, `stabilizedFarField`, `norm_farFieldPhase`,
    `norm_extractedFarFieldPhase_le`, `norm_extractedFarFieldPhase_le_mul`,
    `isBigO_farFieldPhase`, `isBigO_extractedFarFieldPhase`,
    `stabilizedFarField_eq_unextractedFarField`, `norm_nonSolenoidalFarField_le`,
    `norm_extractedSolenoidalFarField_le`, `isBigO_nonSolenoidalFarField`,
    `isBigO_extractedSolenoidalFarField`, `isBigO_stabilizedFarField`,
    `hasComponentOrder_nonSolenoidalFarField`,
    `hasComponentOrder_extractedSolenoidalFarField`, `hasComponentOrder_stabilizedFarField`.
  * Section III.B (lines 478–483, referencing `\eqref{eq:farfield}`):
    `isLittleO_dielectricHarmonicFarField`, `isBigO_dielectricNonSolenoidalAndLoopFarField`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_08314

open Asymptotics BoundaryElement Filter MeasureTheory Set
open scoped InnerProductSpace Topology

/-! ### Private Low-Frequency Asymptotic Helpers -/

private lemma eventually_mem_Ioo_zero_one :
    ∀ᶠ ω : ℝ in nhdsWithin 0 (Set.Ioi 0), ω ∈ Set.Ioo 0 1 := by
  have h1 : ∀ᶠ ω : ℝ in nhdsWithin 0 (Set.Ioi 0), ω < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  have h0 : ∀ᶠ ω : ℝ in nhdsWithin 0 (Set.Ioi 0), (0 : ℝ) < ω :=
    self_mem_nhdsWithin
  filter_upwards [h0, h1] with ω hω0 hω1
  exact ⟨hω0, hω1⟩

private lemma isBigO_zpow_of_le {p q : ℤ} (h : q ≤ p) :
    (fun ω : ℝ ↦ ω ^ p) =O[nhdsWithin 0 (Set.Ioi 0)] (fun ω : ℝ ↦ ω ^ q) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [eventually_mem_Ioo_zero_one] with ω ⟨h0, h1⟩
  rw [one_mul, Real.norm_of_nonneg (zpow_nonneg h0.le p),
    Real.norm_of_nonneg (zpow_nonneg h0.le q)]
  exact zpow_le_zpow_right_of_le_one₀ h0 h1.le h

private lemma isBigO_zpow_add {f g : ℝ → ℝ} {a b : ℤ}
    (hf : f =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ a)
    (hg : g =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ b) :
    (fun ω ↦ f ω + g ω) =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ min a b :=
  (hf.trans (isBigO_zpow_of_le (min_le_left a b))).add
    (hg.trans (isBigO_zpow_of_le (min_le_right a b)))

private lemma isBigO_nonneg_of_le {f g : ℝ → ℝ} {p : ℤ}
    (h0 : ∀ ω, 0 ≤ f ω) (hle : ∀ ω, f ω ≤ g ω)
    (hg : g =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ p) :
    f =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ p :=
  (Asymptotics.IsBigO.of_bound 1 <| Filter.Eventually.of_forall fun ω ↦ by
    rw [one_mul, Real.norm_of_nonneg (h0 ω), Real.norm_of_nonneg ((h0 ω).trans (hle ω))]
    exact hle ω).trans hg

private lemma hasComponentOrder_nonneg_of_le {f g : ℝ → ℝ} {p : WithTop ℤ}
    (h0 : ∀ ω, 0 ≤ f ω) (hle : ∀ ω, f ω ≤ g ω) (hg : HasComponentOrder g p) :
    HasComponentOrder f p := by
  have hfg : f =O[nhdsWithin 0 (Set.Ioi 0)] g :=
    Asymptotics.IsBigO.of_bound 1 <| Filter.Eventually.of_forall fun ω ↦ by
      rw [one_mul, Real.norm_of_nonneg (h0 ω), Real.norm_of_nonneg ((h0 ω).trans (hle ω))]
      exact hle ω
  cases p with
  | top =>
    rw [hasComponentOrder_top] at hg ⊢
    exact fun k ↦ hfg.trans (hg k)
  | coe k =>
    rw [hasComponentOrder_coe] at hg ⊢
    exact hfg.trans hg

private lemma isLittleO_zpow_of_lt {p q : ℤ} (h : q < p) :
    (fun ω : ℝ ↦ ω ^ p) =o[nhdsWithin 0 (Set.Ioi 0)] (fun ω : ℝ ↦ ω ^ q) := by
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω) hzero
    exact absurd hzero (zpow_ne_zero q hω.ne')
  · have hpos : 0 < p - q := sub_pos.mpr h
    have hlim : Tendsto (fun ω : ℝ ↦ ω ^ (p - q)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hp0 : 0 ≤ p - q := hpos.le
      have hne : (p - q).toNat ≠ 0 := by omega
      have hpow : Tendsto (fun ω : ℝ ↦ ω ^ (p - q).toNat) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have h0 : Tendsto (fun ω : ℝ ↦ ω ^ (p - q).toNat) (nhds 0)
            (nhds ((0 : ℝ) ^ (p - q).toNat)) :=
          (continuous_pow (p - q).toNat).continuousAt.tendsto
        rw [zero_pow hne] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      refine hpow.congr fun ω ↦ ?_
      rw [← zpow_natCast, Int.toNat_of_nonneg hp0]
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
    rw [← zpow_sub₀ hω.ne']

/-! ### Continuous Helmholtz Current Decomposition -/

section HelmholtzDecomposition

/-- Continuous Helmholtz surface current sum
$\mathbf{j}(x) = \mathbf{j}^{\Sigma}(x) + \mathbf{j}^{\mathrm{H}}(x) + \mathbf{j}^{\Lambda}(x)$
splitting a surface current into irrotational (non-solenoidal / star), harmonic (global-loop),
and non-harmonic solenoidal (local-loop) components. -/
def helmholtzCurrentSum (jSigma jHarm jLoop : Euclid3 → Vec3C) (x : Euclid3) : Vec3C :=
  jSigma x + jHarm x + jLoop x

/-- Definitional expansion of `helmholtzCurrentSum`. -/
lemma helmholtzCurrentSum_def (jSigma jHarm jLoop : Euclid3 → Vec3C) (x : Euclid3) :
    helmholtzCurrentSum jSigma jHarm jLoop x = jSigma x + jHarm x + jLoop x := by rfl

/-- Pointwise evaluation identity for `helmholtzCurrentSum`. -/
@[simp, grind =]
lemma helmholtzCurrentSum_apply (jSigma jHarm jLoop : Euclid3 → Vec3C) (x : Euclid3) :
    helmholtzCurrentSum jSigma jHarm jLoop x = jSigma x + jHarm x + jLoop x := by rfl

/-- Low-frequency $L^1(\sigma)$ scaling closure for vector sums: if the $L^1(\sigma)$ norms of
`jHarm ω` and `jLoop ω` are $\mathcal{O}(\omega^\beta)$ and $\mathcal{O}(\omega^\gamma)$ as
$\omega \to 0^+$, then the $L^1(\sigma)$ norm of `fun y ↦ jHarm ω y + jLoop ω y` is
$\mathcal{O}(\omega^{\min(\beta, \gamma)})$. -/
theorem isBigO_l1Norm_add_of_zpow (σ : Measure Euclid3) (jHarm jLoop : ℝ → Euclid3 → Vec3C)
    {β γ : ℤ}
    (hintHarm : ∀ ω, Integrable (fun y ↦ ‖jHarm ω y‖) σ)
    (hintLoop : ∀ ω, Integrable (fun y ↦ ‖jLoop ω y‖) σ)
    (hHarm : (fun ω ↦ ∫ y, ‖jHarm ω y‖ ∂σ) =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ β)
    (hLoop : (fun ω ↦ ∫ y, ‖jLoop ω y‖ ∂σ) =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ γ) :
    (fun ω ↦ ∫ y, ‖jHarm ω y + jLoop ω y‖ ∂σ) =O[nhdsWithin 0 (Set.Ioi 0)]
      fun ω ↦ ω ^ min β γ := by
  refine isBigO_nonneg_of_le
    (fun ω ↦ integral_nonneg fun y ↦ norm_nonneg _)
    (fun ω ↦ ?_)
    (isBigO_zpow_add hHarm hLoop)
  calc
    ∫ y, ‖jHarm ω y + jLoop ω y‖ ∂σ
        ≤ ∫ y, (‖jHarm ω y‖ + ‖jLoop ω y‖) ∂σ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun y ↦ norm_nonneg _)
            ((hintHarm ω).add (hintLoop ω))
            (Eventually.of_forall fun y ↦ norm_add_le _ _)
    _ = (∫ y, ‖jHarm ω y‖ ∂σ) + ∫ y, ‖jLoop ω y‖ ∂σ :=
          integral_add (hintHarm ω) (hintLoop ω)

end HelmholtzDecomposition

/-! ### Continuous Unextracted and Stabilized Far-Field Operators -/

section FarFieldOperators

/-- Far-field exponential phase kernel
$\exp(-i \kappa_0 \langle \hat{x}, y \rangle_{\mathbb{R}})$, where
$\kappa_0 = \omega / c_0$ with $c_0 = (\mu_0 \varepsilon_0)^{-1/2}$. -/
noncomputable def farFieldPhase (μ₀ ε₀ ω : ℝ) (xHat y : Euclid3) : ℂ :=
  Complex.exp (-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (⟪xHat, y⟫_ℝ : ℂ))

/-- Definitional expansion of `farFieldPhase`. -/
lemma farFieldPhase_def (μ₀ ε₀ ω : ℝ) (xHat y : Euclid3) :
    farFieldPhase μ₀ ε₀ ω xHat y =
      Complex.exp (-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (⟪xHat, y⟫_ℝ : ℂ)) := by rfl

/-- At zero angular frequency, the far-field phase kernel equals `1`. -/
@[simp, grind =]
lemma farFieldPhase_zero (μ₀ ε₀ : ℝ) (xHat y : Euclid3) :
    farFieldPhase μ₀ ε₀ 0 xHat y = 1 := by
  simp [farFieldPhase_def]

/-- Static-extracted far-field phase kernel
$\exp(-i \kappa_0 \langle \hat{x}, y \rangle_{\mathbb{R}}) - 1$. -/
noncomputable def extractedFarFieldPhase (μ₀ ε₀ ω : ℝ) (xHat y : Euclid3) : ℂ :=
  farFieldPhase μ₀ ε₀ ω xHat y - 1

/-- Definitional expansion of `extractedFarFieldPhase`. -/
lemma extractedFarFieldPhase_def (μ₀ ε₀ ω : ℝ) (xHat y : Euclid3) :
    extractedFarFieldPhase μ₀ ε₀ ω xHat y = farFieldPhase μ₀ ε₀ ω xHat y - 1 := by rfl

/-- At zero angular frequency, the static-extracted far-field phase kernel vanishes. -/
@[simp, grind =]
lemma extractedFarFieldPhase_zero (μ₀ ε₀ : ℝ) (xHat y : Euclid3) :
    extractedFarFieldPhase μ₀ ε₀ 0 xHat y = 0 := by
  simp [extractedFarFieldPhase_def]

/-- Algebraic phase extraction identity
`farFieldPhase μ₀ ε₀ ω xHat y - 1 = extractedFarFieldPhase μ₀ ε₀ ω xHat y`. -/
@[simp, grind =]
lemma farFieldPhase_sub_one (μ₀ ε₀ ω : ℝ) (xHat y : Euclid3) :
    farFieldPhase μ₀ ε₀ ω xHat y - 1 = extractedFarFieldPhase μ₀ ε₀ ω xHat y := by rfl

/-- Continuous unextracted far-field integral operator
$\int \exp(-i \kappa_0 \langle \hat{x}, y \rangle_{\mathbb{R}}) \mathbf{j}(y) \, d\sigma(y)$. -/
noncomputable def unextractedFarField (σ : Measure Euclid3) (μ₀ ε₀ ω : ℝ) (xHat : Euclid3)
    (j : Euclid3 → Vec3C) : Vec3C :=
  ∫ y, farFieldPhase μ₀ ε₀ ω xHat y • j y ∂σ

/-- Definitional integral expansion of `unextractedFarField`. -/
lemma unextractedFarField_def (σ : Measure Euclid3) (μ₀ ε₀ ω : ℝ) (xHat : Euclid3)
    (j : Euclid3 → Vec3C) :
    unextractedFarField σ μ₀ ε₀ ω xHat j =
      ∫ y, farFieldPhase μ₀ ε₀ ω xHat y • j y ∂σ := by rfl

/-- Continuous stabilized far-field integral operator
$\int \exp(-i \kappa_0 \langle \hat{x}, y \rangle_{\mathbb{R}}) \mathbf{j}^{\Sigma}(y) \, d\sigma(y)
+ \int (\exp(-i \kappa_0 \langle \hat{x}, y \rangle_{\mathbb{R}}) - 1)
  \mathbf{j}_{\mathrm{sol}}(y) \, d\sigma(y)$,
where $\mathbf{j}_{\mathrm{sol}} = \mathbf{j}^{\mathrm{H}} + \mathbf{j}^{\Lambda}$ is the
solenoidal component of the surface current. -/
noncomputable def stabilizedFarField (σ : Measure Euclid3) (μ₀ ε₀ ω : ℝ) (xHat : Euclid3)
    (jSigma jSol : Euclid3 → Vec3C) : Vec3C :=
  (∫ y, farFieldPhase μ₀ ε₀ ω xHat y • jSigma y ∂σ) +
    (∫ y, extractedFarFieldPhase μ₀ ε₀ ω xHat y • jSol y ∂σ)

/-- Definitional integral expansion of `stabilizedFarField`. -/
lemma stabilizedFarField_def (σ : Measure Euclid3) (μ₀ ε₀ ω : ℝ) (xHat : Euclid3)
    (jSigma jSol : Euclid3 → Vec3C) :
    stabilizedFarField σ μ₀ ε₀ ω xHat jSigma jSol =
      (∫ y, farFieldPhase μ₀ ε₀ ω xHat y • jSigma y ∂σ) +
        (∫ y, extractedFarFieldPhase μ₀ ε₀ ω xHat y • jSol y ∂σ) := by rfl

/-- Exact unit modulus of the far-field phase kernel:
`‖farFieldPhase μ₀ ε₀ ω xHat y‖ = 1`. -/
@[simp]
theorem norm_farFieldPhase (μ₀ ε₀ ω : ℝ) (xHat y : Euclid3) :
    ‖farFieldPhase μ₀ ε₀ ω xHat y‖ = 1 := by
  rw [farFieldPhase_def]
  rw [show -Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (⟪xHat, y⟫_ℝ : ℂ) =
      ((- (wavenumber μ₀ ε₀ ω * ⟪xHat, y⟫_ℝ) : ℝ) : ℂ) * Complex.I by
    push_cast
    ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- General sharp bound on the static-extracted far-field phase kernel:
`‖extractedFarFieldPhase μ₀ ε₀ ω xHat y‖ ≤ |wavenumber μ₀ ε₀ ω| * ‖xHat‖ * ‖y‖`. -/
theorem norm_extractedFarFieldPhase_le_mul (μ₀ ε₀ ω : ℝ) (xHat y : Euclid3) :
    ‖extractedFarFieldPhase μ₀ ε₀ ω xHat y‖ ≤ |wavenumber μ₀ ε₀ ω| * ‖xHat‖ * ‖y‖ := by
  rw [extractedFarFieldPhase_def, farFieldPhase_def]
  have hrew : -Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (⟪xHat, y⟫_ℝ : ℂ) =
      Complex.I * ((-(wavenumber μ₀ ε₀ ω * ⟪xHat, y⟫_ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hrew]
  have hexp :
      ‖Complex.exp (Complex.I * ((-(wavenumber μ₀ ε₀ ω * ⟪xHat, y⟫_ℝ) : ℝ) : ℂ)) - 1‖ ≤
        ‖-(wavenumber μ₀ ε₀ ω * ⟪xHat, y⟫_ℝ)‖ :=
    Real.norm_exp_I_mul_ofReal_sub_one_le
  rw [Real.norm_eq_abs, abs_neg, abs_mul] at hexp
  have hcs : |⟪xHat, y⟫_ℝ| ≤ ‖xHat‖ * ‖y‖ := abs_real_inner_le_norm xHat y
  calc
    ‖Complex.exp (Complex.I * ((-(wavenumber μ₀ ε₀ ω * ⟪xHat, y⟫_ℝ) : ℝ) : ℂ)) - 1‖
        ≤ |wavenumber μ₀ ε₀ ω| * |⟪xHat, y⟫_ℝ| := hexp
    _ ≤ |wavenumber μ₀ ε₀ ω| * (‖xHat‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
    _ = |wavenumber μ₀ ε₀ ω| * ‖xHat‖ * ‖y‖ := by ring

/-- Unit-direction bound on the static-extracted far-field phase kernel:
when `‖xHat‖ = 1`, `‖extractedFarFieldPhase μ₀ ε₀ ω xHat y‖ ≤ |wavenumber μ₀ ε₀ ω| * ‖y‖`. -/
theorem norm_extractedFarFieldPhase_le (μ₀ ε₀ ω : ℝ) {xHat : Euclid3} (hx : ‖xHat‖ = 1)
    (y : Euclid3) :
    ‖extractedFarFieldPhase μ₀ ε₀ ω xHat y‖ ≤ |wavenumber μ₀ ε₀ ω| * ‖y‖ := by
  simpa [hx, mul_one] using norm_extractedFarFieldPhase_le_mul μ₀ ε₀ ω xHat y

/-- Low-frequency constant-order scaling of the far-field phase kernel:
`farFieldPhase μ₀ ε₀ · xHat y =O[nhdsWithin 0 (Set.Ioi 0)] (1 : ℝ → ℝ)`. -/
theorem isBigO_farFieldPhase (μ₀ ε₀ : ℝ) (xHat y : Euclid3) :
    (fun ω : ℝ ↦ farFieldPhase μ₀ ε₀ ω xHat y) =O[nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (1 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun ω ↦ ?_)
  rw [norm_farFieldPhase, norm_one, mul_one]

/-- Low-frequency linear scaling of the static-extracted far-field phase kernel:
`extractedFarFieldPhase μ₀ ε₀ · xHat y =O[nhdsWithin 0 (Set.Ioi 0)] (fun ω ↦ ω)`. -/
theorem isBigO_extractedFarFieldPhase (μ₀ ε₀ : ℝ) (xHat y : Euclid3) :
    (fun ω : ℝ ↦ extractedFarFieldPhase μ₀ ε₀ ω xHat y) =O[nhdsWithin 0 (Set.Ioi 0)]
      fun ω ↦ ω := by
  refine Asymptotics.IsBigO.of_bound (Real.sqrt (μ₀ * ε₀) * ‖xHat‖ * ‖y‖) ?_
  refine Eventually.of_forall fun ω ↦ ?_
  have hle := norm_extractedFarFieldPhase_le_mul μ₀ ε₀ ω xHat y
  rw [wavenumber_eq_mul_sqrt, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs] at *
  calc
    ‖extractedFarFieldPhase μ₀ ε₀ ω xHat y‖
        ≤ |ω| * Real.sqrt (μ₀ * ε₀) * ‖xHat‖ * ‖y‖ := hle
    _ = Real.sqrt (μ₀ * ε₀) * ‖xHat‖ * ‖y‖ * |ω| := by ring

private lemma aemeasurable_farFieldPhase (μ₀ ε₀ ω : ℝ) (xHat : Euclid3) (σ : Measure Euclid3) :
    AEMeasurable (fun y ↦ farFieldPhase μ₀ ε₀ ω xHat y) σ := by
  have hcont : Continuous (fun y : Euclid3 ↦ farFieldPhase μ₀ ε₀ ω xHat y) := by
    simp only [farFieldPhase_def]
    fun_prop
  exact hcont.measurable.aemeasurable

private lemma aemeasurable_extractedFarFieldPhase (μ₀ ε₀ ω : ℝ) (xHat : Euclid3)
    (σ : Measure Euclid3) :
    AEMeasurable (fun y ↦ extractedFarFieldPhase μ₀ ε₀ ω xHat y) σ := by
  have hcont : Continuous (fun y : Euclid3 ↦ extractedFarFieldPhase μ₀ ε₀ ω xHat y) := by
    simp only [extractedFarFieldPhase_def, farFieldPhase_def]
    fun_prop
  exact hcont.measurable.aemeasurable

private lemma integrable_farFieldPhase_smul (σ : Measure Euclid3) (μ₀ ε₀ ω : ℝ) (xHat : Euclid3)
    {j : Euclid3 → Vec3C} (hj : Integrable j σ) :
    Integrable (fun y ↦ farFieldPhase μ₀ ε₀ ω xHat y • j y) σ :=
  hj.bdd_smul 1 (aemeasurable_farFieldPhase μ₀ ε₀ ω xHat σ).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ (norm_farFieldPhase μ₀ ε₀ ω xHat y).le)

private lemma integrable_extractedFarFieldPhase_smul (σ : Measure Euclid3) (μ₀ ε₀ ω : ℝ)
    (xHat : Euclid3) {j : Euclid3 → Vec3C} (hj : Integrable j σ) :
    Integrable (fun y ↦ extractedFarFieldPhase μ₀ ε₀ ω xHat y • j y) σ := by
  refine hj.bdd_smul 2
    (aemeasurable_extractedFarFieldPhase μ₀ ε₀ ω xHat σ).aestronglyMeasurable ?_
  refine Eventually.of_forall fun y ↦ ?_
  calc
    ‖extractedFarFieldPhase μ₀ ε₀ ω xHat y‖
        = ‖farFieldPhase μ₀ ε₀ ω xHat y - 1‖ := rfl
    _ ≤ ‖farFieldPhase μ₀ ε₀ ω xHat y‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_farFieldPhase, norm_one]; norm_num

/-- Equivalence between the stabilized and unextracted far-field formulas whenever the solenoidal
current `jSol` has zero mean $\int \mathbf{j}_{\mathrm{sol}}\, d\sigma = 0$ and both `jSigma`
and `jSol` are `σ`-integrable. -/
theorem stabilizedFarField_eq_unextractedFarField (σ : Measure Euclid3) (μ₀ ε₀ ω : ℝ)
    (xHat : Euclid3) {jSigma jSol : Euclid3 → Vec3C}
    (hSigma : Integrable jSigma σ) (hSol : Integrable jSol σ)
    (hmean : ∫ y, jSol y ∂σ = 0) :
    stabilizedFarField σ μ₀ ε₀ ω xHat jSigma jSol =
      unextractedFarField σ μ₀ ε₀ ω xHat (fun y ↦ jSigma y + jSol y) := by
  have h1 : Integrable (fun y ↦ farFieldPhase μ₀ ε₀ ω xHat y • jSigma y) σ :=
    integrable_farFieldPhase_smul σ μ₀ ε₀ ω xHat hSigma
  have h2 : Integrable (fun y ↦ farFieldPhase μ₀ ε₀ ω xHat y • jSol y) σ :=
    integrable_farFieldPhase_smul σ μ₀ ε₀ ω xHat hSol
  have hsub :
      ∫ y, extractedFarFieldPhase μ₀ ε₀ ω xHat y • jSol y ∂σ =
        (∫ y, farFieldPhase μ₀ ε₀ ω xHat y • jSol y ∂σ) - ∫ y, jSol y ∂σ := by
    have hfun : (fun y ↦ extractedFarFieldPhase μ₀ ε₀ ω xHat y • jSol y) =
        fun y ↦ farFieldPhase μ₀ ε₀ ω xHat y • jSol y - jSol y := by
      ext y
      rw [extractedFarFieldPhase_def, sub_smul, one_smul]
    rw [hfun, integral_sub h2 hSol]
  rw [stabilizedFarField_def, hsub, hmean, sub_zero, ← integral_add h1 h2, unextractedFarField_def]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [smul_add]

/-- Sharp $L^1(\sigma)$ norm bound for the non-solenoidal far-field contribution:
$\|\int \exp(-i\kappa_0 \langle \hat{x}, y\rangle) \mathbf{j}^{\Sigma}(y)\, d\sigma(y)\|
\le \int \|\mathbf{j}^{\Sigma}(y)\|\, d\sigma(y)$. -/
theorem norm_nonSolenoidalFarField_le (σ : Measure Euclid3) (μ₀ ε₀ ω : ℝ) (xHat : Euclid3)
    (jSigma : Euclid3 → Vec3C) :
    ‖∫ y, farFieldPhase μ₀ ε₀ ω xHat y • jSigma y ∂σ‖ ≤ ∫ y, ‖jSigma y‖ ∂σ := by
  calc
    ‖∫ y, farFieldPhase μ₀ ε₀ ω xHat y • jSigma y ∂σ‖
        ≤ ∫ y, ‖farFieldPhase μ₀ ε₀ ω xHat y • jSigma y‖ ∂σ :=
          norm_integral_le_integral_norm _
    _ = ∫ y, ‖jSigma y‖ ∂σ := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [norm_smul, norm_farFieldPhase, one_mul]

/-- Sharp $L^1(\sigma)$ norm bound for the static-extracted solenoidal far-field contribution:
if `‖xHat‖ = 1`, `∀ᵐ y ∂σ, ‖y‖ ≤ R` with `0 ≤ R`, and `jSol` is `σ`-integrable, then
$\|\int (\exp(-i\kappa_0 \langle \hat{x}, y\rangle) - 1) \mathbf{j}_{\mathrm{sol}}(y)\, d\sigma(y)\|
\le |\kappa_0| R \int \|\mathbf{j}_{\mathrm{sol}}(y)\|\, d\sigma(y)$. -/
theorem norm_extractedSolenoidalFarField_le (σ : Measure Euclid3) (μ₀ ε₀ ω : ℝ)
    {xHat : Euclid3} (hx : ‖xHat‖ = 1) {R : ℝ} (_hR : 0 ≤ R)
    (hbound : ∀ᵐ y ∂σ, ‖y‖ ≤ R) {jSol : Euclid3 → Vec3C} (hSol : Integrable jSol σ) :
    ‖∫ y, extractedFarFieldPhase μ₀ ε₀ ω xHat y • jSol y ∂σ‖ ≤
      |wavenumber μ₀ ε₀ ω| * R * ∫ y, ‖jSol y‖ ∂σ := by
  have hnorm_int : Integrable (fun y ↦ (|wavenumber μ₀ ε₀ ω| * R) * ‖jSol y‖) σ :=
    hSol.norm.const_mul (|wavenumber μ₀ ε₀ ω| * R)
  calc
    ‖∫ y, extractedFarFieldPhase μ₀ ε₀ ω xHat y • jSol y ∂σ‖
        ≤ ∫ y, (|wavenumber μ₀ ε₀ ω| * R) * ‖jSol y‖ ∂σ := by
          refine norm_integral_le_of_norm_le hnorm_int ?_
          filter_upwards [hbound] with y hy
          rw [norm_smul]
          calc
            ‖extractedFarFieldPhase μ₀ ε₀ ω xHat y‖ * ‖jSol y‖
                ≤ (|wavenumber μ₀ ε₀ ω| * ‖y‖) * ‖jSol y‖ :=
                  mul_le_mul_of_nonneg_right (norm_extractedFarFieldPhase_le μ₀ ε₀ ω hx y)
                    (norm_nonneg _)
            _ ≤ (|wavenumber μ₀ ε₀ ω| * R) * ‖jSol y‖ := by
                  gcongr
    _ = |wavenumber μ₀ ε₀ ω| * R * ∫ y, ‖jSol y‖ ∂σ := by
          rw [integral_const_mul]

/-- Low-frequency asymptotic bound for the non-solenoidal far-field integral: if the $L^1(\sigma)$
norm of `jSigma ω` is $\mathcal{O}(\omega^\alpha)$ as $\omega \to 0^+$, then the non-solenoidal
far-field integral is $\mathcal{O}(\omega^\alpha)$. -/
theorem isBigO_nonSolenoidalFarField (σ : Measure Euclid3) (μ₀ ε₀ : ℝ) (xHat : Euclid3)
    (jSigma : ℝ → Euclid3 → Vec3C) {α : ℤ}
    (hSigma : (fun ω ↦ ∫ y, ‖jSigma ω y‖ ∂σ) =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ α) :
    (fun ω ↦ ∫ y, farFieldPhase μ₀ ε₀ ω xHat y • jSigma ω y ∂σ)
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ α := by
  have hnorm :
      (fun ω ↦ ‖∫ y, farFieldPhase μ₀ ε₀ ω xHat y • jSigma ω y ∂σ‖)
        =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ α :=
    isBigO_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun ω ↦ norm_nonSolenoidalFarField_le σ μ₀ ε₀ ω xHat (jSigma ω)) hSigma
  exact hnorm.of_norm_left

/-- Low-frequency asymptotic bound for the static-extracted solenoidal far-field integral:
if `0 < μ₀`, `0 < ε₀`, `‖xHat‖ = 1`, `∀ᵐ y ∂σ, ‖y‖ ≤ R` (`0 ≤ R`), and the $L^1(\sigma)$
norms of `jHarm ω` and `jLoop ω` scale as $\mathcal{O}(\omega^\beta)$ and
$\mathcal{O}(\omega^\gamma)$ as $\omega \to 0^+$, then the extracted solenoidal far-field
contribution scales as $\mathcal{O}(\omega^{\min(\beta, \gamma) + 1})$. -/
theorem isBigO_extractedSolenoidalFarField (σ : Measure Euclid3) {μ₀ ε₀ : ℝ}
    (_hμ : 0 < μ₀) (_hε : 0 < ε₀) {xHat : Euclid3} (hx : ‖xHat‖ = 1)
    {R : ℝ} (hR : 0 ≤ R) (hbound : ∀ᵐ y ∂σ, ‖y‖ ≤ R)
    (jHarm jLoop : ℝ → Euclid3 → Vec3C) {β γ : ℤ}
    (hintHarm : ∀ ω, Integrable (jHarm ω) σ) (hintLoop : ∀ ω, Integrable (jLoop ω) σ)
    (hHarm : (fun ω ↦ ∫ y, ‖jHarm ω y‖ ∂σ) =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ β)
    (hLoop : (fun ω ↦ ∫ y, ‖jLoop ω y‖ ∂σ) =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ γ) :
    (fun ω ↦ ∫ y, extractedFarFieldPhase μ₀ ε₀ ω xHat y • (jHarm ω y + jLoop ω y) ∂σ)
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ (min β γ + 1) := by
  have hl1 :
      (fun ω ↦ ∫ y, ‖jHarm ω y + jLoop ω y‖ ∂σ) =O[nhdsWithin 0 (Set.Ioi 0)]
        fun ω ↦ ω ^ min β γ :=
    isBigO_l1Norm_add_of_zpow σ jHarm jLoop (fun ω ↦ (hintHarm ω).norm)
      (fun ω ↦ (hintLoop ω).norm) hHarm hLoop
  have hmul :
      (fun ω ↦ |wavenumber μ₀ ε₀ ω| * R * ∫ y, ‖jHarm ω y + jLoop ω y‖ ∂σ)
        =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ (min β γ + 1) := by
    have hkappa : (fun ω : ℝ ↦ |wavenumber μ₀ ε₀ ω| * R) =O[nhdsWithin 0 (Set.Ioi 0)]
        fun ω : ℝ ↦ ω := by
      refine Asymptotics.IsBigO.of_bound (Real.sqrt (μ₀ * ε₀) * R) (Eventually.of_forall fun ω ↦ ?_)
      rw [wavenumber_eq_mul_sqrt, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (abs_nonneg _) hR), abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact le_of_eq (by ring)
    have hprod :
        (fun ω ↦ (|wavenumber μ₀ ε₀ ω| * R) * ∫ y, ‖jHarm ω y + jLoop ω y‖ ∂σ)
          =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω * ω ^ min β γ :=
      hkappa.mul hl1
    refine hprod.trans_eventuallyEq ?_
    filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
    rw [zpow_add₀ hω.ne', zpow_one, mul_comm (ω ^ min β γ) ω]
  have hnorm :
      (fun ω ↦ ‖∫ y, extractedFarFieldPhase μ₀ ε₀ ω xHat y • (jHarm ω y + jLoop ω y) ∂σ‖)
        =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ (min β γ + 1) :=
    isBigO_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun ω ↦ norm_extractedSolenoidalFarField_le σ μ₀ ε₀ ω hx hR hbound
        ((hintHarm ω).add (hintLoop ω)))
      hmul
  exact hnorm.of_norm_left

/-- Full low-frequency asymptotic bound for `stabilizedFarField`: under
$\|\mathbf{j}^{\Sigma}\|_1 = \mathcal{O}(\omega^\alpha)$,
$\|\mathbf{j}^{\mathrm{H}}\|_1 = \mathcal{O}(\omega^\beta)$, and
$\|\mathbf{j}^{\Lambda}\|_1 = \mathcal{O}(\omega^\gamma)$ as $\omega \to 0^+$, the stabilized
far field satisfies
`stabilizedFarField σ μ₀ ε₀ ω xHat (jSigma ω) (fun y ↦ jHarm ω y + jLoop ω y)` scales as
$\mathcal{O}(\omega^{\min(\alpha, \min(\beta, \gamma) + 1)})$. -/
theorem isBigO_stabilizedFarField (σ : Measure Euclid3) {μ₀ ε₀ : ℝ}
    (hμ : 0 < μ₀) (hε : 0 < ε₀) {xHat : Euclid3} (hx : ‖xHat‖ = 1)
    {R : ℝ} (hR : 0 ≤ R) (hbound : ∀ᵐ y ∂σ, ‖y‖ ≤ R)
    (jSigma jHarm jLoop : ℝ → Euclid3 → Vec3C) {α β γ : ℤ}
    (hintHarm : ∀ ω, Integrable (jHarm ω) σ) (hintLoop : ∀ ω, Integrable (jLoop ω) σ)
    (hSigma : (fun ω ↦ ∫ y, ‖jSigma ω y‖ ∂σ) =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ α)
    (hHarm : (fun ω ↦ ∫ y, ‖jHarm ω y‖ ∂σ) =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ β)
    (hLoop : (fun ω ↦ ∫ y, ‖jLoop ω y‖ ∂σ) =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ γ) :
    (fun ω ↦ stabilizedFarField σ μ₀ ε₀ ω xHat (jSigma ω) (fun y ↦ jHarm ω y + jLoop ω y))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ min α (min β γ + 1) := by
  have h1 := (isBigO_nonSolenoidalFarField σ μ₀ ε₀ xHat jSigma hSigma).trans
    (isBigO_zpow_of_le (min_le_left α (min β γ + 1)))
  have h2 := (isBigO_extractedSolenoidalFarField σ hμ hε hx hR hbound jHarm jLoop
    hintHarm hintLoop hHarm hLoop).trans
    (isBigO_zpow_of_le (min_le_right α (min β γ + 1)))
  simpa only [stabilizedFarField_def] using h1.add h2

/-- Dielectric harmonic-negligibility theorem (Section III.B): for $(\alpha, \beta, \gamma) =
(1, 1, 0)$, the harmonic surface-current contribution to `stabilizedFarField` is
$\mathcal{O}(\omega^2)$ and hence $o(\omega)$ as $\omega \to 0^+$, so it is asymptotically
negligible relative to the $\mathcal{O}(\omega)$ non-solenoidal and local-loop contributions. -/
theorem isLittleO_dielectricHarmonicFarField (σ : Measure Euclid3) {μ₀ ε₀ : ℝ}
    (hμ : 0 < μ₀) (hε : 0 < ε₀) {xHat : Euclid3} (hx : ‖xHat‖ = 1)
    {R : ℝ} (hR : 0 ≤ R) (hbound : ∀ᵐ y ∂σ, ‖y‖ ≤ R)
    (jHarm : ℝ → Euclid3 → Vec3C) (hintHarm : ∀ ω, Integrable (jHarm ω) σ)
    (hHarm : (fun ω ↦ ∫ y, ‖jHarm ω y‖ ∂σ) =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ (1 : ℤ)) :
    ((fun ω ↦ ∫ y, extractedFarFieldPhase μ₀ ε₀ ω xHat y • jHarm ω y ∂σ)
        =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ (2 : ℤ)) ∧
      ((fun ω ↦ ∫ y, extractedFarFieldPhase μ₀ ε₀ ω xHat y • jHarm ω y ∂σ)
        =o[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω) := by
  have hzero : ∀ _ω : ℝ, Integrable (fun _ : Euclid3 ↦ (0 : Vec3C)) σ :=
    fun _ ↦ integrable_zero _ _ _
  have hO0 : (fun (_ω : ℝ) ↦ ∫ _y : Euclid3, ‖(0 : Vec3C)‖ ∂σ) =O[nhdsWithin 0 (Set.Ioi 0)]
      fun ω : ℝ ↦ ω ^ (1 : ℤ) := by
    have hz : (fun _ : ℝ ↦ (0 : ℝ)) =O[nhdsWithin 0 (Set.Ioi 0)] fun ω : ℝ ↦ ω ^ (1 : ℤ) :=
      Asymptotics.isBigO_zero (fun ω : ℝ ↦ ω ^ (1 : ℤ)) (nhdsWithin 0 (Set.Ioi 0))
    simpa only [norm_zero, integral_zero] using hz
  have hsq :
      (fun ω ↦ ∫ y, extractedFarFieldPhase μ₀ ε₀ ω xHat y • jHarm ω y ∂σ)
        =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ (2 : ℤ) := by
    simpa using isBigO_extractedSolenoidalFarField σ hμ hε hx hR hbound jHarm
      (fun _ _ ↦ 0) hintHarm hzero hHarm hO0
  refine ⟨hsq, ?_⟩
  have hlt : (fun ω : ℝ ↦ ω ^ (2 : ℤ)) =o[nhdsWithin 0 (Set.Ioi 0)] fun ω : ℝ ↦ ω := by
    simpa only [zpow_one] using isLittleO_zpow_of_lt (p := (2 : ℤ)) (q := (1 : ℤ)) (by omega)
  exact hsq.trans_isLittleO hlt

/-- Dielectric non-solenoidal and local-loop far-field scaling (Section III.B): for
$(\alpha, \beta, \gamma) = (1, 1, 0)$, both the non-solenoidal contribution and the local-loop
contribution (and hence the combined `stabilizedFarField`) are $\mathcal{O}(\omega)$ as
$\omega \to 0^+$. -/
theorem isBigO_dielectricNonSolenoidalAndLoopFarField (σ : Measure Euclid3) {μ₀ ε₀ : ℝ}
    (hμ : 0 < μ₀) (hε : 0 < ε₀) {xHat : Euclid3} (hx : ‖xHat‖ = 1)
    {R : ℝ} (hR : 0 ≤ R) (hbound : ∀ᵐ y ∂σ, ‖y‖ ≤ R)
    (jSigma jHarm jLoop : ℝ → Euclid3 → Vec3C)
    (hintHarm : ∀ ω, Integrable (jHarm ω) σ) (hintLoop : ∀ ω, Integrable (jLoop ω) σ)
    (hSigma : (fun ω ↦ ∫ y, ‖jSigma ω y‖ ∂σ) =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ (1 : ℤ))
    (hHarm : (fun ω ↦ ∫ y, ‖jHarm ω y‖ ∂σ) =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ (1 : ℤ))
    (hLoop : (fun ω ↦ ∫ y, ‖jLoop ω y‖ ∂σ) =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ (0 : ℤ)) :
    ((fun ω ↦ ∫ y, farFieldPhase μ₀ ε₀ ω xHat y • jSigma ω y ∂σ)
        =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω) ∧
      ((fun ω ↦ ∫ y, extractedFarFieldPhase μ₀ ε₀ ω xHat y • jLoop ω y ∂σ)
        =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω) ∧
      ((fun ω ↦ stabilizedFarField σ μ₀ ε₀ ω xHat (jSigma ω) (fun y ↦ jHarm ω y + jLoop ω y))
        =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω) := by
  have h1 :
      (fun ω ↦ ∫ y, farFieldPhase μ₀ ε₀ ω xHat y • jSigma ω y ∂σ)
        =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω := by
    simpa only [zpow_one] using isBigO_nonSolenoidalFarField σ μ₀ ε₀ xHat jSigma hSigma
  have hzero : ∀ _ω : ℝ, Integrable (fun _ : Euclid3 ↦ (0 : Vec3C)) σ :=
    fun _ ↦ integrable_zero _ _ _
  have hO0 : (fun (_ω : ℝ) ↦ ∫ _y : Euclid3, ‖(0 : Vec3C)‖ ∂σ) =O[nhdsWithin 0 (Set.Ioi 0)]
      fun ω : ℝ ↦ ω ^ (0 : ℤ) := by
    have hz : (fun _ : ℝ ↦ (0 : ℝ)) =O[nhdsWithin 0 (Set.Ioi 0)] fun ω : ℝ ↦ ω ^ (0 : ℤ) :=
      Asymptotics.isBigO_zero (fun ω : ℝ ↦ ω ^ (0 : ℤ)) (nhdsWithin 0 (Set.Ioi 0))
    simpa only [norm_zero, integral_zero] using hz
  have h2 :
      (fun ω ↦ ∫ y, extractedFarFieldPhase μ₀ ε₀ ω xHat y • jLoop ω y ∂σ)
        =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω := by
    simpa only [zero_add, min_self, zpow_one] using
      isBigO_extractedSolenoidalFarField σ hμ hε hx hR hbound (fun _ _ ↦ 0) jLoop
        hzero hintLoop hO0 hLoop
  have h3 :
      (fun ω ↦ stabilizedFarField σ μ₀ ε₀ ω xHat (jSigma ω) (fun y ↦ jHarm ω y + jLoop ω y))
        =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω := by
    have hmin : min (1 : ℤ) (min (1 : ℤ) (0 : ℤ) + 1) = (1 : ℤ) := by omega
    simpa only [hmin, zpow_one] using
      isBigO_stabilizedFarField σ hμ hε hx hR hbound jSigma jHarm jLoop hintHarm hintLoop
        hSigma hHarm hLoop
  exact ⟨h1, h2, h3⟩

end FarFieldOperators

/-! ### Extended `WithTop ℤ` Far-Field Asymptotics (`0 = \mathcal{O}(\omega^\infty)`) -/

section WithTopFarField

/-- Low-frequency asymptotic bound for the non-solenoidal far-field integral on `WithTop ℤ`:
if `HasComponentOrder (fun ω ↦ ∫ y, ‖jSigma ω y‖ ∂σ) α`, then the norm of the non-solenoidal
far-field integral also has component order `α` (including `α = ⊤` for vanishing components). -/
theorem hasComponentOrder_nonSolenoidalFarField (σ : Measure Euclid3) (μ₀ ε₀ : ℝ) (xHat : Euclid3)
    (jSigma : ℝ → Euclid3 → Vec3C) {α : WithTop ℤ}
    (hSigma : HasComponentOrder (fun ω ↦ ∫ y, ‖jSigma ω y‖ ∂σ) α) :
    HasComponentOrder (fun ω ↦ ‖∫ y, farFieldPhase μ₀ ε₀ ω xHat y • jSigma ω y ∂σ‖) α := by
  exact hasComponentOrder_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun ω ↦ norm_nonSolenoidalFarField_le σ μ₀ ε₀ ω xHat (jSigma ω)) hSigma

/-- Low-frequency asymptotic bound for the static-extracted solenoidal far-field integral on
`WithTop ℤ`: if `0 < μ₀`, `0 < ε₀`, `‖xHat‖ = 1`, `0 ≤ R`, `∀ᵐ y ∂σ, ‖y‖ ≤ R`, `jHarm` and
`jLoop` are `σ`-integrable, and their $L^1(\sigma)$ norms have `HasComponentOrder` exponents
`β, γ : WithTop ℤ`, then the extracted solenoidal far-field integral has order `min β γ + 1`
(covering vanishing components such as `β = ⊤` on simply connected surfaces). -/
theorem hasComponentOrder_extractedSolenoidalFarField (σ : Measure Euclid3) {μ₀ ε₀ : ℝ}
    (hμ : 0 < μ₀) (hε : 0 < ε₀) {xHat : Euclid3} (hx : ‖xHat‖ = 1)
    {R : ℝ} (hR : 0 ≤ R) (hbound : ∀ᵐ y ∂σ, ‖y‖ ≤ R)
    (jHarm jLoop : ℝ → Euclid3 → Vec3C) {β γ : WithTop ℤ}
    (hintHarm : ∀ ω, Integrable (jHarm ω) σ) (hintLoop : ∀ ω, Integrable (jLoop ω) σ)
    (hHarm : HasComponentOrder (fun ω ↦ ∫ y, ‖jHarm ω y‖ ∂σ) β)
    (hLoop : HasComponentOrder (fun ω ↦ ∫ y, ‖jLoop ω y‖ ∂σ) γ) :
    HasComponentOrder
      (fun ω ↦ ‖∫ y, extractedFarFieldPhase μ₀ ε₀ ω xHat y • (jHarm ω y + jLoop ω y) ∂σ‖)
      (min β γ + 1) := by
  cases β with
  | top =>
    cases γ with
    | top =>
      rw [hasComponentOrder_top] at hHarm hLoop
      rw [min_self, WithTop.top_add, hasComponentOrder_top]
      intro k
      have h := isBigO_extractedSolenoidalFarField σ hμ hε hx hR hbound jHarm jLoop
        hintHarm hintLoop (hHarm (k - 1)) (hLoop (k - 1))
      simpa only [min_self, sub_add_cancel] using h.norm_left
    | coe g =>
      rw [hasComponentOrder_top] at hHarm
      rw [hasComponentOrder_coe] at hLoop
      rw [min_eq_right le_top, ← WithTop.coe_one, ← WithTop.coe_add, hasComponentOrder_coe]
      have h := isBigO_extractedSolenoidalFarField σ hμ hε hx hR hbound jHarm jLoop
        hintHarm hintLoop (hHarm g) hLoop
      simpa only [min_self] using h.norm_left
  | coe b =>
    cases γ with
    | top =>
      rw [hasComponentOrder_coe] at hHarm
      rw [hasComponentOrder_top] at hLoop
      rw [min_eq_left le_top, ← WithTop.coe_one, ← WithTop.coe_add, hasComponentOrder_coe]
      have h := isBigO_extractedSolenoidalFarField σ hμ hε hx hR hbound jHarm jLoop
        hintHarm hintLoop hHarm (hLoop b)
      simpa only [min_self] using h.norm_left
    | coe g =>
      rw [hasComponentOrder_coe] at hHarm hLoop
      have hmin : min (b : WithTop ℤ) (g : WithTop ℤ) + 1 =
          ((min b g + 1 : ℤ) : WithTop ℤ) := by
        simp only [min_def, WithTop.coe_le_coe]
        split_ifs <;> simp [← WithTop.coe_one, ← WithTop.coe_add]
      rw [hmin, hasComponentOrder_coe]
      exact (isBigO_extractedSolenoidalFarField σ hμ hε hx hR hbound jHarm jLoop
        hintHarm hintLoop hHarm hLoop).norm_left

/-- Full low-frequency asymptotic bound for `stabilizedFarField` on `WithTop ℤ`: under
`HasComponentOrder` hypotheses with exponents `α β γ : WithTop ℤ`, the norm of
`stabilizedFarField σ μ₀ ε₀ ω xHat (jSigma ω) (fun y ↦ jHarm ω y + jLoop ω y)` has component
order `min α (min β γ + 1)`. -/
theorem hasComponentOrder_stabilizedFarField (σ : Measure Euclid3) {μ₀ ε₀ : ℝ}
    (hμ : 0 < μ₀) (hε : 0 < ε₀) {xHat : Euclid3} (hx : ‖xHat‖ = 1)
    {R : ℝ} (hR : 0 ≤ R) (hbound : ∀ᵐ y ∂σ, ‖y‖ ≤ R)
    (jSigma jHarm jLoop : ℝ → Euclid3 → Vec3C) {α β γ : WithTop ℤ}
    (hintHarm : ∀ ω, Integrable (jHarm ω) σ) (hintLoop : ∀ ω, Integrable (jLoop ω) σ)
    (hSigma : HasComponentOrder (fun ω ↦ ∫ y, ‖jSigma ω y‖ ∂σ) α)
    (hHarm : HasComponentOrder (fun ω ↦ ∫ y, ‖jHarm ω y‖ ∂σ) β)
    (hLoop : HasComponentOrder (fun ω ↦ ∫ y, ‖jLoop ω y‖ ∂σ) γ) :
    HasComponentOrder
      (fun ω ↦ ‖stabilizedFarField σ μ₀ ε₀ ω xHat (jSigma ω) (fun y ↦ jHarm ω y + jLoop ω y)‖)
      (min α (min β γ + 1)) := by
  have h1 := hasComponentOrder_nonSolenoidalFarField σ μ₀ ε₀ xHat jSigma hSigma
  have h2 := hasComponentOrder_extractedSolenoidalFarField σ hμ hε hx hR hbound
    jHarm jLoop hintHarm hintLoop hHarm hLoop
  refine hasComponentOrder_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ω ↦ ?_) (h1.add h2)
  rw [stabilizedFarField_def]
  exact norm_add_le _ _

end WithTopFarField

end Papers.arxiv_2608_08314
