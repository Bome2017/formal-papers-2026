module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan Abeyaratne, Roberto Paroni, Marco
   Picchi Scardaoni, "Surface Growth Driven by an Optimality Criterion", arXiv:2605.13602 (v1),
   https://arxiv.org/abs/2605.13602v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2605_13602.BeamMechanics
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Variational Formulation of Optimality-Driven Surface Growth

Formalization of the discrete-time variational surface growth framework, mean compliance
functional, minimizing-movement regularization, and piecewise-constant finite-element
discretization.

## Main declarations

- `beamMass`, `weightedBeamMass`, `twoLayerBeamMass`, `twoLayerBeamMass_eq`,
  `twoLayerBeamMass_ne_singleDensity_formula`: total cross-sectional beam mass
  $m = \int_0^\ell h(x)\,dx$, single-density weighted mass, and two-layer composite beam mass
  $\int_0^\ell (\rho_0 h_0(x) + \rho_1(h_1(x) - h_0(x)))\,dx$.
- `AdmissibleHeights`, `SubmassAdmissibleHeights`, `RegularizedAdmissibleHeights`,
  `SubmassRegularizedAdmissibleHeights`, `convex_admissibleHeights`,
  `convex_submassAdmissibleHeights`, `convex_regularizedAdmissibleHeights`,
  `convex_submassRegularizedAdmissibleHeights`, `admissibleHeights_nonempty`,
  `regularizedAdmissibleHeights_nonempty`: admissible cross-sectional height profiles
  $h \ge h_{\mathrm{prev}}$ with prescribed exact mass $\int_0^\ell h\,dx = m$ or upper mass bound
  $\int_0^\ell h\,dx \le m$ (both $L^1$ and $L^2$-increment guarded), their convexity, and
  nonemptiness via uniform accretion.
- `meanCompliance`, `complianceDensity`, `inner_compliance_integral`,
  `meanCompliance_eq_integral_cubic`, `oneLayerMeanCompliance`, `multiLayerMeanCompliance`:
  mean compliance $C(h) = \int_0^\ell \int_0^{h(x)} E (\varepsilon(x) + y\kappa(x))^2\,dy\,dx$,
  its cross-sectional cubic reduction, and coupled step-1 and step-$i$ compliance functionals.
- `IsGrowthMinimizer`, `regularizedObjective`, `IsRegularizedGrowthMinimizer`,
  `IsSubmassRegularizedMinimizer`, `isSubmassRegularizedMinimizer_self_of_mono`: incremental
  compliance minimization problems, De Giorgi--Braides $L^2$-regularized problems over
  $L^2$-guarded admissible profiles, and zero material absorption when compliance increases with
  height.
- `gridStep`, `gridNode`, `gridMidpoint`, `discreteComplianceObj`,
  `oneLayerDiscreteComplianceObj`, `discreteMass`, `piecewiseConstProfile`,
  `beamMass_piecewiseConstProfile`, `oneLayerMeanCompliance_piecewiseConstProfile`:
  piecewise-constant finite-element discretization on a uniform mesh of $(0,\ell)$ and exact mass
  and compliance identities.

## Source correspondence

- Section 3 (`sec_sg`), equations `\label{C}`, and Remarks 2 and 3.
- Section 4.2, equations `\label{prob_disc1_cor}`, and Remark
  `\label{rem3}` (`arXiv:2605.13602v1`).

## Formalization Notes

- Section 3, Remark 2 (`superficial_growth_mit_v05.tex`, lines 629--634): when the original core
  ($0 \le y \le h_0(x)$) has mass density $\rho_0$ and the deposited layer
  ($h_0(x) < y \le h_1(x)$) has a distinct mass density $\rho_1 \ne \rho_0$, the total mass after
  the first deposition is $\int_0^\ell (\rho_0 h_0(x) + \rho_1(h_1(x) - h_0(x)))\,dx$
  (`twoLayerBeamMass_eq`) rather than $\int_0^\ell \rho_1 h_1(x)\,dx$
  (`twoLayerBeamMass_ne_singleDensity_formula`). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2605_13602

open MeasureTheory Set

/-! ### Total and Weighted Beam Mass -/

/-- Total mass $m = \int_0^\ell h(x)\,dx$ of a beam of length $\ell$ and cross-sectional height
profile $h$ with unit mass density. -/
noncomputable def beamMass (ℓ : ℝ) (h : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..ℓ, h x

theorem beamMass_def (ℓ : ℝ) (h : ℝ → ℝ) :
    beamMass ℓ h = ∫ x in (0 : ℝ)..ℓ, h x :=
  rfl

/-- Weighted mass $\int_0^\ell \rho(x) h(x)\,dx$ of a beam of length $\ell$, height profile $h$,
and mass density profile $\rho$. -/
noncomputable def weightedBeamMass (ℓ : ℝ) (ρ h : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..ℓ, ρ x * h x

theorem weightedBeamMass_def (ℓ : ℝ) (ρ h : ℝ → ℝ) :
    weightedBeamMass ℓ ρ h = ∫ x in (0 : ℝ)..ℓ, ρ x * h x :=
  rfl

/-- Constant mass density $\rho(x) \equiv \rho_0$ scales `beamMass` by $\rho_0$. -/
theorem weightedBeamMass_const (ℓ ρ₀ : ℝ) (h : ℝ → ℝ) :
    weightedBeamMass ℓ (fun _ ↦ ρ₀) h = ρ₀ * beamMass ℓ h := by
  simp only [weightedBeamMass, beamMass, intervalIntegral.integral_const_mul]

/-- Unit mass density $\rho \equiv 1$ recovers `beamMass`. -/
@[simp]
theorem weightedBeamMass_one_eq_beamMass (ℓ : ℝ) (h : ℝ → ℝ) :
    weightedBeamMass ℓ (fun _ ↦ 1) h = beamMass ℓ h := by
  simp [weightedBeamMass, beamMass]

/-- Total mass of a constant height profile $h(x) \equiv c$ on $[0,\ell]$. -/
theorem beamMass_const (ℓ c : ℝ) :
    beamMass ℓ (fun _ ↦ c) = c * ℓ := by
  simp [beamMass, mul_comm]

/-- Linearity of `beamMass` under pointwise addition of integrable profiles. -/
theorem beamMass_add {ℓ : ℝ} {h₁ h₂ : ℝ → ℝ}
    (hh₁ : IntervalIntegrable h₁ volume 0 ℓ) (hh₂ : IntervalIntegrable h₂ volume 0 ℓ) :
    beamMass ℓ (fun x ↦ h₁ x + h₂ x) = beamMass ℓ h₁ + beamMass ℓ h₂ :=
  intervalIntegral.integral_add hh₁ hh₂

/-- Linearity of `beamMass` under scalar multiplication. -/
theorem beamMass_smul (ℓ c : ℝ) (h : ℝ → ℝ) :
    beamMass ℓ (fun x ↦ c * h x) = c * beamMass ℓ h :=
  intervalIntegral.integral_const_mul c h

/-- Monotonicity of `beamMass` with respect to pointwise ordering of height profiles on $[0,\ell]$
when $0 \le \ell$. -/
theorem beamMass_mono {ℓ : ℝ} {h₁ h₂ : ℝ → ℝ} (hℓ : 0 ≤ ℓ)
    (hh₁ : IntervalIntegrable h₁ volume 0 ℓ) (hh₂ : IntervalIntegrable h₂ volume 0 ℓ)
    (hle : ∀ x ∈ Icc (0 : ℝ) ℓ, h₁ x ≤ h₂ x) :
    beamMass ℓ h₁ ≤ beamMass ℓ h₂ :=
  intervalIntegral.integral_mono_on hℓ hh₁ hh₂ hle

/-- Total mass $\int_0^\ell \int_0^{h_1(x)} \rho(x,y)\,dy\,dx$ of a composite beam whose core
$0 \le y \le h_0(x)$ has mass density $\rho_0$ and whose deposited layer $h_0(x) < y \le h_1(x)$
has mass density $\rho_1$. -/
noncomputable def twoLayerBeamMass (ℓ ρ₀ ρ₁ : ℝ) (h₀ h₁ : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..ℓ, ∫ y in (0 : ℝ)..(h₁ x), if y ≤ h₀ x then ρ₀ else ρ₁

theorem twoLayerBeamMass_def (ℓ ρ₀ ρ₁ : ℝ) (h₀ h₁ : ℝ → ℝ) :
    twoLayerBeamMass ℓ ρ₀ ρ₁ h₀ h₁ =
      ∫ x in (0 : ℝ)..ℓ, ∫ y in (0 : ℝ)..(h₁ x), if y ≤ h₀ x then ρ₀ else ρ₁ :=
  rfl

private lemma inner_twoLayer_density_integral {ρ₀ ρ₁ a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ y in (0 : ℝ)..b, if y ≤ a then ρ₀ else ρ₁) = ρ₀ * a + ρ₁ * (b - a) := by
  have heq1 : EqOn (fun _ : ℝ ↦ ρ₀) (fun y ↦ if y ≤ a then ρ₀ else ρ₁) (Icc 0 a) := by
    intro y hy
    simp [hy.2]
  have heq2 : EqOn (fun _ : ℝ ↦ ρ₁) (fun y ↦ if y ≤ a then ρ₀ else ρ₁) (Ioc a b) := by
    intro y hy
    simp [not_le.mpr hy.1]
  have hint1 : IntervalIntegrable (fun y ↦ if y ≤ a then ρ₀ else ρ₁) volume 0 a := by
    refine ⟨(integrableOn_const (hs := measure_Ioc_lt_top.ne)).congr_fun
      (heq1.mono Ioc_subset_Icc_self) measurableSet_Ioc, ?_⟩
    rw [Ioc_eq_empty (not_lt.mpr ha)]
    exact integrableOn_empty
  have hint2 : IntervalIntegrable (fun y ↦ if y ≤ a then ρ₀ else ρ₁) volume a b := by
    refine ⟨(integrableOn_const (hs := measure_Ioc_lt_top.ne)).congr_fun
      heq2 measurableSet_Ioc, ?_⟩
    rw [Ioc_eq_empty (not_lt.mpr hab)]
    exact integrableOn_empty
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hi1 : (∫ y in (0 : ℝ)..a, if y ≤ a then ρ₀ else ρ₁) = ∫ _ in (0 : ℝ)..a, ρ₀ :=
    intervalIntegral.integral_congr (uIcc_of_le ha ▸ heq1.symm)
  have hi2 : (∫ y in a..b, if y ≤ a then ρ₀ else ρ₁) = ∫ _ in a..b, ρ₁ := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun y hy ↦ ?_)
    rw [uIoc_of_le hab] at hy
    exact (heq2 hy).symm
  rw [hi1, hi2, intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp only [smul_eq_mul, sub_zero]
  ring

/-- Composite mass formula for a beam with core density $\rho_0$ and deposited-layer density
$\rho_1$: for $0 \le \ell$ and $0 \le h_0(x) \le h_1(x)$ on $[0,\ell]$,
`twoLayerBeamMass ℓ ρ₀ ρ₁ h₀ h₁ = ρ₀ * beamMass ℓ h₀ + ρ₁ * beamMass ℓ (h₁ - h₀)`. -/
theorem twoLayerBeamMass_eq {ℓ ρ₀ ρ₁ : ℝ} {h₀ h₁ : ℝ → ℝ} (hℓ : 0 ≤ ℓ)
    (hh₀_int : IntervalIntegrable h₀ volume 0 ℓ) (hh₁_int : IntervalIntegrable h₁ volume 0 ℓ)
    (hh₀_nonneg : ∀ x ∈ Icc (0 : ℝ) ℓ, 0 ≤ h₀ x)
    (hle : ∀ x ∈ Icc (0 : ℝ) ℓ, h₀ x ≤ h₁ x) :
    twoLayerBeamMass ℓ ρ₀ ρ₁ h₀ h₁ =
      ρ₀ * beamMass ℓ h₀ + ρ₁ * beamMass ℓ (fun x ↦ h₁ x - h₀ x) := by
  have hcongr : (∫ x in (0 : ℝ)..ℓ, ∫ y in (0 : ℝ)..(h₁ x), if y ≤ h₀ x then ρ₀ else ρ₁) =
      ∫ x in (0 : ℝ)..ℓ, (ρ₀ * h₀ x + ρ₁ * (h₁ x - h₀ x)) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hℓ] at hx
    exact inner_twoLayer_density_integral (hh₀_nonneg x hx) (hle x hx)
  rw [twoLayerBeamMass_def, hcongr,
    intervalIntegral.integral_add (hh₀_int.const_mul ρ₀) ((hh₁_int.sub hh₀_int).const_mul ρ₁),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    beamMass_def, beamMass_def]

/-- When $\rho_1 = \rho_0$, `twoLayerBeamMass` reduces to $\rho_0 \int_0^\ell h_1(x)\,dx$. -/
theorem twoLayerBeamMass_same_density (ℓ ρ₀ : ℝ) (h₀ h₁ : ℝ → ℝ) :
    twoLayerBeamMass ℓ ρ₀ ρ₀ h₀ h₁ = ρ₀ * beamMass ℓ h₁ := by
  simp [twoLayerBeamMass, beamMass, smul_eq_mul, mul_comm]

/-- Genuine-carrier counterexample to the single-density formula $\int_0^\ell \rho_1 h_1(x)\,dx$
at $i = 1$ in Section 3, Remark 2 when $\rho_0 \ne \rho_1$: for $\ell = 20$, $h_0 \equiv 3/10$,
$h_1 \equiv 1/2$, $\rho_0 = 1$, and $\rho_1 = 2$, the composite beam mass is $14$ whereas
$\int_0^{20} \rho_1 h_1(x)\,dx = 20$. -/
theorem twoLayerBeamMass_ne_singleDensity_formula :
    let ℓ : ℝ := 20
    let ρ₀ : ℝ := 1
    let ρ₁ : ℝ := 2
    let h₀ : ℝ → ℝ := fun _ ↦ 3 / 10
    let h₁ : ℝ → ℝ := fun _ ↦ 1 / 2
    0 < ℓ ∧ 0 < ρ₀ ∧ 0 < ρ₁ ∧ ρ₀ ≠ ρ₁ ∧
      (∀ x ∈ Icc (0 : ℝ) ℓ, 0 < h₀ x ∧ h₀ x ≤ h₁ x) ∧
      twoLayerBeamMass ℓ ρ₀ ρ₁ h₀ h₁ = 14 ∧
      (∫ x in (0 : ℝ)..ℓ, ρ₁ * h₁ x) = 20 ∧
      twoLayerBeamMass ℓ ρ₀ ρ₁ h₀ h₁ ≠ ∫ x in (0 : ℝ)..ℓ, ρ₁ * h₁ x := by
  dsimp only
  have hmass : twoLayerBeamMass 20 1 2 (fun _ ↦ 3 / 10) (fun _ ↦ 1 / 2) = 14 := by
    rw [twoLayerBeamMass_eq (by norm_num) intervalIntegrable_const intervalIntegrable_const
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)]
    simp only [beamMass_const]
    norm_num
  have hnaive : (∫ _ in (0 : ℝ)..20, (2 : ℝ) * (1 / 2 : ℝ)) = 20 := by
    simp
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ _ ↦ ⟨by norm_num, by norm_num⟩, hmass, hnaive, ?_⟩
  rw [hmass, hnaive]
  norm_num

/-! ### Admissible Cross-Sectional Height Sets -/

/-- Set of admissible cross-sectional height profiles $h$ after an accretion step from
$h_{\mathrm{prev}}$ with prescribed total mass $m$: integrable on $[0,\ell]$, satisfying
$\int_0^\ell h(x)\,dx = m$ and the non-ablation constraint $h(x) \ge h_{\mathrm{prev}}(x)$ on
$[0,\ell]$. -/
def AdmissibleHeights (ℓ : ℝ) (hPrev : ℝ → ℝ) (m : ℝ) : Set (ℝ → ℝ) :=
  {h | IntervalIntegrable h volume 0 ℓ ∧ beamMass ℓ h = m ∧
    ∀ x ∈ Icc (0 : ℝ) ℓ, hPrev x ≤ h x}

theorem admissibleHeights_def (ℓ : ℝ) (hPrev : ℝ → ℝ) (m : ℝ) :
    AdmissibleHeights ℓ hPrev m =
      {h | IntervalIntegrable h volume 0 ℓ ∧ beamMass ℓ h = m ∧
        ∀ x ∈ Icc (0 : ℝ) ℓ, hPrev x ≤ h x} :=
  rfl

@[simp]
theorem mem_admissibleHeights_iff {ℓ m : ℝ} {hPrev h : ℝ → ℝ} :
    h ∈ AdmissibleHeights ℓ hPrev m ↔
      IntervalIntegrable h volume 0 ℓ ∧ beamMass ℓ h = m ∧
        ∀ x ∈ Icc (0 : ℝ) ℓ, hPrev x ≤ h x :=
  Iff.rfl

/-- Relaxed admissible set of cross-sectional height profiles $h$ satisfying the upper mass bound
$\int_0^\ell h(x)\,dx \le m$ and $h(x) \ge h_{\mathrm{prev}}(x)$ on $[0,\ell]$, allowing partial or
zero material absorption. -/
def SubmassAdmissibleHeights (ℓ : ℝ) (hPrev : ℝ → ℝ) (m : ℝ) : Set (ℝ → ℝ) :=
  {h | IntervalIntegrable h volume 0 ℓ ∧ beamMass ℓ h ≤ m ∧
    ∀ x ∈ Icc (0 : ℝ) ℓ, hPrev x ≤ h x}

theorem submassAdmissibleHeights_def (ℓ : ℝ) (hPrev : ℝ → ℝ) (m : ℝ) :
    SubmassAdmissibleHeights ℓ hPrev m =
      {h | IntervalIntegrable h volume 0 ℓ ∧ beamMass ℓ h ≤ m ∧
        ∀ x ∈ Icc (0 : ℝ) ℓ, hPrev x ≤ h x} :=
  rfl

@[simp]
theorem mem_submassAdmissibleHeights_iff {ℓ m : ℝ} {hPrev h : ℝ → ℝ} :
    h ∈ SubmassAdmissibleHeights ℓ hPrev m ↔
      IntervalIntegrable h volume 0 ℓ ∧ beamMass ℓ h ≤ m ∧
        ∀ x ∈ Icc (0 : ℝ) ℓ, hPrev x ≤ h x :=
  Iff.rfl

/-- Every exact-mass admissible height profile lies in the submass-admissible set. -/
theorem admissibleHeights_subset_submassAdmissibleHeights (ℓ : ℝ) (hPrev : ℝ → ℝ) (m : ℝ) :
    AdmissibleHeights ℓ hPrev m ⊆ SubmassAdmissibleHeights ℓ hPrev m := by
  intro h hh
  exact ⟨hh.1, le_of_eq hh.2.1, hh.2.2⟩

/-- When $\int_0^\ell h_{\mathrm{prev}}(x)\,dx \le m$, the previous profile $h_{\mathrm{prev}}$
itself belongs to `SubmassAdmissibleHeights`. -/
theorem mem_submassAdmissibleHeights_self {ℓ m : ℝ} {hPrev : ℝ → ℝ}
    (hint : IntervalIntegrable hPrev volume 0 ℓ) (hm : beamMass ℓ hPrev ≤ m) :
    hPrev ∈ SubmassAdmissibleHeights ℓ hPrev m :=
  ⟨hint, hm, fun _ _ ↦ le_rfl⟩

/-- Convexity of the exact-mass admissible height set in $\mathbb{R} \to \mathbb{R}$. -/
theorem convex_admissibleHeights (ℓ : ℝ) (hPrev : ℝ → ℝ) (m : ℝ) :
    Convex ℝ (AdmissibleHeights ℓ hPrev m) := by
  intro h₁ hh₁ h₂ hh₂ a b ha hb hab
  refine ⟨(hh₁.1.const_mul a).add (hh₂.1.const_mul b), ?_, ?_⟩
  · have hsum : beamMass ℓ (a • h₁ + b • h₂) =
        beamMass ℓ (fun x ↦ a * h₁ x) + beamMass ℓ (fun x ↦ b * h₂ x) :=
      beamMass_add (hh₁.1.const_mul a) (hh₂.1.const_mul b)
    rw [hsum, beamMass_smul, beamMass_smul, hh₁.2.1, hh₂.2.1]
    calc a * m + b * m = (a + b) * m := by ring
      _ = 1 * m := by rw [hab]
      _ = m := one_mul m
  · intro x hx
    change hPrev x ≤ a * h₁ x + b * h₂ x
    calc hPrev x = (a + b) * hPrev x := by rw [hab, one_mul]
      _ = a * hPrev x + b * hPrev x := by ring
      _ ≤ a * h₁ x + b * h₂ x :=
        add_le_add (mul_le_mul_of_nonneg_left (hh₁.2.2 x hx) ha)
          (mul_le_mul_of_nonneg_left (hh₂.2.2 x hx) hb)

/-- Convexity of the submass-admissible height set in $\mathbb{R} \to \mathbb{R}$. -/
theorem convex_submassAdmissibleHeights (ℓ : ℝ) (hPrev : ℝ → ℝ) (m : ℝ) :
    Convex ℝ (SubmassAdmissibleHeights ℓ hPrev m) := by
  intro h₁ hh₁ h₂ hh₂ a b ha hb hab
  refine ⟨(hh₁.1.const_mul a).add (hh₂.1.const_mul b), ?_, ?_⟩
  · have hsum : beamMass ℓ (a • h₁ + b • h₂) =
        beamMass ℓ (fun x ↦ a * h₁ x) + beamMass ℓ (fun x ↦ b * h₂ x) :=
      beamMass_add (hh₁.1.const_mul a) (hh₂.1.const_mul b)
    rw [hsum, beamMass_smul, beamMass_smul]
    calc a * beamMass ℓ h₁ + b * beamMass ℓ h₂
        ≤ a * m + b * m :=
          add_le_add (mul_le_mul_of_nonneg_left hh₁.2.1 ha)
            (mul_le_mul_of_nonneg_left hh₂.2.1 hb)
      _ = (a + b) * m := by ring
      _ = m := by rw [hab, one_mul]
  · intro x hx
    change hPrev x ≤ a * h₁ x + b * h₂ x
    calc hPrev x = (a + b) * hPrev x := by rw [hab, one_mul]
      _ = a * hPrev x + b * hPrev x := by ring
      _ ≤ a * h₁ x + b * h₂ x :=
        add_le_add (mul_le_mul_of_nonneg_left (hh₁.2.2 x hx) ha)
          (mul_le_mul_of_nonneg_left (hh₂.2.2 x hx) hb)

/-- Nonemptiness of `AdmissibleHeights` when $0 < \ell$ and $\int_0^\ell h_{\mathrm{prev}}\,dx
\le m$, witnessed by the uniform accretion layer
$h(x) = h_{\mathrm{prev}}(x) + (m - m_{\mathrm{prev}})/\ell$. -/
theorem admissibleHeights_nonempty {ℓ m : ℝ} {hPrev : ℝ → ℝ}
    (hℓ : 0 < ℓ) (hint : IntervalIntegrable hPrev volume 0 ℓ) (hm : beamMass ℓ hPrev ≤ m) :
    (AdmissibleHeights ℓ hPrev m).Nonempty := by
  set δh : ℝ := (m - beamMass ℓ hPrev) / ℓ
  have hδh : 0 ≤ δh := div_nonneg (sub_nonneg.mpr hm) (le_of_lt hℓ)
  refine ⟨fun x ↦ hPrev x + δh, hint.add intervalIntegrable_const, ?_, ?_⟩
  · rw [beamMass_add hint intervalIntegrable_const, beamMass_const]
    have hℓne : ℓ ≠ 0 := ne_of_gt hℓ
    dsimp only [δh]
    field_simp
    ring
  · intro x _
    exact le_add_of_nonneg_right hδh

/-- Set of $L^2$-increment admissible cross-sectional height profiles $h$ after an accretion step
from $h_{\mathrm{prev}}$ with exact total mass $m$: $h \in \mathrm{AdmissibleHeights}\ \ell\
h_{\mathrm{prev}}\ m$ with $(h - h_{\mathrm{prev}})^2$ integrable on $[0,\ell]$. -/
def RegularizedAdmissibleHeights (ℓ : ℝ) (hPrev : ℝ → ℝ) (m : ℝ) : Set (ℝ → ℝ) :=
  {h ∈ AdmissibleHeights ℓ hPrev m |
    IntervalIntegrable (fun x ↦ (h x - hPrev x) ^ 2) volume 0 ℓ}

theorem regularizedAdmissibleHeights_def (ℓ : ℝ) (hPrev : ℝ → ℝ) (m : ℝ) :
    RegularizedAdmissibleHeights ℓ hPrev m =
      {h ∈ AdmissibleHeights ℓ hPrev m |
        IntervalIntegrable (fun x ↦ (h x - hPrev x) ^ 2) volume 0 ℓ} :=
  rfl

@[simp]
theorem mem_regularizedAdmissibleHeights_iff {ℓ m : ℝ} {hPrev h : ℝ → ℝ} :
    h ∈ RegularizedAdmissibleHeights ℓ hPrev m ↔
      h ∈ AdmissibleHeights ℓ hPrev m ∧
        IntervalIntegrable (fun x ↦ (h x - hPrev x) ^ 2) volume 0 ℓ :=
  Iff.rfl

/-- Every $L^2$-regularized admissible profile lies in `AdmissibleHeights`. -/
theorem regularizedAdmissibleHeights_subset_admissibleHeights (ℓ : ℝ) (hPrev : ℝ → ℝ) (m : ℝ) :
    RegularizedAdmissibleHeights ℓ hPrev m ⊆ AdmissibleHeights ℓ hPrev m :=
  fun _ hh ↦ hh.1

/-- Set of $L^2$-increment submass-admissible cross-sectional height profiles $h$ satisfying
$\int_0^\ell h(x)\,dx \le m$, $h(x) \ge h_{\mathrm{prev}}(x)$ on $[0,\ell]$, and integrability of
$(h - h_{\mathrm{prev}})^2$ on $[0,\ell]$. -/
def SubmassRegularizedAdmissibleHeights (ℓ : ℝ) (hPrev : ℝ → ℝ) (m : ℝ) : Set (ℝ → ℝ) :=
  {h ∈ SubmassAdmissibleHeights ℓ hPrev m |
    IntervalIntegrable (fun x ↦ (h x - hPrev x) ^ 2) volume 0 ℓ}

theorem submassRegularizedAdmissibleHeights_def (ℓ : ℝ) (hPrev : ℝ → ℝ) (m : ℝ) :
    SubmassRegularizedAdmissibleHeights ℓ hPrev m =
      {h ∈ SubmassAdmissibleHeights ℓ hPrev m |
        IntervalIntegrable (fun x ↦ (h x - hPrev x) ^ 2) volume 0 ℓ} :=
  rfl

@[simp]
theorem mem_submassRegularizedAdmissibleHeights_iff {ℓ m : ℝ} {hPrev h : ℝ → ℝ} :
    h ∈ SubmassRegularizedAdmissibleHeights ℓ hPrev m ↔
      h ∈ SubmassAdmissibleHeights ℓ hPrev m ∧
        IntervalIntegrable (fun x ↦ (h x - hPrev x) ^ 2) volume 0 ℓ :=
  Iff.rfl

/-- Every $L^2$-guarded submass-admissible profile lies in `SubmassAdmissibleHeights`. -/
theorem submassRegularizedAdmissibleHeights_subset_submassAdmissibleHeights
    (ℓ : ℝ) (hPrev : ℝ → ℝ) (m : ℝ) :
    SubmassRegularizedAdmissibleHeights ℓ hPrev m ⊆ SubmassAdmissibleHeights ℓ hPrev m :=
  fun _ hh ↦ hh.1

/-- Every exact-mass $L^2$-regularized admissible profile lies in
`SubmassRegularizedAdmissibleHeights`. -/
theorem regularizedAdmissibleHeights_subset_submassRegularizedAdmissibleHeights
    (ℓ : ℝ) (hPrev : ℝ → ℝ) (m : ℝ) :
    RegularizedAdmissibleHeights ℓ hPrev m ⊆ SubmassRegularizedAdmissibleHeights ℓ hPrev m :=
  fun _ hh ↦ ⟨admissibleHeights_subset_submassAdmissibleHeights ℓ hPrev m hh.1, hh.2⟩

/-- When $\int_0^\ell h_{\mathrm{prev}}(x)\,dx \le m$, the previous profile $h_{\mathrm{prev}}$
itself belongs to `SubmassRegularizedAdmissibleHeights`. -/
theorem mem_submassRegularizedAdmissibleHeights_self {ℓ m : ℝ} {hPrev : ℝ → ℝ}
    (hint : IntervalIntegrable hPrev volume 0 ℓ) (hm : beamMass ℓ hPrev ≤ m) :
    hPrev ∈ SubmassRegularizedAdmissibleHeights ℓ hPrev m := by
  refine ⟨mem_submassAdmissibleHeights_self hint hm, ?_⟩
  simp [sub_self]

private lemma aestronglyMeasurable_sub_of_sq_int {ℓ : ℝ} {h hPrev : ℝ → ℝ}
    (hge : ∀ x ∈ Icc (0 : ℝ) ℓ, hPrev x ≤ h x)
    (hsq : IntervalIntegrable (fun x ↦ (h x - hPrev x) ^ 2) volume 0 ℓ) :
    AEStronglyMeasurable (fun x ↦ h x - hPrev x) (volume.restrict (Ioc 0 ℓ)) := by
  have hsqrt : AEStronglyMeasurable
      (fun x ↦ Real.sqrt ((h x - hPrev x) ^ 2)) (volume.restrict (Ioc 0 ℓ)) :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hsq.1.aestronglyMeasurable
  refine hsqrt.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact Real.sqrt_sq (sub_nonneg.mpr (hge x (Ioc_subset_Icc_self hx)))

/-- Every profile $h \in \mathrm{RegularizedAdmissibleHeights}\ \ell\ h_{\mathrm{prev}}\ m$ on
$[0,\ell]$ ($0 \le \ell$) has integrable accretion increment $h - h_{\mathrm{prev}}$. -/
theorem intervalIntegrable_sub_of_mem_regularizedAdmissibleHeights {ℓ m : ℝ} (hℓ : 0 ≤ ℓ)
    {hPrev h : ℝ → ℝ} (hh : h ∈ RegularizedAdmissibleHeights ℓ hPrev m) :
    IntervalIntegrable (fun x ↦ h x - hPrev x) volume 0 ℓ := by
  refine ⟨?_, ?_⟩
  · refine (hh.2.1.add (intervalIntegrable_const (c := (1 : ℝ)) (a := 0) (b := ℓ)).1).mono'
      (aestronglyMeasurable_sub_of_sq_int hh.1.2.2 hh.2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simp only [Pi.add_apply, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (hh.1.2.2 x (Ioc_subset_Icc_self hx)))]
    have hsq1 : 0 ≤ (h x - hPrev x - 1) ^ 2 := sq_nonneg _
    have hexp : (h x - hPrev x - 1) ^ 2 =
        (h x - hPrev x) ^ 2 - 2 * (h x - hPrev x) + 1 := by ring
    linarith [sub_nonneg.mpr (hh.1.2.2 x (Ioc_subset_Icc_self hx))]
  · rw [Ioc_eq_empty (not_lt.mpr hℓ)]
    exact integrableOn_empty

private lemma intervalIntegrable_convex_sq_sub {ℓ a b : ℝ} (hℓ : 0 ≤ ℓ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) {hPrev h₁ h₂ : ℝ → ℝ}
    (hge₁ : ∀ x ∈ Icc (0 : ℝ) ℓ, hPrev x ≤ h₁ x)
    (hge₂ : ∀ x ∈ Icc (0 : ℝ) ℓ, hPrev x ≤ h₂ x)
    (hsq₁ : IntervalIntegrable (fun x ↦ (h₁ x - hPrev x) ^ 2) volume 0 ℓ)
    (hsq₂ : IntervalIntegrable (fun x ↦ (h₂ x - hPrev x) ^ 2) volume 0 ℓ) :
    IntervalIntegrable (fun x ↦ ((a • h₁ + b • h₂) x - hPrev x) ^ 2) volume 0 ℓ := by
  have hm₁ := aestronglyMeasurable_sub_of_sq_int hge₁ hsq₁
  have hm₂ := aestronglyMeasurable_sub_of_sq_int hge₂ hsq₂
  have hfun : (fun x ↦ ((a • h₁ + b • h₂) x - hPrev x) ^ 2) =
      fun x ↦ (a * (h₁ x - hPrev x) + b * (h₂ x - hPrev x)) ^ 2 := by
    ext x
    change (a * h₁ x + b * h₂ x - hPrev x) ^ 2 = _
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq]
    ring
  rw [hfun]
  refine ⟨?_, ?_⟩
  · refine ((hsq₁.1.const_mul a).add (hsq₂.1.const_mul b)).mono'
      ((continuous_pow 2).comp_aestronglyMeasurable ((hm₁.const_mul a).add (hm₂.const_mul b))) ?_
    refine Filter.Eventually.of_forall fun x ↦ ?_
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg (sq_nonneg _)]
    have hb_eq : b = 1 - a := by linarith
    have hdiff : a * (h₁ x - hPrev x) ^ 2 + b * (h₂ x - hPrev x) ^ 2 -
        (a * (h₁ x - hPrev x) + b * (h₂ x - hPrev x)) ^ 2 =
        a * b * ((h₁ x - hPrev x) - (h₂ x - hPrev x)) ^ 2 := by
      rw [hb_eq]
      ring
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ((h₁ x - hPrev x) - (h₂ x - hPrev x)))]
  · rw [Ioc_eq_empty (not_lt.mpr hℓ)]
    exact integrableOn_empty

/-- Convexity of `RegularizedAdmissibleHeights` when $0 \le \ell$. -/
theorem convex_regularizedAdmissibleHeights {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hPrev : ℝ → ℝ) (m : ℝ) :
    Convex ℝ (RegularizedAdmissibleHeights ℓ hPrev m) := by
  intro h₁ hh₁ h₂ hh₂ a b ha hb hab
  exact ⟨convex_admissibleHeights ℓ hPrev m hh₁.1 hh₂.1 ha hb hab,
    intervalIntegrable_convex_sq_sub hℓ ha hb hab hh₁.1.2.2 hh₂.1.2.2 hh₁.2 hh₂.2⟩

/-- Convexity of `SubmassRegularizedAdmissibleHeights` when $0 \le \ell$. -/
theorem convex_submassRegularizedAdmissibleHeights {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hPrev : ℝ → ℝ) (m : ℝ) :
    Convex ℝ (SubmassRegularizedAdmissibleHeights ℓ hPrev m) := by
  intro h₁ hh₁ h₂ hh₂ a b ha hb hab
  exact ⟨convex_submassAdmissibleHeights ℓ hPrev m hh₁.1 hh₂.1 ha hb hab,
    intervalIntegrable_convex_sq_sub hℓ ha hb hab hh₁.1.2.2 hh₂.1.2.2 hh₁.2 hh₂.2⟩

/-- Nonemptiness of `RegularizedAdmissibleHeights` when $0 < \ell$ and
$\int_0^\ell h_{\mathrm{prev}}\,dx \le m$, witnessed by uniform accretion
$h(x) = h_{\mathrm{prev}}(x) + (m - m_{\mathrm{prev}})/\ell$. -/
theorem regularizedAdmissibleHeights_nonempty {ℓ m : ℝ} {hPrev : ℝ → ℝ}
    (hℓ : 0 < ℓ) (hint : IntervalIntegrable hPrev volume 0 ℓ) (hm : beamMass ℓ hPrev ≤ m) :
    (RegularizedAdmissibleHeights ℓ hPrev m).Nonempty := by
  set δh : ℝ := (m - beamMass ℓ hPrev) / ℓ
  have hδh : 0 ≤ δh := div_nonneg (sub_nonneg.mpr hm) (le_of_lt hℓ)
  refine ⟨fun x ↦ hPrev x + δh, ⟨hint.add intervalIntegrable_const, ?_, ?_⟩, ?_⟩
  · rw [beamMass_add hint intervalIntegrable_const, beamMass_const]
    have hℓne : ℓ ≠ 0 := ne_of_gt hℓ
    dsimp only [δh]
    field_simp
    ring
  · intro x _
    exact le_add_of_nonneg_right hδh
  · simp [add_sub_cancel_left]

/-! ### Mean Compliance Functional -/

/-- Mean compliance $C(h) = \int_0^\ell \int_0^{h(x)} E\,(\varepsilon(x) + y\kappa(x))^2\,dy\,dx$
of a Bernoulli--Navier beam with Young's modulus $E$, height profile $h$, axial strain
$\varepsilon$, and curvature $\kappa$. -/
noncomputable def meanCompliance (E ℓ : ℝ) (h ε κ : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..ℓ, ∫ y in (0 : ℝ)..(h x), E * (ε x + y * κ x) ^ 2

theorem meanCompliance_def (E ℓ : ℝ) (h ε κ : ℝ → ℝ) :
    meanCompliance E ℓ h ε κ =
      ∫ x in (0 : ℝ)..ℓ, ∫ y in (0 : ℝ)..(h x), E * (ε x + y * κ x) ^ 2 :=
  rfl

/-- Equivalence of `meanCompliance` with the double integral of $E\,e(x,y)^2$ using
`totalStrain`. -/
theorem meanCompliance_eq_totalStrain (E ℓ : ℝ) (h ε κ : ℝ → ℝ) :
    meanCompliance E ℓ h ε κ =
      ∫ x in (0 : ℝ)..ℓ, ∫ y in (0 : ℝ)..(h x), E * (totalStrain ε κ x y) ^ 2 :=
  rfl

/-- Cross-sectional mean compliance integrand
$E (\varepsilon^2 h + \varepsilon \kappa h^2 + \frac{1}{3} \kappa^2 h^3)$ obtained after
integrating $E (\varepsilon + y\kappa)^2$ over $y \in [0,h]$. -/
noncomputable def complianceDensity (E h ε κ : ℝ) : ℝ :=
  E * (ε ^ 2 * h + ε * κ * h ^ 2 + (1 / 3 : ℝ) * κ ^ 2 * h ^ 3)

theorem complianceDensity_def (E h ε κ : ℝ) :
    complianceDensity E h ε κ =
      E * (ε ^ 2 * h + ε * κ * h ^ 2 + (1 / 3 : ℝ) * κ ^ 2 * h ^ 3) :=
  rfl

/-- Exact evaluation of the cross-sectional thickness integral
$\int_0^h E(\varepsilon + y\kappa)^2\,dy = E(\varepsilon^2 h + \varepsilon\kappa h^2 +
\frac{1}{3}\kappa^2 h^3)$ by the Fundamental Theorem of Calculus. -/
theorem inner_compliance_integral (E h ε κ : ℝ) :
    (∫ y in (0 : ℝ)..h, E * (ε + y * κ) ^ 2) = complianceDensity E h ε κ := by
  have hderiv : ∀ y ∈ uIcc (0 : ℝ) h,
      HasDerivAt (fun t ↦ complianceDensity E t ε κ) (E * (ε + y * κ) ^ 2) y := by
    intro y _
    have ht1 : HasDerivAt (fun t : ℝ ↦ ε ^ 2 * t) (ε ^ 2) y := by
      simpa using (hasDerivAt_id y).const_mul (ε ^ 2)
    have ht2 : HasDerivAt (fun t : ℝ ↦ ε * κ * t ^ 2) (ε * κ * (2 * y)) y := by
      have hp2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by
        simpa using hasDerivAt_pow 2 y
      exact hp2.const_mul (ε * κ)
    have ht3 : HasDerivAt (fun t : ℝ ↦ (1 / 3 : ℝ) * κ ^ 2 * t ^ 3)
        ((1 / 3 : ℝ) * κ ^ 2 * (3 * y ^ 2)) y := by
      have hp3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * y ^ 2) y := by
        simpa using hasDerivAt_pow 3 y
      exact hp3.const_mul ((1 / 3 : ℝ) * κ ^ 2)
    exact (((ht1.fun_add ht2).fun_add ht3).const_mul E).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun y ↦ E * (ε + y * κ) ^ 2) volume 0 h :=
    (continuous_const.mul ((continuous_const.add
      (continuous_id.mul continuous_const)).pow 2)).intervalIntegrable 0 h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [complianceDensity]
  ring

/-- Reduction of the two-dimensional mean compliance integral to the single-variable cubic
integral $E \int_0^\ell (\varepsilon^2(x) h(x) + \varepsilon(x)\kappa(x) h^2(x) +
\frac{1}{3}\kappa^2(x) h^3(x))\,dx$. -/
theorem meanCompliance_eq_integral_cubic (E ℓ : ℝ) (h ε κ : ℝ → ℝ) :
    meanCompliance E ℓ h ε κ =
      ∫ x in (0 : ℝ)..ℓ, complianceDensity E (h x) (ε x) (κ x) := by
  simp_rw [meanCompliance, inner_compliance_integral]

/-- Non-negativity of `complianceDensity` when $0 \le E$ and $0 \le h$. -/
theorem complianceDensity_nonneg {E h ε κ : ℝ} (hE : 0 ≤ E) (hh : 0 ≤ h) :
    0 ≤ complianceDensity E h ε κ := by
  rw [← inner_compliance_integral]
  exact intervalIntegral.integral_nonneg hh (fun y _ ↦ mul_nonneg hE (sq_nonneg _))

/-- Non-negativity of `meanCompliance` when $0 \le E$, $0 \le \ell$, and $0 \le h(x)$ on
$[0,\ell]$. -/
theorem meanCompliance_nonneg {E ℓ : ℝ} {h ε κ : ℝ → ℝ}
    (hE : 0 ≤ E) (hℓ : 0 ≤ ℓ) (hh : ∀ x ∈ Icc (0 : ℝ) ℓ, 0 ≤ h x) :
    0 ≤ meanCompliance E ℓ h ε κ := by
  rw [meanCompliance_eq_integral_cubic]
  exact intervalIntegral.integral_nonneg hℓ (fun x hx ↦ complianceDensity_nonneg hE (hh x hx))

/-! ### Incremental and Regularized Variational Growth Problems -/

/-- Global minimizer condition for an incremental surface growth step from $h_{\mathrm{prev}}$
with prescribed mass $m$ and compliance objective $C$: $h \in \mathrm{AdmissibleHeights}\ \ell\
h_{\mathrm{prev}}\ m$ minimizes $C$ over all admissible profiles. -/
def IsGrowthMinimizer (ℓ m : ℝ) (C : (ℝ → ℝ) → ℝ) (hPrev h : ℝ → ℝ) : Prop :=
  h ∈ AdmissibleHeights ℓ hPrev m ∧
    ∀ hTilde ∈ AdmissibleHeights ℓ hPrev m, C h ≤ C hTilde

theorem isGrowthMinimizer_def (ℓ m : ℝ) (C : (ℝ → ℝ) → ℝ) (hPrev h : ℝ → ℝ) :
    IsGrowthMinimizer ℓ m C hPrev h ↔
      h ∈ AdmissibleHeights ℓ hPrev m ∧
        ∀ hTilde ∈ AdmissibleHeights ℓ hPrev m, C h ≤ C hTilde :=
  Iff.rfl

/-- Minimizing-movement regularized compliance objective
$C(h) + \frac{1}{2\tau} \int_0^\ell |h(x) - h_{\mathrm{prev}}(x)|^2\,dx$ with regularization
parameter $\tau > 0$. -/
noncomputable def regularizedObjective (ℓ τ : ℝ) (C : (ℝ → ℝ) → ℝ) (hPrev h : ℝ → ℝ) : ℝ :=
  C h + (1 / (2 * τ)) * ∫ x in (0 : ℝ)..ℓ, (h x - hPrev x) ^ 2

theorem regularizedObjective_def (ℓ τ : ℝ) (C : (ℝ → ℝ) → ℝ) (hPrev h : ℝ → ℝ) :
    regularizedObjective ℓ τ C hPrev h =
      C h + (1 / (2 * τ)) * ∫ x in (0 : ℝ)..ℓ, (h x - hPrev x) ^ 2 :=
  rfl

/-- Evaluating the regularized objective at $h = h_{\mathrm{prev}}$ eliminates the penalty term. -/
@[simp]
theorem regularizedObjective_self (ℓ τ : ℝ) (C : (ℝ → ℝ) → ℝ) (hPrev : ℝ → ℝ) :
    regularizedObjective ℓ τ C hPrev hPrev = C hPrev := by
  simp [regularizedObjective]

/-- For $0 \le \ell$ and $0 < \tau$, the $L^2$ penalty is non-negative, so `regularizedObjective`
dominates the unregularized objective $C(h)$. -/
theorem regularizedObjective_ge_base {ℓ τ : ℝ} {C : (ℝ → ℝ) → ℝ} {hPrev h : ℝ → ℝ}
    (hℓ : 0 ≤ ℓ) (hτ : 0 < τ) :
    C h ≤ regularizedObjective ℓ τ C hPrev h := by
  have hpen : 0 ≤ (1 / (2 * τ)) * ∫ x in (0 : ℝ)..ℓ, (h x - hPrev x) ^ 2 := by
    refine mul_nonneg (div_nonneg zero_le_one (by linarith)) ?_
    exact intervalIntegral.integral_nonneg hℓ (fun _ _ ↦ sq_nonneg _)
  linarith [regularizedObjective_def ℓ τ C hPrev h]

/-- Global minimizer condition for the $L^2$-regularized growth problem with exact mass constraint
$\int_0^\ell h(x)\,dx = m$ over `RegularizedAdmissibleHeights`. -/
def IsRegularizedGrowthMinimizer (ℓ τ m : ℝ) (C : (ℝ → ℝ) → ℝ) (hPrev h : ℝ → ℝ) : Prop :=
  h ∈ RegularizedAdmissibleHeights ℓ hPrev m ∧
    ∀ hTilde ∈ RegularizedAdmissibleHeights ℓ hPrev m,
      regularizedObjective ℓ τ C hPrev h ≤ regularizedObjective ℓ τ C hPrev hTilde

theorem isRegularizedGrowthMinimizer_def (ℓ τ m : ℝ) (C : (ℝ → ℝ) → ℝ) (hPrev h : ℝ → ℝ) :
    IsRegularizedGrowthMinimizer ℓ τ m C hPrev h ↔
      h ∈ RegularizedAdmissibleHeights ℓ hPrev m ∧
        ∀ hTilde ∈ RegularizedAdmissibleHeights ℓ hPrev m,
          regularizedObjective ℓ τ C hPrev h ≤ regularizedObjective ℓ τ C hPrev hTilde :=
  Iff.rfl

/-- Global minimizer condition for the $L^2$-regularized growth problem with submass constraint
$\int_0^\ell h(x)\,dx \le m$ over `SubmassRegularizedAdmissibleHeights`, allowing the beam to
reject supplied material. -/
def IsSubmassRegularizedMinimizer (ℓ τ m : ℝ) (C : (ℝ → ℝ) → ℝ) (hPrev h : ℝ → ℝ) : Prop :=
  h ∈ SubmassRegularizedAdmissibleHeights ℓ hPrev m ∧
    ∀ hTilde ∈ SubmassRegularizedAdmissibleHeights ℓ hPrev m,
      regularizedObjective ℓ τ C hPrev h ≤ regularizedObjective ℓ τ C hPrev hTilde

theorem isSubmassRegularizedMinimizer_def (ℓ τ m : ℝ) (C : (ℝ → ℝ) → ℝ) (hPrev h : ℝ → ℝ) :
    IsSubmassRegularizedMinimizer ℓ τ m C hPrev h ↔
      h ∈ SubmassRegularizedAdmissibleHeights ℓ hPrev m ∧
        ∀ hTilde ∈ SubmassRegularizedAdmissibleHeights ℓ hPrev m,
          regularizedObjective ℓ τ C hPrev h ≤ regularizedObjective ℓ τ C hPrev hTilde :=
  Iff.rfl

/-- Zero material absorption under submass regularization: if $C(h) = \int_0^\ell c(x, h(x))\,dx$
where $y \mapsto c(x, y)$ is monotone nondecreasing on $[h_{\mathrm{prev}}(x), \infty)$ for every
$x \in [0,\ell]$, then $h_{\mathrm{prev}}$ itself is a global minimizer of the submass
regularized growth problem. -/
theorem isSubmassRegularizedMinimizer_self_of_mono {ℓ τ m : ℝ} {C : (ℝ → ℝ) → ℝ}
    {c : ℝ → ℝ → ℝ} {hPrev : ℝ → ℝ}
    (hℓ : 0 ≤ ℓ) (hτ : 0 < τ)
    (hintPrev : IntervalIntegrable hPrev volume 0 ℓ) (hm : beamMass ℓ hPrev ≤ m)
    (hC : ∀ h ∈ SubmassRegularizedAdmissibleHeights ℓ hPrev m,
      C h = ∫ x in (0 : ℝ)..ℓ, c x (h x))
    (hcInt : ∀ h ∈ SubmassRegularizedAdmissibleHeights ℓ hPrev m,
      IntervalIntegrable (fun x ↦ c x (h x)) volume 0 ℓ)
    (hcMono : ∀ x ∈ Icc (0 : ℝ) ℓ, ∀ y, hPrev x ≤ y → c x (hPrev x) ≤ c x y) :
    IsSubmassRegularizedMinimizer ℓ τ m C hPrev hPrev := by
  have hself : hPrev ∈ SubmassRegularizedAdmissibleHeights ℓ hPrev m :=
    mem_submassRegularizedAdmissibleHeights_self hintPrev hm
  refine ⟨hself, fun hTilde hhTilde ↦ ?_⟩
  rw [regularizedObjective_self, hC hPrev hself]
  have hmonoInt : (∫ x in (0 : ℝ)..ℓ, c x (hPrev x)) ≤ ∫ x in (0 : ℝ)..ℓ, c x (hTilde x) :=
    intervalIntegral.integral_mono_on hℓ (hcInt hPrev hself) (hcInt hTilde hhTilde)
      (fun x hx ↦ hcMono x hx (hTilde x) (hhTilde.1.2.2 x hx))
  rw [← hC hTilde hhTilde] at hmonoInt
  exact le_trans hmonoInt (regularizedObjective_ge_base hℓ hτ)

/-! ### Piecewise-Constant Finite-Element Discretization -/

/-- Mesh spacing $\delta := \ell / N$ of a uniform partition of $(0,\ell)$ into $N$
subintervals. -/
noncomputable def gridStep (ℓ : ℝ) (N : ℕ) : ℝ :=
  ℓ / (N : ℝ)

theorem gridStep_def (ℓ : ℝ) (N : ℕ) :
    gridStep ℓ N = ℓ / (N : ℝ) :=
  rfl

/-- Mesh node $x_{j+1} = j\,\delta$ for $j \in \{0, \dots, N\}$. -/
noncomputable def gridNode (ℓ : ℝ) (N j : ℕ) : ℝ :=
  (j : ℝ) * gridStep ℓ N

theorem gridNode_def (ℓ : ℝ) (N j : ℕ) :
    gridNode ℓ N j = (j : ℝ) * gridStep ℓ N :=
  rfl

/-- Midpoint $x^c_{j+1} = (j + \frac{1}{2})\delta$ of the $j$-th subinterval
$(x_{j+1}, x_{j+2})$ for $j \in \mathrm{Fin}\ N$. -/
noncomputable def gridMidpoint (ℓ : ℝ) (N : ℕ) (j : Fin N) : ℝ :=
  ((j : ℝ) + 1 / 2) * gridStep ℓ N

theorem gridMidpoint_def (ℓ : ℝ) (N : ℕ) (j : Fin N) :
    gridMidpoint ℓ N j = ((j : ℝ) + 1 / 2) * gridStep ℓ N :=
  rfl

/-- Characterization of `gridMidpoint` as the arithmetic average $(x_{j+1} + x_{j+2}) / 2$ of the
adjacent mesh nodes. -/
theorem gridMidpoint_eq_average (ℓ : ℝ) (N : ℕ) (j : Fin N) :
    gridMidpoint ℓ N j = (gridNode ℓ N j.1 + gridNode ℓ N (j.1 + 1)) / 2 := by
  simp only [gridMidpoint, gridNode, Nat.cast_add, Nat.cast_one]
  ring

/-- When $0 < \ell$, the midpoint `gridMidpoint ℓ N j` lies strictly inside the $j$-th subinterval
$(x_{j+1}, x_{j+2})$. -/
theorem gridMidpoint_mem_Ioo {ℓ : ℝ} (hℓ : 0 < ℓ) (N : ℕ) (j : Fin N) :
    gridMidpoint ℓ N j ∈ Ioo (gridNode ℓ N j.1) (gridNode ℓ N (j.1 + 1)) := by
  have hδ : 0 < gridStep ℓ N := div_pos hℓ (Nat.cast_pos.mpr j.pos)
  simp only [mem_Ioo, gridMidpoint, gridNode, Nat.cast_add, Nat.cast_one]
  constructor <;> nlinarith

/-- Discrete midpoint-quadrature compliance objective $\delta \sum_{j=0}^{N-1} c_j$ associated
with piecewise-constant nodal heights $h^{(j)}$ evaluated at the subinterval midpoints. -/
noncomputable def discreteComplianceObj (E ℓ : ℝ) (N : ℕ) (hVec : Fin N → ℝ)
    (ε κ : ℝ → ℝ) : ℝ :=
  gridStep ℓ N *
    ∑ j : Fin N, complianceDensity E (hVec j) (ε (gridMidpoint ℓ N j)) (κ (gridMidpoint ℓ N j))

theorem discreteComplianceObj_def (E ℓ : ℝ) (N : ℕ) (hVec : Fin N → ℝ) (ε κ : ℝ → ℝ) :
    discreteComplianceObj E ℓ N hVec ε κ =
      gridStep ℓ N *
        ∑ j : Fin N,
          complianceDensity E (hVec j) (ε (gridMidpoint ℓ N j)) (κ (gridMidpoint ℓ N j)) :=
  rfl

/-- Discrete total mass $\delta \sum_{j=0}^{N-1} h^{(j)}$ of a piecewise-constant height vector. -/
noncomputable def discreteMass (ℓ : ℝ) (N : ℕ) (hVec : Fin N → ℝ) : ℝ :=
  gridStep ℓ N * ∑ j : Fin N, hVec j

theorem discreteMass_def (ℓ : ℝ) (N : ℕ) (hVec : Fin N → ℝ) :
    discreteMass ℓ N hVec = gridStep ℓ N * ∑ j : Fin N, hVec j :=
  rfl

/-- Admissibility predicate for a discrete vector $h^{(j)}$ in the finite-dimensional problem:
$\delta \sum_{j=0}^{N-1} h^{(j)} = m$ and $h^{(j)} \ge h_{\mathrm{prev}}(x^c_{j+1})$ for all
$j \in \mathrm{Fin}\ N$. -/
def IsDiscreteAdmissible (ℓ m : ℝ) (N : ℕ) (hPrev : ℝ → ℝ) (hVec : Fin N → ℝ) : Prop :=
  discreteMass ℓ N hVec = m ∧ ∀ j : Fin N, hPrev (gridMidpoint ℓ N j) ≤ hVec j

theorem isDiscreteAdmissible_def (ℓ m : ℝ) (N : ℕ) (hPrev : ℝ → ℝ) (hVec : Fin N → ℝ) :
    IsDiscreteAdmissible ℓ m N hPrev hVec ↔
      discreteMass ℓ N hVec = m ∧ ∀ j : Fin N, hPrev (gridMidpoint ℓ N j) ≤ hVec j :=
  Iff.rfl

/-- Piecewise-constant function on $[0,\ell)$ taking the value $h^{(j)}$ on each subinterval
$[x_{j+1}, x_{j+2})$ for $j \in \mathrm{Fin}\ N$. -/
noncomputable def piecewiseConstProfile (ℓ : ℝ) (N : ℕ) (hVec : Fin N → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin N,
    (Ico (gridNode ℓ N j.1) (gridNode ℓ N (j.1 + 1))).indicator (fun _ ↦ hVec j) x

theorem piecewiseConstProfile_def (ℓ : ℝ) (N : ℕ) (hVec : Fin N → ℝ) (x : ℝ) :
    piecewiseConstProfile ℓ N hVec x =
      ∑ j : Fin N,
        (Ico (gridNode ℓ N j.1) (gridNode ℓ N (j.1 + 1))).indicator (fun _ ↦ hVec j) x :=
  rfl

/-- On the $j$-th half-open subinterval $[x_{j+1}, x_{j+2})$ with $0 < \ell$,
`piecewiseConstProfile ℓ N hVec` equals $h^{(j)}$. -/
theorem piecewiseConstProfile_apply_of_mem_Ico {ℓ : ℝ} (hℓ : 0 < ℓ) {N : ℕ}
    (hVec : Fin N → ℝ) (j : Fin N) {x : ℝ}
    (hx : x ∈ Ico (gridNode ℓ N j.1) (gridNode ℓ N (j.1 + 1))) :
    piecewiseConstProfile ℓ N hVec x = hVec j := by
  have hδ : 0 < gridStep ℓ N := div_pos hℓ (Nat.cast_pos.mpr j.pos)
  rw [piecewiseConstProfile_def, Finset.sum_eq_single j]
  · exact indicator_of_mem hx _
  · intro k _ hkj
    refine indicator_of_notMem (fun hxk ↦ ?_) _
    have hne : k.1 ≠ j.1 := Fin.val_ne_of_ne hkj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (k.1 + 1 : ℕ) ≤ j.1 := Nat.succ_le_of_lt hlt
      have hnode : gridNode ℓ N (k.1 + 1) ≤ gridNode ℓ N j.1 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (le_of_lt hδ)
      linarith [hx.1, hxk.2]
    · have hle : (j.1 + 1 : ℕ) ≤ k.1 := Nat.succ_le_of_lt hgt
      have hnode : gridNode ℓ N (j.1 + 1) ≤ gridNode ℓ N k.1 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (le_of_lt hδ)
      linarith [hx.2, hxk.1]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- On the open subinterval $(x_{j+1}, x_{j+2})$ with $0 < \ell$,
`piecewiseConstProfile ℓ N hVec` equals $h^{(j)}$. -/
theorem piecewiseConstProfile_apply_of_mem_Ioo {ℓ : ℝ} (hℓ : 0 < ℓ) {N : ℕ}
    (hVec : Fin N → ℝ) (j : Fin N) {x : ℝ}
    (hx : x ∈ Ioo (gridNode ℓ N j.1) (gridNode ℓ N (j.1 + 1))) :
    piecewiseConstProfile ℓ N hVec x = hVec j :=
  piecewiseConstProfile_apply_of_mem_Ico hℓ hVec j ⟨le_of_lt hx.1, hx.2⟩

private lemma intervalIntegrable_indicator_Ico_const (a b u v c : ℝ) :
    IntervalIntegrable ((Ico u v).indicator (fun _ ↦ c)) volume a b :=
  ⟨(integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ico,
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ico⟩

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hf' : ∀ i ∈ s, IntervalIntegrable (f i) volume a b :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
      convert IntervalIntegrable.sum s hf' using 1
      ext x
      simp
    simp_rw [Finset.sum_insert hj]
    rw [intervalIntegral.integral_add (hf j (Finset.mem_insert_self j s)) hsum_int, ih hf']

/-- Interval integrability of `piecewiseConstProfile` on $[0,\ell]$. -/
theorem intervalIntegrable_piecewiseConstProfile (ℓ : ℝ) (N : ℕ) (hVec : Fin N → ℝ) :
    IntervalIntegrable (piecewiseConstProfile ℓ N hVec) volume 0 ℓ := by
  unfold piecewiseConstProfile
  convert IntervalIntegrable.sum Finset.univ fun j _ ↦
    intervalIntegrable_indicator_Ico_const 0 ℓ (gridNode ℓ N j.1) (gridNode ℓ N (j.1 + 1))
      (hVec j) using 1
  ext x
  simp

private lemma integral_indicator_Ico_subinterval {ℓ : ℝ} (hℓ : 0 < ℓ) {N : ℕ} (j : Fin N)
    (c : ℝ) :
    (∫ x in (0 : ℝ)..ℓ,
        (Ico (gridNode ℓ N j.1) (gridNode ℓ N (j.1 + 1))).indicator (fun _ ↦ c) x) =
      gridStep ℓ N * c := by
  have hNpos : 0 < N := j.pos
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNpos)
  have hδ : 0 ≤ gridStep ℓ N := div_nonneg (le_of_lt hℓ) (Nat.cast_nonneg N)
  have ha0 : 0 ≤ gridNode ℓ N j.1 :=
    mul_nonneg (Nat.cast_nonneg j.1) hδ
  have hbℓ : gridNode ℓ N (j.1 + 1) ≤ ℓ := by
    have hle : ((j.1 + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt j.isLt)
    calc gridNode ℓ N (j.1 + 1) = ((j.1 + 1 : ℕ) : ℝ) * (ℓ / (N : ℝ)) := rfl
      _ ≤ (N : ℝ) * (ℓ / (N : ℝ)) := mul_le_mul_of_nonneg_right hle hδ
      _ = ℓ := by field_simp
  have hae : (Ico (gridNode ℓ N j.1) (gridNode ℓ N (j.1 + 1))).indicator (fun _ ↦ c) =ᵐ[volume]
      (Ioc (gridNode ℓ N j.1) (gridNode ℓ N (j.1 + 1))).indicator (fun _ ↦ c) :=
    indicator_ae_eq_of_ae_eq_set Ico_ae_eq_Ioc
  rw [intervalIntegral.integral_of_le (le_of_lt hℓ),
    setIntegral_congr_ae measurableSet_Ioc (hae.mono fun _ hx _ ↦ hx),
    setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (Ioc_subset_Ioc ha0 hbℓ)]
  simp only [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc]
  have hab : gridNode ℓ N j.1 ≤ gridNode ℓ N (j.1 + 1) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ j.1)) hδ
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  have hdiff : gridNode ℓ N (j.1 + 1) - gridNode ℓ N j.1 = gridStep ℓ N := by
    simp only [gridNode, Nat.cast_add, Nat.cast_one]
    ring
  rw [hdiff]

/-- Exact mass identity between the continuous piecewise-constant profile on $[0,\ell]$ and the
discrete finite-element mass $\delta \sum_{j=0}^{N-1} h^{(j)}$ for $0 < \ell$. -/
theorem beamMass_piecewiseConstProfile {ℓ : ℝ} (hℓ : 0 < ℓ) (N : ℕ) (hVec : Fin N → ℝ) :
    beamMass ℓ (piecewiseConstProfile ℓ N hVec) = discreteMass ℓ N hVec := by
  simp_rw [beamMass_def, piecewiseConstProfile_def]
  rw [intervalIntegral_finset_sum Finset.univ _ 0 ℓ fun j _ ↦
    intervalIntegrable_indicator_Ico_const 0 ℓ (gridNode ℓ N j.1) (gridNode ℓ N (j.1 + 1)) (hVec j)]
  simp_rw [integral_indicator_Ico_subinterval hℓ]
  rw [← Finset.mul_sum, discreteMass_def]

/-- Coupled step-1 mean compliance functional $C_1(h_1)$ from `\label{C}`--`\label{prob_disc1}`,
in which the equilibrium axial strain $\varepsilon(x)$ and curvature $\kappa(x)$ are determined at
each cross-section $x$ by `oneLayerEquilAxialStrain` and `oneLayerEquilCurvature` at height
$h_1(x)$. -/
noncomputable def oneLayerMeanCompliance (E ℓ : ℝ) (M h₀ ε₁p κ₁p h₁ : ℝ → ℝ) : ℝ :=
  meanCompliance E ℓ h₁
    (fun x ↦ oneLayerEquilAxialStrain E (M x) (h₀ x) (h₁ x) (ε₁p x) (κ₁p x))
    (fun x ↦ oneLayerEquilCurvature E (M x) (h₀ x) (h₁ x) (ε₁p x) (κ₁p x))

theorem oneLayerMeanCompliance_def (E ℓ : ℝ) (M h₀ ε₁p κ₁p h₁ : ℝ → ℝ) :
    oneLayerMeanCompliance E ℓ M h₀ ε₁p κ₁p h₁ =
      meanCompliance E ℓ h₁
        (fun x ↦ oneLayerEquilAxialStrain E (M x) (h₀ x) (h₁ x) (ε₁p x) (κ₁p x))
        (fun x ↦ oneLayerEquilCurvature E (M x) (h₀ x) (h₁ x) (ε₁p x) (κ₁p x)) :=
  rfl

/-- Coupled step-$i$ mean compliance functional $C_i(h_i)$ from `\label{prob_disc1_3}`, in which
the previous cross-sectional height history $(h_0, \dots, h_{i-1})$ is extended at index $i$ by
the candidate profile $h_i$, and $\varepsilon(x), \kappa(x)$ are determined by
`multiLayerEquilAxialStrain` and `multiLayerEquilCurvature`. -/
noncomputable def multiLayerMeanCompliance (E ℓ : ℝ) (M : ℝ → ℝ)
    (hPrevSeq εp κp : ℕ → ℝ → ℝ) (i : ℕ) (hᵢ : ℝ → ℝ) : ℝ :=
  meanCompliance E ℓ hᵢ
    (fun x ↦ multiLayerEquilAxialStrain E (M x)
      (Function.update (fun j ↦ hPrevSeq j x) i (hᵢ x))
      (fun j ↦ εp j x) (fun j ↦ κp j x) i)
    (fun x ↦ multiLayerEquilCurvature E (M x)
      (Function.update (fun j ↦ hPrevSeq j x) i (hᵢ x))
      (fun j ↦ εp j x) (fun j ↦ κp j x) i)

theorem multiLayerMeanCompliance_def (E ℓ : ℝ) (M : ℝ → ℝ)
    (hPrevSeq εp κp : ℕ → ℝ → ℝ) (i : ℕ) (hᵢ : ℝ → ℝ) :
    multiLayerMeanCompliance E ℓ M hPrevSeq εp κp i hᵢ =
      meanCompliance E ℓ hᵢ
        (fun x ↦ multiLayerEquilAxialStrain E (M x)
          (Function.update (fun j ↦ hPrevSeq j x) i (hᵢ x))
          (fun j ↦ εp j x) (fun j ↦ κp j x) i)
        (fun x ↦ multiLayerEquilCurvature E (M x)
          (Function.update (fun j ↦ hPrevSeq j x) i (hᵢ x))
          (fun j ↦ εp j x) (fun j ↦ κp j x) i) :=
  rfl

/-- At step $i = 1$, `multiLayerMeanCompliance` coincides with `oneLayerMeanCompliance`. -/
theorem multiLayerMeanCompliance_one_eq_oneLayerMeanCompliance (E ℓ : ℝ) (M : ℝ → ℝ)
    (hPrevSeq εp κp : ℕ → ℝ → ℝ) (h₁ : ℝ → ℝ) :
    multiLayerMeanCompliance E ℓ M hPrevSeq εp κp 1 h₁ =
      oneLayerMeanCompliance E ℓ M (hPrevSeq 0) (εp 1) (κp 1) h₁ := by
  rw [multiLayerMeanCompliance_def, oneLayerMeanCompliance_def]
  congr 1 <;> ext x
  · rw [(multiLayerEquil_one E (M x) _ _ _).1]
    simp
  · rw [(multiLayerEquil_one E (M x) _ _ _).2]
    simp

/-- Coupled finite-element midpoint-quadrature objective $\delta \sum_{j=0}^{N-1} c_j$ from
Remark 3, where $\varepsilon(x^c_j)$ and $\kappa(x^c_j)$ depend on the
nodal height $h_1^{(j)}$ via `\label{eps1}` and `\label{k1}`. -/
noncomputable def oneLayerDiscreteComplianceObj (E ℓ : ℝ) (N : ℕ)
    (M h₀ ε₁p κ₁p : ℝ → ℝ) (hVec : Fin N → ℝ) : ℝ :=
  gridStep ℓ N *
    ∑ j : Fin N,
      let xc := gridMidpoint ℓ N j
      complianceDensity E (hVec j)
        (oneLayerEquilAxialStrain E (M xc) (h₀ xc) (hVec j) (ε₁p xc) (κ₁p xc))
        (oneLayerEquilCurvature E (M xc) (h₀ xc) (hVec j) (ε₁p xc) (κ₁p xc))

theorem oneLayerDiscreteComplianceObj_def (E ℓ : ℝ) (N : ℕ)
    (M h₀ ε₁p κ₁p : ℝ → ℝ) (hVec : Fin N → ℝ) :
    oneLayerDiscreteComplianceObj E ℓ N M h₀ ε₁p κ₁p hVec =
      gridStep ℓ N *
        ∑ j : Fin N,
          let xc := gridMidpoint ℓ N j
          complianceDensity E (hVec j)
            (oneLayerEquilAxialStrain E (M xc) (h₀ xc) (hVec j) (ε₁p xc) (κ₁p xc))
            (oneLayerEquilCurvature E (M xc) (h₀ xc) (hVec j) (ε₁p xc) (κ₁p xc)) :=
  rfl

/-- Exact agreement between `oneLayerMeanCompliance` evaluated on `piecewiseConstProfile ℓ N hVec`
and the finite-dimensional objective `oneLayerDiscreteComplianceObj` when $0 < \ell$, $0 < N$,
and the beam data $(M, h_0, \varepsilon_1^p, \kappa_1^p)$ are constant on each mesh subinterval
$[x_{j+1}, x_{j+2})$. -/
theorem oneLayerMeanCompliance_piecewiseConstProfile (E : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) {N : ℕ}
    (hN : 0 < N) (M h₀ ε₁p κ₁p : ℝ → ℝ) (hVec : Fin N → ℝ)
    (hM : ∀ (j : Fin N) {x : ℝ},
      x ∈ Ico (gridNode ℓ N j.1) (gridNode ℓ N (j.1 + 1)) → M x = M (gridMidpoint ℓ N j))
    (hh₀ : ∀ (j : Fin N) {x : ℝ},
      x ∈ Ico (gridNode ℓ N j.1) (gridNode ℓ N (j.1 + 1)) → h₀ x = h₀ (gridMidpoint ℓ N j))
    (hε₁p : ∀ (j : Fin N) {x : ℝ},
      x ∈ Ico (gridNode ℓ N j.1) (gridNode ℓ N (j.1 + 1)) → ε₁p x = ε₁p (gridMidpoint ℓ N j))
    (hκ₁p : ∀ (j : Fin N) {x : ℝ},
      x ∈ Ico (gridNode ℓ N j.1) (gridNode ℓ N (j.1 + 1)) → κ₁p x = κ₁p (gridMidpoint ℓ N j)) :
    oneLayerMeanCompliance E ℓ M h₀ ε₁p κ₁p (piecewiseConstProfile ℓ N hVec) =
      oneLayerDiscreteComplianceObj E ℓ N M h₀ ε₁p κ₁p hVec := by
  let cVec : Fin N → ℝ := fun j ↦
    let xc := gridMidpoint ℓ N j
    complianceDensity E (hVec j)
      (oneLayerEquilAxialStrain E (M xc) (h₀ xc) (hVec j) (ε₁p xc) (κ₁p xc))
      (oneLayerEquilCurvature E (M xc) (h₀ xc) (hVec j) (ε₁p xc) (κ₁p xc))
  have hcover : ∀ x ∈ Ico (0 : ℝ) ℓ, ∃ j : Fin N,
      x ∈ Ico (gridNode ℓ N j.1) (gridNode ℓ N (j.1 + 1)) := by
    intro x hx
    have hδ_pos : 0 < gridStep ℓ N := div_pos hℓ (Nat.cast_pos.mpr hN)
    have hquot_nonneg : 0 ≤ x / gridStep ℓ N := div_nonneg hx.1 (le_of_lt hδ_pos)
    have hquot_lt : x / gridStep ℓ N < (N : ℝ) := by
      rw [div_lt_iff₀ hδ_pos]
      have hmul : (N : ℝ) * gridStep ℓ N = ℓ := by
        rw [gridStep_def]
        field_simp [(Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN))]
      linarith [hx.2]
    let k : ℕ := ⌊x / gridStep ℓ N⌋₊
    have hk_lt : k < N := (Nat.floor_lt hquot_nonneg).mpr hquot_lt
    refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
    · dsimp only [gridNode]
      exact (le_div_iff₀ hδ_pos).mp (Nat.floor_le hquot_nonneg)
    · dsimp only [gridNode]
      rw [Nat.cast_add, Nat.cast_one]
      exact (div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one (x / gridStep ℓ N))
  have heq_Ico : EqOn
      (fun x ↦ complianceDensity E (piecewiseConstProfile ℓ N hVec x)
        (oneLayerEquilAxialStrain E (M x) (h₀ x)
          (piecewiseConstProfile ℓ N hVec x) (ε₁p x) (κ₁p x))
        (oneLayerEquilCurvature E (M x) (h₀ x)
          (piecewiseConstProfile ℓ N hVec x) (ε₁p x) (κ₁p x)))
      (piecewiseConstProfile ℓ N cVec) (Ico 0 ℓ) := by
    intro x hx
    dsimp only
    obtain ⟨j, hj⟩ := hcover x hx
    rw [piecewiseConstProfile_apply_of_mem_Ico hℓ hVec j hj,
      piecewiseConstProfile_apply_of_mem_Ico hℓ cVec j hj,
      hM j hj, hh₀ j hj, hε₁p j hj, hκ₁p j hj]
  rw [oneLayerMeanCompliance_def, meanCompliance_eq_integral_cubic]
  have hae : (Ioc (0 : ℝ) ℓ : Set ℝ) =ᵐ[volume] Ico (0 : ℝ) ℓ := Ico_ae_eq_Ioc.symm
  have hint_eq :
      (∫ x in (0 : ℝ)..ℓ, complianceDensity E (piecewiseConstProfile ℓ N hVec x)
        (oneLayerEquilAxialStrain E (M x) (h₀ x)
          (piecewiseConstProfile ℓ N hVec x) (ε₁p x) (κ₁p x))
        (oneLayerEquilCurvature E (M x) (h₀ x)
          (piecewiseConstProfile ℓ N hVec x) (ε₁p x) (κ₁p x))) =
      ∫ x in (0 : ℝ)..ℓ, piecewiseConstProfile ℓ N cVec x := by
    rw [intervalIntegral.integral_of_le (le_of_lt hℓ),
      intervalIntegral.integral_of_le (le_of_lt hℓ),
      setIntegral_congr_set hae, setIntegral_congr_set hae]
    exact setIntegral_congr_fun measurableSet_Ico heq_Ico
  rw [hint_eq, ← beamMass_def, beamMass_piecewiseConstProfile hℓ N cVec,
    discreteMass_def, oneLayerDiscreteComplianceObj_def]

end Papers.arxiv_2605_13602

end
