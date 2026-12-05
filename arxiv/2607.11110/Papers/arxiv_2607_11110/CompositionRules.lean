module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aruzhan Tleubek, Salah A Faroughi, "Neural
   Discovery of Memory and Nonlocal Kernels in Integro-Differential Equations with Constrained
   Kolmogorov--Arnold Networks", arXiv:2607.11110 (v1), https://arxiv.org/abs/2607.11110v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Lag Normalization, Composition Rules, and Layer-Average Preservation

This module formalizes the coordinate-wise power-law lag normalization, the first-layer and
deep-layer univariate shape-constraint composition rules, and the node-average preservation
properties for hard-constrained Monotone--Convex Kolmogorov--Arnold Networks (MC-KAN) from
`arXiv:2607.11110v1` under standard Lean axioms.

## Main declarations

- `lagDomain` and `interiorLagDomain`: closed box $\prod_i [\tau_i^{\min}, \tau_i^{\max}]$ and
  open box $\prod_i (\tau_i^{\min}, \tau_i^{\max})$ of spatio-temporal lag coordinates.
- `powerLawNormalize` and `lagNormalize`: scalar and coordinate-wise power-law lag normalization
  $\tau \mapsto ((\tau - \tau^{\min}) / (\tau^{\max} - \tau^{\min}))^{\alpha}$ for
  $\alpha \in (0, 1]$, together with endpoint values, interval mapping, strict monotonicity,
  concavity on $[\tau^{\min}, \tau^{\max}]$, and interior $C^2$ regularity and derivative signs.
- `first_layer_composition`: composition of a monotone increasing concave map into $[0, 1]$ with
  a positive antitone convex edge function yields a positive antitone convex function.
- `deep_layer_composition`, `deep_layer_composition_Icc`, `deep_layer_composition_deriv`, and
  `deep_layer_composition_c2`: composition of an antitone convex function into $[0, 1]$ with a
  positive monotone increasing convex edge function preserves positivity, antitonicity, and
  convexity, proved both directly via order-convexity inequalities and via the interior $C^2$
  chain rule with boundary continuity extension.
- `nodeAverage`: arithmetic mean $(1 / m) \sum_q v_q$ across incoming KAN layer edges and its
  preservation of $(0, 1)$-bounds, positivity, antitonicity, and convexity.

## Source correspondence

- Power-law input normalization (`\label{eq:bernstein-normalization}`,
  `main_arxiv_v1.tex:332-338`, `main_arxiv_v1.tex:1192`): `lagDomain`, `interiorLagDomain`,
  `powerLawNormalize`, `lagNormalize`, `concaveOn_powerLawNormalize`.
- Node-average aggregation (`\label{eq:mc-kan-layer}`, `main_arxiv_v1.tex:340-345`):
  `nodeAverage`, `nodeAverage_mem_Ioo`, `antitoneOn_nodeAverage`, `convexOn_nodeAverage`.
- First-layer composition rule (`\label{lem:first-layer-composition}`,
  `main_arxiv_v1.tex:1162-1170`): `first_layer_composition`.
- Deep-layer composition rule (`\label{lem:deep-layer-composition}`,
  `main_arxiv_v1.tex:1172-1179`): `deep_layer_composition`, `deep_layer_composition_Icc`,
  `deep_layer_composition_deriv`, `deep_layer_composition_c2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_11110

/-! ### Spatio-Temporal Lag Domains and Power-Law Normalization -/

/-- Closed spatio-temporal lag box $\prod_{i=1}^d [\tau_i^{\min}, \tau_i^{\max}]$. -/
def lagDomain {d : ℕ} (τMin τMax : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {τ | ∀ i, τ i ∈ Set.Icc (τMin i) (τMax i)}

/-- Definitional expansion of `lagDomain`. -/
theorem lagDomain_def {d : ℕ} (τMin τMax : Fin d → ℝ) :
    lagDomain τMin τMax = {τ | ∀ i, τ i ∈ Set.Icc (τMin i) (τMax i)} := by
  rfl

/-- Membership in `lagDomain` holds if and only if each coordinate lies in its closed interval. -/
@[simp, grind =]
theorem mem_lagDomain_iff {d : ℕ} {τMin τMax τ : Fin d → ℝ} :
    τ ∈ lagDomain τMin τMax ↔ ∀ i, τ i ∈ Set.Icc (τMin i) (τMax i) := by
  rfl

/-- Open interior spatio-temporal lag box $\prod_{i=1}^d (\tau_i^{\min}, \tau_i^{\max})$. -/
def interiorLagDomain {d : ℕ} (τMin τMax : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {τ | ∀ i, τ i ∈ Set.Ioo (τMin i) (τMax i)}

/-- Definitional expansion of `interiorLagDomain`. -/
theorem interiorLagDomain_def {d : ℕ} (τMin τMax : Fin d → ℝ) :
    interiorLagDomain τMin τMax = {τ | ∀ i, τ i ∈ Set.Ioo (τMin i) (τMax i)} := by
  rfl

/-- Membership in `interiorLagDomain` holds if and only if each coordinate lies in its open
interval. -/
@[simp, grind =]
theorem mem_interiorLagDomain_iff {d : ℕ} {τMin τMax τ : Fin d → ℝ} :
    τ ∈ interiorLagDomain τMin τMax ↔ ∀ i, τ i ∈ Set.Ioo (τMin i) (τMax i) := by
  rfl

/-- The open interior lag domain is contained in the closed lag domain. -/
theorem interiorLagDomain_subset_lagDomain {d : ℕ} (τMin τMax : Fin d → ℝ) :
    interiorLagDomain τMin τMax ⊆ lagDomain τMin τMax := by
  exact fun _ hτ i ↦ Set.Ioo_subset_Icc_self (hτ i)

/-- The closed lag domain is convex in $\mathbb{R}^d$. -/
theorem convex_lagDomain {d : ℕ} (τMin τMax : Fin d → ℝ) :
    Convex ℝ (lagDomain τMin τMax) := by
  intro x hx y hy a b ha hb hab i
  exact convex_Icc (τMin i) (τMax i) (hx i) (hy i) ha hb hab

/-- The open interior lag domain is convex in $\mathbb{R}^d$. -/
theorem convex_interiorLagDomain {d : ℕ} (τMin τMax : Fin d → ℝ) :
    Convex ℝ (interiorLagDomain τMin τMax) := by
  intro x hx y hy a b ha hb hab i
  exact convex_Ioo (τMin i) (τMax i) (hx i) (hy i) ha hb hab

/-- Updating a single coordinate of a point in `lagDomain` stays in `lagDomain` if and only if
the new coordinate lies in $[\tau_i^{\min}, \tau_i^{\max}]$. -/
theorem update_mem_lagDomain_iff {d : ℕ} {τMin τMax τ : Fin d → ℝ}
    (hτ : τ ∈ lagDomain τMin τMax) (i : Fin d) (x : ℝ) :
    Function.update τ i x ∈ lagDomain τMin τMax ↔ x ∈ Set.Icc (τMin i) (τMax i) := by
  constructor
  · intro h
    simpa using h i
  · intro hx j
    rcases eq_or_ne j i with rfl | hji
    · simpa using hx
    · simpa [hji] using hτ j

/-- Scalar power-law lag normalization
$\tau \mapsto ((\tau - \tau^{\min}) / (\tau^{\max} - \tau^{\min}))^\alpha$. -/
noncomputable def powerLawNormalize (τMin τMax α τ : ℝ) : ℝ :=
  ((τ - τMin) / (τMax - τMin)) ^ α

/-- Unapplied definitional equation for `powerLawNormalize`. -/
theorem powerLawNormalize_def (τMin τMax α : ℝ) :
    powerLawNormalize τMin τMax α = fun τ ↦ ((τ - τMin) / (τMax - τMin)) ^ α := by
  rfl

/-- Pointwise evaluation of `powerLawNormalize`. -/
@[simp, grind =]
theorem powerLawNormalize_apply (τMin τMax α τ : ℝ) :
    powerLawNormalize τMin τMax α τ = ((τ - τMin) / (τMax - τMin)) ^ α := by
  rfl

/-- Coordinate-wise power-law lag normalization mapping a lag vector $\boldsymbol{\tau}$ to its
normalized coordinates in $[0, 1]^d$. -/
noncomputable def lagNormalize {d : ℕ} (τMin τMax α τ : Fin d → ℝ) (i : Fin d) : ℝ :=
  powerLawNormalize (τMin i) (τMax i) (α i) (τ i)

/-- Unapplied definitional equation for `lagNormalize`. -/
theorem lagNormalize_def {d : ℕ} (τMin τMax α : Fin d → ℝ) :
    lagNormalize τMin τMax α =
      fun τ i ↦ powerLawNormalize (τMin i) (τMax i) (α i) (τ i) := by
  rfl

/-- Coordinate evaluation of `lagNormalize` in terms of `powerLawNormalize`. -/
@[simp, grind =]
theorem lagNormalize_apply {d : ℕ} (τMin τMax α τ : Fin d → ℝ) (i : Fin d) :
    lagNormalize τMin τMax α τ i = powerLawNormalize (τMin i) (τMax i) (α i) (τ i) := by
  rfl

/-- Updating coordinate `i` updates the `i`-th normalized lag coordinate via
`powerLawNormalize`. -/
theorem lagNormalize_update_same {d : ℕ} (τMin τMax α τ : Fin d → ℝ) (i : Fin d) (x : ℝ) :
    lagNormalize τMin τMax α (Function.update τ i x) i =
      powerLawNormalize (τMin i) (τMax i) (α i) x := by
  simp only [lagNormalize_apply, Function.update_self]

/-- Updating coordinate `i` leaves all other normalized lag coordinates `q ≠ i` unchanged. -/
theorem lagNormalize_update_ne {d : ℕ} (τMin τMax α τ : Fin d → ℝ) {i q : Fin d}
    (hq : q ≠ i) (x : ℝ) :
    lagNormalize τMin τMax α (Function.update τ i x) q = lagNormalize τMin τMax α τ q := by
  simp only [lagNormalize_apply, Function.update_of_ne hq]

/-- At the left endpoint $\tau^{\min}$, `powerLawNormalize` evaluates to $0$ whenever
$\alpha > 0$. -/
theorem powerLawNormalize_left (τMin τMax : ℝ) {α : ℝ} (hα : 0 < α) :
    powerLawNormalize τMin τMax α τMin = 0 := by
  simp [Real.zero_rpow hα.ne']

/-- At the right endpoint $\tau^{\max} > \tau^{\min}$, `powerLawNormalize` evaluates to $1$. -/
theorem powerLawNormalize_right {τMin τMax : ℝ} (hτ : τMin < τMax) (α : ℝ) :
    powerLawNormalize τMin τMax α τMax = 1 := by
  have hsub : τMax - τMin ≠ 0 := sub_ne_zero.mpr hτ.ne'
  simp [div_self hsub]

/-- For unit exponent $\alpha = 1$, `powerLawNormalize` reduces to standard affine
normalization. -/
theorem powerLawNormalize_one (τMin τMax τ : ℝ) :
    powerLawNormalize τMin τMax 1 τ = (τ - τMin) / (τMax - τMin) := by
  simp

/-- Power-law normalization maps the closed interval $[\tau^{\min}, \tau^{\max}]$ into $[0, 1]$
for $\tau^{\min} < \tau^{\max}$ and $\alpha \in (0, 1]$. -/
theorem mapsTo_powerLawNormalize {τMin τMax α : ℝ} (hτ : τMin < τMax)
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    Set.MapsTo (powerLawNormalize τMin τMax α) (Set.Icc τMin τMax) (Set.Icc 0 1) := by
  intro τ hmem
  have hden : 0 < τMax - τMin := sub_pos.mpr hτ
  have hu0 : 0 ≤ (τ - τMin) / (τMax - τMin) :=
    div_nonneg (sub_nonneg.mpr hmem.1) hden.le
  have hu1 : (τ - τMin) / (τMax - τMin) ≤ 1 :=
    (div_le_one hden).mpr (sub_le_sub_right hmem.2 τMin)
  exact ⟨Real.rpow_nonneg hu0 α, Real.rpow_le_one hu0 hu1 hα.1.le⟩

/-- Power-law normalization maps the open interval $(\tau^{\min}, \tau^{\max})$ into $(0, 1)$
for $\tau^{\min} < \tau^{\max}$ and $\alpha \in (0, 1]$. -/
theorem mapsTo_powerLawNormalize_Ioo {τMin τMax α : ℝ} (hτ : τMin < τMax)
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    Set.MapsTo (powerLawNormalize τMin τMax α) (Set.Ioo τMin τMax) (Set.Ioo 0 1) := by
  intro τ hmem
  have hden : 0 < τMax - τMin := sub_pos.mpr hτ
  have hu0 : 0 < (τ - τMin) / (τMax - τMin) :=
    div_pos (sub_pos.mpr hmem.1) hden
  have hu1 : (τ - τMin) / (τMax - τMin) < 1 :=
    (div_lt_one hden).mpr (sub_lt_sub_right hmem.2 τMin)
  exact ⟨Real.rpow_pos_of_pos hu0 α, Real.rpow_lt_one hu0.le hu1 hα.1⟩

/-- Power-law normalization is strictly increasing on $[\tau^{\min}, \tau^{\max}]$ whenever
$\tau^{\min} < \tau^{\max}$ and $\alpha > 0$. -/
theorem strictMonoOn_powerLawNormalize {τMin τMax α : ℝ} (hτ : τMin < τMax) (hα : 0 < α) :
    StrictMonoOn (powerLawNormalize τMin τMax α) (Set.Icc τMin τMax) := by
  intro x hx y _ hxy
  have hden : 0 < τMax - τMin := sub_pos.mpr hτ
  have hx0 : 0 ≤ (x - τMin) / (τMax - τMin) :=
    div_nonneg (sub_nonneg.mpr hx.1) hden.le
  have hlt : (x - τMin) / (τMax - τMin) < (y - τMin) / (τMax - τMin) :=
    div_lt_div_of_pos_right (sub_lt_sub_right hxy τMin) hden
  exact Real.rpow_lt_rpow hx0 hlt hα

/-- Power-law normalization is monotone increasing on $[\tau^{\min}, \tau^{\max}]$ whenever
$\tau^{\min} < \tau^{\max}$ and $\alpha > 0$. -/
theorem monotoneOn_powerLawNormalize {τMin τMax α : ℝ} (hτ : τMin < τMax) (hα : 0 < α) :
    MonotoneOn (powerLawNormalize τMin τMax α) (Set.Icc τMin τMax) :=
  (strictMonoOn_powerLawNormalize hτ hα).monotoneOn

/-- Power-law normalization is concave on $[\tau^{\min}, \tau^{\max}]$ for
$\tau^{\min} < \tau^{\max}$ and $\alpha \in (0, 1]$. -/
theorem concaveOn_powerLawNormalize {τMin τMax α : ℝ} (hτ : τMin < τMax)
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    ConcaveOn ℝ (Set.Icc τMin τMax) (powerLawNormalize τMin τMax α) := by
  let L : ℝ →ᵃ[ℝ] ℝ :=
    (τMax - τMin)⁻¹ • (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ τMin)
  have hcomp : ConcaveOn ℝ (L ⁻¹' Set.Ici 0) ((fun x : ℝ ↦ x ^ α) ∘ L) :=
    (Real.concaveOn_rpow hα.1.le hα.2).comp_affineMap L
  have hsub : Set.Icc τMin τMax ⊆ L ⁻¹' Set.Ici 0 := by
    intro τ hmem
    have hden : 0 < τMax - τMin := sub_pos.mpr hτ
    change 0 ≤ (τMax - τMin)⁻¹ * (τ - τMin)
    exact mul_nonneg (inv_nonneg.mpr hden.le) (sub_nonneg.mpr hmem.1)
  have heq : ((fun x : ℝ ↦ x ^ α) ∘ L) = powerLawNormalize τMin τMax α := by
    ext τ
    simp [L, div_eq_inv_mul]
  rw [← heq]
  exact hcomp.subset hsub (convex_Icc τMin τMax)

/-- Private `HasDerivAt` helper for `powerLawNormalize` on the open interval
$(\tau^{\min}, \tau^{\max})$. -/
private theorem hasDerivAt_powerLawNormalize {τMin τMax : ℝ} (hτ : τMin < τMax) (α : ℝ)
    {τ : ℝ} (hmem : τ ∈ Set.Ioo τMin τMax) :
    HasDerivAt (powerLawNormalize τMin τMax α)
      (α / (τMax - τMin) * ((τ - τMin) / (τMax - τMin)) ^ (α - 1)) τ := by
  rw [powerLawNormalize_def]
  have hden : 0 < τMax - τMin := sub_pos.mpr hτ
  have hu : 0 < (τ - τMin) / (τMax - τMin) := div_pos (sub_pos.mpr hmem.1) hden
  have haff : HasDerivAt (fun x ↦ (x - τMin) / (τMax - τMin)) (1 / (τMax - τMin)) τ :=
    ((hasDerivAt_id τ).sub_const τMin).div_const (τMax - τMin)
  have hr : HasDerivAt (fun x ↦ ((x - τMin) / (τMax - τMin)) ^ α)
      (1 / (τMax - τMin) * α * ((τ - τMin) / (τMax - τMin)) ^ (α - 1)) τ :=
    haff.rpow_const (Or.inl hu.ne')
  have h_eq :
      1 / (τMax - τMin) * α * ((τ - τMin) / (τMax - τMin)) ^ (α - 1) =
        α / (τMax - τMin) * ((τ - τMin) / (τMax - τMin)) ^ (α - 1) := by
    ring
  rwa [h_eq] at hr

/-- Power-law normalization is $C^2$ smooth on the open interval $(\tau^{\min}, \tau^{\max})$. -/
theorem contDiffOn_powerLawNormalize_Ioo {τMin τMax : ℝ} (hτ : τMin < τMax) (α : ℝ) :
    ContDiffOn ℝ 2 (powerLawNormalize τMin τMax α) (Set.Ioo τMin τMax) := by
  have hden : 0 < τMax - τMin := sub_pos.mpr hτ
  have haff : ContDiffOn ℝ 2 (fun τ : ℝ ↦ (τ - τMin) / (τMax - τMin)) (Set.Ioo τMin τMax) :=
    (contDiffOn_id.sub contDiffOn_const).div_const (τMax - τMin)
  exact haff.rpow_const_of_ne fun τ hmem ↦
    (div_pos (sub_pos.mpr hmem.1) hden).ne'

/-- Power-law normalization is differentiable on $(\tau^{\min}, \tau^{\max})$. -/
theorem differentiableOn_powerLawNormalize_Ioo {τMin τMax : ℝ} (hτ : τMin < τMax) (α : ℝ) :
    DifferentiableOn ℝ (powerLawNormalize τMin τMax α) (Set.Ioo τMin τMax) :=
  fun _ hmem ↦ (hasDerivAt_powerLawNormalize hτ α hmem).differentiableAt.differentiableWithinAt

/-- First derivative of `powerLawNormalize` on $(\tau^{\min}, \tau^{\max})$. -/
theorem deriv_powerLawNormalize {τMin τMax : ℝ} (hτ : τMin < τMax) (α : ℝ)
    {τ : ℝ} (hmem : τ ∈ Set.Ioo τMin τMax) :
    deriv (powerLawNormalize τMin τMax α) τ =
      α / (τMax - τMin) * ((τ - τMin) / (τMax - τMin)) ^ (α - 1) :=
  (hasDerivAt_powerLawNormalize hτ α hmem).deriv

/-- Second derivative of `powerLawNormalize` on $(\tau^{\min}, \tau^{\max})$. -/
theorem deriv2_powerLawNormalize {τMin τMax : ℝ} (hτ : τMin < τMax) (α : ℝ)
    {τ : ℝ} (hmem : τ ∈ Set.Ioo τMin τMax) :
    deriv (deriv (powerLawNormalize τMin τMax α)) τ =
      α * (α - 1) / (τMax - τMin) ^ 2 * ((τ - τMin) / (τMax - τMin)) ^ (α - 2) := by
  have hden : 0 < τMax - τMin := sub_pos.mpr hτ
  have hne : τMax - τMin ≠ 0 := hden.ne'
  have hu : 0 < (τ - τMin) / (τMax - τMin) := div_pos (sub_pos.mpr hmem.1) hden
  have haff : HasDerivAt (fun x ↦ (x - τMin) / (τMax - τMin)) (1 / (τMax - τMin)) τ :=
    ((hasDerivAt_id τ).sub_const τMin).div_const (τMax - τMin)
  have hrpow : HasDerivAt (fun x ↦ ((x - τMin) / (τMax - τMin)) ^ (α - 1))
      ((1 / (τMax - τMin)) * (α - 1) * ((τ - τMin) / (τMax - τMin)) ^ (α - 1 - 1)) τ :=
    haff.rpow_const (Or.inl hu.ne')
  have hmul0 : HasDerivAt
      (fun x ↦ α / (τMax - τMin) * ((x - τMin) / (τMax - τMin)) ^ (α - 1))
      (α / (τMax - τMin) *
        ((1 / (τMax - τMin)) * (α - 1) * ((τ - τMin) / (τMax - τMin)) ^ (α - 1 - 1))) τ :=
    hrpow.const_mul (α / (τMax - τMin))
  have hexp : α - 1 - 1 = α - 2 := by ring
  have h_eq :
      α / (τMax - τMin) *
          ((1 / (τMax - τMin)) * (α - 1) * ((τ - τMin) / (τMax - τMin)) ^ (α - 1 - 1)) =
        α * (α - 1) / (τMax - τMin) ^ 2 * ((τ - τMin) / (τMax - τMin)) ^ (α - 2) := by
    rw [hexp]
    field_simp [hne]
  rw [h_eq] at hmul0
  have hev : deriv (powerLawNormalize τMin τMax α) =ᶠ[nhds τ]
      fun x ↦ α / (τMax - τMin) * ((x - τMin) / (τMax - τMin)) ^ (α - 1) := by
    filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with x hx
    exact deriv_powerLawNormalize hτ α hx
  exact (hmul0.congr_of_eventuallyEq hev).deriv

/-- The first derivative of `powerLawNormalize` is nonnegative on $(\tau^{\min}, \tau^{\max})$
for $\alpha \in (0, 1]$. -/
theorem deriv_powerLawNormalize_nonneg {τMin τMax α : ℝ} (hτ : τMin < τMax)
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) {τ : ℝ} (hmem : τ ∈ Set.Ioo τMin τMax) :
    0 ≤ deriv (powerLawNormalize τMin τMax α) τ := by
  rw [deriv_powerLawNormalize hτ α hmem]
  have hden : 0 < τMax - τMin := sub_pos.mpr hτ
  have hu : 0 ≤ (τ - τMin) / (τMax - τMin) := div_nonneg (sub_nonneg.mpr hmem.1.le) hden.le
  exact mul_nonneg (div_nonneg hα.1.le hden.le) (Real.rpow_nonneg hu (α - 1))

/-- The second derivative of `powerLawNormalize` is nonpositive on $(\tau^{\min}, \tau^{\max})$
for $\alpha \in (0, 1]$. -/
theorem deriv2_powerLawNormalize_nonpos {τMin τMax α : ℝ} (hτ : τMin < τMax)
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) {τ : ℝ} (hmem : τ ∈ Set.Ioo τMin τMax) :
    deriv (deriv (powerLawNormalize τMin τMax α)) τ ≤ 0 := by
  rw [deriv2_powerLawNormalize hτ α hmem]
  have hden : 0 < τMax - τMin := sub_pos.mpr hτ
  have hu : 0 ≤ (τ - τMin) / (τMax - τMin) := div_nonneg (sub_nonneg.mpr hmem.1.le) hden.le
  have hcoef : α * (α - 1) / (τMax - τMin) ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hα.1.le (sub_nonpos.mpr hα.2))
      (sq_nonneg (τMax - τMin))
  exact mul_nonpos_of_nonpos_of_nonneg hcoef (Real.rpow_nonneg hu (α - 2))

/-! ### First-Layer Composition Rule -/

/-- First-layer univariate composition rule: if $t : [a, b] \to [0, 1]$ is monotone increasing
and concave and $\varphi : [0, 1] \to \mathbb{R}_{> 0}$ is antitone and convex, then
$\varphi \circ t$ is positive, antitone, and convex on $[a, b]$. -/
theorem first_layer_composition {a b : ℝ} {t φ : ℝ → ℝ}
    (ht_maps : Set.MapsTo t (Set.Icc a b) (Set.Icc 0 1))
    (ht_mono : MonotoneOn t (Set.Icc a b))
    (ht_conc : ConcaveOn ℝ (Set.Icc a b) t)
    (hφ_pos : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 < φ z)
    (hφ_anti : AntitoneOn φ (Set.Icc 0 1))
    (hφ_conv : ConvexOn ℝ (Set.Icc 0 1) φ) :
    (∀ x ∈ Set.Icc a b, 0 < (φ ∘ t) x) ∧
      AntitoneOn (φ ∘ t) (Set.Icc a b) ∧
      ConvexOn ℝ (Set.Icc a b) (φ ∘ t) := by
  refine ⟨fun x hx ↦ hφ_pos (t x) (ht_maps hx), ?_, ?_⟩
  · intro x hx y hy hxy
    exact hφ_anti (ht_maps hx) (ht_maps hy) (ht_mono hx hy hxy)
  · refine ⟨ht_conc.1, fun x hx y hy u v hu hv huv ↦ ?_⟩
    have hxy_mem : u • x + v • y ∈ Set.Icc a b := ht_conc.1 hx hy hu hv huv
    have hcombo_mem : u • t x + v • t y ∈ Set.Icc (0 : ℝ) 1 :=
      hφ_conv.1 (ht_maps hx) (ht_maps hy) hu hv huv
    calc
      φ (t (u • x + v • y)) ≤ φ (u • t x + v • t y) :=
        hφ_anti hcombo_mem (ht_maps hxy_mem) (ht_conc.2 hx hy hu hv huv)
      _ ≤ u • φ (t x) + v • φ (t y) :=
        hφ_conv.2 (ht_maps hx) (ht_maps hy) hu hv huv

/-! ### Deep-Layer Composition Rules -/

/-- Deep-layer univariate composition rule on an arbitrary closed interval $[a, b]$: if
$g : [a, b] \to [0, 1]$ is antitone and convex and $\varphi : [0, 1] \to \mathbb{R}_{> 0}$ is
monotone increasing and convex, then $\varphi \circ g$ is positive, antitone, and convex on
$[a, b]$. -/
theorem deep_layer_composition_Icc {a b : ℝ} {g φ : ℝ → ℝ}
    (hg_maps : Set.MapsTo g (Set.Icc a b) (Set.Icc 0 1))
    (hg_anti : AntitoneOn g (Set.Icc a b))
    (hg_conv : ConvexOn ℝ (Set.Icc a b) g)
    (hφ_pos : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 < φ z)
    (hφ_mono : MonotoneOn φ (Set.Icc 0 1))
    (hφ_conv : ConvexOn ℝ (Set.Icc 0 1) φ) :
    (∀ x ∈ Set.Icc a b, 0 < (φ ∘ g) x) ∧
      AntitoneOn (φ ∘ g) (Set.Icc a b) ∧
      ConvexOn ℝ (Set.Icc a b) (φ ∘ g) := by
  refine ⟨fun x hx ↦ hφ_pos (g x) (hg_maps hx), ?_, ?_⟩
  · intro x hx y hy hxy
    exact hφ_mono (hg_maps hy) (hg_maps hx) (hg_anti hx hy hxy)
  · refine ⟨hg_conv.1, fun x hx y hy u v hu hv huv ↦ ?_⟩
    have hxy_mem : u • x + v • y ∈ Set.Icc a b := hg_conv.1 hx hy hu hv huv
    have hcombo_mem : u • g x + v • g y ∈ Set.Icc (0 : ℝ) 1 :=
      hφ_conv.1 (hg_maps hx) (hg_maps hy) hu hv huv
    calc
      φ (g (u • x + v • y)) ≤ φ (u • g x + v • g y) :=
        hφ_mono (hg_maps hxy_mem) hcombo_mem (hg_conv.2 hx hy hu hv huv)
      _ ≤ u • φ (g x) + v • φ (g y) :=
        hφ_conv.2 (hg_maps hx) (hg_maps hy) hu hv huv

/-- Deep-layer univariate composition rule on $[0, 1]$ and its interior $(0, 1)$: if
$g : [0, 1] \to [0, 1]$ is antitone and convex and $\varphi : [0, 1] \to \mathbb{R}_{> 0}$ is
monotone increasing and convex, then $\varphi \circ g$ is positive, antitone, and convex on both
$(0, 1)$ and $[0, 1]$. -/
theorem deep_layer_composition {g φ : ℝ → ℝ}
    (hg_maps : Set.MapsTo g (Set.Icc 0 1) (Set.Icc 0 1))
    (hg_anti : AntitoneOn g (Set.Icc 0 1))
    (hg_conv : ConvexOn ℝ (Set.Icc 0 1) g)
    (hφ_pos : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 < φ z)
    (hφ_mono : MonotoneOn φ (Set.Icc 0 1))
    (hφ_conv : ConvexOn ℝ (Set.Icc 0 1) φ) :
    ((∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < (φ ∘ g) x) ∧
      AntitoneOn (φ ∘ g) (Set.Ioo 0 1) ∧
      ConvexOn ℝ (Set.Ioo 0 1) (φ ∘ g)) ∧
    ((∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < (φ ∘ g) x) ∧
      AntitoneOn (φ ∘ g) (Set.Icc 0 1) ∧
      ConvexOn ℝ (Set.Icc 0 1) (φ ∘ g)) := by
  have hclosed :=
    deep_layer_composition_Icc hg_maps hg_anti hg_conv hφ_pos hφ_mono hφ_conv
  refine ⟨⟨fun x hx ↦ hclosed.1 x (Set.Ioo_subset_Icc_self hx),
    hclosed.2.1.mono Set.Ioo_subset_Icc_self,
    hclosed.2.2.subset Set.Ioo_subset_Icc_self (convex_Ioo 0 1)⟩, hclosed⟩

/-- Private `HasDerivAt` first-order chain-rule helper on an open interval $(a, b)$. -/
private theorem hasDerivAt_comp_Ioo {a b : ℝ} {g φ : ℝ → ℝ}
    (hg_open : Set.MapsTo g (Set.Ioo a b) (Set.Ioo 0 1))
    (hg_diff1 : DifferentiableOn ℝ g (Set.Ioo a b))
    (hφ_diff1 : DifferentiableOn ℝ φ (Set.Ioo 0 1))
    {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (φ ∘ g) (deriv φ (g x) * deriv g x) x := by
  have hgx : g x ∈ Set.Ioo (0 : ℝ) 1 := hg_open hx
  have hd_g : HasDerivAt g (deriv g x) x :=
    ((hg_diff1 x hx).differentiableAt (Ioo_mem_nhds hx.1 hx.2)).hasDerivAt
  have hd_φ : HasDerivAt φ (deriv φ (g x)) (g x) :=
    ((hφ_diff1 (g x) hgx).differentiableAt (Ioo_mem_nhds hgx.1 hgx.2)).hasDerivAt
  exact hd_φ.comp x hd_g

/-- Private `HasDerivAt` second-order chain-rule helper on an open interval $(a, b)$. -/
private theorem hasDerivAt_deriv_comp_Ioo {a b : ℝ} {g φ : ℝ → ℝ}
    (hg_open : Set.MapsTo g (Set.Ioo a b) (Set.Ioo 0 1))
    (hg_diff1 : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg_diff2 : DifferentiableOn ℝ (deriv g) (Set.Ioo a b))
    (hφ_diff1 : DifferentiableOn ℝ φ (Set.Ioo 0 1))
    (hφ_diff2 : DifferentiableOn ℝ (deriv φ) (Set.Ioo 0 1))
    {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (deriv (φ ∘ g))
      (deriv (deriv φ) (g x) * (deriv g x) ^ 2 + deriv φ (g x) * deriv (deriv g) x) x := by
  have hgx : g x ∈ Set.Ioo (0 : ℝ) 1 := hg_open hx
  have hd_g : HasDerivAt g (deriv g x) x :=
    ((hg_diff1 x hx).differentiableAt (Ioo_mem_nhds hx.1 hx.2)).hasDerivAt
  have hd_dg : HasDerivAt (deriv g) (deriv (deriv g) x) x :=
    ((hg_diff2 x hx).differentiableAt (Ioo_mem_nhds hx.1 hx.2)).hasDerivAt
  have hd_dφ : HasDerivAt (deriv φ) (deriv (deriv φ) (g x)) (g x) :=
    ((hφ_diff2 (g x) hgx).differentiableAt (Ioo_mem_nhds hgx.1 hgx.2)).hasDerivAt
  have hcomp : HasDerivAt (fun y ↦ deriv φ (g y)) (deriv (deriv φ) (g x) * deriv g x) x :=
    hd_dφ.comp x hd_g
  have hprod : HasDerivAt (fun y ↦ deriv φ (g y) * deriv g y)
      (deriv (deriv φ) (g x) * deriv g x * deriv g x + deriv φ (g x) * deriv (deriv g) x) x :=
    hcomp.mul hd_dg
  have h_eq :
      deriv (deriv φ) (g x) * deriv g x * deriv g x + deriv φ (g x) * deriv (deriv g) x =
        deriv (deriv φ) (g x) * (deriv g x) ^ 2 + deriv φ (g x) * deriv (deriv g) x := by
    ring
  rw [h_eq] at hprod
  have hev : deriv (φ ∘ g) =ᶠ[nhds x] fun y ↦ deriv φ (g y) * deriv g y := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (hasDerivAt_comp_Ioo hg_open hg_diff1 hφ_diff1 hy).deriv
  exact hprod.congr_of_eventuallyEq hev

/-- Interior first- and second-order chain-rule identities for $\varphi \circ g$ on $(a, b)$:
$(\varphi \circ g)'(x) = \varphi'(g(x)) g'(x)$ and
$(\varphi \circ g)''(x) = \varphi''(g(x)) (g'(x))^2 + \varphi'(g(x)) g''(x)$. -/
theorem deep_layer_composition_deriv {a b : ℝ} {g φ : ℝ → ℝ}
    (hg_open : Set.MapsTo g (Set.Ioo a b) (Set.Ioo 0 1))
    (hg_diff1 : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg_diff2 : DifferentiableOn ℝ (deriv g) (Set.Ioo a b))
    (hφ_diff1 : DifferentiableOn ℝ φ (Set.Ioo 0 1))
    (hφ_diff2 : DifferentiableOn ℝ (deriv φ) (Set.Ioo 0 1))
    {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    deriv (φ ∘ g) x = deriv φ (g x) * deriv g x ∧
      deriv (deriv (φ ∘ g)) x =
        deriv (deriv φ) (g x) * (deriv g x) ^ 2 + deriv φ (g x) * deriv (deriv g) x :=
  ⟨(hasDerivAt_comp_Ioo hg_open hg_diff1 hφ_diff1 hx).deriv,
    (hasDerivAt_deriv_comp_Ioo hg_open hg_diff1 hg_diff2 hφ_diff1 hφ_diff2 hx).deriv⟩

/-- Differential deep-layer composition theorem: twice-differentiable interior sign conditions
$g' \le 0$, $g'' \ge 0$ on $(a, b)$ and $\varphi' \ge 0$, $\varphi'' \ge 0$ on $(0, 1)$ imply
$(\varphi \circ g)' \le 0$, $(\varphi \circ g)'' \ge 0$, antitonicity, and convexity on
$(a, b)$, and continuity on the closed intervals extends positivity, antitonicity, and convexity
to $[a, b]$. -/
theorem deep_layer_composition_c2 {a b : ℝ} {g φ : ℝ → ℝ}
    (hg_closed : Set.MapsTo g (Set.Icc a b) (Set.Icc 0 1))
    (hg_open : Set.MapsTo g (Set.Ioo a b) (Set.Ioo 0 1))
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hg_diff1 : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg_diff2 : DifferentiableOn ℝ (deriv g) (Set.Ioo a b))
    (hg_deriv1 : ∀ x ∈ Set.Ioo a b, deriv g x ≤ 0)
    (hg_deriv2 : ∀ x ∈ Set.Ioo a b, 0 ≤ deriv (deriv g) x)
    (hφ_pos : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 < φ z)
    (hφ_cont : ContinuousOn φ (Set.Icc 0 1))
    (hφ_diff1 : DifferentiableOn ℝ φ (Set.Ioo 0 1))
    (hφ_diff2 : DifferentiableOn ℝ (deriv φ) (Set.Ioo 0 1))
    (hφ_deriv1 : ∀ z ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ deriv φ z)
    (hφ_deriv2 : ∀ z ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ deriv (deriv φ) z) :
    (∀ x ∈ Set.Ioo a b, deriv (φ ∘ g) x ≤ 0) ∧
      (∀ x ∈ Set.Ioo a b, 0 ≤ deriv (deriv (φ ∘ g)) x) ∧
      ((∀ x ∈ Set.Ioo a b, 0 < (φ ∘ g) x) ∧
        AntitoneOn (φ ∘ g) (Set.Ioo a b) ∧
        ConvexOn ℝ (Set.Ioo a b) (φ ∘ g)) ∧
      ((∀ x ∈ Set.Icc a b, 0 < (φ ∘ g) x) ∧
        AntitoneOn (φ ∘ g) (Set.Icc a b) ∧
        ConvexOn ℝ (Set.Icc a b) (φ ∘ g)) := by
  have hd1_sign : ∀ x ∈ Set.Ioo a b, deriv (φ ∘ g) x ≤ 0 := by
    intro x hx
    rw [(deep_layer_composition_deriv hg_open hg_diff1 hg_diff2 hφ_diff1 hφ_diff2 hx).1]
    exact mul_nonpos_of_nonneg_of_nonpos (hφ_deriv1 (g x) (hg_open hx)) (hg_deriv1 x hx)
  have hd2_sign : ∀ x ∈ Set.Ioo a b, 0 ≤ deriv (deriv (φ ∘ g)) x := by
    intro x hx
    rw [(deep_layer_composition_deriv hg_open hg_diff1 hg_diff2 hφ_diff1 hφ_diff2 hx).2]
    exact add_nonneg
      (mul_nonneg (hφ_deriv2 (g x) (hg_open hx)) (sq_nonneg (deriv g x)))
      (mul_nonneg (hφ_deriv1 (g x) (hg_open hx)) (hg_deriv2 x hx))
  have hcomp_cont : ContinuousOn (φ ∘ g) (Set.Icc a b) :=
    hφ_cont.comp hg_cont hg_closed
  have hcomp_diff1 : DifferentiableOn ℝ (φ ∘ g) (interior (Set.Icc a b)) := by
    rw [interior_Icc]
    exact fun x hx ↦
      (hasDerivAt_comp_Ioo hg_open hg_diff1 hφ_diff1 hx).differentiableAt.differentiableWithinAt
  have hcomp_diff2 : DifferentiableOn ℝ (deriv (φ ∘ g)) (interior (Set.Icc a b)) := by
    rw [interior_Icc]
    exact fun x hx ↦
      (hasDerivAt_deriv_comp_Ioo hg_open hg_diff1 hg_diff2 hφ_diff1 hφ_diff2
        hx).differentiableAt.differentiableWithinAt
  have hanti_closed : AntitoneOn (φ ∘ g) (Set.Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b) hcomp_cont hcomp_diff1
      (by rwa [interior_Icc])
  have hconv_closed : ConvexOn ℝ (Set.Icc a b) (φ ∘ g) :=
    convexOn_of_deriv2_nonneg (convex_Icc a b) hcomp_cont hcomp_diff1 hcomp_diff2
      (by
        rw [interior_Icc]
        intro x hx
        simpa [Function.iterate_succ_apply'] using hd2_sign x hx)
  have hpos_closed : ∀ x ∈ Set.Icc a b, 0 < (φ ∘ g) x :=
    fun x hx ↦ hφ_pos (g x) (hg_closed hx)
  exact ⟨hd1_sign, hd2_sign,
    ⟨fun x hx ↦ hpos_closed x (Set.Ioo_subset_Icc_self hx),
      hanti_closed.mono Set.Ioo_subset_Icc_self,
      hconv_closed.subset Set.Ioo_subset_Icc_self (convex_Ioo a b)⟩,
    ⟨hpos_closed, hanti_closed, hconv_closed⟩⟩

/-! ### Layer-Average Preservation -/

/-- Uniform average $(1 / m) \sum_{q=1}^m v_q$ of incoming univariate edge values at a hidden or
output node of an MC-KAN layer. -/
noncomputable def nodeAverage {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ q : Fin m, v q

/-- Unapplied definitional equation for `nodeAverage`. -/
theorem nodeAverage_def {m : ℕ} :
    nodeAverage (m := m) = fun v ↦ (1 / (m : ℝ)) * ∑ q : Fin m, v q := by
  rfl

/-- Evaluation formula for `nodeAverage`. -/
@[simp, grind =]
theorem nodeAverage_apply {m : ℕ} (v : Fin m → ℝ) :
    nodeAverage v = (1 / (m : ℝ)) * ∑ q : Fin m, v q := by
  rfl

/-- Averaging $m \ge 1$ edge values in $(0, 1)$ keeps the node output strictly in $(0, 1)$. -/
theorem nodeAverage_mem_Ioo {m : ℕ} (hm : 0 < m) {v : Fin m → ℝ}
    (hv : ∀ q, v q ∈ Set.Ioo (0 : ℝ) 1) :
    nodeAverage v ∈ Set.Ioo (0 : ℝ) 1 := by
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    Finset.univ_nonempty
  have hsum_pos : 0 < ∑ q : Fin m, v q :=
    Finset.sum_pos (fun q _ ↦ (hv q).1) hne
  have hsum_lt : ∑ q : Fin m, v q < (m : ℝ) := by
    calc
      ∑ q : Fin m, v q < ∑ _q : Fin m, (1 : ℝ) :=
        Finset.sum_lt_sum_of_nonempty hne (fun q _ ↦ (hv q).2)
      _ = (m : ℝ) := by simp
  constructor
  · rw [nodeAverage_apply]
    exact mul_pos (one_div_pos.mpr hm_real) hsum_pos
  · rw [nodeAverage_apply]
    calc
      1 / (m : ℝ) * ∑ q : Fin m, v q < 1 / (m : ℝ) * (m : ℝ) :=
        mul_lt_mul_of_pos_left hsum_lt (one_div_pos.mpr hm_real)
      _ = 1 := one_div_mul_cancel hm_real.ne'

/-- Averaging $m \ge 1$ strictly positive edge values produces a strictly positive output. -/
theorem nodeAverage_pos {m : ℕ} (hm : 0 < m) {v : Fin m → ℝ}
    (hv : ∀ q, 0 < v q) :
    0 < nodeAverage v := by
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    Finset.univ_nonempty
  rw [nodeAverage_apply]
  exact mul_pos (one_div_pos.mpr hm_real) (Finset.sum_pos (fun q _ ↦ hv q) hne)

/-- Averaging $m \ge 1$ edge values in $[0, 1]$ keeps the node output in $[0, 1]$. -/
theorem nodeAverage_mem_Icc {m : ℕ} (hm : 0 < m) {v : Fin m → ℝ}
    (hv : ∀ q, v q ∈ Set.Icc (0 : ℝ) 1) :
    nodeAverage v ∈ Set.Icc (0 : ℝ) 1 := by
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsum_nonneg : 0 ≤ ∑ q : Fin m, v q :=
    Finset.sum_nonneg fun q _ ↦ (hv q).1
  have hsum_le : ∑ q : Fin m, v q ≤ (m : ℝ) := by
    calc
      ∑ q : Fin m, v q ≤ ∑ _q : Fin m, (1 : ℝ) :=
        Finset.sum_le_sum fun q _ ↦ (hv q).2
      _ = (m : ℝ) := by simp
  constructor
  · rw [nodeAverage_apply]
    exact mul_nonneg (one_div_nonneg.mpr hm_real.le) hsum_nonneg
  · rw [nodeAverage_apply]
    calc
      1 / (m : ℝ) * ∑ q : Fin m, v q ≤ 1 / (m : ℝ) * (m : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr hm_real.le)
      _ = 1 := one_div_mul_cancel hm_real.ne'

/-- Pointwise node-averaging preserves antitonicity on any subset $s \subseteq \mathbb{R}$. -/
theorem antitoneOn_nodeAverage {m : ℕ} {s : Set ℝ} {f : Fin m → ℝ → ℝ}
    (hf : ∀ q, AntitoneOn (f q) s) :
    AntitoneOn (fun x ↦ nodeAverage (fun q ↦ f q x)) s := by
  intro x hx y hy hxy
  simp only [nodeAverage_apply]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun q _ ↦ hf q hx hy hxy) (by positivity)

/-- Pointwise node-averaging preserves monotonicity on any subset $s \subseteq \mathbb{R}$. -/
theorem monotoneOn_nodeAverage {m : ℕ} {s : Set ℝ} {f : Fin m → ℝ → ℝ}
    (hf : ∀ q, MonotoneOn (f q) s) :
    MonotoneOn (fun x ↦ nodeAverage (fun q ↦ f q x)) s := by
  intro x hx y hy hxy
  simp only [nodeAverage_apply]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun q _ ↦ hf q hx hy hxy) (by positivity)

/-- Pointwise node-averaging preserves convexity on any convex set $s$ in a real module $E$. -/
theorem convexOn_nodeAverage {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) {f : Fin m → E → ℝ}
    (hf : ∀ q, ConvexOn ℝ s (f q)) :
    ConvexOn ℝ s (fun x ↦ nodeAverage (fun q ↦ f q x)) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [nodeAverage_apply, smul_eq_mul]
  calc
    1 / (m : ℝ) * ∑ q : Fin m, f q (a • x + b • y)
      ≤ 1 / (m : ℝ) * ∑ q : Fin m, (a * f q x + b * f q y) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum fun q _ ↦ (hf q).2 hx hy ha hb hab
    _ = a * (1 / (m : ℝ) * ∑ q : Fin m, f q x) +
          b * (1 / (m : ℝ) * ∑ q : Fin m, f q y) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        ring

end Papers.arxiv_2607_11110
