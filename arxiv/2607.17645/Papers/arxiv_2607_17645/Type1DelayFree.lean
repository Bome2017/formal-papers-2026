module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Bîrdac, Alexandru Fikl, Eva
   Kaslik, Raluca Mureșan, "Macroscopic Multistability and Bifurcations in Theta-Neuron
   Networks with Distributed Delays", arXiv:2607.17645, https://arxiv.org/abs/2607.17645.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2607_17645.Linearization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Type 1 Equilibria: Upper-Semicircle Instability and Delay-Free Classification

This module formalizes Remark 4.1 (delay-independent instability of all type 1 equilibria on the
upper semicircle for every admissible delay kernel) and Proposition 4.1 (the complete count and
delay-free asymptotic stability classification of type 1 equilibria across the regions delimited
by the saddle-node bifurcation curve `Γ_SN^{(1)}` and the boundary line `Σ = {(κ, η) | η = 0}`),
together with the unique delay-free stable lower-semicircle equilibrium in the fourth quadrant
`κ > 0`, `η < 0`. All proofs hold under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_17645.upperType1_unstable_for_all_admissible_kernels`: Remark 4.1, showing
  that every upper-semicircle type 1 equilibrium (`φ ∈ (0, π)`) is spectrally unstable for the
  2 × 2 characteristic equation regardless of the admissible delay kernel and delay `τ ≥ 0`.
* `Papers.arxiv_2607_17645.type1SaddleNodeKappa`,
  `Papers.arxiv_2607_17645.type1SaddleNodeEta`,
  `Papers.arxiv_2607_17645.type1SaddleNodeCurve`, `Papers.arxiv_2607_17645.sigmaLine`:
  parametric saddle-node bifurcation curve `Γ_SN^{(1)}` and boundary line `Σ`.
* `Papers.arxiv_2607_17645.type1EtaPlus`, `Papers.arxiv_2607_17645.type1EtaMinus`: upper and
  lower branches `η_±(κ)` of `Γ_SN^{(1)}` for `κ < -27 / 32`, with `η_-(κ) < η_+(κ)`, continuity,
  and convergence to the cusp `(-27 / 32, -1 / 8)` as `κ → (-27 / 32)⁻`.
* `Papers.arxiv_2607_17645.type1EquilibriumSet`,
  `Papers.arxiv_2607_17645.type1ComplexEquilibriumSet`,
  `Papers.arxiv_2607_17645.IsDelayFreeType1AsympStable`,
  `Papers.arxiv_2607_17645.type1StableEquilibriumSet`: angle and complex equilibrium sets and
  delay-free asymptotic stability predicate.
* `Papers.arxiv_2607_17645.type1_delayFree_count_and_stability`: Proposition 4.1, classifying
  `(N₁, S₁)` across the four regions of `(Γ_SN^{(1)} ∪ Σ)ᶜ`.
* `Papers.arxiv_2607_17645.lowerType1Equil`,
  `Papers.arxiv_2607_17645.existsUnique_lowerType1Equilibrium_fourthQuadrant`: unique delay-free
  asymptotically stable lower-semicircle type 1 equilibrium in the fourth quadrant `κ > 0, η < 0`.

## Source correspondence

* `article_theta.tex` (`arXiv:2607.17645`):
  Section 4, Section 4.1, Section 4.2 (fourth-quadrant lower equilibrium `z_a^\star`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_17645

open Filter MeasureTheory Polynomial Set Topology
open scoped Complex

/-! ### Private trigonometric and calculus helpers -/

private lemma one_add_cos_pos_of_Ioo {φ : ℝ} (hφ : φ ∈ Ioo (-Real.pi) Real.pi) :
    0 < 1 + Real.cos φ := by
  have hcos_half : 0 < Real.cos (φ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  have h2 : Real.cos φ = 2 * Real.cos (φ / 2) ^ 2 - 1 := by
    simpa [mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] using Real.cos_two_mul (φ / 2)
  nlinarith

private lemma tan_half_eq_sin_div_one_add_cos {φ : ℝ} (hφ : φ ∈ Ioo (-Real.pi) Real.pi) :
    Real.tan (φ / 2) = Real.sin φ / (1 + Real.cos φ) := by
  have hcos_half : 0 < Real.cos (φ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  have hsin2 : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
    simpa [mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] using Real.sin_two_mul (φ / 2)
  have hcos2 : 1 + Real.cos φ = 2 * Real.cos (φ / 2) ^ 2 := by
    have h2 : Real.cos φ = 2 * Real.cos (φ / 2) ^ 2 - 1 := by
      simpa [mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] using Real.cos_two_mul (φ / 2)
    linarith
  rw [Real.tan_eq_sin_div_cos, hsin2, hcos2]
  field_simp [hcos_half.ne']

private lemma hasDerivAt_one_sub (u : ℝ) : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
  simpa using (hasDerivAt_id u).const_sub (1 : ℝ)

private lemma hasDerivAt_one_add (u : ℝ) : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 u := by
  simpa using (hasDerivAt_id u).const_add (1 : ℝ)

/-! ### Section 4, Remark 4.1: Upper-semicircle instability for all admissible kernels -/

/-- For every `φ ∈ (0, π)`, the radial characteristic root `s₁(φ) = 2 tan (φ / 2)` is strictly
positive and `a₁(φ) < 0`. -/
theorem s1Root_pos_of_mem_Ioo {φ : ℝ} (hφ : φ ∈ Ioo 0 Real.pi) :
    0 < s1Root φ ∧ a1Coeff φ < 0 := by
  have htan : 0 < Real.tan (φ / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hφ.1]) (by linarith [hφ.2])
  rw [s1Root_apply, a1Coeff_apply]
  exact ⟨by linarith, by linarith⟩

/-- For every `φ ∈ (-π, 0)`, the radial characteristic root `s₁(φ) = 2 tan (φ / 2)` is strictly
negative and `a₁(φ) > 0`. -/
theorem s1Root_neg_of_mem_Ioo {φ : ℝ} (hφ : φ ∈ Ioo (-Real.pi) 0) :
    s1Root φ < 0 ∧ 0 < a1Coeff φ := by
  have hpos := (s1Root_pos_of_mem_Ioo (φ := -φ) ⟨by linarith [hφ.2], by linarith [hφ.1]⟩).1
  rw [s1Root_apply, neg_div, Real.tan_neg] at hpos
  rw [s1Root_apply, a1Coeff_apply]
  exact ⟨by linarith, by linarith⟩

/-- Remark 4.1: Every type 1 equilibrium on the upper semicircle (`φ ∈ (0, π)`) is spectrally
unstable for the 2 × 2 characteristic equation `polarCharDet η κ 1 φ (laplaceStieltjes μ) · τ`
(equivalently `(s - s₁(φ)) Δ₁(s, τ)`), for every admissible delay kernel `l` and every `τ ≥ 0`. -/
theorem upperType1_unstable_for_all_admissible_kernels {η κ φ : ℝ}
    {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ τ : ℝ}
    (heq : IsType1Equilibrium η κ φ) (hφ : φ ∈ Ioo 0 Real.pi)
    (_hl : IsAdmissibleDelayKernel l μ σ) (_hτ : 0 ≤ τ) :
    IsSpectrallyUnstable (fun s ↦ polarCharDet η κ 1 φ (laplaceStieltjes μ) s τ) ∧
      IsSpectrallyUnstable
        (fun s ↦ (s - (s1Root φ : ℂ)) * type1CharDelta κ φ (laplaceStieltjes μ) s τ) := by
  have hre : 0 < ((s1Root φ : ℂ)).re := by
    rw [Complex.ofReal_re]; exact (s1Root_pos_of_mem_Ioo hφ).1
  exact ⟨(isSpectrallyUnstable_iff _).mpr
      ⟨(s1Root φ : ℂ), by rw [polarCharDet_type1_eq heq, sub_self, zero_mul], hre⟩,
    (isSpectrallyUnstable_iff _).mpr ⟨(s1Root φ : ℂ), by rw [sub_self, zero_mul], hre⟩⟩

/-! ### Saddle-node bifurcation curve `Γ_SN^{(1)}` and equilibrium function calculus -/

/-- Parametric `κ`-coordinate `κ(u) = -1 / ((1 - u) (1 + u)²)` of `Γ_SN^{(1)}`. -/
noncomputable def type1SaddleNodeKappa (u : ℝ) : ℝ := -1 / ((1 - u) * (1 + u) ^ 2)

lemma type1SaddleNodeKappa_def :
    type1SaddleNodeKappa = fun u ↦ -1 / ((1 - u) * (1 + u) ^ 2) := by rfl

@[simp]
lemma type1SaddleNodeKappa_apply (u : ℝ) :
    type1SaddleNodeKappa u = -1 / ((1 - u) * (1 + u) ^ 2) := by rfl

/-- Parametric `η`-coordinate `η(u) = -u (1 - u) / (1 + u)²` of `Γ_SN^{(1)}`. -/
noncomputable def type1SaddleNodeEta (u : ℝ) : ℝ := -u * (1 - u) / (1 + u) ^ 2

lemma type1SaddleNodeEta_def :
    type1SaddleNodeEta = fun u ↦ -u * (1 - u) / (1 + u) ^ 2 := by rfl

@[simp]
lemma type1SaddleNodeEta_apply (u : ℝ) :
    type1SaddleNodeEta u = -u * (1 - u) / (1 + u) ^ 2 := by rfl

/-- The saddle-node bifurcation curve `Γ_SN^{(1)} ⊆ ℝ × ℝ` in the `(κ, η)`-plane. -/
def type1SaddleNodeCurve : Set (ℝ × ℝ) :=
  {p | ∃ u ∈ Ioo (-1 : ℝ) 1, p = (type1SaddleNodeKappa u, type1SaddleNodeEta u)}

lemma type1SaddleNodeCurve_def :
    type1SaddleNodeCurve =
      {p | ∃ u ∈ Ioo (-1 : ℝ) 1, p = (type1SaddleNodeKappa u, type1SaddleNodeEta u)} := by rfl

@[simp]
lemma mem_type1SaddleNodeCurve_iff (p : ℝ × ℝ) :
    p ∈ type1SaddleNodeCurve ↔
      ∃ u ∈ Ioo (-1 : ℝ) 1, p = (type1SaddleNodeKappa u, type1SaddleNodeEta u) := by rfl

/-- The boundary line `Σ = {(κ, η) | η = 0}` where an equilibrium hits `z⋆ = 1`. -/
def sigmaLine : Set (ℝ × ℝ) := {p | p.2 = 0}

lemma sigmaLine_def : sigmaLine = {p : ℝ × ℝ | p.2 = 0} := by rfl

@[simp]
lemma mem_sigmaLine_iff (p : ℝ × ℝ) : p ∈ sigmaLine ↔ p.2 = 0 := by rfl

/-- Cusp point evaluation `(κ(1/3), η(1/3)) = (-27/32, -1/8)` on `Γ_SN^{(1)}`. -/
theorem type1SaddleNode_cusp :
    type1SaddleNodeKappa (1 / 3) = -27 / 32 ∧ type1SaddleNodeEta (1 / 3) = -1 / 8 := by
  simp only [type1SaddleNodeKappa_apply, type1SaddleNodeEta_apply]; norm_num

/-- Intersection `(κ(0), η(0)) = (-1, 0)` of `Γ_SN^{(1)}` with the boundary line `Σ`. -/
theorem type1SaddleNode_zero :
    type1SaddleNodeKappa 0 = -1 ∧ type1SaddleNodeEta 0 = 0 := by
  simp only [type1SaddleNodeKappa_apply, type1SaddleNodeEta_apply]; norm_num

/-- Derivative of `type1EquilFn κ` at any `u ≠ -1`: `F_κ'(u) = 2 κ (1 - u) + 2 / (1 + u)²`. -/
theorem hasDerivAt_type1EquilFn (κ : ℝ) {u : ℝ} (hu : 1 + u ≠ 0) :
    HasDerivAt (type1EquilFn κ) (2 * κ * (1 - u) + 2 / (1 + u) ^ 2) u := by
  rw [type1EquilFn_def]
  have hsq : HasDerivAt (fun x : ℝ ↦ -κ * (1 - x) ^ 2) (2 * κ * (1 - u)) u := by
    convert ((hasDerivAt_one_sub u).pow 2).const_mul (-κ) using 1; ring
  have hdiv : HasDerivAt (fun x : ℝ ↦ (1 - x) / (1 + x)) (-2 / (1 + u) ^ 2) u := by
    convert (hasDerivAt_one_sub u).div (hasDerivAt_one_add u) hu using 1
    field_simp [hu]; ring
  convert hsq.sub hdiv using 1; ring

/-- Value of `deriv (type1EquilFn κ) u` for `u ≠ -1`. -/
theorem deriv_type1EquilFn (κ : ℝ) {u : ℝ} (hu : 1 + u ≠ 0) :
    deriv (type1EquilFn κ) u = 2 * κ * (1 - u) + 2 / (1 + u) ^ 2 :=
  (hasDerivAt_type1EquilFn κ hu).deriv

/-- Factored form of `deriv (type1EquilFn κ) u` for `u ∈ (-1, 1)`. -/
theorem deriv_type1EquilFn_eq_mul (κ : ℝ) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    deriv (type1EquilFn κ) u = 2 * (1 - u) * (κ - type1SaddleNodeKappa u) := by
  have h1u : 1 + u ≠ 0 := by linarith [hu.1]
  have h1mu : 1 - u ≠ 0 := by linarith [hu.2]
  rw [deriv_type1EquilFn κ h1u, type1SaddleNodeKappa_apply]; field_simp [h1u, h1mu]; ring

/-- Along `Γ_SN^{(1)}`, evaluating `type1EquilFn` at `κ = κ(u)` gives `η(u)`. -/
theorem type1EquilFn_type1SaddleNodeKappa {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    type1EquilFn (type1SaddleNodeKappa u) u = type1SaddleNodeEta u := by
  have h1u : 1 + u ≠ 0 := by linarith [hu.1]
  have h1mu : 1 - u ≠ 0 := by linarith [hu.2]
  rw [type1EquilFn_apply, type1SaddleNodeKappa_apply, type1SaddleNodeEta_apply]
  field_simp [h1u, h1mu]; ring

/-- Critical-value characterization of `Γ_SN^{(1)}` for `u ∈ (-1, 1)`. -/
theorem deriv_type1EquilFn_eq_zero_and_eq_iff {κ η u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    deriv (type1EquilFn κ) u = 0 ∧ type1EquilFn κ u = η ↔
      κ = type1SaddleNodeKappa u ∧ η = type1SaddleNodeEta u := by
  rw [deriv_type1EquilFn_eq_mul κ hu]
  refine ⟨fun ⟨hd, hval⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]; exact ⟨by ring,
    type1EquilFn_type1SaddleNodeKappa hu⟩⟩
  have hκ : κ = type1SaddleNodeKappa u :=
    sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left (by linarith [hu.2]))
  exact ⟨hκ, by rw [← hval, hκ, type1EquilFn_type1SaddleNodeKappa hu]⟩

/-- Relation between `a₁(φ) = b₁(κ, φ)` (zero root `s = 0` of `Δ₁`) and `κ = κ(cos φ)`. -/
theorem a1Coeff_eq_b1Coeff_iff_type1SaddleNodeKappa {κ φ : ℝ}
    (hφ : φ ∈ Ioo (-Real.pi) Real.pi) (hφ0 : φ ≠ 0) :
    a1Coeff φ = b1Coeff κ φ ↔ κ = type1SaddleNodeKappa (Real.cos φ) := by
  have hsin_ne : Real.sin φ ≠ 0 := by
    rcases lt_or_gt_of_ne hφ0 with hneg | hpos
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt hneg hφ.1).ne
    · exact (Real.sin_pos_of_pos_of_lt_pi hpos hφ.2).ne'
  have h1cos : 1 + Real.cos φ ≠ 0 := (one_add_cos_pos_of_Ioo hφ).ne'
  have hsin2 : Real.sin φ ^ 2 = (1 - Real.cos φ) * (1 + Real.cos φ) := by
    nlinarith [Real.sin_sq_add_cos_sq φ]
  have h1mcos : 1 - Real.cos φ ≠ 0 := fun h0 ↦
    hsin_ne (sq_eq_zero_iff.mp (by rw [hsin2, h0, zero_mul]))
  rw [a1Coeff_apply, b1Coeff_apply, type1SaddleNodeKappa_apply,
    tan_half_eq_sin_div_one_add_cos hφ, mul_div_assoc', div_eq_iff h1cos]
  have hfac : 2 * κ * Real.sin φ ^ 3 * (1 + Real.cos φ) =
      2 * Real.sin φ * (κ * ((1 - Real.cos φ) * (1 + Real.cos φ) ^ 2)) := by
    calc
      2 * κ * Real.sin φ ^ 3 * (1 + Real.cos φ) =
          2 * Real.sin φ * (κ * Real.sin φ ^ 2 * (1 + Real.cos φ)) := by ring
      _ = 2 * Real.sin φ * (κ * ((1 - Real.cos φ) * (1 + Real.cos φ) ^ 2)) := by rw [hsin2]; ring
  rw [hfac]
  have hden : (1 - Real.cos φ) * (1 + Real.cos φ) ^ 2 ≠ 0 :=
    mul_ne_zero h1mcos (pow_ne_zero 2 h1cos)
  refine ⟨fun heq ↦ ?_, fun hκ ↦ by rw [hκ, div_mul_cancel₀ _ hden]; ring⟩
  rw [eq_div_iff hden]
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hsin_ne) (by linarith)

/-! ### Analysis of `type1SaddleNodeKappa` and construction of branches `η_±(κ)` -/

/-- On `(-1, 1)`, `type1SaddleNodeKappa u ≤ -27 / 32`. -/
theorem type1SaddleNodeKappa_le_cusp {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    type1SaddleNodeKappa u ≤ -27 / 32 := by
  rw [type1SaddleNodeKappa_apply]
  have hpos : 0 < (1 - u) * (1 + u) ^ 2 := by
    have : 0 < 1 - u := by linarith [hu.2]
    have : 0 < 1 + u := by linarith [hu.1]
    positivity
  have : 0 < u + 5 / 3 := by linarith [hu.1]
  have : 0 ≤ (u - 1 / 3) ^ 2 * (u + 5 / 3) := by positivity
  rw [div_le_iff₀ hpos]; nlinarith

/-- Equality `type1SaddleNodeKappa u = -27 / 32` on `(-1, 1)` holds iff `u = 1 / 3`. -/
theorem type1SaddleNodeKappa_eq_cusp_iff {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    type1SaddleNodeKappa u = -27 / 32 ↔ u = 1 / 3 := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ type1SaddleNode_cusp.1⟩
  rw [type1SaddleNodeKappa_apply] at heq
  have hpos : 0 < (1 - u) * (1 + u) ^ 2 := by
    have : 0 < 1 - u := by linarith [hu.2]
    have : 0 < 1 + u := by linarith [hu.1]
    positivity
  rw [div_eq_iff hpos.ne'] at heq
  have hprod : (u - 1 / 3) ^ 2 * (u + 5 / 3) = 0 := by nlinarith
  have hsq0 : (u - 1 / 3) ^ 2 = 0 := (mul_eq_zero.mp hprod).resolve_right (by linarith [hu.1])
  linarith [sq_eq_zero_iff.mp hsq0]

private lemma hasDerivAt_type1SaddleNodeKappa {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt type1SaddleNodeKappa ((1 - 3 * u) / ((1 - u) ^ 2 * (1 + u) ^ 3)) u := by
  rw [type1SaddleNodeKappa_def]
  have h1u : 1 + u ≠ 0 := by linarith [hu.1]
  have h1mu : 1 - u ≠ 0 := by linarith [hu.2]
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ 2) (2 * (1 + u)) u := by
    convert (hasDerivAt_one_add u).pow 2 using 1; ring
  have hd : HasDerivAt (fun x : ℝ ↦ (1 - x) * (1 + x) ^ 2) ((1 - 3 * u) * (1 + u)) u := by
    convert (hasDerivAt_one_sub u).mul h2 using 1; ring
  have hne : (1 - u) * (1 + u) ^ 2 ≠ 0 := mul_ne_zero h1mu (pow_ne_zero 2 h1u)
  convert (hasDerivAt_const u (-1 : ℝ)).div hd hne using 1
  field_simp [h1u, h1mu]; ring

private lemma continuousOn_type1SaddleNodeKappa :
    ContinuousOn type1SaddleNodeKappa (Ioo (-1 : ℝ) 1) :=
  fun _ hu ↦ (hasDerivAt_type1SaddleNodeKappa hu).continuousAt.continuousWithinAt

/-- `type1SaddleNodeKappa` is strictly increasing on `(-1, 1/3]`. -/
theorem strictMonoOn_type1SaddleNodeKappa_left :
    StrictMonoOn type1SaddleNodeKappa (Ioc (-1 : ℝ) (1 / 3)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    (continuousOn_type1SaddleNodeKappa.mono fun _ hu ↦ ⟨hu.1, by linarith [hu.2]⟩) fun u hu ↦ ?_
  rw [interior_Ioc] at hu
  have hu' : u ∈ Ioo (-1 : ℝ) 1 := ⟨hu.1, by linarith [hu.2]⟩
  rw [(hasDerivAt_type1SaddleNodeKappa hu').deriv]
  have : 0 < 1 - 3 * u := by linarith [hu.2]
  have : 0 < 1 - u := by linarith [hu'.2]
  have : 0 < 1 + u := by linarith [hu'.1]
  positivity

/-- `type1SaddleNodeKappa` is strictly decreasing on `[1/3, 1)`. -/
theorem strictAntiOn_type1SaddleNodeKappa_right :
    StrictAntiOn type1SaddleNodeKappa (Ico (1 / 3 : ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ico _ _)
    (continuousOn_type1SaddleNodeKappa.mono fun _ hu ↦ ⟨by linarith [hu.1], hu.2⟩) fun u hu ↦ ?_
  rw [interior_Ico] at hu
  have hu' : u ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
  rw [(hasDerivAt_type1SaddleNodeKappa hu').deriv]
  have hden : 0 < (1 - u) ^ 2 * (1 + u) ^ 3 := by
    have : 0 < 1 - u := by linarith [hu'.2]
    have : 0 < 1 + u := by linarith [hu'.1]
    positivity
  exact div_neg_of_neg_of_pos (by linarith [hu.1]) hden

private lemma tendsto_type1SaddleNodeKappa_neg_one :
    Tendsto type1SaddleNodeKappa (𝓝[>] (-1 : ℝ)) atBot := by
  rw [tendsto_atBot]; intro M
  let C := max (-M) 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δ := min (1 / 2) (1 / (2 * C))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT (by linarith : (-1 : ℝ) < -1 + δ)] with u hu
  rw [type1SaddleNodeKappa_apply]
  have h1u : 0 < 1 + u := by linarith [hu.1]
  have h1u_lt : 1 + u < δ := by linarith [hu.2]
  have h1mu : 0 < 1 - u := by linarith [lt_of_lt_of_le h1u_lt (min_le_left _ _)]
  have hden_pos : 0 < (1 - u) * (1 + u) ^ 2 := by positivity
  have hden_le : (1 - u) * (1 + u) ^ 2 ≤ 2 * δ := by
    have : 1 + u < 1 / 2 := lt_of_lt_of_le h1u_lt (min_le_left _ _)
    nlinarith [hu.1]
  have h2δ : 2 * δ ≤ 1 / C := by
    have := min_le_right (1 / 2 : ℝ) (1 / (2 * C))
    have : 2 * (1 / (2 * C)) = 1 / C := by field_simp [hC.ne']
    linarith
  have hprod : C * ((1 - u) * (1 + u) ^ 2) ≤ 1 := by
    have := (le_div_iff₀' hC).mp (le_trans hden_le h2δ); linarith
  rw [div_le_iff₀ hden_pos]; nlinarith [le_max_left (-M) 1]

private lemma tendsto_type1SaddleNodeKappa_one :
    Tendsto type1SaddleNodeKappa (𝓝[<] (1 : ℝ)) atBot := by
  rw [tendsto_atBot]; intro M
  let C := max (-M) 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δ := min (1 / 2) (1 / (4 * C))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  filter_upwards [Ioo_mem_nhdsLT (by linarith : (1 : ℝ) - δ < 1)] with u hu
  rw [type1SaddleNodeKappa_apply]
  have h1mu : 0 < 1 - u := by linarith [hu.2]
  have h1mu_lt : 1 - u < δ := by linarith [hu.1]
  have h1u : 0 < 1 + u := by linarith [lt_of_lt_of_le h1mu_lt (min_le_left _ _)]
  have hden_pos : 0 < (1 - u) * (1 + u) ^ 2 := by positivity
  have hden_le : (1 - u) * (1 + u) ^ 2 ≤ 4 * δ := by
    have : (1 + u) ^ 2 ≤ 4 := by nlinarith [hu.2]
    nlinarith
  have h4δ : 4 * δ ≤ 1 / C := by
    have := min_le_right (1 / 2 : ℝ) (1 / (4 * C))
    have : 4 * (1 / (4 * C)) = 1 / C := by field_simp [hC.ne']
    linarith
  have hprod : C * ((1 - u) * (1 + u) ^ 2) ≤ 1 := by
    have := (le_div_iff₀' hC).mp (le_trans hden_le h4δ); linarith
  rw [div_le_iff₀ hden_pos]; nlinarith [le_max_left (-M) 1]

/-- For every `κ < -27 / 32`, there is a unique `u_+ ∈ (-1, 1/3)` with `κ(u_+) = κ`. -/
theorem existsUnique_type1UpperBranchParam {κ : ℝ} (hκ : κ < -27 / 32) :
    ∃! u : ℝ, u ∈ Ioo (-1 : ℝ) (1 / 3) ∧ type1SaddleNodeKappa u = κ := by
  obtain ⟨a, hfa, ha⟩ := ((tendsto_type1SaddleNodeKappa_neg_one.eventually
    (eventually_lt_atBot κ)).and (Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1 / 3))).exists
  have hcont := continuousOn_type1SaddleNodeKappa.mono (t := Icc a (1 / 3))
    fun _ hx ↦ ⟨lt_of_lt_of_le ha.1 hx.1, by linarith [hx.2]⟩
  obtain ⟨u, huIoo, hu_eq⟩ := intermediate_value_Ioo ha.2.le hcont
    (by rw [type1SaddleNode_cusp.1]; exact ⟨hfa, hκ⟩)
  exact ⟨u, ⟨⟨lt_trans ha.1 huIoo.1, huIoo.2⟩, hu_eq⟩, fun v ⟨hv, hv_eq⟩ ↦
    strictMonoOn_type1SaddleNodeKappa_left.injOn ⟨hv.1, hv.2.le⟩
      ⟨lt_trans ha.1 huIoo.1, huIoo.2.le⟩ (hv_eq.trans hu_eq.symm)⟩

/-- For every `κ < -27 / 32`, there is a unique `u_- ∈ (1/3, 1)` with `κ(u_-) = κ`. -/
theorem existsUnique_type1LowerBranchParam {κ : ℝ} (hκ : κ < -27 / 32) :
    ∃! u : ℝ, u ∈ Ioo (1 / 3 : ℝ) 1 ∧ type1SaddleNodeKappa u = κ := by
  obtain ⟨b, hfb, hb⟩ := ((tendsto_type1SaddleNodeKappa_one.eventually
    (eventually_lt_atBot κ)).and (Ioo_mem_nhdsLT (by norm_num : (1 / 3 : ℝ) < 1))).exists
  have hcont := continuousOn_type1SaddleNodeKappa.mono (t := Icc (1 / 3) b)
    fun _ hx ↦ ⟨by linarith [hx.1], lt_of_le_of_lt hx.2 hb.2⟩
  obtain ⟨u, huIoo, hu_eq⟩ := intermediate_value_Ioo' hb.1.le hcont
    (by rw [type1SaddleNode_cusp.1]; exact ⟨hfb, hκ⟩)
  exact ⟨u, ⟨⟨huIoo.1, lt_trans huIoo.2 hb.2⟩, hu_eq⟩, fun v ⟨hv, hv_eq⟩ ↦
    strictAntiOn_type1SaddleNodeKappa_right.injOn ⟨hv.1.le, hv.2⟩
      ⟨huIoo.1.le, lt_trans huIoo.2 hb.2⟩ (hv_eq.trans hu_eq.symm)⟩

/-- Parameter `u_+(κ) ∈ (-1, 1/3)` of the upper saddle-node branch `η_+(κ)` for `κ < -27/32`
(extended by `1/3` for `κ ≥ -27/32`). -/
noncomputable def type1UpperBranchParam (κ : ℝ) : ℝ :=
  if hκ : κ < -27 / 32 then (existsUnique_type1UpperBranchParam hκ).choose else 1 / 3

/-- Parameter `u_-(κ) ∈ (1/3, 1)` of the lower saddle-node branch `η_-(κ)` for `κ < -27/32`
(extended by `1/3` for `κ ≥ -27/32`). -/
noncomputable def type1LowerBranchParam (κ : ℝ) : ℝ :=
  if hκ : κ < -27 / 32 then (existsUnique_type1LowerBranchParam hκ).choose else 1 / 3

/-- Upper saddle-node branch `η_+(κ) = η(u_+(κ))` for `κ < -27 / 32`. -/
noncomputable def type1EtaPlus (κ : ℝ) : ℝ := type1SaddleNodeEta (type1UpperBranchParam κ)

/-- Lower saddle-node branch `η_-(κ) = η(u_-(κ))` for `κ < -27 / 32`. -/
noncomputable def type1EtaMinus (κ : ℝ) : ℝ := type1SaddleNodeEta (type1LowerBranchParam κ)

lemma type1EtaPlus_def :
    type1EtaPlus = fun κ ↦ type1SaddleNodeEta (type1UpperBranchParam κ) := by rfl

@[simp]
lemma type1EtaPlus_apply (κ : ℝ) :
    type1EtaPlus κ = type1SaddleNodeEta (type1UpperBranchParam κ) := by rfl

lemma type1EtaMinus_def :
    type1EtaMinus = fun κ ↦ type1SaddleNodeEta (type1LowerBranchParam κ) := by rfl

@[simp]
lemma type1EtaMinus_apply (κ : ℝ) :
    type1EtaMinus κ = type1SaddleNodeEta (type1LowerBranchParam κ) := by rfl

/-- Specification of `type1UpperBranchParam κ` for `κ < -27 / 32`. -/
theorem type1UpperBranchParam_spec {κ : ℝ} (hκ : κ < -27 / 32) :
    type1UpperBranchParam κ ∈ Ioo (-1 : ℝ) (1 / 3) ∧
      type1SaddleNodeKappa (type1UpperBranchParam κ) = κ := by
  dsimp only [type1UpperBranchParam]; split_ifs with h
  · exact (existsUnique_type1UpperBranchParam h).choose_spec.1
  · exact absurd hκ h

/-- Uniqueness of `type1UpperBranchParam κ` for `κ < -27 / 32`. -/
theorem type1UpperBranchParam_unique {κ u : ℝ} (hκ : κ < -27 / 32)
    (hu : u ∈ Ioo (-1 : ℝ) (1 / 3)) (hEq : type1SaddleNodeKappa u = κ) :
    u = type1UpperBranchParam κ := by
  dsimp only [type1UpperBranchParam]; split_ifs with h
  · exact (existsUnique_type1UpperBranchParam h).choose_spec.2 u ⟨hu, hEq⟩
  · exact absurd hκ h

/-- Specification of `type1LowerBranchParam κ` for `κ < -27 / 32`. -/
theorem type1LowerBranchParam_spec {κ : ℝ} (hκ : κ < -27 / 32) :
    type1LowerBranchParam κ ∈ Ioo (1 / 3 : ℝ) 1 ∧
      type1SaddleNodeKappa (type1LowerBranchParam κ) = κ := by
  dsimp only [type1LowerBranchParam]; split_ifs with h
  · exact (existsUnique_type1LowerBranchParam h).choose_spec.1
  · exact absurd hκ h

/-- Uniqueness of `type1LowerBranchParam κ` for `κ < -27 / 32`. -/
theorem type1LowerBranchParam_unique {κ u : ℝ} (hκ : κ < -27 / 32)
    (hu : u ∈ Ioo (1 / 3 : ℝ) 1) (hEq : type1SaddleNodeKappa u = κ) :
    u = type1LowerBranchParam κ := by
  dsimp only [type1LowerBranchParam]; split_ifs with h
  · exact (existsUnique_type1LowerBranchParam h).choose_spec.2 u ⟨hu, hEq⟩
  · exact absurd hκ h

/-- At `κ = -1`, `u_+(-1) = 0` and `η_+(-1) = 0`. -/
theorem type1UpperBranchParam_neg_one :
    type1UpperBranchParam (-1) = 0 ∧ type1EtaPlus (-1) = 0 := by
  have hu : (0 : ℝ) = type1UpperBranchParam (-1) :=
    type1UpperBranchParam_unique (by norm_num) ⟨by norm_num, by norm_num⟩ type1SaddleNode_zero.1
  exact ⟨hu.symm, by rw [type1EtaPlus_apply, ← hu]; exact type1SaddleNode_zero.2⟩

/-- Value of `type1EquilFn κ` at `u_+(κ)` equals `η_+(κ)`. -/
theorem type1EquilFn_upperBranchParam {κ : ℝ} (hκ : κ < -27 / 32) :
    type1EquilFn κ (type1UpperBranchParam κ) = type1EtaPlus κ := by
  obtain ⟨hu, hκu⟩ := type1UpperBranchParam_spec hκ
  rw [type1EtaPlus_apply, ← type1EquilFn_type1SaddleNodeKappa ⟨hu.1, by linarith [hu.2]⟩, hκu]

/-- Value of `type1EquilFn κ` at `u_-(κ)` equals `η_-(κ)`. -/
theorem type1EquilFn_lowerBranchParam {κ : ℝ} (hκ : κ < -27 / 32) :
    type1EquilFn κ (type1LowerBranchParam κ) = type1EtaMinus κ := by
  obtain ⟨hu, hκu⟩ := type1LowerBranchParam_spec hκ
  rw [type1EtaMinus_apply, ← type1EquilFn_type1SaddleNodeKappa ⟨by linarith [hu.1], hu.2⟩, hκu]

/-- Both branches `(κ, η_+(κ))` and `(κ, η_-(κ))` lie on `Γ_SN^{(1)}` for `κ < -27 / 32`. -/
theorem mem_type1SaddleNodeCurve_branches {κ : ℝ} (hκ : κ < -27 / 32) :
    (κ, type1EtaPlus κ) ∈ type1SaddleNodeCurve ∧
      (κ, type1EtaMinus κ) ∈ type1SaddleNodeCurve := by
  obtain ⟨hup, hκp⟩ := type1UpperBranchParam_spec hκ
  obtain ⟨hum, hκm⟩ := type1LowerBranchParam_spec hκ
  exact ⟨⟨type1UpperBranchParam κ, ⟨hup.1, by linarith [hup.2]⟩,
      Prod.ext hκp.symm (type1EtaPlus_apply κ)⟩,
    ⟨type1LowerBranchParam κ, ⟨by linarith [hum.1], hum.2⟩,
      Prod.ext hκm.symm (type1EtaMinus_apply κ)⟩⟩

/-- Membership characterization of `Γ_SN^{(1)}` via its cusp and two branches `η_±(κ)`. -/
theorem mem_type1SaddleNodeCurve_iff_branches (κ η : ℝ) :
    (κ, η) ∈ type1SaddleNodeCurve ↔
      (κ = -27 / 32 ∧ η = -1 / 8) ∨
        (κ < -27 / 32 ∧ (η = type1EtaPlus κ ∨ η = type1EtaMinus κ)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, hpair⟩
    have hκ : κ = type1SaddleNodeKappa u := congrArg Prod.fst hpair
    have hη : η = type1SaddleNodeEta u := congrArg Prod.snd hpair
    rcases lt_trichotomy u (1 / 3) with hlt | rfl | hgt
    · have hκlt : κ < -27 / 32 := by
        rw [hκ, ← type1SaddleNode_cusp.1]
        exact strictMonoOn_type1SaddleNodeKappa_left ⟨hu.1, hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt
      exact Or.inr ⟨hκlt, Or.inl <| by
        rw [hη, type1UpperBranchParam_unique hκlt ⟨hu.1, hlt⟩ hκ.symm, type1EtaPlus_apply]⟩
    · exact Or.inl ⟨hκ.trans type1SaddleNode_cusp.1, hη.trans type1SaddleNode_cusp.2⟩
    · have hκlt : κ < -27 / 32 := by
        rw [hκ, ← type1SaddleNode_cusp.1]
        exact strictAntiOn_type1SaddleNodeKappa_right ⟨le_rfl, by norm_num⟩ ⟨hgt.le, hu.2⟩ hgt
      exact Or.inr ⟨hκlt, Or.inr <| by
        rw [hη, type1LowerBranchParam_unique hκlt ⟨hgt, hu.2⟩ hκ.symm, type1EtaMinus_apply]⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hκ, rfl | rfl⟩)
    · exact ⟨1 / 3, ⟨by norm_num, by norm_num⟩,
        Prod.ext type1SaddleNode_cusp.1.symm type1SaddleNode_cusp.2.symm⟩
    · exact (mem_type1SaddleNodeCurve_branches hκ).1
    · exact (mem_type1SaddleNodeCurve_branches hκ).2

/-- Sign of `η_+(κ)` relative to `κ = -1`: positive for `κ < -1`, zero at `κ = -1`, negative for
`-1 < κ < -27 / 32`. -/
theorem type1EtaPlus_sign {κ : ℝ} (hκ : κ < -27 / 32) :
    (κ < -1 → 0 < type1EtaPlus κ) ∧
      (κ = -1 → type1EtaPlus κ = 0) ∧
      (-1 < κ → type1EtaPlus κ < 0) := by
  obtain ⟨hup, hκp⟩ := type1UpperBranchParam_spec hκ
  have h1mu : 0 < 1 - type1UpperBranchParam κ := by linarith [hup.2]
  have h1pu : 0 < (1 + type1UpperBranchParam κ) ^ 2 := by
    have : 0 < 1 + type1UpperBranchParam κ := by linarith [hup.1]
    positivity
  refine ⟨fun hlt ↦ ?_, fun h ↦ h ▸ type1UpperBranchParam_neg_one.2, fun hgt ↦ ?_⟩
  · have hu_neg : type1UpperBranchParam κ < 0 := by
      by_contra hge; push Not at hge
      have hle := strictMonoOn_type1SaddleNodeKappa_left.monotoneOn
        ⟨by norm_num, by norm_num⟩ ⟨hup.1, hup.2.le⟩ hge
      rw [type1SaddleNode_zero.1, hκp] at hle; linarith
    rw [type1EtaPlus_apply, type1SaddleNodeEta_apply]; exact div_pos (by nlinarith) h1pu
  · have hu_pos : 0 < type1UpperBranchParam κ := by
      by_contra hle; push Not at hle
      have hle' := strictMonoOn_type1SaddleNodeKappa_left.monotoneOn
        ⟨hup.1, hup.2.le⟩ ⟨by norm_num, by norm_num⟩ hle
      rw [type1SaddleNode_zero.1, hκp] at hle'; linarith
    rw [type1EtaPlus_apply, type1SaddleNodeEta_apply]
    exact div_neg_of_neg_of_pos (by nlinarith) h1pu

/-- The lower branch `η_-(κ)` is strictly negative for all `κ < -27 / 32`. -/
theorem type1EtaMinus_neg {κ : ℝ} (hκ : κ < -27 / 32) : type1EtaMinus κ < 0 := by
  obtain ⟨hum, _⟩ := type1LowerBranchParam_spec hκ
  rw [type1EtaMinus_apply, type1SaddleNodeEta_apply]
  have : 0 < type1LowerBranchParam κ := by linarith [hum.1]
  have : 0 < 1 - type1LowerBranchParam κ := by linarith [hum.2]
  have h3 : 0 < (1 + type1LowerBranchParam κ) ^ 2 := by
    have : 0 < 1 + type1LowerBranchParam κ := by linarith [hum.1]
    positivity
  exact div_neg_of_neg_of_pos (by nlinarith) h3

private lemma continuousOn_type1EquilFn (κ : ℝ) :
    ContinuousOn (type1EquilFn κ) (Ioc (-1 : ℝ) 1) :=
  fun _ hu ↦ (hasDerivAt_type1EquilFn κ (by linarith [hu.1])).continuousAt.continuousWithinAt

/-- Value `type1EquilFn κ 1 = 0`. -/
theorem type1EquilFn_one (κ : ℝ) : type1EquilFn κ 1 = 0 := by simp [type1EquilFn_apply]

private lemma tendsto_type1EquilFn_neg_one (κ : ℝ) :
    Tendsto (type1EquilFn κ) (𝓝[>] (-1 : ℝ)) atBot := by
  rw [tendsto_atBot]; intro M
  let C := 4 * |κ| + max (-M) 1
  have hC : 0 < C := by
    have : 0 < max (-M) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have : 0 ≤ 4 * |κ| := by positivity
    linarith
  let δ := min (1 / 2) (1 / C)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT (by linarith : (-1 : ℝ) < -1 + δ)] with u hu
  rw [type1EquilFn_apply]
  have h1u : 0 < 1 + u := by linarith [hu.1]
  have h1u_lt : 1 + u < δ := by linarith [hu.2]
  have h1mu : 1 ≤ 1 - u := by linarith [lt_of_lt_of_le h1u_lt (min_le_left _ _)]
  have hsq : (1 - u) ^ 2 ≤ 4 := by nlinarith [hu.1]
  have hterm1 : -κ * (1 - u) ^ 2 ≤ 4 * |κ| := by
    nlinarith [neg_le_abs κ, sq_nonneg (1 - u), abs_nonneg κ]
  have hinv : C ≤ (1 - u) / (1 + u) := by
    rw [le_div_iff₀ h1u]
    have := (le_div_iff₀' hC).mp (le_trans h1u_lt.le (min_le_right _ _)); linarith
  dsimp only [C] at hinv; linarith [le_max_left (-M) 1]

/-- For `κ ≥ -27 / 32`, `type1EquilFn κ` is strictly increasing on `(-1, 1]`. -/
theorem strictMonoOn_type1EquilFn_of_ge {κ : ℝ} (hκ : -27 / 32 ≤ κ) :
    StrictMonoOn (type1EquilFn κ) (Ioc (-1 : ℝ) 1) := by
  intro x hx y hy hxy
  have hcont := (continuousOn_type1EquilFn κ).mono (t := Icc x y)
    fun _ hz ↦ ⟨lt_of_lt_of_le hx.1 hz.1, le_trans hz.2 hy.2⟩
  have hmono : MonotoneOn (type1EquilFn κ) (Icc x y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc x y) hcont
      (fun z hz ↦ by
        rw [interior_Icc] at hz
        exact (hasDerivAt_type1EquilFn κ
          (by linarith [hx.1, hz.1])).differentiableAt.differentiableWithinAt)
      fun z hz ↦ ?_
    rw [interior_Icc] at hz
    have hz' : z ∈ Ioo (-1 : ℝ) 1 := ⟨lt_trans hx.1 hz.1, lt_of_lt_of_le hz.2 hy.2⟩
    rw [deriv_type1EquilFn_eq_mul κ hz']
    have : 0 < 1 - z := by linarith [hz'.2]
    have : 0 ≤ κ - type1SaddleNodeKappa z := by linarith [type1SaddleNodeKappa_le_cusp hz']
    positivity
  rcases (hmono ⟨le_rfl, hxy.le⟩ ⟨hxy.le, le_rfl⟩ hxy.le).eq_or_lt with heq | hlt
  · exfalso
    have eq_third : ∀ {z}, z ∈ Ioo (-1 : ℝ) 1 → deriv (type1EquilFn κ) z = 0 → z = 1 / 3 := by
      intro z hz hd; rw [deriv_type1EquilFn_eq_mul κ hz] at hd
      have hκeq := sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left (by linarith [hz.2]))
      exact (type1SaddleNodeKappa_eq_cusp_iff hz).mp
        (le_antisymm (type1SaddleNodeKappa_le_cusp hz) (hκeq ▸ hκ))
    obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_zero hxy hcont heq
    have hc13 := eq_third ⟨lt_trans hx.1 hc.1, lt_of_lt_of_le hc.2 hy.2⟩ hdc
    have hxc := le_antisymm (hmono ⟨le_rfl, hxy.le⟩ ⟨hc.1.le, hc.2.le⟩ hc.1.le)
      (heq ▸ hmono ⟨hc.1.le, hc.2.le⟩ ⟨hxy.le, le_rfl⟩ hc.2.le)
    obtain ⟨d, hd, hdd⟩ :=
      exists_deriv_eq_zero hc.1 (hcont.mono (Icc_subset_Icc_right hc.2.le)) hxc
    have hd13 := eq_third ⟨lt_trans hx.1 hd.1, lt_of_lt_of_le (lt_trans hd.2 hc.2) hy.2⟩ hdd
    linarith [hd.2, hc13, hd13]
  · exact hlt

private lemma deriv_type1EquilFn_sign_subintervals {κ u : ℝ} (hκ : κ < -27 / 32) :
    (u ∈ Ioo (-1 : ℝ) (type1UpperBranchParam κ) → 0 < deriv (type1EquilFn κ) u) ∧
      (u ∈ Ioo (type1UpperBranchParam κ) (type1LowerBranchParam κ) →
        deriv (type1EquilFn κ) u < 0) ∧
      (u ∈ Ioo (type1LowerBranchParam κ) 1 → 0 < deriv (type1EquilFn κ) u) := by
  obtain ⟨hup, hκp⟩ := type1UpperBranchParam_spec hκ
  obtain ⟨hum, hκm⟩ := type1LowerBranchParam_spec hκ
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_, fun hu ↦ ?_⟩
  · have hu' : u ∈ Ioo (-1 : ℝ) 1 := ⟨hu.1, by linarith [hu.2, hup.2]⟩
    rw [deriv_type1EquilFn_eq_mul κ hu']
    have hlt : type1SaddleNodeKappa u < κ := hκp ▸
      strictMonoOn_type1SaddleNodeKappa_left ⟨hu.1, by linarith [hu.2, hup.2]⟩
        ⟨hup.1, hup.2.le⟩ hu.2
    have : 0 < 1 - u := by linarith [hu'.2]
    have : 0 < κ - type1SaddleNodeKappa u := by linarith
    positivity
  · have hu' : u ∈ Ioo (-1 : ℝ) 1 := ⟨lt_trans hup.1 hu.1, lt_trans hu.2 hum.2⟩
    rw [deriv_type1EquilFn_eq_mul κ hu']
    have hgt : κ < type1SaddleNodeKappa u := by
      rcases le_or_gt u (1 / 3) with hle | hgt3
      · exact hκp ▸ strictMonoOn_type1SaddleNodeKappa_left ⟨hup.1, hup.2.le⟩ ⟨hu'.1, hle⟩ hu.1
      · exact hκm ▸ strictAntiOn_type1SaddleNodeKappa_right
          ⟨hgt3.le, hu'.2⟩ ⟨hum.1.le, hum.2⟩ hu.2
    nlinarith [hu'.2]
  · have hu' : u ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hum.1, hu.1], hu.2⟩
    rw [deriv_type1EquilFn_eq_mul κ hu']
    have hlt : type1SaddleNodeKappa u < κ := hκm ▸
      strictAntiOn_type1SaddleNodeKappa_right ⟨hum.1.le, hum.2⟩
        ⟨by linarith [hum.1, hu.1], hu.2⟩ hu.1
    have : 0 < 1 - u := by linarith [hu'.2]
    have : 0 < κ - type1SaddleNodeKappa u := by linarith
    positivity

/-- Piecewise strict monotonicity of `type1EquilFn κ` on `(-1, u_+]`, `[u_+, u_-]`, and `[u_-, 1]`
for `κ < -27 / 32`. -/
theorem type1EquilFn_piecewise_mono {κ : ℝ} (hκ : κ < -27 / 32) :
    StrictMonoOn (type1EquilFn κ) (Ioc (-1 : ℝ) (type1UpperBranchParam κ)) ∧
      StrictAntiOn (type1EquilFn κ) (Icc (type1UpperBranchParam κ) (type1LowerBranchParam κ)) ∧
      StrictMonoOn (type1EquilFn κ) (Icc (type1LowerBranchParam κ) 1) := by
  obtain ⟨hup, _⟩ := type1UpperBranchParam_spec hκ
  obtain ⟨hum, _⟩ := type1LowerBranchParam_spec hκ
  refine ⟨strictMonoOn_of_deriv_pos (convex_Ioc _ _)
      ((continuousOn_type1EquilFn κ).mono fun _ hu ↦ ⟨hu.1, by linarith [hu.2, hup.2]⟩)
      fun _ hu ↦ ?_,
    strictAntiOn_of_deriv_neg (convex_Icc _ _)
      ((continuousOn_type1EquilFn κ).mono fun _ hu ↦
        ⟨lt_of_lt_of_le hup.1 hu.1, le_trans hu.2 hum.2.le⟩)
      fun _ hu ↦ ?_,
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((continuousOn_type1EquilFn κ).mono fun _ hu ↦ ⟨by linarith [hum.1, hu.1], hu.2⟩)
      fun _ hu ↦ ?_⟩
  · rw [interior_Ioc] at hu; exact (deriv_type1EquilFn_sign_subintervals hκ).1 hu
  · rw [interior_Icc] at hu; exact (deriv_type1EquilFn_sign_subintervals hκ).2.1 hu
  · rw [interior_Icc] at hu; exact (deriv_type1EquilFn_sign_subintervals hκ).2.2 hu

/-- The two saddle-node branches satisfy `η_-(κ) < η_+(κ)` for every `κ < -27 / 32`. -/
theorem type1EtaMinus_lt_type1EtaPlus {κ : ℝ} (hκ : κ < -27 / 32) :
    type1EtaMinus κ < type1EtaPlus κ := by
  obtain ⟨hup, _⟩ := type1UpperBranchParam_spec hκ
  obtain ⟨hum, _⟩ := type1LowerBranchParam_spec hκ
  have hlt : type1UpperBranchParam κ < type1LowerBranchParam κ := lt_trans hup.2 hum.1
  rw [← type1EquilFn_lowerBranchParam hκ, ← type1EquilFn_upperBranchParam hκ]
  exact (type1EquilFn_piecewise_mono hκ).2.1 ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt

/-- Convergence of `type1UpperBranchParam κ` to `1/3` as `κ → (-27/32)⁻`. -/
theorem tendsto_type1UpperBranchParam_cusp :
    Tendsto type1UpperBranchParam (𝓝[<] (-27 / 32 : ℝ)) (𝓝 (1 / 3 : ℝ)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let u₀ := max (1 / 3 - ε / 2) 0
  have hu₀ : u₀ ∈ Ioo (-1 : ℝ) (1 / 3) :=
    ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _), max_lt (by linarith) (by norm_num)⟩
  have hκ₀ : type1SaddleNodeKappa u₀ < -27 / 32 := type1SaddleNode_cusp.1 ▸
    strictMonoOn_type1SaddleNodeKappa_left ⟨hu₀.1, hu₀.2.le⟩ ⟨by norm_num, le_rfl⟩ hu₀.2
  filter_upwards [Ioo_mem_nhdsLT hκ₀] with κ hκ
  obtain ⟨hup, hκp⟩ := type1UpperBranchParam_spec hκ.2
  have hu_gt : u₀ < type1UpperBranchParam κ := by
    by_contra hle; push Not at hle
    have := strictMonoOn_type1SaddleNodeKappa_left.monotoneOn
      ⟨hup.1, hup.2.le⟩ ⟨hu₀.1, hu₀.2.le⟩ hle
    rw [hκp] at this; linarith [hκ.1]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [le_max_left (1 / 3 - ε / 2) 0], by linarith [hup.2]⟩

/-- Convergence of `type1LowerBranchParam κ` to `1/3` as `κ → (-27/32)⁻`. -/
theorem tendsto_type1LowerBranchParam_cusp :
    Tendsto type1LowerBranchParam (𝓝[<] (-27 / 32 : ℝ)) (𝓝 (1 / 3 : ℝ)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let u₀ := min (1 / 3 + ε / 2) (2 / 3)
  have hu₀ : u₀ ∈ Ioo (1 / 3 : ℝ) 1 :=
    ⟨lt_min (by linarith) (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  have hκ₀ : type1SaddleNodeKappa u₀ < -27 / 32 := type1SaddleNode_cusp.1 ▸
    strictAntiOn_type1SaddleNodeKappa_right ⟨le_rfl, by norm_num⟩ ⟨hu₀.1.le, hu₀.2⟩ hu₀.1
  filter_upwards [Ioo_mem_nhdsLT hκ₀] with κ hκ
  obtain ⟨hum, hκm⟩ := type1LowerBranchParam_spec hκ.2
  have hu_lt : type1LowerBranchParam κ < u₀ := by
    by_contra hge; push Not at hge
    have := strictAntiOn_type1SaddleNodeKappa_right.antitoneOn
      ⟨hu₀.1.le, hu₀.2⟩ ⟨hum.1.le, hum.2⟩ hge
    rw [hκm] at this; linarith [hκ.1]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hum.1], by linarith [min_le_left (1 / 3 + ε / 2) (2 / 3)]⟩

private lemma continuousAt_type1SaddleNodeEta {u : ℝ} (hu : 1 + u ≠ 0) :
    ContinuousAt type1SaddleNodeEta u := by
  rw [type1SaddleNodeEta_def]; fun_prop (disch := exact pow_ne_zero 2 hu)

/-- Both branches `η_+(κ)` and `η_-(κ)` converge to `-1 / 8` at the cusp `κ → (-27 / 32)⁻`. -/
theorem tendsto_type1EtaBranches_cusp :
    Tendsto type1EtaPlus (𝓝[<] (-27 / 32 : ℝ)) (𝓝 (-1 / 8 : ℝ)) ∧
      Tendsto type1EtaMinus (𝓝[<] (-27 / 32 : ℝ)) (𝓝 (-1 / 8 : ℝ)) := by
  have hcont : ContinuousAt type1SaddleNodeEta (1 / 3) :=
    continuousAt_type1SaddleNodeEta (by norm_num)
  rw [type1EtaPlus_def, type1EtaMinus_def, ← type1SaddleNode_cusp.2]
  exact ⟨hcont.tendsto.comp tendsto_type1UpperBranchParam_cusp,
    hcont.tendsto.comp tendsto_type1LowerBranchParam_cusp⟩

private lemma continuousOn_inverse_of_strictMono {a b : ℝ} {f g : ℝ → ℝ}
    (hf : StrictMonoOn f (Ioo a b)) (hspec : ∀ κ < -27 / 32, g κ ∈ Ioo a b ∧ f (g κ) = κ)
    (hfb : ∀ u ∈ Ioo a b, f u < -27 / 32) :
    ContinuousOn g (Iio (-27 / 32 : ℝ)) := by
  intro κ₀ hκ₀
  rw [ContinuousWithinAt, nhdsWithin_eq_nhds.mpr (Iio_mem_nhds hκ₀), Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨hg0, hf0⟩ := hspec κ₀ hκ₀
  let uL := max (g κ₀ - ε / 2) ((a + g κ₀) / 2)
  let uR := min (g κ₀ + ε / 2) ((g κ₀ + b) / 2)
  have huL : uL ∈ Ioo a (g κ₀) :=
    ⟨lt_of_lt_of_le (by linarith [hg0.1]) (le_max_right _ _),
      max_lt (by linarith) (by linarith [hg0.1])⟩
  have huR : uR ∈ Ioo (g κ₀) b :=
    ⟨lt_min (by linarith) (by linarith [hg0.2]),
      lt_of_le_of_lt (min_le_right _ _) (by linarith [hg0.2])⟩
  have hL : f uL < κ₀ := hf0 ▸ hf ⟨huL.1, lt_trans huL.2 hg0.2⟩ hg0 huL.2
  have hR : κ₀ < f uR := hf0 ▸ hf hg0 ⟨lt_trans hg0.1 huR.1, huR.2⟩ huR.1
  filter_upwards [Ioo_mem_nhds hL hR] with κ hκ
  obtain ⟨hg, hfg⟩ := hspec κ (lt_trans hκ.2 (hfb uR ⟨lt_trans hg0.1 huR.1, huR.2⟩))
  have hgt : uL < g κ := by
    by_contra hle; push Not at hle
    have := hf.monotoneOn hg ⟨huL.1, lt_trans huL.2 hg0.2⟩ hle; rw [hfg] at this; linarith [hκ.1]
  have hlt : g κ < uR := by
    by_contra hge; push Not at hge
    have := hf.monotoneOn ⟨lt_trans hg0.1 huR.1, huR.2⟩ hg hge; rw [hfg] at this; linarith [hκ.2]
  have h1 : g κ₀ - ε / 2 ≤ uL := le_max_left _ _
  have h2 : uR ≤ g κ₀ + ε / 2 := min_le_left _ _
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Continuity of `type1EtaPlus` and `type1EtaMinus` on `(-∞, -27 / 32)`. -/
theorem continuousOn_type1EtaBranches :
    ContinuousOn type1EtaPlus (Iio (-27 / 32 : ℝ)) ∧
      ContinuousOn type1EtaMinus (Iio (-27 / 32 : ℝ)) := by
  have hup_cont : ContinuousOn type1UpperBranchParam (Iio (-27 / 32 : ℝ)) :=
    continuousOn_inverse_of_strictMono
      (strictMonoOn_type1SaddleNodeKappa_left.mono Ioo_subset_Ioc_self)
      (fun _ hκ ↦ type1UpperBranchParam_spec hκ)
      fun _ hu ↦ type1SaddleNode_cusp.1 ▸
        strictMonoOn_type1SaddleNodeKappa_left ⟨hu.1, hu.2.le⟩ ⟨by norm_num, le_rfl⟩ hu.2
  have hum_cont : ContinuousOn type1LowerBranchParam (Iio (-27 / 32 : ℝ)) := by
    have hneg : ContinuousOn (fun κ ↦ -type1LowerBranchParam κ) (Iio (-27 / 32 : ℝ)) :=
      continuousOn_inverse_of_strictMono (a := -1) (b := -(1 / 3))
        (f := fun v ↦ type1SaddleNodeKappa (-v))
        (fun x hx y hy hxy ↦ strictAntiOn_type1SaddleNodeKappa_right
          ⟨by linarith [hy.2], by linarith [hy.1]⟩ ⟨by linarith [hx.2], by linarith [hx.1]⟩
          (by linarith))
        (fun κ hκ ↦ by
          obtain ⟨hum, hκm⟩ := type1LowerBranchParam_spec hκ
          exact ⟨⟨by linarith [hum.2], by linarith [hum.1]⟩, by simpa using hκm⟩)
        (fun v hv ↦ type1SaddleNode_cusp.1 ▸ strictAntiOn_type1SaddleNodeKappa_right
          ⟨le_rfl, by norm_num⟩ ⟨by linarith [hv.2], by linarith [hv.1]⟩ (by linarith [hv.2]))
    simpa using hneg.neg
  refine ⟨fun κ hκ ↦ ?_, fun κ hκ ↦ ?_⟩
  · have hup := (type1UpperBranchParam_spec hκ).1
    rw [type1EtaPlus_def]
    exact (continuousAt_type1SaddleNodeEta (by linarith [hup.1])).comp_continuousWithinAt
      (hup_cont κ hκ)
  · have hum := (type1LowerBranchParam_spec hκ).1
    rw [type1EtaMinus_def]
    exact (continuousAt_type1SaddleNodeEta (by linarith [hum.1])).comp_continuousWithinAt
      (hum_cont κ hκ)

/-! ### Delay-free stability criterion and equilibrium sets -/

/-- The angle set `{φ ∈ (-π, π) \ {0} | IsType1Equilibrium η κ φ}` of type 1 equilibria. -/
def type1EquilibriumSet (η κ : ℝ) : Set ℝ := {φ | IsType1Equilibrium η κ φ}

lemma type1EquilibriumSet_def (η κ : ℝ) :
    type1EquilibriumSet η κ = {φ | IsType1Equilibrium η κ φ} := by rfl

@[simp]
lemma mem_type1EquilibriumSet_iff (η κ φ : ℝ) :
    φ ∈ type1EquilibriumSet η κ ↔ IsType1Equilibrium η κ φ := by rfl

/-- The complex unit-circle set `{z ∈ ℂ | ∃ φ, IsType1Equilibrium η κ φ ∧ z = exp (i φ)}`. -/
def type1ComplexEquilibriumSet (η κ : ℝ) : Set ℂ :=
  {z : ℂ | ∃ φ, IsType1Equilibrium η κ φ ∧ z = Complex.exp (Complex.I * (φ : ℂ))}

lemma type1ComplexEquilibriumSet_def (η κ : ℝ) :
    type1ComplexEquilibriumSet η κ =
      {z : ℂ | ∃ φ, IsType1Equilibrium η κ φ ∧ z = Complex.exp (Complex.I * (φ : ℂ))} := by rfl

/-- Bijection between angle-parameterized and unit-circle complex type 1 equilibria. -/
theorem natCard_type1EquilibriumSet_eq_complex (η κ : ℝ) :
    Nat.card (type1EquilibriumSet η κ) = Nat.card (type1ComplexEquilibriumSet η κ) := by
  have hinj : InjOn (fun φ : ℝ ↦ Complex.exp (Complex.I * (φ : ℂ)))
      (type1EquilibriumSet η κ) := by
    intro φ₁ h₁ φ₂ h₂ heq
    have h1 := (isType1Equilibrium_iff η κ φ₁).mp h₁
    have h2 := (isType1Equilibrium_iff η κ φ₂).mp h₂
    have heq' : Complex.exp ((φ₁ : ℂ) * Complex.I) = Complex.exp ((φ₂ : ℂ) * Complex.I) := by
      simpa [mul_comm] using heq
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq'
    have him := congrArg Complex.im hn
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I).im = 2 * Real.pi := by
      rw [Complex.mul_im, show (2 * (Real.pi : ℂ)).re = 2 * Real.pi by simp,
        show (2 * (Real.pi : ℂ)).im = 0 by simp, Complex.I_im, Complex.I_re]; ring
    have hdiff : φ₁ - φ₂ = (n : ℝ) * (2 * Real.pi) := by
      rw [Complex.mul_im, Complex.add_im, Complex.mul_im, Complex.mul_im, h2piI] at him
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.intCast_re, Complex.intCast_im] at him; linarith
    have hn_lt : (n : ℝ) < 1 := by nlinarith [h1.1.2, h2.1.1, Real.pi_pos]
    have hn_gt : (-1 : ℝ) < (n : ℝ) := by nlinarith [h1.1.1, h2.1.2, Real.pi_pos]
    have hn0 : n = 0 := by
      have : n < 1 := by exact_mod_cast hn_lt
      have : -1 < n := by exact_mod_cast hn_gt
      omega
    rw [hn0, Int.cast_zero, zero_mul] at hdiff; linarith
  have himg : (fun φ : ℝ ↦ Complex.exp (Complex.I * (φ : ℂ))) '' type1EquilibriumSet η κ =
      type1ComplexEquilibriumSet η κ := by
    ext z; simp [type1ComplexEquilibriumSet_def, eq_comm]
  rw [← himg, Nat.card_coe_set_eq, Nat.card_coe_set_eq, hinj.ncard_image]

/-- Delay-free spectral asymptotic stability predicate for a type 1 equilibrium: both delay-free
characteristic roots `s₁ = 2 tan (φ/2)` and `s₂ = b₁(κ, φ) - a₁(φ)` are strictly negative. -/
def IsDelayFreeType1AsympStable (η κ φ : ℝ) : Prop :=
  IsType1Equilibrium η κ φ ∧ 2 * Real.tan (φ / 2) < 0 ∧ b1Coeff κ φ < a1Coeff φ

lemma isDelayFreeType1AsympStable_def (η κ : ℝ) :
    IsDelayFreeType1AsympStable η κ =
      fun φ ↦ IsType1Equilibrium η κ φ ∧ 2 * Real.tan (φ / 2) < 0 ∧ b1Coeff κ φ < a1Coeff φ := by
  rfl

lemma isDelayFreeType1AsympStable_iff (η κ φ : ℝ) :
    IsDelayFreeType1AsympStable η κ φ ↔
      IsType1Equilibrium η κ φ ∧ 2 * Real.tan (φ / 2) < 0 ∧ b1Coeff κ φ < a1Coeff φ := by rfl

/-- Equivalence between `IsDelayFreeType1AsympStable` and `IsSpectrallyAsympStable` of the full
delay-free 2 × 2 characteristic determinant `polarCharDet η κ 1 φ (fun _ ↦ 1) · 0`. -/
theorem isDelayFreeType1AsympStable_iff_spectrallyAsympStable {η κ φ : ℝ}
    (heq : IsType1Equilibrium η κ φ) :
    IsDelayFreeType1AsympStable η κ φ ↔
      IsSpectrallyAsympStable (fun s ↦ polarCharDet η κ 1 φ (fun _ ↦ 1) s 0) := by
  rw [isDelayFreeType1AsympStable_iff, isSpectrallyAsympStable_iff]
  refine ⟨fun ⟨_, hs1, hs2⟩ s hdet ↦ ?_, fun hstab ↦ ⟨heq, ?_, ?_⟩⟩
  · rcases (polarCharDet_type1_eq_zero_iff heq _ _ _).mp hdet with rfl | hdelta
    · rw [Complex.ofReal_re, s1Root_apply]; exact hs1
    · rw [type1CharDelta_apply] at hdelta; simp only [mul_one] at hdelta
      have hs_eq : s = ((b1Coeff κ φ - a1Coeff φ : ℝ) : ℂ) := by
        push_cast; linear_combination hdelta
      rw [hs_eq, Complex.ofReal_re]; linarith
  · have h1 := hstab (s1Root φ : ℂ) (by rw [polarCharDet_type1_eq_zero_iff heq]; exact Or.inl rfl)
    rwa [Complex.ofReal_re, s1Root_apply] at h1
  · have h2 := hstab ((b1Coeff κ φ - a1Coeff φ : ℝ) : ℂ) (by
      rw [polarCharDet_type1_eq_zero_iff heq]; right
      rw [type1CharDelta_apply]; simp only [mul_one]; push_cast; ring)
    rw [Complex.ofReal_re] at h2; linarith

/-- The set of delay-free asymptotically stable type 1 equilibrium angles. -/
def type1StableEquilibriumSet (η κ : ℝ) : Set ℝ := {φ | IsDelayFreeType1AsympStable η κ φ}

lemma type1StableEquilibriumSet_def (η κ : ℝ) :
    type1StableEquilibriumSet η κ = {φ | IsDelayFreeType1AsympStable η κ φ} := by rfl

@[simp]
lemma mem_type1StableEquilibriumSet_iff (η κ φ : ℝ) :
    φ ∈ type1StableEquilibriumSet η κ ↔ IsDelayFreeType1AsympStable η κ φ := by rfl

/-- Exact algebraic relation between `s₂ = b₁ - a₁` at `φ ∈ (-π, 0)` and `F_κ'(cos φ)`. -/
theorem type1_secondRoot_eq_neg_mul_deriv {κ φ : ℝ} (hφ : φ ∈ Ioo (-Real.pi) 0) :
    b1Coeff κ φ - a1Coeff φ =
      -(Real.sqrt (1 - Real.cos φ ^ 2) * (1 + Real.cos φ) *
        deriv (type1EquilFn κ) (Real.cos φ)) := by
  have hφ_Ioo : φ ∈ Ioo (-Real.pi) Real.pi := ⟨hφ.1, lt_trans hφ.2 Real.pi_pos⟩
  have hsin_neg : Real.sin φ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hφ.2 hφ.1
  have hsqrt : Real.sqrt (1 - Real.cos φ ^ 2) = -Real.sin φ := by
    rw [show 1 - Real.cos φ ^ 2 = (-Real.sin φ) ^ 2 by nlinarith [Real.sin_sq_add_cos_sq φ],
      Real.sqrt_sq (by linarith)]
  have h1cos : 1 + Real.cos φ ≠ 0 := (one_add_cos_pos_of_Ioo hφ_Ioo).ne'
  have hsin3 : Real.sin φ ^ 3 = Real.sin φ * ((1 - Real.cos φ) * (1 + Real.cos φ)) := by
    have h2 : Real.sin φ ^ 2 = (1 - Real.cos φ) * (1 + Real.cos φ) := by
      nlinarith [Real.sin_sq_add_cos_sq φ]
    calc
      Real.sin φ ^ 3 = Real.sin φ * Real.sin φ ^ 2 := by ring
      _ = Real.sin φ * ((1 - Real.cos φ) * (1 + Real.cos φ)) := by rw [h2]
  rw [b1Coeff_apply, a1Coeff_apply, tan_half_eq_sin_div_one_add_cos hφ_Ioo, hsqrt,
    deriv_type1EquilFn κ h1cos, hsin3]
  field_simp [h1cos]; ring

/-- Polynomial-derivative form `b₁(κ, φ) - a₁(φ) = √(1 - u²) P₁'(u)` at a lower-semicircle type 1
equilibrium (`u = cos φ`). -/
theorem type1_secondRoot_eq_sqrt_mul_polyP1_deriv {η κ φ : ℝ}
    (heq : IsType1Equilibrium η κ φ) (hφ : φ ∈ Ioo (-Real.pi) 0) :
    b1Coeff κ φ - a1Coeff φ =
      Real.sqrt (1 - Real.cos φ ^ 2) *
        (Polynomial.derivative (polyP1 η κ)).eval (Real.cos φ) := by
  have hφ_Ioo : φ ∈ Ioo (-Real.pi) Real.pi := ⟨hφ.1, lt_trans hφ.2 Real.pi_pos⟩
  have hFn := (isType1Equilibrium_iff_type1EquilFn hφ_Ioo hφ.2.ne).mp heq
  have h1cos : 1 + Real.cos φ ≠ 0 := (one_add_cos_pos_of_Ioo hφ_Ioo).ne'
  have hpoly : (Polynomial.derivative (polyP1 η κ)).eval (Real.cos φ) =
      -(1 + Real.cos φ) * deriv (type1EquilFn κ) (Real.cos φ) := by
    have hP1 : (Polynomial.derivative (polyP1 η κ)).eval (Real.cos φ) =
        3 * κ * Real.cos φ ^ 2 - 2 * κ * Real.cos φ + (η - κ - 1) := by
      rw [polyP1_def]
      simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
        Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_X_pow,
        Polynomial.derivative_X, mul_one, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, add_zero]
      ring
    rw [hP1, ← hFn, type1EquilFn_apply, deriv_type1EquilFn κ h1cos]; field_simp [h1cos]; ring
  rw [type1_secondRoot_eq_neg_mul_deriv hφ, hpoly]; ring

/-- Delay-free asymptotic stability holds iff `φ ∈ (-π, 0)` and `F_κ'(cos φ) > 0`. -/
theorem isDelayFreeType1AsympStable_iff_lower_and_deriv_pos {η κ φ : ℝ}
    (heq : IsType1Equilibrium η κ φ) :
    IsDelayFreeType1AsympStable η κ φ ↔
      φ ∈ Ioo (-Real.pi) 0 ∧ 0 < deriv (type1EquilFn κ) (Real.cos φ) := by
  have hφ := (isType1Equilibrium_iff η κ φ).mp heq
  have hprod_pos : ∀ hlow : φ ∈ Ioo (-Real.pi) 0,
      0 < Real.sqrt (1 - Real.cos φ ^ 2) * (1 + Real.cos φ) := fun hlow ↦ by
    have hsin_neg := Real.sin_neg_of_neg_of_neg_pi_lt hlow.2 hlow.1
    have hsqrt_pos : 0 < Real.sqrt (1 - Real.cos φ ^ 2) := by
      rw [show 1 - Real.cos φ ^ 2 = Real.sin φ ^ 2 by nlinarith [Real.sin_sq_add_cos_sq φ]]
      exact Real.sqrt_pos.mpr (sq_pos_of_ne_zero hsin_neg.ne)
    exact mul_pos hsqrt_pos (one_add_cos_pos_of_Ioo hφ.1)
  rw [isDelayFreeType1AsympStable_iff]
  refine ⟨fun ⟨_, htan, hba⟩ ↦ ?_, fun ⟨hlow, hderiv⟩ ↦ ?_⟩
  · have hlow : φ ∈ Ioo (-Real.pi) 0 := ⟨hφ.1.1, by
      rcases lt_or_gt_of_ne hφ.2.1 with hneg | hpos
      · exact hneg
      · have := (s1Root_pos_of_mem_Ioo ⟨hpos, hφ.1.2⟩).1; rw [s1Root_apply] at this; linarith⟩
    have hrel := type1_secondRoot_eq_neg_mul_deriv (κ := κ) hlow
    have hp := hprod_pos hlow; exact ⟨hlow, by nlinarith⟩
  · have hs1 := (s1Root_neg_of_mem_Ioo hlow).1; rw [s1Root_apply] at hs1
    have hrel := type1_secondRoot_eq_neg_mul_deriv (κ := κ) hlow
    have hp := hprod_pos hlow; exact ⟨heq, hs1, by nlinarith⟩

/-! ### Root counting for `F_κ(u) = η` on `(-1, 1)` and Proposition 4.1 -/

private def uRootSet (η κ : ℝ) : Set ℝ :=
  {u ∈ Ioo (-1 : ℝ) 1 | type1EquilFn κ u = η}

private def uStableRootSet (η κ : ℝ) : Set ℝ :=
  {u ∈ Ioo (-1 : ℝ) 1 | type1EquilFn κ u = η ∧ 0 < deriv (type1EquilFn κ) u}

private lemma mem_Ioo_neg_one_one_of_angle {φ : ℝ} (hφ : φ ∈ Ioo (-Real.pi) Real.pi)
    (hφ0 : φ ≠ 0) : Real.cos φ ∈ Ioo (-1 : ℝ) 1 := by
  refine ⟨by linarith [one_add_cos_pos_of_Ioo hφ], ?_⟩
  rcases lt_or_gt_of_ne hφ0 with hneg | hpos
  · rw [← Real.cos_zero, ← Real.cos_neg φ]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨by linarith, by linarith [hφ.1]⟩
      (by linarith)
  · rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, hφ.2.le⟩ hpos

private lemma arccos_mem_Ioo {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    Real.arccos u ∈ Ioo 0 Real.pi :=
  ⟨Real.arccos_pos.mpr hu.2, Real.arccos_lt_pi.mpr hu.1⟩

private lemma neg_arccos_mem_Ioo {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    -Real.arccos u ∈ Ioo (-Real.pi) 0 := by
  have h := arccos_mem_Ioo hu; exact ⟨by linarith [h.2], by linarith [h.1]⟩

private lemma type1EquilibriumSet_eq_union_arccos (η κ : ℝ) :
    type1EquilibriumSet η κ =
      (Real.arccos '' uRootSet η κ) ∪ ((fun u ↦ -Real.arccos u) '' uRootSet η κ) := by
  ext φ
  simp only [mem_type1EquilibriumSet_iff, mem_union, mem_image, uRootSet, Set.mem_ofPred_eq]
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hφ := (isType1Equilibrium_iff η κ φ).mp heq
    have hFn := (isType1Equilibrium_iff_type1EquilFn hφ.1 hφ.2.1).mp heq
    have hu := mem_Ioo_neg_one_one_of_angle hφ.1 hφ.2.1
    rcases lt_or_gt_of_ne hφ.2.1 with hneg | hpos
    · exact Or.inr ⟨Real.cos φ, ⟨hu, hFn⟩, by
        rw [← Real.cos_neg φ, Real.arccos_cos (by linarith) (by linarith [hφ.1.1])]; ring⟩
    · exact Or.inl ⟨Real.cos φ, ⟨hu, hFn⟩, Real.arccos_cos hpos.le hφ.1.2.le⟩
  · rintro (⟨u, ⟨hu, hFn⟩, rfl⟩ | ⟨u, ⟨hu, hFn⟩, rfl⟩)
    · have ha := arccos_mem_Ioo hu
      rw [isType1Equilibrium_iff_type1EquilFn ⟨lt_trans (neg_lt_zero.mpr Real.pi_pos) ha.1, ha.2⟩
        ha.1.ne', Real.cos_arccos hu.1.le hu.2.le]; exact hFn
    · have ha := neg_arccos_mem_Ioo hu
      rw [isType1Equilibrium_iff_type1EquilFn ⟨ha.1, lt_trans ha.2 Real.pi_pos⟩ ha.2.ne,
        Real.cos_neg, Real.cos_arccos hu.1.le hu.2.le]; exact hFn

private lemma type1StableEquilibriumSet_eq_image (η κ : ℝ) :
    type1StableEquilibriumSet η κ = (fun u ↦ -Real.arccos u) '' uStableRootSet η κ := by
  ext φ
  simp only [mem_type1StableEquilibriumSet_iff, mem_image, uStableRootSet, Set.mem_ofPred_eq]
  refine ⟨fun hstab ↦ ?_, ?_⟩
  · obtain ⟨hlow, hderiv⟩ :=
      (isDelayFreeType1AsympStable_iff_lower_and_deriv_pos hstab.1).mp hstab
    have hφ := (isType1Equilibrium_iff η κ φ).mp hstab.1
    have hFn := (isType1Equilibrium_iff_type1EquilFn hφ.1 hφ.2.1).mp hstab.1
    exact ⟨Real.cos φ, ⟨mem_Ioo_neg_one_one_of_angle hφ.1 hφ.2.1, hFn, hderiv⟩, by
      rw [← Real.cos_neg φ, Real.arccos_cos (by linarith [hlow.2]) (by linarith [hlow.1])]; ring⟩
  · rintro ⟨u, ⟨hu, hFn, hderiv⟩, rfl⟩
    have ha := neg_arccos_mem_Ioo hu
    have heq : IsType1Equilibrium η κ (-Real.arccos u) := by
      rw [isType1Equilibrium_iff_type1EquilFn ⟨ha.1, lt_trans ha.2 Real.pi_pos⟩ ha.2.ne,
        Real.cos_neg, Real.cos_arccos hu.1.le hu.2.le]; exact hFn
    rw [isDelayFreeType1AsympStable_iff_lower_and_deriv_pos heq, Real.cos_neg,
      Real.cos_arccos hu.1.le hu.2.le]
    exact ⟨ha, hderiv⟩

private lemma injOn_arccos_Ioo : InjOn Real.arccos (Ioo (-1 : ℝ) 1) := by
  intro u hu v hv heq
  have := congrArg Real.cos heq
  rwa [Real.cos_arccos hu.1.le hu.2.le, Real.cos_arccos hv.1.le hv.2.le] at this

private lemma injOn_neg_arccos_Ioo : InjOn (fun u ↦ -Real.arccos u) (Ioo (-1 : ℝ) 1) :=
  fun _ hu _ hv heq ↦ injOn_arccos_Ioo hu hv (neg_inj.mp heq)

private lemma natCard_type1EquilibriumSet_eq_two_mul (η κ : ℝ) (hfin : (uRootSet η κ).Finite) :
    Nat.card (type1EquilibriumSet η κ) = 2 * (uRootSet η κ).ncard := by
  rw [Nat.card_coe_set_eq, type1EquilibriumSet_eq_union_arccos]
  have hdisj : Disjoint (Real.arccos '' uRootSet η κ)
      ((fun u ↦ -Real.arccos u) '' uRootSet η κ) := by
    rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hveq⟩
    linarith [(arccos_mem_Ioo hu.1).1, (neg_arccos_mem_Ioo hv.1).2]
  have hsub : uRootSet η κ ⊆ Ioo (-1 : ℝ) 1 := fun _ h ↦ h.1
  rw [Set.ncard_union_eq hdisj (hfin.image _) (hfin.image _),
    (injOn_arccos_Ioo.mono hsub).ncard_image,
    (injOn_neg_arccos_Ioo.mono hsub).ncard_image, two_mul]

private lemma natCard_type1StableEquilibriumSet_eq (η κ : ℝ) :
    Nat.card (type1StableEquilibriumSet η κ) = (uStableRootSet η κ).ncard := by
  rw [Nat.card_coe_set_eq, type1StableEquilibriumSet_eq_image]
  have hsub : uStableRootSet η κ ⊆ Ioo (-1 : ℝ) 1 := fun _ h ↦ h.1
  exact (injOn_neg_arccos_Ioo.mono hsub).ncard_image

private lemma finite_uRootSet (η κ : ℝ) : (uRootSet η κ).Finite := by
  by_cases hκ : -27 / 32 ≤ κ
  · exact Set.Subsingleton.finite fun _ hx _ hy ↦
      (strictMonoOn_type1EquilFn_of_ge hκ).injOn ⟨hx.1.1, hx.1.2.le⟩ ⟨hy.1.1, hy.1.2.le⟩
        (hx.2.trans hy.2.symm)
  · push Not at hκ
    obtain ⟨h1, h2, h3⟩ := type1EquilFn_piecewise_mono hκ
    have hcov : uRootSet η κ ⊆
        (uRootSet η κ ∩ Ioc (-1 : ℝ) (type1UpperBranchParam κ)) ∪
        (uRootSet η κ ∩ Icc (type1UpperBranchParam κ) (type1LowerBranchParam κ)) ∪
        (uRootSet η κ ∩ Icc (type1LowerBranchParam κ) 1) := fun u hu ↦ by
      by_cases hle1 : u ≤ type1UpperBranchParam κ
      · exact Or.inl (Or.inl ⟨hu, hu.1.1, hle1⟩)
      · by_cases hle2 : u ≤ type1LowerBranchParam κ
        · exact Or.inl (Or.inr ⟨hu, le_of_not_ge hle1, hle2⟩)
        · exact Or.inr ⟨hu, le_of_not_ge hle2, hu.1.2.le⟩
    have hf1 : (uRootSet η κ ∩ Ioc (-1 : ℝ) (type1UpperBranchParam κ)).Finite :=
      Set.Subsingleton.finite fun _ hx _ hy ↦ h1.injOn hx.2 hy.2 (hx.1.2.trans hy.1.2.symm)
    have hf2 : (uRootSet η κ ∩ Icc (type1UpperBranchParam κ) (type1LowerBranchParam κ)).Finite :=
      Set.Subsingleton.finite fun _ hx _ hy ↦ h2.injOn hx.2 hy.2 (hx.1.2.trans hy.1.2.symm)
    have hf3 : (uRootSet η κ ∩ Icc (type1LowerBranchParam κ) 1).Finite :=
      Set.Subsingleton.finite fun _ hx _ hy ↦ h3.injOn hx.2 hy.2 (hx.1.2.trans hy.1.2.symm)
    exact ((hf1.union hf2).union hf3).subset hcov

/-- The set of type 1 equilibria is finite for every parameter pair `(η, κ)`. -/
theorem finite_type1EquilibriumSet (η κ : ℝ) : (type1EquilibriumSet η κ).Finite := by
  rw [type1EquilibriumSet_eq_union_arccos]
  exact ((finite_uRootSet η κ).image _).union ((finite_uRootSet η κ).image _)

private lemma existsUnique_root_left {κ b η : ℝ} (hb : b ∈ Ioc (-1 : ℝ) 1)
    (hmono : StrictMonoOn (type1EquilFn κ) (Ioc (-1 : ℝ) b)) (hη : η < type1EquilFn κ b) :
    ∃! u : ℝ, u ∈ Ioo (-1 : ℝ) b ∧ type1EquilFn κ u = η := by
  obtain ⟨a, hfa, ha⟩ := (((tendsto_type1EquilFn_neg_one κ).eventually
    (eventually_lt_atBot η)).and (Ioo_mem_nhdsGT hb.1)).exists
  have hcont := (continuousOn_type1EquilFn κ).mono (t := Icc a b)
    fun _ hx ↦ ⟨lt_of_lt_of_le ha.1 hx.1, le_trans hx.2 hb.2⟩
  obtain ⟨u, huIoo, hu_eq⟩ := intermediate_value_Ioo ha.2.le hcont ⟨hfa, hη⟩
  exact ⟨u, ⟨⟨lt_trans ha.1 huIoo.1, huIoo.2⟩, hu_eq⟩, fun v ⟨hv, hv_eq⟩ ↦
    hmono.injOn ⟨hv.1, hv.2.le⟩ ⟨lt_trans ha.1 huIoo.1, huIoo.2.le⟩ (hv_eq.trans hu_eq.symm)⟩

private lemma existsUnique_root_anti {κ a b η : ℝ} (hab : a < b) (ha : -1 < a) (hb : b ≤ 1)
    (hanti : StrictAntiOn (type1EquilFn κ) (Icc a b))
    (hη1 : type1EquilFn κ b < η) (hη2 : η < type1EquilFn κ a) :
    ∃! u : ℝ, u ∈ Ioo a b ∧ type1EquilFn κ u = η := by
  have hcont := (continuousOn_type1EquilFn κ).mono (t := Icc a b)
    fun _ hx ↦ ⟨lt_of_lt_of_le ha hx.1, le_trans hx.2 hb⟩
  obtain ⟨u, huIoo, hu_eq⟩ := intermediate_value_Ioo' hab.le hcont ⟨hη1, hη2⟩
  exact ⟨u, ⟨huIoo, hu_eq⟩, fun v ⟨hv, hv_eq⟩ ↦
    hanti.injOn ⟨hv.1.le, hv.2.le⟩ ⟨huIoo.1.le, huIoo.2.le⟩ (hv_eq.trans hu_eq.symm)⟩

private lemma existsUnique_root_mono {κ a b η : ℝ} (hab : a < b) (ha : -1 < a) (hb : b ≤ 1)
    (hmono : StrictMonoOn (type1EquilFn κ) (Icc a b))
    (hη1 : type1EquilFn κ a < η) (hη2 : η < type1EquilFn κ b) :
    ∃! u : ℝ, u ∈ Ioo a b ∧ type1EquilFn κ u = η := by
  have hcont := (continuousOn_type1EquilFn κ).mono (t := Icc a b)
    fun _ hx ↦ ⟨lt_of_lt_of_le ha hx.1, le_trans hx.2 hb⟩
  obtain ⟨u, huIoo, hu_eq⟩ := intermediate_value_Ioo hab.le hcont ⟨hη1, hη2⟩
  exact ⟨u, ⟨huIoo, hu_eq⟩, fun v ⟨hv, hv_eq⟩ ↦
    hmono.injOn ⟨hv.1.le, hv.2.le⟩ ⟨huIoo.1.le, huIoo.2.le⟩ (hv_eq.trans hu_eq.symm)⟩

/-- Region 1 of Proposition 4.1: `(N₁, S₁) = (0, 0)` when `η > 0` and either `κ ≥ -1` or
`(κ < -1 ∧ η > η_+(κ))`. -/
theorem type1_delayFree_region1 {κ η : ℝ}
    (h : 0 < η ∧ (-1 ≤ κ ∨ (κ < -1 ∧ type1EtaPlus κ < η))) :
    Nat.card (type1EquilibriumSet η κ) = 0 ∧ Nat.card (type1StableEquilibriumSet η κ) = 0 := by
  have hempty : uRootSet η κ = ∅ := by
    ext u
    simp only [uRootSet, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hu hEq
    by_cases hκ : -27 / 32 ≤ κ
    · have hlt := strictMonoOn_type1EquilFn_of_ge hκ ⟨hu.1, hu.2.le⟩ ⟨by norm_num, le_rfl⟩ hu.2
      rw [type1EquilFn_one, hEq] at hlt; linarith [h.1]
    · push Not at hκ
      obtain ⟨h1, h2, h3⟩ := type1EquilFn_piecewise_mono hκ
      obtain ⟨hup, _⟩ := type1UpperBranchParam_spec hκ
      obtain ⟨hum, _⟩ := type1LowerBranchParam_spec hκ
      have hmax : type1EquilFn κ u ≤ max (type1EtaPlus κ) 0 := by
        by_cases hle1 : u ≤ type1UpperBranchParam κ
        · have := h1.monotoneOn ⟨hu.1, hle1⟩ ⟨hup.1, le_rfl⟩ hle1
          rw [type1EquilFn_upperBranchParam hκ] at this; exact le_trans this (le_max_left _ _)
        · by_cases hle2 : u ≤ type1LowerBranchParam κ
          · have := h2.antitoneOn ⟨le_rfl, (lt_trans hup.2 hum.1).le⟩
              ⟨le_of_not_ge hle1, hle2⟩ (le_of_not_ge hle1)
            rw [type1EquilFn_upperBranchParam hκ] at this; exact le_trans this (le_max_left _ _)
          · have := h3.monotoneOn ⟨le_of_not_ge hle2, hu.2.le⟩ ⟨hum.2.le, le_rfl⟩ hu.2.le
            rw [type1EquilFn_one] at this; exact le_trans this (le_max_right _ _)
      rw [hEq] at hmax
      rcases h.2 with hge | ⟨_, hηgt⟩
      · have hηp_le : type1EtaPlus κ ≤ 0 := by
          rcases hge.eq_or_lt with rfl | hgt
          · exact ((type1EtaPlus_sign hκ).2.1 rfl).le
          · exact ((type1EtaPlus_sign hκ).2.2 hgt).le
        have : max (type1EtaPlus κ) 0 = 0 := max_eq_right hηp_le; linarith [h.1]
      · linarith [max_lt hηgt h.1]
  have hstab_empty : uStableRootSet η κ = ∅ := by
    ext u; simp only [uStableRootSet, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hu hEq _; have : u ∈ uRootSet η κ := ⟨hu, hEq⟩; rw [hempty] at this; exact this
  rw [natCard_type1EquilibriumSet_eq_two_mul η κ (finite_uRootSet η κ),
    natCard_type1StableEquilibriumSet_eq, hempty, hstab_empty]; simp

/-- Region 2 of Proposition 4.1: `(N₁, S₁) = (4, 1)` when `κ < -1` and `0 < η < η_+(κ)`. -/
theorem type1_delayFree_region2 {κ η : ℝ} (hκ1 : κ < -1) (hη0 : 0 < η)
    (hηp : η < type1EtaPlus κ) :
    Nat.card (type1EquilibriumSet η κ) = 4 ∧ Nat.card (type1StableEquilibriumSet η κ) = 1 := by
  have hκ : κ < -27 / 32 := by linarith
  obtain ⟨hup, _⟩ := type1UpperBranchParam_spec hκ
  obtain ⟨hum, _⟩ := type1LowerBranchParam_spec hκ
  obtain ⟨hm1, ha2, hm3⟩ := type1EquilFn_piecewise_mono hκ
  have hηm := type1EtaMinus_neg hκ
  have hup_lt : type1UpperBranchParam κ < type1LowerBranchParam κ := lt_trans hup.2 hum.1
  obtain ⟨u₁, ⟨hu₁_mem, hu₁_eq⟩, hu₁_uniq⟩ := existsUnique_root_left (η := η)
    ⟨hup.1, by linarith [hup.2]⟩ hm1 (by rw [type1EquilFn_upperBranchParam hκ]; exact hηp)
  obtain ⟨u₂, ⟨hu₂_mem, hu₂_eq⟩, hu₂_uniq⟩ := existsUnique_root_anti (η := η) hup_lt hup.1
    hum.2.le ha2 (by rw [type1EquilFn_lowerBranchParam hκ]; linarith)
    (by rw [type1EquilFn_upperBranchParam hκ]; exact hηp)
  have hu_set : uRootSet η κ = {u₁, u₂} := by
    ext u; simp only [uRootSet, Set.mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨hu, hEq⟩ ↦ ?_, ?_⟩
    · rcases lt_trichotomy u (type1UpperBranchParam κ) with hlt1 | rfl | hgt1
      · exact Or.inl (hu₁_uniq u ⟨⟨hu.1, hlt1⟩, hEq⟩)
      · rw [type1EquilFn_upperBranchParam hκ] at hEq; linarith
      · rcases lt_trichotomy u (type1LowerBranchParam κ) with hlt2 | rfl | hgt2
        · exact Or.inr (hu₂_uniq u ⟨⟨hgt1, hlt2⟩, hEq⟩)
        · rw [type1EquilFn_lowerBranchParam hκ] at hEq; linarith
        · have hlt0 := hm3 ⟨hgt2.le, hu.2.le⟩ ⟨hum.2.le, le_rfl⟩ hu.2
          rw [type1EquilFn_one, hEq] at hlt0; linarith
    · rintro (rfl | rfl)
      · exact ⟨⟨hu₁_mem.1, by linarith [hu₁_mem.2, hup.2]⟩, hu₁_eq⟩
      · exact ⟨⟨lt_trans hup.1 hu₂_mem.1, lt_trans hu₂_mem.2 hum.2⟩, hu₂_eq⟩
  have hne : u₁ ≠ u₂ := by linarith [hu₁_mem.2, hu₂_mem.1]
  have hd1 := (deriv_type1EquilFn_sign_subintervals hκ).1 hu₁_mem
  have hd2 := (deriv_type1EquilFn_sign_subintervals hκ).2.1 hu₂_mem
  have hstab_set : uStableRootSet η κ = {u₁} := by
    ext u; simp only [uStableRootSet, Set.mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨hu, hEq, hd⟩ ↦ ?_, fun h ↦ h ▸ ⟨⟨hu₁_mem.1, by linarith [hu₁_mem.2, hup.2]⟩,
      hu₁_eq, hd1⟩⟩
    have hmem : u ∈ uRootSet η κ := ⟨hu, hEq⟩; rw [hu_set] at hmem
    rcases hmem with rfl | rfl
    · rfl
    · linarith
  rw [natCard_type1EquilibriumSet_eq_two_mul η κ (finite_uRootSet η κ),
    natCard_type1StableEquilibriumSet_eq, hu_set, hstab_set,
    Set.ncard_pair hne, Set.ncard_singleton]
  exact ⟨by norm_num, rfl⟩

/-- Region 3 of Proposition 4.1: `(N₁, S₁) = (6, 2)` when `κ < -27 / 32` and
`η_-(κ) < η < min 0 (η_+(κ))`. -/
theorem type1_delayFree_region3 {κ η : ℝ} (hκ : κ < -27 / 32)
    (hηm : type1EtaMinus κ < η) (hη_lt : η < min 0 (type1EtaPlus κ)) :
    Nat.card (type1EquilibriumSet η κ) = 6 ∧ Nat.card (type1StableEquilibriumSet η κ) = 2 := by
  have hη0 : η < 0 := lt_of_lt_of_le hη_lt (min_le_left _ _)
  have hηp : η < type1EtaPlus κ := lt_of_lt_of_le hη_lt (min_le_right _ _)
  obtain ⟨hup, _⟩ := type1UpperBranchParam_spec hκ
  obtain ⟨hum, _⟩ := type1LowerBranchParam_spec hκ
  obtain ⟨hm1, ha2, hm3⟩ := type1EquilFn_piecewise_mono hκ
  have hup_lt : type1UpperBranchParam κ < type1LowerBranchParam κ := lt_trans hup.2 hum.1
  obtain ⟨u₁, ⟨hu₁_mem, hu₁_eq⟩, hu₁_uniq⟩ := existsUnique_root_left (η := η)
    ⟨hup.1, by linarith [hup.2]⟩ hm1 (by rw [type1EquilFn_upperBranchParam hκ]; exact hηp)
  obtain ⟨u₂, ⟨hu₂_mem, hu₂_eq⟩, hu₂_uniq⟩ := existsUnique_root_anti (η := η) hup_lt hup.1
    hum.2.le ha2 (by rw [type1EquilFn_lowerBranchParam hκ]; exact hηm)
    (by rw [type1EquilFn_upperBranchParam hκ]; exact hηp)
  obtain ⟨u₃, ⟨hu₃_mem, hu₃_eq⟩, hu₃_uniq⟩ := existsUnique_root_mono (η := η) hum.2
    (by linarith [hum.1]) le_rfl hm3 (by rw [type1EquilFn_lowerBranchParam hκ]; exact hηm)
    (by rw [type1EquilFn_one]; exact hη0)
  have hu_set : uRootSet η κ = {u₁, u₂, u₃} := by
    ext u; simp only [uRootSet, Set.mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨hu, hEq⟩ ↦ ?_, ?_⟩
    · rcases lt_trichotomy u (type1UpperBranchParam κ) with hlt1 | rfl | hgt1
      · exact Or.inl (hu₁_uniq u ⟨⟨hu.1, hlt1⟩, hEq⟩)
      · rw [type1EquilFn_upperBranchParam hκ] at hEq; linarith
      · rcases lt_trichotomy u (type1LowerBranchParam κ) with hlt2 | rfl | hgt2
        · exact Or.inr (Or.inl (hu₂_uniq u ⟨⟨hgt1, hlt2⟩, hEq⟩))
        · rw [type1EquilFn_lowerBranchParam hκ] at hEq; linarith
        · exact Or.inr (Or.inr (hu₃_uniq u ⟨⟨hgt2, hu.2⟩, hEq⟩))
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨hu₁_mem.1, by linarith [hu₁_mem.2, hup.2]⟩, hu₁_eq⟩
      · exact ⟨⟨lt_trans hup.1 hu₂_mem.1, lt_trans hu₂_mem.2 hum.2⟩, hu₂_eq⟩
      · exact ⟨⟨by linarith [hum.1, hu₃_mem.1], hu₃_mem.2⟩, hu₃_eq⟩
  have h12 : u₁ ≠ u₂ := by linarith [hu₁_mem.2, hu₂_mem.1]
  have h13 : u₁ ≠ u₃ := by linarith [hu₁_mem.2, hup_lt, hu₃_mem.1]
  have h23 : u₂ ≠ u₃ := by linarith [hu₂_mem.2, hu₃_mem.1]
  have hd1 := (deriv_type1EquilFn_sign_subintervals hκ).1 hu₁_mem
  have hd2 := (deriv_type1EquilFn_sign_subintervals hκ).2.1 hu₂_mem
  have hd3 := (deriv_type1EquilFn_sign_subintervals hκ).2.2 hu₃_mem
  have hstab_set : uStableRootSet η κ = {u₁, u₃} := by
    ext u; simp only [uStableRootSet, Set.mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨hu, hEq, hd⟩ ↦ ?_, ?_⟩
    · have hmem : u ∈ uRootSet η κ := ⟨hu, hEq⟩; rw [hu_set] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact Or.inl rfl
      · linarith
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨hu₁_mem.1, by linarith [hu₁_mem.2, hup.2]⟩, hu₁_eq, hd1⟩
      · exact ⟨⟨by linarith [hum.1, hu₃_mem.1], hu₃_mem.2⟩, hu₃_eq, hd3⟩
  have hcard3 : ({u₁, u₂, u₃} : Set ℝ).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [h12, h13]), Set.ncard_pair h23]
  rw [natCard_type1EquilibriumSet_eq_two_mul η κ (finite_uRootSet η κ),
    natCard_type1StableEquilibriumSet_eq, hu_set, hstab_set, hcard3, Set.ncard_pair h13]
  exact ⟨by norm_num, rfl⟩

/-- Region 4 of Proposition 4.1: `(N₁, S₁) = (2, 1)` when `(κ, η) ∉ Γ_SN^{(1)} ∪ Σ` and
`η < 0`, with either `κ ≥ -27 / 32`, or `κ < -27 / 32` and `(η < η_-(κ) ∨ η_+(κ) < η)`. -/
theorem type1_delayFree_region4 {κ η : ℝ} (hη0 : η < 0)
    (hnot : (κ, η) ∉ type1SaddleNodeCurve)
    (hcase : -27 / 32 ≤ κ ∨ (κ < -27 / 32 ∧ (η < type1EtaMinus κ ∨ type1EtaPlus κ < η))) :
    Nat.card (type1EquilibriumSet η κ) = 2 ∧ Nat.card (type1StableEquilibriumSet η κ) = 1 := by
  have hex : ∃ u₀ ∈ Ioo (-1 : ℝ) 1, uRootSet η κ = {u₀} ∧ 0 < deriv (type1EquilFn κ) u₀ := by
    rcases hcase with hκge | ⟨hκ, hlt | hgt⟩
    · obtain ⟨u₀, ⟨hu₀_mem, hu₀_eq⟩, hu₀_uniq⟩ := existsUnique_root_left (η := η)
        ⟨by norm_num, le_rfl⟩ (strictMonoOn_type1EquilFn_of_ge hκge)
        (by rw [type1EquilFn_one]; exact hη0)
      have hd_ge : 0 ≤ deriv (type1EquilFn κ) u₀ := by
        rw [deriv_type1EquilFn_eq_mul κ hu₀_mem]
        have : 0 < 1 - u₀ := by linarith [hu₀_mem.2]
        have : 0 ≤ κ - type1SaddleNodeKappa u₀ := by
          linarith [type1SaddleNodeKappa_le_cusp hu₀_mem]
        positivity
      have hd_pos : 0 < deriv (type1EquilFn κ) u₀ := hd_ge.lt_of_ne' fun hd0 ↦ by
        have hsn := (deriv_type1EquilFn_eq_zero_and_eq_iff hu₀_mem).mp ⟨hd0, hu₀_eq⟩
        exact hnot ⟨u₀, hu₀_mem, Prod.ext hsn.1 hsn.2⟩
      refine ⟨u₀, hu₀_mem, ?_, hd_pos⟩
      ext u; simp only [uRootSet, Set.mem_ofPred_eq, mem_singleton_iff]
      exact ⟨fun h ↦ hu₀_uniq u h, fun h ↦ h ▸ ⟨hu₀_mem, hu₀_eq⟩⟩
    · obtain ⟨hup, _⟩ := type1UpperBranchParam_spec hκ
      obtain ⟨hum, _⟩ := type1LowerBranchParam_spec hκ
      obtain ⟨hm1, ha2, hm3⟩ := type1EquilFn_piecewise_mono hκ
      have hup_lt : type1UpperBranchParam κ < type1LowerBranchParam κ := lt_trans hup.2 hum.1
      have hηp_gt := lt_trans hlt (type1EtaMinus_lt_type1EtaPlus hκ)
      obtain ⟨u₀, ⟨hu₀_mem, hu₀_eq⟩, hu₀_uniq⟩ := existsUnique_root_left (η := η)
        ⟨hup.1, by linarith [hup.2]⟩ hm1 (by rw [type1EquilFn_upperBranchParam hκ]; exact hηp_gt)
      have hu₀_Ioo : u₀ ∈ Ioo (-1 : ℝ) 1 := ⟨hu₀_mem.1, by linarith [hu₀_mem.2, hup.2]⟩
      refine ⟨u₀, hu₀_Ioo, ?_, (deriv_type1EquilFn_sign_subintervals hκ).1 hu₀_mem⟩
      ext u; simp only [uRootSet, Set.mem_ofPred_eq, mem_singleton_iff]
      refine ⟨fun ⟨hu, hEq⟩ ↦ ?_, fun h ↦ h ▸ ⟨hu₀_Ioo, hu₀_eq⟩⟩
      rcases lt_trichotomy u (type1UpperBranchParam κ) with hlt1 | rfl | hgt1
      · exact hu₀_uniq u ⟨⟨hu.1, hlt1⟩, hEq⟩
      · rw [type1EquilFn_upperBranchParam hκ] at hEq; linarith
      · by_cases hle2 : u ≤ type1LowerBranchParam κ
        · have := ha2.antitoneOn ⟨hgt1.le, hle2⟩ ⟨hup_lt.le, le_rfl⟩ hle2
          rw [type1EquilFn_lowerBranchParam hκ, hEq] at this; linarith
        · have := hm3.monotoneOn ⟨le_rfl, hum.2.le⟩ ⟨le_of_not_ge hle2, hu.2.le⟩
            (le_of_not_ge hle2)
          rw [type1EquilFn_lowerBranchParam hκ, hEq] at this; linarith
    · obtain ⟨hup, _⟩ := type1UpperBranchParam_spec hκ
      obtain ⟨hum, _⟩ := type1LowerBranchParam_spec hκ
      obtain ⟨hm1, ha2, hm3⟩ := type1EquilFn_piecewise_mono hκ
      have hup_lt : type1UpperBranchParam κ < type1LowerBranchParam κ := lt_trans hup.2 hum.1
      have hηm_lt := lt_trans (type1EtaMinus_lt_type1EtaPlus hκ) hgt
      obtain ⟨u₀, ⟨hu₀_mem, hu₀_eq⟩, hu₀_uniq⟩ := existsUnique_root_mono (η := η) hum.2
        (by linarith [hum.1]) le_rfl hm3 (by rw [type1EquilFn_lowerBranchParam hκ]; exact hηm_lt)
        (by rw [type1EquilFn_one]; exact hη0)
      have hu₀_Ioo : u₀ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hum.1, hu₀_mem.1], hu₀_mem.2⟩
      refine ⟨u₀, hu₀_Ioo, ?_, (deriv_type1EquilFn_sign_subintervals hκ).2.2 hu₀_mem⟩
      ext u; simp only [uRootSet, Set.mem_ofPred_eq, mem_singleton_iff]
      refine ⟨fun ⟨hu, hEq⟩ ↦ ?_, fun h ↦ h ▸ ⟨hu₀_Ioo, hu₀_eq⟩⟩
      rcases lt_trichotomy u (type1LowerBranchParam κ) with hlt2 | rfl | hgt2
      · by_cases hle1 : u ≤ type1UpperBranchParam κ
        · have := hm1.monotoneOn ⟨hu.1, hle1⟩ ⟨hup.1, le_rfl⟩ hle1
          rw [type1EquilFn_upperBranchParam hκ, hEq] at this; linarith
        · have := ha2.antitoneOn ⟨le_rfl, hup_lt.le⟩ ⟨le_of_not_ge hle1, hlt2.le⟩
            (le_of_not_ge hle1)
          rw [type1EquilFn_upperBranchParam hκ, hEq] at this; linarith
      · rw [type1EquilFn_lowerBranchParam hκ] at hEq; linarith
      · exact hu₀_uniq u ⟨⟨hgt2, hu.2⟩, hEq⟩
  obtain ⟨u₀, hu₀_Ioo, hroot_eq, hd_pos⟩ := hex
  have hstab_eq : uStableRootSet η κ = {u₀} := by
    ext u; simp only [uStableRootSet, Set.mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨hu, hEq, _⟩ ↦ ?_, fun hu_eq ↦ ?_⟩
    · have : u ∈ uRootSet η κ := ⟨hu, hEq⟩; rwa [hroot_eq, mem_singleton_iff] at this
    · subst hu_eq
      have hmem : u ∈ uRootSet η κ := by rw [hroot_eq]; exact mem_singleton u
      exact ⟨hu₀_Ioo, hmem.2, hd_pos⟩
  rw [natCard_type1EquilibriumSet_eq_two_mul η κ (finite_uRootSet η κ),
    natCard_type1StableEquilibriumSet_eq, hroot_eq, hstab_eq, Set.ncard_singleton]
  exact ⟨by norm_num, rfl⟩

/-- Proposition 4.1 (Number and stability of type 1 equilibria when `τ = 0`):
for every `(κ, η) ∉ Γ_SN^{(1)} ∪ Σ`, the pair `(N₁, S₁)` of total type 1 equilibria and delay-free
asymptotically stable type 1 equilibria equals `(0, 0)`, `(4, 1)`, `(6, 2)`, or `(2, 1)` according
to the exact four-region partition of the `(κ, η)`-plane. -/
theorem type1_delayFree_count_and_stability {κ η : ℝ}
    (hnot : (κ, η) ∉ type1SaddleNodeCurve ∪ sigmaLine) :
    (0 < η ∧ (-1 ≤ κ ∨ (κ < -1 ∧ type1EtaPlus κ < η)) →
      (Nat.card (type1EquilibriumSet η κ), Nat.card (type1StableEquilibriumSet η κ)) = (0, 0)) ∧
    (κ < -1 ∧ 0 < η ∧ η < type1EtaPlus κ →
      (Nat.card (type1EquilibriumSet η κ), Nat.card (type1StableEquilibriumSet η κ)) = (4, 1)) ∧
    (κ < -27 / 32 ∧ type1EtaMinus κ < η ∧ η < min 0 (type1EtaPlus κ) →
      (Nat.card (type1EquilibriumSet η κ), Nat.card (type1StableEquilibriumSet η κ)) = (6, 2)) ∧
    (¬ (0 < η ∧ (-1 ≤ κ ∨ (κ < -1 ∧ type1EtaPlus κ < η))) →
      ¬ (κ < -1 ∧ 0 < η ∧ η < type1EtaPlus κ) →
      ¬ (κ < -27 / 32 ∧ type1EtaMinus κ < η ∧ η < min 0 (type1EtaPlus κ)) →
      (Nat.card (type1EquilibriumSet η κ),
        Nat.card (type1StableEquilibriumSet η κ)) = (2, 1)) := by
  have hnotSN : (κ, η) ∉ type1SaddleNodeCurve := fun h ↦ hnot (Or.inl h)
  have hηne : η ≠ 0 := fun h ↦ hnot (Or.inr h)
  refine ⟨fun h1 ↦ Prod.ext (type1_delayFree_region1 h1).1 (type1_delayFree_region1 h1).2,
    fun ⟨hκ1, hη0, hηp⟩ ↦
      Prod.ext (type1_delayFree_region2 hκ1 hη0 hηp).1 (type1_delayFree_region2 hκ1 hη0 hηp).2,
    fun ⟨hκ, hηm, hη_lt⟩ ↦
      Prod.ext (type1_delayFree_region3 hκ hηm hη_lt).1 (type1_delayFree_region3 hκ hηm hη_lt).2,
    fun hn1 hn2 hn3 ↦ ?_⟩
  have hη0 : η < 0 := by
    rcases lt_or_gt_of_ne hηne with hneg | hpos
    · exact hneg
    · exfalso
      by_cases hκge : -1 ≤ κ
      · exact hn1 ⟨hpos, Or.inl hκge⟩
      · push Not at hκge
        rcases lt_trichotomy η (type1EtaPlus κ) with hlt | heq | hgt
        · exact hn2 ⟨hκge, hpos, hlt⟩
        · exact hnotSN ((mem_type1SaddleNodeCurve_iff_branches κ η).mpr
            (Or.inr ⟨by linarith, Or.inl heq⟩))
        · exact hn1 ⟨hpos, Or.inr ⟨hκge, hgt⟩⟩
  have hcase : -27 / 32 ≤ κ ∨
      (κ < -27 / 32 ∧ (η < type1EtaMinus κ ∨ type1EtaPlus κ < η)) := by
    by_cases hκge : -27 / 32 ≤ κ
    · exact Or.inl hκge
    · push Not at hκge
      have hne_m : η ≠ type1EtaMinus κ := fun h ↦
        hnotSN ((mem_type1SaddleNodeCurve_iff_branches κ η).mpr (Or.inr ⟨hκge, Or.inr h⟩))
      have hne_p : η ≠ type1EtaPlus κ := fun h ↦
        hnotSN ((mem_type1SaddleNodeCurve_iff_branches κ η).mpr (Or.inr ⟨hκge, Or.inl h⟩))
      refine Or.inr ⟨hκge, ?_⟩
      rcases lt_or_gt_of_ne hne_m with hltm | hgtm
      · exact Or.inl hltm
      · rcases lt_or_gt_of_ne hne_p with hltp | hgtp
        · exact absurd ⟨hκge, hgtm, lt_min hη0 hltp⟩ hn3
        · exact Or.inr hgtp
  exact Prod.ext (type1_delayFree_region4 hη0 hnotSN hcase).1
    (type1_delayFree_region4 hη0 hnotSN hcase).2

/-! ### Unique delay-free stable lower-semicircle equilibrium in the fourth quadrant -/

/-- In the fourth quadrant (`κ > 0`, `η < 0`), there is a unique type 1 equilibrium angle
`φ⋆ ∈ (-π, 0)` on the lower semicircle. -/
theorem existsUnique_lowerType1Equilibrium_fourthQuadrant {η κ : ℝ}
    (hκ : 0 < κ) (hη : η < 0) :
    ∃! φ : ℝ, φ ∈ Ioo (-Real.pi) 0 ∧ IsType1Equilibrium η κ φ := by
  obtain ⟨u₀, ⟨hu₀_mem, hu₀_eq⟩, hu₀_uniq⟩ := existsUnique_root_left (η := η)
    ⟨by norm_num, le_rfl⟩ (strictMonoOn_type1EquilFn_of_ge (by linarith : -27 / 32 ≤ κ))
    (by rw [type1EquilFn_one]; exact hη)
  have hφ₀_mem := neg_arccos_mem_Ioo hu₀_mem
  have hφ₀_eq : IsType1Equilibrium η κ (-Real.arccos u₀) := by
    rw [isType1Equilibrium_iff_type1EquilFn ⟨hφ₀_mem.1, lt_trans hφ₀_mem.2 Real.pi_pos⟩
      hφ₀_mem.2.ne, Real.cos_neg, Real.cos_arccos hu₀_mem.1.le hu₀_mem.2.le]
    exact hu₀_eq
  refine ⟨-Real.arccos u₀, ⟨hφ₀_mem, hφ₀_eq⟩, fun φ ⟨hφ_mem, hφ_eq⟩ ↦ ?_⟩
  have hφ_Ioo : φ ∈ Ioo (-Real.pi) Real.pi := ⟨hφ_mem.1, lt_trans hφ_mem.2 Real.pi_pos⟩
  have hcos_eq : Real.cos φ = u₀ := hu₀_uniq (Real.cos φ)
    ⟨mem_Ioo_neg_one_one_of_angle hφ_Ioo hφ_mem.2.ne,
      (isType1Equilibrium_iff_type1EquilFn hφ_Ioo hφ_mem.2.ne).mp hφ_eq⟩
  have harc : Real.arccos u₀ = -φ := by
    rw [← hcos_eq, ← Real.cos_neg φ, Real.arccos_cos (by linarith [hφ_mem.2])
      (by linarith [hφ_mem.1])]
  linarith

/-- The unique lower-semicircle type 1 equilibrium angle `φ⋆ ∈ (-π, 0)` in the fourth quadrant
`κ > 0, η < 0` (set to `-π / 2` outside the fourth quadrant). -/
noncomputable def lowerType1Equil (η κ : ℝ) : ℝ :=
  if h : 0 < κ ∧ η < 0 then
    (existsUnique_lowerType1Equilibrium_fourthQuadrant h.1 h.2).choose
  else -Real.pi / 2

lemma lowerType1Equil_def :
    lowerType1Equil = fun η κ ↦
      if h : 0 < κ ∧ η < 0 then
        (existsUnique_lowerType1Equilibrium_fourthQuadrant h.1 h.2).choose
      else -Real.pi / 2 := by rfl

/-- Specification of `lowerType1Equil η κ` in the fourth quadrant `κ > 0, η < 0`. -/
theorem lowerType1Equil_spec {η κ : ℝ} (hκ : 0 < κ) (hη : η < 0) :
    lowerType1Equil η κ ∈ Ioo (-Real.pi) 0 ∧
      IsType1Equilibrium η κ (lowerType1Equil η κ) ∧
      IsDelayFreeType1AsympStable η κ (lowerType1Equil η κ) ∧
      0 < a1Coeff (lowerType1Equil η κ) ∧
      b1Coeff κ (lowerType1Equil η κ) < 0 ∧
      b1Coeff κ (lowerType1Equil η κ) < a1Coeff (lowerType1Equil η κ) := by
  have hspec : lowerType1Equil η κ ∈ Ioo (-Real.pi) 0 ∧
      IsType1Equilibrium η κ (lowerType1Equil η κ) := by
    dsimp only [lowerType1Equil]; split_ifs with h
    · exact (existsUnique_lowerType1Equilibrium_fourthQuadrant h.1 h.2).choose_spec.1
    · exact absurd ⟨hκ, hη⟩ h
  have hlow := hspec.1
  have heq := hspec.2
  have hs1 := s1Root_neg_of_mem_Ioo hlow
  have hsin_neg := Real.sin_neg_of_neg_of_neg_pi_lt hlow.2 hlow.1
  have hb1_neg : b1Coeff κ (lowerType1Equil η κ) < 0 := by
    rw [b1Coeff_apply]
    have hsin3 : Real.sin (lowerType1Equil η κ) ^ 3 < 0 := by
      rw [show Real.sin (lowerType1Equil η κ) ^ 3 =
        Real.sin (lowerType1Equil η κ) * Real.sin (lowerType1Equil η κ) ^ 2 by ring]
      exact mul_neg_of_neg_of_pos hsin_neg (sq_pos_of_ne_zero hsin_neg.ne)
    nlinarith
  have hba : b1Coeff κ (lowerType1Equil η κ) < a1Coeff (lowerType1Equil η κ) := by
    linarith [hs1.2]
  have htan : 2 * Real.tan (lowerType1Equil η κ / 2) < 0 := by
    have h1 := hs1.1; rwa [s1Root_apply] at h1
  exact ⟨hlow, heq, (isDelayFreeType1AsympStable_iff _ _ _).mpr ⟨heq, htan, hba⟩,
    hs1.2, hb1_neg, hba⟩

/-- Uniqueness of `lowerType1Equil η κ` in the fourth quadrant `κ > 0, η < 0`. -/
theorem lowerType1Equil_unique {η κ φ : ℝ} (hκ : 0 < κ) (hη : η < 0)
    (hφ : φ ∈ Ioo (-Real.pi) 0) (heq : IsType1Equilibrium η κ φ) :
    φ = lowerType1Equil η κ := by
  dsimp only [lowerType1Equil]; split_ifs with h
  · exact (existsUnique_lowerType1Equilibrium_fourthQuadrant h.1 h.2).choose_spec.2 φ ⟨hφ, heq⟩
  · exact absurd ⟨hκ, hη⟩ h

end Papers.arxiv_2607_17645
