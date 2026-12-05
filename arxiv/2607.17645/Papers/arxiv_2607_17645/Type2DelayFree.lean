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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2607_17645.Linearization

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Delay-Free Classification of Type 2 Equilibria

This module formalizes the delay-free analysis and complete classification of type 2 equilibria
(real equilibria `z⋆ ∈ (-1, 1)`) for the reduced macroscopic theta-neuron network. It establishes
the calculus and boundary asymptotics of `F_κ^{(2)}`, the parametric saddle-node bifurcation curve
`Γ_SN^{(2)}` and its smooth negative graph `η = η_SN^{(2)}(κ)` for `κ > 0`, the delay-free
characteristic equation `s² - (1 - z⋆²) F_κ'(z⋆) = 0` with center/saddle spectral
characterizations, the exact region-by-region equilibrium count `N₂ ∈ {0, 1, 2}`, and named
selectors `type2CenterEquil` (`z_c⋆`) and `type2SaddleEquil` (`z_s⋆`). All proofs hold under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_17645.type2EquilFnDeriv`,
  `Papers.arxiv_2607_17645.hasDerivAt_type2EquilFn`,
  `Papers.arxiv_2607_17645.tendsto_type2EquilFn_neg_one`,
  `Papers.arxiv_2607_17645.tendsto_type2EquilFn_one`: derivative and boundary limits of
  `type2EquilFn κ` on `(-1, 1)`.
* `Papers.arxiv_2607_17645.type2SaddleNodeKappa`,
  `Papers.arxiv_2607_17645.type2SaddleNodeEta`,
  `Papers.arxiv_2607_17645.type2SaddleNodeCurve`,
  `Papers.arxiv_2607_17645.type2SaddleNodeParam`,
  `Papers.arxiv_2607_17645.type2SaddleNodeEtaFn`,
  `Papers.arxiv_2607_17645.contDiffOn_type2SaddleNodeEtaFn`: parametric saddle-node curve
  `Γ_SN^{(2)}`, bijectivity of `κ(u)`, and smooth negative graph `η = η_SN^{(2)}(κ)` on `(0, ∞)`.
* `Papers.arxiv_2607_17645.IsDelayFreeType2Center`,
  `Papers.arxiv_2607_17645.IsDelayFreeType2Saddle`,
  `Papers.arxiv_2607_17645.cartesianCharDet_type2_delayFree`,
  `Papers.arxiv_2607_17645.isDelayFreeType2Center_charRoots_iff`,
  `Papers.arxiv_2607_17645.isDelayFreeType2Saddle_charRoots_iff`,
  `Papers.arxiv_2607_17645.not_isSpectrallyAsympStable_type2_delayFree`: delay-free
  characteristic factorization and spectral classification.
* `Papers.arxiv_2607_17645.type2EquilibriumSet`,
  `Papers.arxiv_2607_17645.finite_type2EquilibriumSet`,
  `Papers.arxiv_2607_17645.type2_delayFree_count`,
  `Papers.arxiv_2607_17645.existsUnique_type2_of_eta_pos`,
  `Papers.arxiv_2607_17645.type2_delayFree_two_equilibria`,
  `Papers.arxiv_2607_17645.type2CenterEquil`,
  `Papers.arxiv_2607_17645.type2SaddleEquil`: complete count and center/saddle classification.

## Source correspondence

* `article_theta.tex` (`arXiv:2607.17645`):
  Section 5.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_17645

open Filter MeasureTheory Set Topology
open scoped Complex

/-! ### Private calculus helpers -/

private lemma hasDerivAt_one_sub (u : ℝ) : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
  simpa using (hasDerivAt_id u).const_sub (1 : ℝ)

private lemma hasDerivAt_one_add (u : ℝ) : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 u := by
  simpa using (hasDerivAt_id u).const_add (1 : ℝ)

private lemma hasDerivAt_two_sub (u : ℝ) : HasDerivAt (fun x : ℝ ↦ 2 - x) (-1) u := by
  simpa using (hasDerivAt_id u).const_sub (2 : ℝ)

/-! ### Derivative and boundary asymptotics of `type2EquilFn` on `(-1, 1)` -/

/-- Derivative formula `F_κ'(z) = κ (2 - z) - 4 (1 - z) / (1 + z)³` of `type2EquilFn κ`. -/
noncomputable def type2EquilFnDeriv (κ z : ℝ) : ℝ :=
  κ * (2 - z) - 4 * (1 - z) / (1 + z) ^ 3

lemma type2EquilFnDeriv_def (κ : ℝ) :
    type2EquilFnDeriv κ = fun z ↦ κ * (2 - z) - 4 * (1 - z) / (1 + z) ^ 3 := by
  rfl

@[simp]
lemma type2EquilFnDeriv_apply (κ z : ℝ) :
    type2EquilFnDeriv κ z = κ * (2 - z) - 4 * (1 - z) / (1 + z) ^ 3 := by
  rfl

/-- Derivative of `type2EquilFn κ` at any `z ≠ -1`. -/
theorem hasDerivAt_type2EquilFn_of_ne (κ : ℝ) {z : ℝ} (hz : 1 + z ≠ 0) :
    HasDerivAt (type2EquilFn κ) (type2EquilFnDeriv κ z) z := by
  rw [type2EquilFn_def, type2EquilFnDeriv_apply]
  have hfrac : HasDerivAt (fun x : ℝ ↦ (1 - x) / (1 + x)) (-2 / (1 + z) ^ 2) z := by
    convert (hasDerivAt_one_sub z).div (hasDerivAt_one_add z) hz using 1
    field_simp [hz]
    ring
  have hsq : HasDerivAt (fun x : ℝ ↦ ((1 - x) / (1 + x)) ^ 2)
      (-4 * (1 - z) / (1 + z) ^ 3) z := by
    refine (hfrac.fun_pow 2).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [hz]
    ring
  have hI : HasDerivAt (fun x : ℝ ↦ 3 / 2 - 2 * x + x ^ 2 / 2) (-(2 - z)) z := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 3 / 2 - 2 * x) (-2) z := by
      have h2x : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 z := by
        simpa using (hasDerivAt_id z).const_mul (2 : ℝ)
      exact ((hasDerivAt_const z (3 / 2 : ℝ)).fun_sub h2x).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) z z := by
      convert (hasDerivAt_pow 2 z).div_const (2 : ℝ) using 1
      ring
    exact (h1.fun_add h2).congr_deriv (by ring)
  convert hsq.sub (hI.const_mul κ) using 1
  ring

/-- Derivative of `type2EquilFn κ` at any `z ∈ (-1, 1)`. -/
theorem hasDerivAt_type2EquilFn (κ : ℝ) {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (type2EquilFn κ) (type2EquilFnDeriv κ z) z :=
  hasDerivAt_type2EquilFn_of_ne κ (by linarith [hz.1])

/-- Value `deriv (type2EquilFn κ) z = type2EquilFnDeriv κ z` for `z ∈ (-1, 1)`. -/
theorem deriv_type2EquilFn (κ : ℝ) {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    deriv (type2EquilFn κ) z = type2EquilFnDeriv κ z :=
  (hasDerivAt_type2EquilFn κ hz).deriv

/-- Value `type2EquilFn κ 1 = 0`. -/
theorem type2EquilFn_one (κ : ℝ) : type2EquilFn κ 1 = 0 := by
  rw [type2EquilFn_apply]
  ring

private lemma continuousOn_type2EquilFn (κ : ℝ) :
    ContinuousOn (type2EquilFn κ) (Ioc (-1 : ℝ) 1) :=
  fun _ hz ↦
    (hasDerivAt_type2EquilFn_of_ne κ (by linarith [hz.1])).continuousAt.continuousWithinAt

/-- Right-hand boundary limit `lim_{z → -1⁺} F_κ^{(2)}(z) = +∞`. -/
theorem tendsto_type2EquilFn_neg_one (κ : ℝ) :
    Tendsto (type2EquilFn κ) (𝓝[>] (-1 : ℝ)) atTop := by
  rw [tendsto_atTop]
  intro M
  let C : ℝ := max (M + 4 * |κ|) 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δ : ℝ := min (1 / 2) (1 / Real.sqrt C)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT (by linarith : (-1 : ℝ) < -1 + δ)] with z hz
  rw [type2EquilFn_apply]
  have h1z : 0 < 1 + z := by linarith [hz.1]
  have h1z_lt : 1 + z < δ := by linarith [hz.2]
  have h1z_half : 1 + z < 1 / 2 := lt_of_lt_of_le h1z_lt (min_le_left _ _)
  have h1mz : 1 ≤ 1 - z := by linarith [h1z_half]
  have hI_nonneg : 0 ≤ 3 / 2 - 2 * z + z ^ 2 / 2 := by
    have : 3 / 2 - 2 * z + z ^ 2 / 2 = (z - 1) ^ 2 / 2 + (1 - z) := by ring
    nlinarith [sq_nonneg (z - 1)]
  have hI_le : 3 / 2 - 2 * z + z ^ 2 / 2 ≤ 4 := by nlinarith [hz.1, h1z_half]
  have hκ_le : κ * (3 / 2 - 2 * z + z ^ 2 / 2) ≤ 4 * |κ| := by
    calc
      κ * (3 / 2 - 2 * z + z ^ 2 / 2) ≤ |κ| * (3 / 2 - 2 * z + z ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right (le_abs_self κ) hI_nonneg
      _ ≤ |κ| * 4 := mul_le_mul_of_nonneg_left hI_le (abs_nonneg κ)
      _ = 4 * |κ| := by ring
  have hsq_pos : 0 < (1 + z) ^ 2 := by positivity
  have hprod : Real.sqrt C * (1 + z) ≤ 1 := by
    have hle : 1 + z ≤ 1 / Real.sqrt C := le_trans h1z_lt.le (min_le_right _ _)
    have hsqrt_pos : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
    exact (le_div_iff₀' hsqrt_pos).mp (by simpa [one_div] using hle)
  have hC_mul : C * (1 + z) ^ 2 ≤ 1 := by
    have hsq1 : (Real.sqrt C * (1 + z)) ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (by positivity) hprod 2
    rw [mul_pow, Real.sq_sqrt hC.le, one_pow] at hsq1
    exact hsq1
  have hfrac : C ≤ ((1 - z) / (1 + z)) ^ 2 := by
    rw [div_pow, le_div_iff₀ hsq_pos]
    have hnum : (1 : ℝ) ≤ (1 - z) ^ 2 := by nlinarith
    linarith
  have hM : M + 4 * |κ| ≤ C := le_max_left _ _
  linarith

/-- Left-hand boundary limit `lim_{z → 1⁻} F_κ^{(2)}(z) = 0`. -/
theorem tendsto_type2EquilFn_one (κ : ℝ) :
    Tendsto (type2EquilFn κ) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hcont : ContinuousAt (type2EquilFn κ) 1 :=
    (hasDerivAt_type2EquilFn_of_ne κ (by norm_num)).continuousAt
  rw [← type2EquilFn_one κ]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-! ### Saddle-node bifurcation curve `Γ_SN^{(2)}` and smooth graph `η = η_SN^{(2)}(κ)` -/

/-- Parametric `κ`-coordinate of the type 2 saddle-node curve `Γ_SN^{(2)}`:
`κ(u) = 4 (1 - u) / ((1 + u)³ (2 - u))` for `u ∈ (-1, 1)`. -/
noncomputable def type2SaddleNodeKappa (u : ℝ) : ℝ :=
  4 * (1 - u) / ((1 + u) ^ 3 * (2 - u))

lemma type2SaddleNodeKappa_def :
    type2SaddleNodeKappa = fun u ↦ 4 * (1 - u) / ((1 + u) ^ 3 * (2 - u)) := by
  rfl

@[simp]
lemma type2SaddleNodeKappa_apply (u : ℝ) :
    type2SaddleNodeKappa u = 4 * (1 - u) / ((1 + u) ^ 3 * (2 - u)) := by
  rfl

/-- Parametric `η`-coordinate of the type 2 saddle-node curve `Γ_SN^{(2)}`:
`η(u) = -(1 - u)² (u² - 3 u + 4) / ((1 + u)³ (2 - u))` for `u ∈ (-1, 1)`. -/
noncomputable def type2SaddleNodeEta (u : ℝ) : ℝ :=
  -(1 - u) ^ 2 * (u ^ 2 - 3 * u + 4) / ((1 + u) ^ 3 * (2 - u))

lemma type2SaddleNodeEta_def :
    type2SaddleNodeEta =
      fun u ↦ -(1 - u) ^ 2 * (u ^ 2 - 3 * u + 4) / ((1 + u) ^ 3 * (2 - u)) := by
  rfl

@[simp]
lemma type2SaddleNodeEta_apply (u : ℝ) :
    type2SaddleNodeEta u = -(1 - u) ^ 2 * (u ^ 2 - 3 * u + 4) / ((1 + u) ^ 3 * (2 - u)) := by
  rfl

/-- The type 2 saddle-node bifurcation curve `Γ_SN^{(2)} ⊆ ℝ × ℝ` in the `(κ, η)`-plane. -/
def type2SaddleNodeCurve : Set (ℝ × ℝ) :=
  {p | ∃ u ∈ Ioo (-1 : ℝ) 1, p = (type2SaddleNodeKappa u, type2SaddleNodeEta u)}

lemma type2SaddleNodeCurve_def :
    type2SaddleNodeCurve =
      {p | ∃ u ∈ Ioo (-1 : ℝ) 1, p = (type2SaddleNodeKappa u, type2SaddleNodeEta u)} := by
  rfl

@[simp]
lemma mem_type2SaddleNodeCurve_iff (p : ℝ × ℝ) :
    p ∈ type2SaddleNodeCurve ↔
      ∃ u ∈ Ioo (-1 : ℝ) 1, p = (type2SaddleNodeKappa u, type2SaddleNodeEta u) := by
  rfl

/-- Factored form `F_κ'(u) = (2 - u) (κ - type2SaddleNodeKappa u)` for `u ∈ (-1, 1)`. -/
theorem type2EquilFnDeriv_eq_mul (κ : ℝ) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    type2EquilFnDeriv κ u = (2 - u) * (κ - type2SaddleNodeKappa u) := by
  have h1u : 1 + u ≠ 0 := by linarith [hu.1]
  have h2u : 2 - u ≠ 0 := by linarith [hu.2]
  rw [type2EquilFnDeriv_apply, type2SaddleNodeKappa_apply]
  field_simp [h1u, h2u]

/-- Along `Γ_SN^{(2)}`, evaluating `type2EquilFn` at `κ = type2SaddleNodeKappa u` yields
`type2SaddleNodeEta u`. -/
theorem type2EquilFn_type2SaddleNodeKappa {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    type2EquilFn (type2SaddleNodeKappa u) u = type2SaddleNodeEta u := by
  have h1u : 1 + u ≠ 0 := by linarith [hu.1]
  have h2u : 2 - u ≠ 0 := by linarith [hu.2]
  rw [type2EquilFn_apply, type2SaddleNodeKappa_apply, type2SaddleNodeEta_apply]
  field_simp [h1u, h2u]
  ring

/-- Double-root characterization of `Γ_SN^{(2)}` on `(-1, 1)`:
`F_κ^{(2)}(u) = η ∧ F_κ^{(2)}'(u) = 0` holds iff `κ = κ(u)` and `η = η(u)`. -/
theorem type2EquilFn_doubleRoot_iff {κ η u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    type2EquilFn κ u = η ∧ type2EquilFnDeriv κ u = 0 ↔
      κ = type2SaddleNodeKappa u ∧ η = type2SaddleNodeEta u := by
  have h2u : 2 - u ≠ 0 := by linarith [hu.2]
  rw [type2EquilFnDeriv_eq_mul κ hu]
  constructor
  · rintro ⟨hval, hd⟩
    have hκ : κ = type2SaddleNodeKappa u :=
      sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left h2u)
    exact ⟨hκ, by rw [← hval, hκ, type2EquilFn_type2SaddleNodeKappa hu]⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨type2EquilFn_type2SaddleNodeKappa hu, by ring⟩

/-- Positivity `0 < type2SaddleNodeKappa u` on `(-1, 1)`. -/
theorem type2SaddleNodeKappa_pos {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    0 < type2SaddleNodeKappa u := by
  rw [type2SaddleNodeKappa_apply]
  have h1 : 0 < 1 - u := by linarith [hu.2]
  have h2 : 0 < 1 + u := by linarith [hu.1]
  have h3 : 0 < 2 - u := by linarith [hu.2]
  positivity

/-- Negativity `type2SaddleNodeEta u < 0` on `(-1, 1)`. -/
theorem type2SaddleNodeEta_neg {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    type2SaddleNodeEta u < 0 := by
  rw [type2SaddleNodeEta_apply]
  have h1 : 0 < (1 - u) ^ 2 := sq_pos_of_pos (by linarith [hu.2])
  have hq : 0 < u ^ 2 - 3 * u + 4 := by
    have : u ^ 2 - 3 * u + 4 = (u - 3 / 2) ^ 2 + 7 / 4 := by ring
    nlinarith [sq_nonneg (u - 3 / 2)]
  have hden : 0 < (1 + u) ^ 3 * (2 - u) := by
    have ha : 0 < 1 + u := by linarith [hu.1]
    have hb : 0 < 2 - u := by linarith [hu.2]
    positivity
  exact div_neg_of_neg_of_pos (by nlinarith) hden

/-- Derivative of `type2SaddleNodeKappa` at any `u ∈ (-1, 1)`:
`K'(u) = -4 (3 u² - 8 u + 7) / ((1 + u)⁴ (2 - u)²)`. -/
theorem hasDerivAt_type2SaddleNodeKappa {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt type2SaddleNodeKappa
      (-4 * (3 * u ^ 2 - 8 * u + 7) / ((1 + u) ^ 4 * (2 - u) ^ 2)) u := by
  have h1u : 1 + u ≠ 0 := by linarith [hu.1]
  have h2u : 2 - u ≠ 0 := by linarith [hu.2]
  have hden_ne : (1 + u) ^ 3 * (2 - u) ≠ 0 := mul_ne_zero (pow_ne_zero 3 h1u) h2u
  rw [type2SaddleNodeKappa_def]
  have hnum : HasDerivAt (fun x : ℝ ↦ 4 * (1 - x)) (-4) u := by
    simpa using (hasDerivAt_one_sub u).const_mul (4 : ℝ)
  have hden : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ 3 * (2 - x))
      (3 * (1 + u) ^ 2 * (2 - u) - (1 + u) ^ 3) u := by
    have hp : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ 3) (3 * (1 + u) ^ 2) u := by
      simpa using (hasDerivAt_one_add u).fun_pow 3
    exact (hp.fun_mul (hasDerivAt_two_sub u)).congr_deriv (by ring)
  refine (hnum.fun_div hden hden_ne).congr_deriv ?_
  field_simp [h1u, h2u]
  ring

/-- The derivative `deriv type2SaddleNodeKappa u` is strictly negative on `(-1, 1)`. -/
theorem deriv_type2SaddleNodeKappa_neg {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    deriv type2SaddleNodeKappa u < 0 := by
  rw [(hasDerivAt_type2SaddleNodeKappa hu).deriv]
  have hq : 0 < 3 * u ^ 2 - 8 * u + 7 := by
    have : 3 * u ^ 2 - 8 * u + 7 = 3 * (u - 4 / 3) ^ 2 + 5 / 3 := by ring
    nlinarith [sq_nonneg (u - 4 / 3)]
  have hden : 0 < (1 + u) ^ 4 * (2 - u) ^ 2 := by
    have ha : 0 < 1 + u := by linarith [hu.1]
    have hb : 0 < 2 - u := by linarith [hu.2]
    positivity
  exact div_neg_of_neg_of_pos (by nlinarith) hden

private lemma continuousOn_type2SaddleNodeKappa :
    ContinuousOn type2SaddleNodeKappa (Ioo (-1 : ℝ) 1) :=
  fun _ hu ↦ (hasDerivAt_type2SaddleNodeKappa hu).continuousAt.continuousWithinAt

/-- `type2SaddleNodeKappa` is strictly decreasing on `(-1, 1)`. -/
theorem strictAntiOn_type2SaddleNodeKappa :
    StrictAntiOn type2SaddleNodeKappa (Ioo (-1 : ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo (-1 : ℝ) 1) continuousOn_type2SaddleNodeKappa ?_
  intro u hu
  rw [interior_Ioo] at hu
  exact deriv_type2SaddleNodeKappa_neg hu

/-- Boundary limit `lim_{u → -1⁺} K(u) = +∞`. -/
theorem tendsto_type2SaddleNodeKappa_neg_one :
    Tendsto type2SaddleNodeKappa (𝓝[>] (-1 : ℝ)) atTop := by
  rw [tendsto_atTop]
  intro M
  let C : ℝ := max M 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δ : ℝ := min (1 / 2) (1 / C)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT (by linarith : (-1 : ℝ) < -1 + δ)] with u hu
  rw [type2SaddleNodeKappa_apply]
  have h1u : 0 < 1 + u := by linarith [hu.1]
  have h1u_lt : 1 + u < δ := by linarith [hu.2]
  have h1u_half : 1 + u < 1 / 2 := lt_of_lt_of_le h1u_lt (min_le_left _ _)
  have h1mu : 3 / 2 < 1 - u := by linarith [h1u_half]
  have h2mu_pos : 0 < 2 - u := by linarith [h1u_half]
  have h2mu_le : 2 - u < 3 := by linarith [hu.1]
  have hden_pos : 0 < (1 + u) ^ 3 * (2 - u) := by positivity
  have h1u_pow : (1 + u) ^ 3 ≤ 1 + u := by
    have hsq : (1 + u) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hden_le : (1 + u) ^ 3 * (2 - u) ≤ 3 * δ := by nlinarith
  have hC_prod : C * ((1 + u) ^ 3 * (2 - u)) ≤ 3 := by
    have hδC : δ ≤ 1 / C := min_le_right _ _
    have hCδ : C * δ ≤ 1 := (le_div_iff₀' hC).mp (by simpa [one_div] using hδC)
    nlinarith
  rw [le_div_iff₀ hden_pos]
  have hMC : M ≤ C := le_max_left _ _
  nlinarith

/-- Boundary limit `lim_{u → 1⁻} K(u) = 0`. -/
theorem tendsto_type2SaddleNodeKappa_one :
    Tendsto type2SaddleNodeKappa (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hcont : ContinuousAt type2SaddleNodeKappa 1 := by
    rw [type2SaddleNodeKappa_def]
    fun_prop (disch := norm_num)
  have hval : type2SaddleNodeKappa 1 = 0 := by simp [type2SaddleNodeKappa_apply]
  rw [← hval]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- `type2SaddleNodeKappa` maps `(-1, 1)` bijectively onto `(0, ∞)`. -/
theorem bijOn_type2SaddleNodeKappa :
    BijOn type2SaddleNodeKappa (Ioo (-1 : ℝ) 1) (Ioi (0 : ℝ)) := by
  refine ⟨fun _ hu ↦ type2SaddleNodeKappa_pos hu, strictAntiOn_type2SaddleNodeKappa.injOn, ?_⟩
  intro κ hκ
  have hev_l := (tendsto_type2SaddleNodeKappa_neg_one.eventually (eventually_gt_atTop κ)).and
    (Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 0))
  obtain ⟨a, hfa, ha⟩ := hev_l.exists
  have hev_r := (tendsto_type2SaddleNodeKappa_one.eventually (Iio_mem_nhds hκ)).and
    (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1))
  obtain ⟨b, hfb, hb⟩ := hev_r.exists
  have hab : a < b := lt_trans ha.2 hb.1
  have hcont : ContinuousOn type2SaddleNodeKappa (Icc a b) :=
    continuousOn_type2SaddleNodeKappa.mono fun _ hx ↦
      ⟨lt_of_lt_of_le ha.1 hx.1, lt_of_le_of_lt hx.2 hb.2⟩
  obtain ⟨u, huIoo, hu_eq⟩ := intermediate_value_Ioo' hab.le hcont ⟨hfb, hfa⟩
  exact ⟨u, ⟨lt_trans ha.1 huIoo.1, lt_trans huIoo.2 hb.2⟩, hu_eq⟩

/-- For every `κ > 0`, there is a unique `u ∈ (-1, 1)` with `type2SaddleNodeKappa u = κ`. -/
theorem existsUnique_type2SaddleNodeParam {κ : ℝ} (hκ : 0 < κ) :
    ∃! u : ℝ, u ∈ Ioo (-1 : ℝ) 1 ∧ type2SaddleNodeKappa u = κ := by
  obtain ⟨u, hu, hu_eq⟩ := bijOn_type2SaddleNodeKappa.surjOn hκ
  exact ⟨u, ⟨hu, hu_eq⟩, fun v ⟨hv, hv_eq⟩ ↦
    bijOn_type2SaddleNodeKappa.injOn hv hu (hv_eq.trans hu_eq.symm)⟩

/-- Inverse saddle-node parameter `u_min(κ) ∈ (-1, 1)` for `κ > 0` (set to `0` for `κ ≤ 0`). -/
noncomputable def type2SaddleNodeParam (κ : ℝ) : ℝ :=
  if hκ : 0 < κ then (existsUnique_type2SaddleNodeParam hκ).choose else 0

lemma type2SaddleNodeParam_def :
    type2SaddleNodeParam =
      fun κ ↦ if hκ : 0 < κ then (existsUnique_type2SaddleNodeParam hκ).choose else 0 := by
  rfl

/-- Smooth negative saddle-node graph `η_SN^{(2)}(κ) = η(u_min(κ))` for `κ > 0`. -/
noncomputable def type2SaddleNodeEtaFn (κ : ℝ) : ℝ :=
  type2SaddleNodeEta (type2SaddleNodeParam κ)

lemma type2SaddleNodeEtaFn_def :
    type2SaddleNodeEtaFn = fun κ ↦ type2SaddleNodeEta (type2SaddleNodeParam κ) := by
  rfl

@[simp]
lemma type2SaddleNodeEtaFn_apply (κ : ℝ) :
    type2SaddleNodeEtaFn κ = type2SaddleNodeEta (type2SaddleNodeParam κ) := by
  rfl

/-- Specification of `type2SaddleNodeParam κ` for `κ > 0`. -/
theorem type2SaddleNodeParam_spec {κ : ℝ} (hκ : 0 < κ) :
    type2SaddleNodeParam κ ∈ Ioo (-1 : ℝ) 1 ∧
      type2SaddleNodeKappa (type2SaddleNodeParam κ) = κ := by
  have heq : type2SaddleNodeParam κ = (existsUnique_type2SaddleNodeParam hκ).choose := by
    simp only [type2SaddleNodeParam, hκ, ↓reduceDIte]
  rw [heq]
  exact (existsUnique_type2SaddleNodeParam hκ).choose_spec.1

/-- Uniqueness of `type2SaddleNodeParam κ` for `κ > 0`. -/
theorem type2SaddleNodeParam_unique {κ u : ℝ} (hκ : 0 < κ)
    (hu : u ∈ Ioo (-1 : ℝ) 1) (hEq : type2SaddleNodeKappa u = κ) :
    u = type2SaddleNodeParam κ := by
  have heq : type2SaddleNodeParam κ = (existsUnique_type2SaddleNodeParam hκ).choose := by
    simp only [type2SaddleNodeParam, hκ, ↓reduceDIte]
  rw [heq]
  exact (existsUnique_type2SaddleNodeParam hκ).choose_spec.2 u ⟨hu, hEq⟩

/-- Left inverse identity `type2SaddleNodeParam (type2SaddleNodeKappa u) = u` on `(-1, 1)`. -/
theorem type2SaddleNodeParam_comp_kappa {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    type2SaddleNodeParam (type2SaddleNodeKappa u) = u :=
  (type2SaddleNodeParam_unique (type2SaddleNodeKappa_pos hu) hu rfl).symm

/-- Negativity `η_SN^{(2)}(κ) < 0` for all `κ > 0`. -/
theorem type2SaddleNodeEtaFn_neg {κ : ℝ} (hκ : 0 < κ) : type2SaddleNodeEtaFn κ < 0 := by
  rw [type2SaddleNodeEtaFn_apply]
  exact type2SaddleNodeEta_neg (type2SaddleNodeParam_spec hκ).1

/-- Smoothness (`C^∞`) of `type2SaddleNodeParam` on `(0, ∞)`. -/
theorem contDiffOn_type2SaddleNodeParam :
    ContDiffOn ℝ (⊤ : ℕ∞) type2SaddleNodeParam (Ioi (0 : ℝ)) := by
  intro κ hκ
  obtain ⟨hu, hκu⟩ := type2SaddleNodeParam_spec hκ
  set u := type2SaddleNodeParam κ
  have h1u : 1 + u ≠ 0 := by linarith [hu.1]
  have h2u : 2 - u ≠ 0 := by linarith [hu.2]
  have hK_cd : ContDiffAt ℝ (⊤ : ℕ∞) type2SaddleNodeKappa u := by
    rw [type2SaddleNodeKappa_def]
    have hnum : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ 4 * (1 - x)) u :=
      contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id)
    have hden : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ (1 + x) ^ 3 * (2 - x)) u :=
      ((contDiffAt_const.add contDiffAt_id).pow 3).mul (contDiffAt_const.sub contDiffAt_id)
    exact hnum.div hden (mul_ne_zero (pow_ne_zero 3 h1u) h2u)
  have hderiv := hasDerivAt_type2SaddleNodeKappa hu
  have hd_ne : -4 * (3 * u ^ 2 - 8 * u + 7) / ((1 + u) ^ 4 * (2 - u) ^ 2) ≠ 0 := by
    rw [← hderiv.deriv]
    exact (deriv_type2SaddleNodeKappa_neg hu).ne
  have hfd := hderiv.hasFDerivAt_equiv hd_ne
  have hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by decide
  have hinv_cd : ContDiffAt ℝ (⊤ : ℕ∞) (hK_cd.localInverse hfd hn) (type2SaddleNodeKappa u) :=
    hK_cd.to_localInverse hfd hn
  have hleft : ∀ᶠ x in 𝓝 u, type2SaddleNodeParam (type2SaddleNodeKappa x) = x := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with x hx
    exact type2SaddleNodeParam_comp_kappa hx
  have heq : type2SaddleNodeParam =ᶠ[𝓝 (type2SaddleNodeKappa u)] hK_cd.localInverse hfd hn :=
    (hK_cd.hasStrictFDerivAt hfd hn).localInverse_unique hleft
  have hcd_at : ContDiffAt ℝ (⊤ : ℕ∞) type2SaddleNodeParam κ := by
    rw [← hκu]
    exact hinv_cd.congr_of_eventuallyEq heq
  exact hcd_at.contDiffWithinAt

/-- Smoothness (`C^∞`) of the saddle-node graph `η = η_SN^{(2)}(κ)` on `(0, ∞)`. -/
theorem contDiffOn_type2SaddleNodeEtaFn :
    ContDiffOn ℝ (⊤ : ℕ∞) type2SaddleNodeEtaFn (Ioi (0 : ℝ)) := by
  intro κ hκ
  obtain ⟨hu, _⟩ := type2SaddleNodeParam_spec hκ
  set u := type2SaddleNodeParam κ
  have h1u : 1 + u ≠ 0 := by linarith [hu.1]
  have h2u : 2 - u ≠ 0 := by linarith [hu.2]
  have hη_cd : ContDiffAt ℝ (⊤ : ℕ∞) type2SaddleNodeEta u := by
    rw [type2SaddleNodeEta_def]
    have hnum : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun x : ℝ ↦ -(1 - x) ^ 2 * (x ^ 2 - 3 * x + 4)) u :=
      (((contDiffAt_const.sub contDiffAt_id).pow 2).neg).mul
        (((contDiffAt_id.pow 2).sub (contDiffAt_const.mul contDiffAt_id)).add contDiffAt_const)
    have hden : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ (1 + x) ^ 3 * (2 - x)) u :=
      ((contDiffAt_const.add contDiffAt_id).pow 3).mul (contDiffAt_const.sub contDiffAt_id)
    exact hnum.div hden (mul_ne_zero (pow_ne_zero 3 h1u) h2u)
  rw [type2SaddleNodeEtaFn_def]
  exact hη_cd.comp_contDiffWithinAt κ (contDiffOn_type2SaddleNodeParam κ hκ)

/-- Graph characterization of `Γ_SN^{(2)}`: `(κ, η) ∈ Γ_SN^{(2)}` iff `0 < κ` and
`η = η_SN^{(2)}(κ)`. -/
theorem mem_type2SaddleNodeCurve_iff_graph (κ η : ℝ) :
    (κ, η) ∈ type2SaddleNodeCurve ↔ 0 < κ ∧ η = type2SaddleNodeEtaFn κ := by
  constructor
  · rintro ⟨u, hu, hpair⟩
    have hκ : κ = type2SaddleNodeKappa u := congrArg Prod.fst hpair
    have hη : η = type2SaddleNodeEta u := congrArg Prod.snd hpair
    have hκ_pos : 0 < κ := hκ ▸ type2SaddleNodeKappa_pos hu
    refine ⟨hκ_pos, ?_⟩
    rw [type2SaddleNodeEtaFn_apply, hκ, type2SaddleNodeParam_comp_kappa hu, hη]
  · rintro ⟨hκ, rfl⟩
    obtain ⟨hu, hκu⟩ := type2SaddleNodeParam_spec hκ
    exact ⟨type2SaddleNodeParam κ, hu, Prod.ext hκu.symm (type2SaddleNodeEtaFn_apply κ)⟩

/-- Value of `type2EquilFn κ` at `u_min(κ)` equals `η_SN^{(2)}(κ)` for `κ > 0`. -/
theorem type2EquilFn_saddleNodeParam {κ : ℝ} (hκ : 0 < κ) :
    type2EquilFn κ (type2SaddleNodeParam κ) = type2SaddleNodeEtaFn κ := by
  obtain ⟨hu, hκu⟩ := type2SaddleNodeParam_spec hκ
  rw [type2SaddleNodeEtaFn_apply]
  calc
    type2EquilFn κ (type2SaddleNodeParam κ) =
        type2EquilFn (type2SaddleNodeKappa (type2SaddleNodeParam κ))
          (type2SaddleNodeParam κ) := by rw [hκu]
    _ = type2SaddleNodeEta (type2SaddleNodeParam κ) := type2EquilFn_type2SaddleNodeKappa hu

/-- For `κ ≤ 0`, `type2EquilFnDeriv κ z` is strictly negative on `(-1, 1)`. -/
theorem type2EquilFnDeriv_neg_of_kappa_nonpos {κ z : ℝ} (hκ : κ ≤ 0) (hz : z ∈ Ioo (-1 : ℝ) 1) :
    type2EquilFnDeriv κ z < 0 := by
  rw [type2EquilFnDeriv_eq_mul κ hz]
  have h2z : 0 < 2 - z := by linarith [hz.2]
  have hK : 0 < type2SaddleNodeKappa z := type2SaddleNodeKappa_pos hz
  nlinarith

/-- For `κ ≤ 0`, `type2EquilFn κ` is strictly decreasing on `(-1, 1]`. -/
theorem strictAntiOn_type2EquilFn_of_kappa_nonpos {κ : ℝ} (hκ : κ ≤ 0) :
    StrictAntiOn (type2EquilFn κ) (Ioc (-1 : ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc (-1 : ℝ) 1) (continuousOn_type2EquilFn κ) ?_
  intro z hz
  rw [interior_Ioc] at hz
  rw [deriv_type2EquilFn κ hz]
  exact type2EquilFnDeriv_neg_of_kappa_nonpos hκ hz

/-- Derivative sign of `type2EquilFn κ` on `(-1, u_min(κ))` and `(u_min(κ), 1)` for `κ > 0`. -/
theorem type2EquilFnDeriv_sign_of_kappa_pos {κ z : ℝ} (hκ : 0 < κ) :
    (z ∈ Ioo (-1 : ℝ) (type2SaddleNodeParam κ) → type2EquilFnDeriv κ z < 0) ∧
      (z ∈ Ioo (type2SaddleNodeParam κ) 1 → 0 < type2EquilFnDeriv κ z) := by
  obtain ⟨hu, hκu⟩ := type2SaddleNodeParam_spec hκ
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · have hz' : z ∈ Ioo (-1 : ℝ) 1 := ⟨hz.1, lt_trans hz.2 hu.2⟩
    rw [type2EquilFnDeriv_eq_mul κ hz']
    have hlt : κ < type2SaddleNodeKappa z := by
      rw [← hκu]
      exact strictAntiOn_type2SaddleNodeKappa hz' hu hz.2
    have h2z : 0 < 2 - z := by linarith [hz'.2]
    nlinarith
  · have hz' : z ∈ Ioo (-1 : ℝ) 1 := ⟨lt_trans hu.1 hz.1, hz.2⟩
    rw [type2EquilFnDeriv_eq_mul κ hz']
    have hlt : type2SaddleNodeKappa z < κ := by
      rw [← hκu]
      exact strictAntiOn_type2SaddleNodeKappa hu hz' hz.1
    have h2z : 0 < 2 - z := by linarith [hz'.2]
    nlinarith

/-- Piecewise strict monotonicity of `type2EquilFn κ` for `κ > 0`: strictly decreasing on
`(-1, u_min(κ)]` and strictly increasing on `[u_min(κ), 1]`. -/
theorem type2EquilFn_piecewise_mono_of_kappa_pos {κ : ℝ} (hκ : 0 < κ) :
    StrictAntiOn (type2EquilFn κ) (Ioc (-1 : ℝ) (type2SaddleNodeParam κ)) ∧
      StrictMonoOn (type2EquilFn κ) (Icc (type2SaddleNodeParam κ) 1) := by
  obtain ⟨hu, _⟩ := type2SaddleNodeParam_spec hκ
  refine ⟨?_, ?_⟩
  · refine strictAntiOn_of_deriv_neg (convex_Ioc _ _)
      ((continuousOn_type2EquilFn κ).mono fun _ hz ↦ ⟨hz.1, le_trans hz.2 hu.2.le⟩) ?_
    intro z hz
    rw [interior_Ioc] at hz
    rw [deriv_type2EquilFn κ ⟨hz.1, lt_trans hz.2 hu.2⟩]
    exact (type2EquilFnDeriv_sign_of_kappa_pos hκ).1 hz
  · refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((continuousOn_type2EquilFn κ).mono fun _ hz ↦ ⟨lt_of_lt_of_le hu.1 hz.1, hz.2⟩) ?_
    intro z hz
    rw [interior_Icc] at hz
    rw [deriv_type2EquilFn κ ⟨lt_trans hu.1 hz.1, hz.2⟩]
    exact (type2EquilFnDeriv_sign_of_kappa_pos hκ).2 hz

/-- For `κ > 0`, `u_min(κ)` is the unique global minimizer of `type2EquilFn κ` on `(-1, 1)`, with
minimum value `η_SN^{(2)}(κ)`. -/
theorem type2SaddleNodeParam_isUniqueMin {κ : ℝ} (hκ : 0 < κ) :
    type2SaddleNodeParam κ ∈ Ioo (-1 : ℝ) 1 ∧
      type2EquilFn κ (type2SaddleNodeParam κ) = type2SaddleNodeEtaFn κ ∧
      ∀ z ∈ Ioo (-1 : ℝ) 1,
        type2SaddleNodeEtaFn κ ≤ type2EquilFn κ z ∧
          (type2EquilFn κ z = type2SaddleNodeEtaFn κ ↔ z = type2SaddleNodeParam κ) := by
  obtain ⟨hu, _⟩ := type2SaddleNodeParam_spec hκ
  obtain ⟨hanti, hmono⟩ := type2EquilFn_piecewise_mono_of_kappa_pos hκ
  refine ⟨hu, type2EquilFn_saddleNodeParam hκ, fun z hz ↦ ?_⟩
  rcases lt_trichotomy z (type2SaddleNodeParam κ) with hlt | rfl | hgt
  · have hstrict := hanti ⟨hz.1, hlt.le⟩ ⟨hu.1, le_rfl⟩ hlt
    rw [type2EquilFn_saddleNodeParam hκ] at hstrict
    exact ⟨hstrict.le, ⟨fun heq ↦ absurd heq hstrict.ne', fun heq ↦ absurd heq hlt.ne⟩⟩
  · have hval := type2EquilFn_saddleNodeParam hκ
    exact ⟨hval.ge, ⟨fun _ ↦ rfl, fun _ ↦ hval⟩⟩
  · have hstrict := hmono ⟨le_rfl, hu.2.le⟩ ⟨hgt.le, hz.2.le⟩ hgt
    rw [type2EquilFn_saddleNodeParam hκ] at hstrict
    exact ⟨hstrict.le, ⟨fun heq ↦ absurd heq hstrict.ne', fun heq ↦ absurd heq hgt.ne'⟩⟩

/-! ### Delay-free characteristic equation, center and saddle characterizations -/

/-- Exact relation `a₂(z) - b₂(κ, z) = -(1 - z²) F_κ'(z)` for all `z ≠ -1`. -/
theorem a2Coeff_sub_b2Coeff_eq (κ : ℝ) {z : ℝ} (hz : 1 + z ≠ 0) :
    a2Coeff z - b2Coeff κ z = -(1 - z ^ 2) * type2EquilFnDeriv κ z := by
  rw [a2Coeff_apply, b2Coeff_apply, type2EquilFnDeriv_apply]
  field_simp [hz]
  ring

/-- Delay-free Cartesian characteristic determinant at a type 2 equilibrium:
`cartesianCharDet η κ z (laplaceStieltjes μ) s 0 = s² - (1 - z²) F_κ'(z)`. -/
theorem cartesianCharDet_type2_delayFree {η κ z : ℝ} {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ : ℝ}
    (hk : IsAdmissibleDelayKernel l μ σ) (heq : IsType2Equilibrium η κ z) (s : ℂ) :
    cartesianCharDet η κ z (laplaceStieltjes μ) s 0 =
      s ^ 2 - (((1 - z ^ 2) * type2EquilFnDeriv κ z : ℝ) : ℂ) := by
  have hzI := ((isType2Equilibrium_iff η κ z).mp heq).1
  have h1z : 1 + z ≠ 0 := by linarith [hzI.1]
  rw [cartesianCharDet_type2_eq heq, type2CharDelta_apply, Complex.ofReal_zero, zero_mul,
    hk.laplaceStieltjes_zero, mul_one]
  have hsub := congrArg (fun r : ℝ ↦ (r : ℂ)) (a2Coeff_sub_b2Coeff_eq κ h1z)
  push_cast at hsub ⊢
  linear_combination hsub

/-- Delay-free polar characteristic determinant at a nonzero type 2 equilibrium:
`polarCharDet η κ |z| φ (laplaceStieltjes μ) s 0 = s² - (1 - z²) F_κ'(z)`. -/
theorem polarCharDet_type2_delayFree {η κ z : ℝ} {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ : ℝ}
    (hk : IsAdmissibleDelayKernel l μ σ) (heq : IsType2Equilibrium η κ z) (hz : z ≠ 0) (s : ℂ) :
    polarCharDet η κ |z| (if 0 < z then 0 else Real.pi) (laplaceStieltjes μ) s 0 =
      s ^ 2 - (((1 - z ^ 2) * type2EquilFnDeriv κ z : ℝ) : ℂ) := by
  rw [polarCharDet_type2_eq heq hz, ← cartesianCharDet_type2_eq heq]
  exact cartesianCharDet_type2_delayFree hk heq s

/-- Delay-free type 2 center predicate: `z ∈ (-1, 1)` and `b₂(κ, z) < a₂(z)`. -/
def IsDelayFreeType2Center (κ z : ℝ) : Prop :=
  z ∈ Ioo (-1 : ℝ) 1 ∧ b2Coeff κ z < a2Coeff z

lemma isDelayFreeType2Center_def (κ : ℝ) :
    IsDelayFreeType2Center κ = fun z ↦ z ∈ Ioo (-1 : ℝ) 1 ∧ b2Coeff κ z < a2Coeff z := by
  rfl

@[simp]
lemma isDelayFreeType2Center_iff (κ z : ℝ) :
    IsDelayFreeType2Center κ z ↔ z ∈ Ioo (-1 : ℝ) 1 ∧ b2Coeff κ z < a2Coeff z := by
  rfl

/-- Delay-free type 2 saddle predicate: `z ∈ (-1, 1)` and `a₂(z) < b₂(κ, z)`. -/
def IsDelayFreeType2Saddle (κ z : ℝ) : Prop :=
  z ∈ Ioo (-1 : ℝ) 1 ∧ a2Coeff z < b2Coeff κ z

lemma isDelayFreeType2Saddle_def (κ : ℝ) :
    IsDelayFreeType2Saddle κ = fun z ↦ z ∈ Ioo (-1 : ℝ) 1 ∧ a2Coeff z < b2Coeff κ z := by
  rfl

@[simp]
lemma isDelayFreeType2Saddle_iff (κ z : ℝ) :
    IsDelayFreeType2Saddle κ z ↔ z ∈ Ioo (-1 : ℝ) 1 ∧ a2Coeff z < b2Coeff κ z := by
  rfl

/-- On `(-1, 1)`, `IsDelayFreeType2Center κ z` is equivalent to `F_κ'(z) < 0`. -/
theorem isDelayFreeType2Center_iff_deriv_neg {κ z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    IsDelayFreeType2Center κ z ↔ type2EquilFnDeriv κ z < 0 := by
  have h1z : 1 + z ≠ 0 := by linarith [hz.1]
  have h1mz2 : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
  rw [isDelayFreeType2Center_iff, and_iff_right hz]
  have hrel := a2Coeff_sub_b2Coeff_eq κ h1z
  constructor <;> intro h <;> nlinarith

/-- On `(-1, 1)`, `IsDelayFreeType2Saddle κ z` is equivalent to `0 < F_κ'(z)`. -/
theorem isDelayFreeType2Saddle_iff_deriv_pos {κ z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    IsDelayFreeType2Saddle κ z ↔ 0 < type2EquilFnDeriv κ z := by
  have h1z : 1 + z ≠ 0 := by linarith [hz.1]
  have h1mz2 : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
  rw [isDelayFreeType2Saddle_iff, and_iff_right hz]
  have hrel := a2Coeff_sub_b2Coeff_eq κ h1z
  constructor <;> intro h <;> nlinarith

/-- Spectral characterization of a delay-free type 2 center: its delay-free characteristic roots
are precisely the two nonzero conjugate purely imaginary roots `± i √(a₂ - b₂)`. -/
theorem isDelayFreeType2Center_charRoots_iff {η κ z : ℝ} {l : ℝ → Measure ℝ} {μ : Measure ℝ}
    {σ : ℝ} (hk : IsAdmissibleDelayKernel l μ σ) (heq : IsType2Equilibrium η κ z)
    (hc : IsDelayFreeType2Center κ z) :
    0 < Real.sqrt (a2Coeff z - b2Coeff κ z) ∧
      ∀ s : ℂ, cartesianCharDet η κ z (laplaceStieltjes μ) s 0 = 0 ↔
        s = Complex.I * (Real.sqrt (a2Coeff z - b2Coeff κ z) : ℂ) ∨
          s = -(Complex.I * (Real.sqrt (a2Coeff z - b2Coeff κ z) : ℂ)) := by
  have hpos : 0 < a2Coeff z - b2Coeff κ z := sub_pos.mpr hc.2
  refine ⟨Real.sqrt_pos.mpr hpos, fun s ↦ ?_⟩
  rw [cartesianCharDet_type2_eq heq, type2CharDelta_apply, Complex.ofReal_zero, zero_mul,
    hk.laplaceStieltjes_zero, mul_one]
  set ω : ℝ := Real.sqrt (a2Coeff z - b2Coeff κ z)
  have hωsq : ω ^ 2 = a2Coeff z - b2Coeff κ z := Real.sq_sqrt hpos.le
  have hfac : s ^ 2 + (a2Coeff z : ℂ) - (b2Coeff κ z : ℂ) =
      (s - Complex.I * (ω : ℂ)) * (s + Complex.I * (ω : ℂ)) := by
    have hωC : ((ω : ℂ) ^ 2) = (a2Coeff z : ℂ) - (b2Coeff κ z : ℂ) := by
      exact_mod_cast hωsq
    calc
      s ^ 2 + (a2Coeff z : ℂ) - (b2Coeff κ z : ℂ) = s ^ 2 + (ω : ℂ) ^ 2 := by
        linear_combination -hωC
      _ = (s - Complex.I * (ω : ℂ)) * (s + Complex.I * (ω : ℂ)) := by
        linear_combination (ω : ℂ) ^ 2 * Complex.I_sq
  rw [hfac, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- Spectral characterization of a delay-free type 2 saddle: its delay-free characteristic roots
are precisely the two nonzero opposite-sign real roots `± √(b₂ - a₂)` (hence spectrally unstable).
-/
theorem isDelayFreeType2Saddle_charRoots_iff {η κ z : ℝ} {l : ℝ → Measure ℝ} {μ : Measure ℝ}
    {σ : ℝ} (hk : IsAdmissibleDelayKernel l μ σ) (heq : IsType2Equilibrium η κ z)
    (hsad : IsDelayFreeType2Saddle κ z) :
    0 < Real.sqrt (b2Coeff κ z - a2Coeff z) ∧
      (∀ s : ℂ, cartesianCharDet η κ z (laplaceStieltjes μ) s 0 = 0 ↔
        s = (Real.sqrt (b2Coeff κ z - a2Coeff z) : ℂ) ∨
          s = -((Real.sqrt (b2Coeff κ z - a2Coeff z) : ℂ))) ∧
      IsSpectrallyUnstable (fun s ↦ cartesianCharDet η κ z (laplaceStieltjes μ) s 0) := by
  have hpos : 0 < b2Coeff κ z - a2Coeff z := sub_pos.mpr hsad.2
  have hsqrt_pos : 0 < Real.sqrt (b2Coeff κ z - a2Coeff z) := Real.sqrt_pos.mpr hpos
  have hroots : ∀ s : ℂ, cartesianCharDet η κ z (laplaceStieltjes μ) s 0 = 0 ↔
      s = (Real.sqrt (b2Coeff κ z - a2Coeff z) : ℂ) ∨
        s = -((Real.sqrt (b2Coeff κ z - a2Coeff z) : ℂ)) := by
    intro s
    rw [cartesianCharDet_type2_eq heq, type2CharDelta_apply, Complex.ofReal_zero, zero_mul,
      hk.laplaceStieltjes_zero, mul_one]
    set r : ℝ := Real.sqrt (b2Coeff κ z - a2Coeff z)
    have hrsq : r ^ 2 = b2Coeff κ z - a2Coeff z := Real.sq_sqrt hpos.le
    have hfac : s ^ 2 + (a2Coeff z : ℂ) - (b2Coeff κ z : ℂ) =
        (s - (r : ℂ)) * (s + (r : ℂ)) := by
      have hrC : ((r : ℂ) ^ 2) = (b2Coeff κ z : ℂ) - (a2Coeff z : ℂ) := by
        exact_mod_cast hrsq
      linear_combination hrC
    rw [hfac, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  refine ⟨hsqrt_pos, hroots, ?_⟩
  rw [isSpectrallyUnstable_iff]
  refine ⟨(Real.sqrt (b2Coeff κ z - a2Coeff z) : ℂ), (hroots _).mpr (Or.inl rfl), ?_⟩
  rw [Complex.ofReal_re]
  exact hsqrt_pos

/-- No type 2 equilibrium is delay-free spectrally asymptotically stable. -/
theorem not_isSpectrallyAsympStable_type2_delayFree {η κ z : ℝ} {l : ℝ → Measure ℝ}
    {μ : Measure ℝ} {σ : ℝ} (hk : IsAdmissibleDelayKernel l μ σ)
    (heq : IsType2Equilibrium η κ z) :
    ¬ IsSpectrallyAsympStable (fun s ↦ cartesianCharDet η κ z (laplaceStieltjes μ) s 0) := by
  intro hstab
  rw [isSpectrallyAsympStable_iff] at hstab
  have hzI := ((isType2Equilibrium_iff η κ z).mp heq).1
  rcases lt_trichotomy (a2Coeff z) (b2Coeff κ z) with hlt | heq_ab | hgt
  · obtain ⟨hpos, hroots, _⟩ := isDelayFreeType2Saddle_charRoots_iff hk heq ⟨hzI, hlt⟩
    have hre := hstab (Real.sqrt (b2Coeff κ z - a2Coeff z) : ℂ) ((hroots _).mpr (Or.inl rfl))
    rw [Complex.ofReal_re] at hre
    linarith
  · have hzero : cartesianCharDet η κ z (laplaceStieltjes μ) 0 0 = 0 := by
      rw [cartesianCharDet_type2_eq heq, type2CharDelta_apply, Complex.ofReal_zero, zero_mul,
        hk.laplaceStieltjes_zero, mul_one, heq_ab]
      ring
    have hre := hstab 0 hzero
    simp at hre
  · obtain ⟨_, hroots⟩ := isDelayFreeType2Center_charRoots_iff hk heq ⟨hzI, hgt⟩
    have hre := hstab (Complex.I * (Real.sqrt (a2Coeff z - b2Coeff κ z) : ℂ))
      ((hroots _).mpr (Or.inl rfl))
    simp at hre

/-! ### Complete classification, counts, and named selectors (Proposition 5.1) -/

/-- The set `{z ∈ (-1, 1) | IsType2Equilibrium η κ z}` of type 2 equilibria. -/
def type2EquilibriumSet (η κ : ℝ) : Set ℝ :=
  {z | IsType2Equilibrium η κ z}

lemma type2EquilibriumSet_def (η κ : ℝ) :
    type2EquilibriumSet η κ = {z | IsType2Equilibrium η κ z} := by
  rfl

@[simp]
lemma mem_type2EquilibriumSet_iff (η κ z : ℝ) :
    z ∈ type2EquilibriumSet η κ ↔ IsType2Equilibrium η κ z := by
  rfl

/-- Every type 2 equilibrium set is finite (at most two elements). -/
theorem finite_type2EquilibriumSet (η κ : ℝ) : (type2EquilibriumSet η κ).Finite := by
  by_cases hκ : κ ≤ 0
  · have hinj := (strictAntiOn_type2EquilFn_of_kappa_nonpos hκ).injOn
    refine Set.Subsingleton.finite fun x hx y hy ↦ ?_
    have hxI := ((isType2Equilibrium_iff η κ x).mp hx).1
    have hyI := ((isType2Equilibrium_iff η κ y).mp hy).1
    have hfx := (isType2Equilibrium_iff_type2EquilFn hxI).mp hx
    have hfy := (isType2Equilibrium_iff_type2EquilFn hyI).mp hy
    exact hinj ⟨hxI.1, hxI.2.le⟩ ⟨hyI.1, hyI.2.le⟩ (hfx.trans hfy.symm)
  · push Not at hκ
    obtain ⟨hanti, hmono⟩ := type2EquilFn_piecewise_mono_of_kappa_pos hκ
    have hcov : type2EquilibriumSet η κ ⊆
        (type2EquilibriumSet η κ ∩ Ioc (-1 : ℝ) (type2SaddleNodeParam κ)) ∪
        (type2EquilibriumSet η κ ∩ Icc (type2SaddleNodeParam κ) 1) := by
      intro z hz
      have hzI := ((isType2Equilibrium_iff η κ z).mp hz).1
      by_cases hle : z ≤ type2SaddleNodeParam κ
      · left; exact ⟨hz, hzI.1, hle⟩
      · right; exact ⟨hz, le_of_not_ge hle, hzI.2.le⟩
    have hf1 : (type2EquilibriumSet η κ ∩ Ioc (-1 : ℝ) (type2SaddleNodeParam κ)).Finite := by
      refine Set.Subsingleton.finite fun x hx y hy ↦ ?_
      have hxI := ((isType2Equilibrium_iff η κ x).mp hx.1).1
      have hyI := ((isType2Equilibrium_iff η κ y).mp hy.1).1
      exact hanti.injOn hx.2 hy.2
        (((isType2Equilibrium_iff_type2EquilFn hxI).mp hx.1).trans
          ((isType2Equilibrium_iff_type2EquilFn hyI).mp hy.1).symm)
    have hf2 : (type2EquilibriumSet η κ ∩ Icc (type2SaddleNodeParam κ) 1).Finite := by
      refine Set.Subsingleton.finite fun x hx y hy ↦ ?_
      have hxI := ((isType2Equilibrium_iff η κ x).mp hx.1).1
      have hyI := ((isType2Equilibrium_iff η κ y).mp hy.1).1
      exact hmono.injOn hx.2 hy.2
        (((isType2Equilibrium_iff_type2EquilFn hxI).mp hx.1).trans
          ((isType2Equilibrium_iff_type2EquilFn hyI).mp hy.1).symm)
    exact (hf1.union hf2).subset hcov

private lemma existsUnique_type2_root_left {κ b η : ℝ} (hb : b ∈ Ioc (-1 : ℝ) 1)
    (hanti : StrictAntiOn (type2EquilFn κ) (Ioc (-1 : ℝ) b)) (hη : type2EquilFn κ b < η) :
    ∃! z : ℝ, z ∈ Ioo (-1 : ℝ) b ∧ type2EquilFn κ z = η := by
  have hev := ((tendsto_type2EquilFn_neg_one κ).eventually (eventually_gt_atTop η)).and
    (Ioo_mem_nhdsGT hb.1)
  obtain ⟨a, hfa, ha⟩ := hev.exists
  have hcont : ContinuousOn (type2EquilFn κ) (Icc a b) :=
    (continuousOn_type2EquilFn κ).mono fun _ hx ↦
      ⟨lt_of_lt_of_le ha.1 hx.1, le_trans hx.2 hb.2⟩
  obtain ⟨z, hzIoo, hz_eq⟩ := intermediate_value_Ioo' ha.2.le hcont ⟨hη, hfa⟩
  refine ⟨z, ⟨⟨lt_trans ha.1 hzIoo.1, hzIoo.2⟩, hz_eq⟩, fun w ⟨hw, hw_eq⟩ ↦ ?_⟩
  exact hanti.injOn ⟨hw.1, hw.2.le⟩ ⟨lt_trans ha.1 hzIoo.1, hzIoo.2.le⟩ (hw_eq.trans hz_eq.symm)

private lemma existsUnique_type2_root_right {κ a η : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1)
    (hmono : StrictMonoOn (type2EquilFn κ) (Icc a 1))
    (hη1 : type2EquilFn κ a < η) (hη2 : η < 0) :
    ∃! z : ℝ, z ∈ Ioo a 1 ∧ type2EquilFn κ z = η := by
  have hcont : ContinuousOn (type2EquilFn κ) (Icc a 1) :=
    (continuousOn_type2EquilFn κ).mono fun _ hx ↦ ⟨lt_of_lt_of_le ha.1 hx.1, hx.2⟩
  obtain ⟨z, hzIoo, hz_eq⟩ := intermediate_value_Ioo ha.2.le hcont
    ⟨hη1, by rw [type2EquilFn_one]; exact hη2⟩
  refine ⟨z, ⟨hzIoo, hz_eq⟩, fun w ⟨hw, hw_eq⟩ ↦ ?_⟩
  exact hmono.injOn ⟨hw.1.le, hw.2.le⟩ ⟨hzIoo.1.le, hzIoo.2.le⟩ (hw_eq.trans hz_eq.symm)

/-- Zero-equilibrium region: no type 2 equilibria exist when `η < 0` and either
`κ ≤ 0` or `(0 < κ ∧ η < η_SN^{(2)}(κ))`. -/
theorem type2EquilibriumSet_eq_empty {η κ : ℝ}
    (h : η < 0 ∧ (κ ≤ 0 ∨ (0 < κ ∧ η < type2SaddleNodeEtaFn κ))) :
    type2EquilibriumSet η κ = ∅ := by
  ext z
  simp only [mem_type2EquilibriumSet_iff, mem_empty_iff_false, iff_false]
  intro heq
  have hzI := ((isType2Equilibrium_iff η κ z).mp heq).1
  have hfz := (isType2Equilibrium_iff_type2EquilFn hzI).mp heq
  rcases h.2 with hκ | ⟨hκ, hηlt⟩
  · have hgt := strictAntiOn_type2EquilFn_of_kappa_nonpos hκ ⟨hzI.1, hzI.2.le⟩
      ⟨by norm_num, le_rfl⟩ hzI.2
    rw [type2EquilFn_one, hfz] at hgt
    linarith [h.1]
  · have hmin := ((type2SaddleNodeParam_isUniqueMin hκ).2.2 z hzI).1
    linarith

/-- Single-equilibrium region (`N₂ = 1`): for `η > 0`, there is a unique type 2 equilibrium,
and it is a delay-free center. -/
theorem existsUnique_type2_of_eta_pos {η κ : ℝ} (hη : 0 < η) :
    ∃! z : ℝ, IsType2Equilibrium η κ z ∧ IsDelayFreeType2Center κ z := by
  by_cases hκ : κ ≤ 0
  · obtain ⟨z₀, ⟨hz₀_mem, hz₀_eq⟩, hz₀_uniq⟩ :=
      existsUnique_type2_root_left (κ := κ) (b := 1) ⟨by norm_num, le_rfl⟩
        (strictAntiOn_type2EquilFn_of_kappa_nonpos hκ) (by rw [type2EquilFn_one]; exact hη)
    have hEq0 : IsType2Equilibrium η κ z₀ :=
      (isType2Equilibrium_iff_type2EquilFn hz₀_mem).mpr hz₀_eq
    have hc0 : IsDelayFreeType2Center κ z₀ :=
      (isDelayFreeType2Center_iff_deriv_neg hz₀_mem).mpr
        (type2EquilFnDeriv_neg_of_kappa_nonpos hκ hz₀_mem)
    refine ⟨z₀, ⟨hEq0, hc0⟩, fun z ⟨heq, _⟩ ↦ ?_⟩
    have hzI := ((isType2Equilibrium_iff η κ z).mp heq).1
    exact hz₀_uniq z ⟨hzI, (isType2Equilibrium_iff_type2EquilFn hzI).mp heq⟩
  · push Not at hκ
    obtain ⟨hu, _⟩ := type2SaddleNodeParam_spec hκ
    obtain ⟨hanti, hmono⟩ := type2EquilFn_piecewise_mono_of_kappa_pos hκ
    have hη_gt : type2EquilFn κ (type2SaddleNodeParam κ) < η := by
      rw [type2EquilFn_saddleNodeParam hκ]
      linarith [type2SaddleNodeEtaFn_neg hκ]
    obtain ⟨z₀, ⟨hz₀_mem, hz₀_eq⟩, hz₀_uniq⟩ :=
      existsUnique_type2_root_left (κ := κ) (b := type2SaddleNodeParam κ) ⟨hu.1, hu.2.le⟩
        hanti hη_gt
    have hz₀_Ioo : z₀ ∈ Ioo (-1 : ℝ) 1 := ⟨hz₀_mem.1, lt_trans hz₀_mem.2 hu.2⟩
    have hEq0 : IsType2Equilibrium η κ z₀ :=
      (isType2Equilibrium_iff_type2EquilFn hz₀_Ioo).mpr hz₀_eq
    have hc0 : IsDelayFreeType2Center κ z₀ :=
      (isDelayFreeType2Center_iff_deriv_neg hz₀_Ioo).mpr
        ((type2EquilFnDeriv_sign_of_kappa_pos hκ).1 hz₀_mem)
    refine ⟨z₀, ⟨hEq0, hc0⟩, fun z ⟨heq, _⟩ ↦ ?_⟩
    have hzI := ((isType2Equilibrium_iff η κ z).mp heq).1
    have hfz := (isType2Equilibrium_iff_type2EquilFn hzI).mp heq
    rcases lt_or_ge z (type2SaddleNodeParam κ) with hlt | hge
    · exact hz₀_uniq z ⟨⟨hzI.1, hlt⟩, hfz⟩
    · exfalso
      have hlt0 := hmono ⟨hge, hzI.2.le⟩ ⟨hu.2.le, le_rfl⟩ hzI.2
      rw [type2EquilFn_one, hfz] at hlt0
      linarith

/-- Stronger uniqueness for `η > 0`: `∃! z, IsType2Equilibrium η κ z`, and that unique equilibrium
is a delay-free center. -/
theorem existsUnique_type2Equilibrium_of_eta_pos {η κ : ℝ} (hη : 0 < η) :
    (∃! z : ℝ, IsType2Equilibrium η κ z) ∧
      ∀ z : ℝ, IsType2Equilibrium η κ z → IsDelayFreeType2Center κ z := by
  obtain ⟨z₀, ⟨heq0, hc0⟩, huniq⟩ := existsUnique_type2_of_eta_pos (η := η) (κ := κ) hη
  have hall : ∀ z : ℝ, IsType2Equilibrium η κ z → z = z₀ := by
    intro z heq
    have hzI := ((isType2Equilibrium_iff η κ z).mp heq).1
    have hfz := (isType2Equilibrium_iff_type2EquilFn hzI).mp heq
    have hc : IsDelayFreeType2Center κ z := by
      by_cases hκ : κ ≤ 0
      · exact (isDelayFreeType2Center_iff_deriv_neg hzI).mpr
          (type2EquilFnDeriv_neg_of_kappa_nonpos hκ hzI)
      · push Not at hκ
        obtain ⟨hu, _⟩ := type2SaddleNodeParam_spec hκ
        obtain ⟨_, hmono⟩ := type2EquilFn_piecewise_mono_of_kappa_pos hκ
        have hlt : z < type2SaddleNodeParam κ := by
          by_contra hge
          push Not at hge
          have hlt0 := hmono ⟨hge, hzI.2.le⟩ ⟨hu.2.le, le_rfl⟩ hzI.2
          rw [type2EquilFn_one, hfz] at hlt0
          linarith
        exact (isDelayFreeType2Center_iff_deriv_neg hzI).mpr
          ((type2EquilFnDeriv_sign_of_kappa_pos hκ).1 ⟨hzI.1, hlt⟩)
    exact huniq z ⟨heq, hc⟩
  exact ⟨⟨z₀, heq0, hall⟩, fun z heq ↦ (hall z heq).symm ▸ hc0⟩

/-- Two-equilibrium region (`N₂ = 2`): for `κ > 0` and `η_SN^{(2)}(κ) < η < 0`, there exist
distinct `z_c < z_s` such that `type2EquilibriumSet η κ = {z_c, z_s}`, `z_c` is a center
(`z_c < u_min(κ)`), and `z_s` is a saddle (`u_min(κ) < z_s`). -/
theorem type2_delayFree_two_equilibria {η κ : ℝ} (hκ : 0 < κ)
    (hη_gt : type2SaddleNodeEtaFn κ < η) (hη_lt : η < 0) :
    ∃ z_c z_s : ℝ,
      z_c < z_s ∧
      type2EquilibriumSet η κ = {z_c, z_s} ∧
      IsDelayFreeType2Center κ z_c ∧
      IsDelayFreeType2Saddle κ z_s := by
  obtain ⟨hu, _⟩ := type2SaddleNodeParam_spec hκ
  obtain ⟨hanti, hmono⟩ := type2EquilFn_piecewise_mono_of_kappa_pos hκ
  have hη_min : type2EquilFn κ (type2SaddleNodeParam κ) < η := by
    rwa [type2EquilFn_saddleNodeParam hκ]
  obtain ⟨z_c, ⟨hzc_mem, hzc_eq⟩, hzc_uniq⟩ :=
    existsUnique_type2_root_left (κ := κ) (b := type2SaddleNodeParam κ) ⟨hu.1, hu.2.le⟩
      hanti hη_min
  obtain ⟨z_s, ⟨hzs_mem, hzs_eq⟩, hzs_uniq⟩ :=
    existsUnique_type2_root_right (κ := κ) (a := type2SaddleNodeParam κ) hu hmono hη_min hη_lt
  have hzc_Ioo : z_c ∈ Ioo (-1 : ℝ) 1 := ⟨hzc_mem.1, lt_trans hzc_mem.2 hu.2⟩
  have hzs_Ioo : z_s ∈ Ioo (-1 : ℝ) 1 := ⟨lt_trans hu.1 hzs_mem.1, hzs_mem.2⟩
  refine ⟨z_c, z_s, lt_trans hzc_mem.2 hzs_mem.1, ?_,
    (isDelayFreeType2Center_iff_deriv_neg hzc_Ioo).mpr
      ((type2EquilFnDeriv_sign_of_kappa_pos hκ).1 hzc_mem),
    (isDelayFreeType2Saddle_iff_deriv_pos hzs_Ioo).mpr
      ((type2EquilFnDeriv_sign_of_kappa_pos hκ).2 hzs_mem)⟩
  ext z
  simp only [mem_type2EquilibriumSet_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro heq
    have hzI := ((isType2Equilibrium_iff η κ z).mp heq).1
    have hfz := (isType2Equilibrium_iff_type2EquilFn hzI).mp heq
    rcases lt_trichotomy z (type2SaddleNodeParam κ) with hlt | rfl | hgt
    · left; exact hzc_uniq z ⟨⟨hzI.1, hlt⟩, hfz⟩
    · exfalso; linarith
    · right; exact hzs_uniq z ⟨⟨hgt, hzI.2⟩, hfz⟩
  · rintro (rfl | rfl)
    · exact (isType2Equilibrium_iff_type2EquilFn hzc_Ioo).mpr hzc_eq
    · exact (isType2Equilibrium_iff_type2EquilFn hzs_Ioo).mpr hzs_eq

/-- Number of type 2 equilibria when `τ = 0`: for `(κ, η) ∉ Γ_SN^{(2)}` and `η ≠ 0`,
`N₂ = Nat.card (type2EquilibriumSet η κ)` equals `0`, `2`, or `1` across the three exhaustive
regions of the complement of `Γ_SN^{(2)} ∪ {η = 0}`. -/
theorem type2_delayFree_count {κ η : ℝ} (hnot : (κ, η) ∉ type2SaddleNodeCurve) (hη : η ≠ 0) :
    (η < 0 ∧ (κ ≤ 0 ∨ (0 < κ ∧ η < type2SaddleNodeEtaFn κ)) →
      Nat.card (type2EquilibriumSet η κ) = 0) ∧
    (0 < κ ∧ type2SaddleNodeEtaFn κ < η ∧ η < 0 →
      Nat.card (type2EquilibriumSet η κ) = 2) ∧
    (0 < η → Nat.card (type2EquilibriumSet η κ) = 1) ∧
    ((η < 0 ∧ (κ ≤ 0 ∨ (0 < κ ∧ η < type2SaddleNodeEtaFn κ))) ∨
      (0 < κ ∧ type2SaddleNodeEtaFn κ < η ∧ η < 0) ∨ 0 < η) := by
  refine ⟨fun h0 ↦ ?_, fun ⟨hκ, hgt, hlt⟩ ↦ ?_, fun hpos ↦ ?_, ?_⟩
  · rw [type2EquilibriumSet_eq_empty h0, Nat.card_coe_set_eq, Set.ncard_empty]
  · obtain ⟨z_c, z_s, hlt_cs, hset, _, _⟩ := type2_delayFree_two_equilibria hκ hgt hlt
    rw [hset, Nat.card_coe_set_eq, Set.ncard_pair hlt_cs.ne]
  · obtain ⟨⟨z₀, heq0, huniq⟩, _⟩ :=
      existsUnique_type2Equilibrium_of_eta_pos (η := η) (κ := κ) hpos
    have hset : type2EquilibriumSet η κ = {z₀} := by
      ext z
      simp only [mem_type2EquilibriumSet_iff, mem_singleton_iff]
      exact ⟨huniq z, fun hz ↦ hz ▸ heq0⟩
    rw [hset, Nat.card_coe_set_eq, Set.ncard_singleton]
  · rcases lt_or_gt_of_ne hη with hneg | hpos
    · by_cases hκ : κ ≤ 0
      · exact Or.inl ⟨hneg, Or.inl hκ⟩
      · push Not at hκ
        rcases lt_trichotomy η (type2SaddleNodeEtaFn κ) with hlt | heq | hgt
        · exact Or.inl ⟨hneg, Or.inr ⟨hκ, hlt⟩⟩
        · exact absurd ((mem_type2SaddleNodeCurve_iff_graph κ η).mpr ⟨hκ, heq⟩) hnot
        · exact Or.inr (Or.inl ⟨hκ, hgt, hneg⟩)
    · exact Or.inr (Or.inr hpos)

/-- Uniqueness of the delay-free type 2 center equilibrium whenever `0 < η` or
`0 < κ ∧ η_SN^{(2)}(κ) < η < 0`. -/
theorem existsUnique_type2CenterEquil {η κ : ℝ}
    (h : 0 < η ∨ (0 < κ ∧ type2SaddleNodeEtaFn κ < η ∧ η < 0)) :
    ∃! z : ℝ, IsType2Equilibrium η κ z ∧ IsDelayFreeType2Center κ z := by
  rcases h with hpos | ⟨hκ, hgt, hlt⟩
  · exact existsUnique_type2_of_eta_pos hpos
  · obtain ⟨z_c, z_s, hlt_cs, hset, hc, hsad⟩ := type2_delayFree_two_equilibria hκ hgt hlt
    have hzc_eq : IsType2Equilibrium η κ z_c := by
      have : z_c ∈ type2EquilibriumSet η κ := by rw [hset]; exact mem_insert z_c {z_s}
      exact this
    refine ⟨z_c, ⟨hzc_eq, hc⟩, fun z ⟨heq, hcz⟩ ↦ ?_⟩
    have hmem : z ∈ type2EquilibriumSet η κ := heq
    rw [hset] at hmem
    rcases hmem with rfl | rfl
    · rfl
    · exfalso; linarith [hcz.2, hsad.2]

/-- Uniqueness of the delay-free type 2 saddle equilibrium whenever
`0 < κ ∧ η_SN^{(2)}(κ) < η < 0`. -/
theorem existsUnique_type2SaddleEquil {η κ : ℝ} (hκ : 0 < κ)
    (hη_gt : type2SaddleNodeEtaFn κ < η) (hη_lt : η < 0) :
    ∃! z : ℝ, IsType2Equilibrium η κ z ∧ IsDelayFreeType2Saddle κ z := by
  obtain ⟨z_c, z_s, hlt_cs, hset, hc, hsad⟩ := type2_delayFree_two_equilibria hκ hη_gt hη_lt
  have hzs_eq : IsType2Equilibrium η κ z_s := by
    have : z_s ∈ type2EquilibriumSet η κ := by
      rw [hset]; exact mem_insert_of_mem z_c (mem_singleton z_s)
    exact this
  refine ⟨z_s, ⟨hzs_eq, hsad⟩, fun z ⟨heq, hsz⟩ ↦ ?_⟩
  have hmem : z ∈ type2EquilibriumSet η κ := heq
  rw [hset] at hmem
  rcases hmem with rfl | rfl
  · exfalso; linarith [hc.2, hsz.2]
  · rfl

/-- The unique delay-free type 2 center equilibrium `z_c⋆(κ, η) ∈ (-1, 1)` in the `N₂ = 1` and
`N₂ = 2` regions (set to `0` outside those regions). -/
noncomputable def type2CenterEquil (η κ : ℝ) : ℝ :=
  if h : 0 < η ∨ (0 < κ ∧ type2SaddleNodeEtaFn κ < η ∧ η < 0) then
    (existsUnique_type2CenterEquil h).choose
  else 0

lemma type2CenterEquil_def :
    type2CenterEquil = fun η κ ↦
      if h : 0 < η ∨ (0 < κ ∧ type2SaddleNodeEtaFn κ < η ∧ η < 0) then
        (existsUnique_type2CenterEquil h).choose
      else 0 := by
  rfl

/-- The unique delay-free type 2 saddle equilibrium `z_s⋆(κ, η) ∈ (-1, 1)` in the `N₂ = 2` region
`0 < κ ∧ η_SN^{(2)}(κ) < η < 0` (set to `0` outside that region). -/
noncomputable def type2SaddleEquil (η κ : ℝ) : ℝ :=
  if h : 0 < κ ∧ type2SaddleNodeEtaFn κ < η ∧ η < 0 then
    (existsUnique_type2SaddleEquil h.1 h.2.1 h.2.2).choose
  else 0

lemma type2SaddleEquil_def :
    type2SaddleEquil = fun η κ ↦
      if h : 0 < κ ∧ type2SaddleNodeEtaFn κ < η ∧ η < 0 then
        (existsUnique_type2SaddleEquil h.1 h.2.1 h.2.2).choose
      else 0 := by
  rfl

/-- Specification of `type2CenterEquil η κ`: it is a type 2 equilibrium and a delay-free center
whenever `0 < η` or `(0 < κ ∧ η_SN^{(2)}(κ) < η < 0)`. -/
theorem type2CenterEquil_spec {η κ : ℝ}
    (h : 0 < η ∨ (0 < κ ∧ type2SaddleNodeEtaFn κ < η ∧ η < 0)) :
    IsType2Equilibrium η κ (type2CenterEquil η κ) ∧
      IsDelayFreeType2Center κ (type2CenterEquil η κ) := by
  have heq : type2CenterEquil η κ = (existsUnique_type2CenterEquil h).choose := by
    simp only [type2CenterEquil, h, ↓reduceDIte]
  rw [heq]
  exact (existsUnique_type2CenterEquil h).choose_spec.1

/-- Uniqueness equality for `type2CenterEquil η κ`. -/
theorem type2CenterEquil_eq {η κ z : ℝ}
    (h : 0 < η ∨ (0 < κ ∧ type2SaddleNodeEtaFn κ < η ∧ η < 0))
    (heq : IsType2Equilibrium η κ z) (hc : IsDelayFreeType2Center κ z) :
    z = type2CenterEquil η κ := by
  have hdef : type2CenterEquil η κ = (existsUnique_type2CenterEquil h).choose := by
    simp only [type2CenterEquil, h, ↓reduceDIte]
  rw [hdef]
  exact (existsUnique_type2CenterEquil h).choose_spec.2 z ⟨heq, hc⟩

/-- Specification of `type2SaddleEquil η κ`: it is a type 2 equilibrium and a delay-free saddle
whenever `0 < κ ∧ η_SN^{(2)}(κ) < η < 0`. -/
theorem type2SaddleEquil_spec {η κ : ℝ} (hκ : 0 < κ)
    (hη_gt : type2SaddleNodeEtaFn κ < η) (hη_lt : η < 0) :
    IsType2Equilibrium η κ (type2SaddleEquil η κ) ∧
      IsDelayFreeType2Saddle κ (type2SaddleEquil η κ) := by
  have hcond : 0 < κ ∧ type2SaddleNodeEtaFn κ < η ∧ η < 0 := ⟨hκ, hη_gt, hη_lt⟩
  have heq : type2SaddleEquil η κ = (existsUnique_type2SaddleEquil hκ hη_gt hη_lt).choose := by
    simp only [type2SaddleEquil, hcond, and_self, ↓reduceDIte]
  rw [heq]
  exact (existsUnique_type2SaddleEquil hκ hη_gt hη_lt).choose_spec.1

/-- Uniqueness equality for `type2SaddleEquil η κ`. -/
theorem type2SaddleEquil_eq {η κ z : ℝ} (hκ : 0 < κ)
    (hη_gt : type2SaddleNodeEtaFn κ < η) (hη_lt : η < 0)
    (heq : IsType2Equilibrium η κ z) (hsad : IsDelayFreeType2Saddle κ z) :
    z = type2SaddleEquil η κ := by
  have hcond : 0 < κ ∧ type2SaddleNodeEtaFn κ < η ∧ η < 0 := ⟨hκ, hη_gt, hη_lt⟩
  have hdef : type2SaddleEquil η κ = (existsUnique_type2SaddleEquil hκ hη_gt hη_lt).choose := by
    simp only [type2SaddleEquil, hcond, and_self, ↓reduceDIte]
  rw [hdef]
  exact (existsUnique_type2SaddleEquil hκ hη_gt hη_lt).choose_spec.2 z ⟨heq, hsad⟩

/-- In the `N₂ = 2` region, `type2CenterEquil η κ < type2SaddleEquil η κ` and
`type2EquilibriumSet η κ = {type2CenterEquil η κ, type2SaddleEquil η κ}`. -/
theorem type2CenterEquil_lt_type2SaddleEquil {η κ : ℝ} (hκ : 0 < κ)
    (hη_gt : type2SaddleNodeEtaFn κ < η) (hη_lt : η < 0) :
    type2CenterEquil η κ < type2SaddleEquil η κ ∧
      type2EquilibriumSet η κ = {type2CenterEquil η κ, type2SaddleEquil η κ} := by
  obtain ⟨z_c, z_s, hlt, hset, hc, hsad⟩ := type2_delayFree_two_equilibria hκ hη_gt hη_lt
  have hzc_eq : IsType2Equilibrium η κ z_c := by
    have : z_c ∈ type2EquilibriumSet η κ := by rw [hset]; exact mem_insert z_c {z_s}
    exact this
  have hzs_eq : IsType2Equilibrium η κ z_s := by
    have : z_s ∈ type2EquilibriumSet η κ := by
      rw [hset]; exact mem_insert_of_mem z_c (mem_singleton z_s)
    exact this
  have h1 : z_c = type2CenterEquil η κ :=
    type2CenterEquil_eq (Or.inr ⟨hκ, hη_gt, hη_lt⟩) hzc_eq hc
  have h2 : z_s = type2SaddleEquil η κ :=
    type2SaddleEquil_eq hκ hη_gt hη_lt hzs_eq hsad
  rw [← h1, ← h2]
  exact ⟨hlt, hset⟩

end Papers.arxiv_2607_17645
