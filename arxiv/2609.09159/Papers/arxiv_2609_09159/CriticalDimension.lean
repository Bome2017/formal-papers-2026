module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Loftus, "Spectral origin of the
   topological gap exponent d + η: mechanism, kernel, decomposition, and scope",
   arXiv:2609.09159 (v1), https://arxiv.org/abs/2609.09159. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2609_09159.SpectralScaling

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Critical Dimension Criterion for the Spectral Integral Mechanism

Formalizes Section 3.4 (Eq. (9) and Theorem 1) of Matthew Loftus, "Spectral origin of the
topological gap exponent $d + \eta$: mechanism, kernel, decomposition, and scope",
`arXiv:2609.09159v1`, together with the sharp three-regime trichotomy at $\alpha = -2\eta$ and
compiling counterexamples at the boundary and non-2D regimes.

## Main declarations

* `criticalDim_lt_iff`, `criticalDim_eq_iff`, `criticalDim_gt_iff`: algebraic equivalences
  separating the infrared-dominated ($d < 2 + \eta$), marginal ($d = 2 + \eta$), and
  ultraviolet-dominated ($d > 2 + \eta$) regimes at $\alpha = -2\eta$.
* `criticalDim_lt_iff_eq_two_of_pos_of_lt_one`, `criticalDim_lt_iff_eq_two_and_pos`: confinement
  of $d < 2 + \eta$ to $d = 2$ for physical dimensions $d \geq 2$ and $\eta < 1$.
* `tendsto_radialSpectralIntegral_crit_ir`, `tendsto_radialSpectralIntegral_crit_marginal`,
  `tendsto_radialSpectralIntegral_crit_marginal_div_pow`, `tendsto_radialSpectralIntegral_crit_uv`:
  continuum radial spectral integral asymptotics at $\alpha = -2\eta$ in all three regimes.
* `latticePowerLawSpectralSum_crit_theta_ir`, `latticePowerLawSpectralSum_crit_theta_marginal`,
  `latticePowerLawSpectralSum_crit_theta_uv`: discrete Brillouin-zone two-sided $\Theta$-bounds
  at $\alpha = -2\eta$ in all three regimes.
* `radialSpectralIntegral_crit_gap_scaling_iff`,
  `radialSpectralIntegral_crit_gap_scaling_iff_of_ne_zero`,
  `latticePowerLawSpectralSum_crit_gap_theta_iff`,
  `latticePowerLawSpectralSum_crit_gap_theta_iff_of_ne_zero`: sharp necessary and sufficient
  characterizations of when $I(-2\eta) \sim L^{d + \eta}$ holds.
* `counterexample_radial_marginal_boundary_tendsto`,
  `counterexample_radial_marginal_boundary_unbounded`,
  `counterexample_lattice_marginal_boundary_unbounded`,
  `counterexample_radial_one_dim_ir_tendsto`, `counterexample_radial_one_dim_ir_unbounded`,
  `counterexample_lattice_one_dim_ir_unbounded`, `counterexample_radial_three_dim_zero_eta_scales`,
  `counterexample_lattice_three_dim_zero_eta_scales`: explicit counterexamples illustrating the
  scope conditions on Theorem 1.

## Source correspondence

Formalizes Section 3.4 (, , Theorem 1) of
Matthew Loftus, "Spectral origin of the topological gap exponent $d + \eta$: mechanism, kernel,
decomposition, and scope", `arXiv:2609.09159v1`
(`spectral_integral_mechanism.tex`).

## Formalization Notes

In `arXiv:2609.09159v1`, Section 3.4 (Theorem 1) states without dimension or boundary
restrictions that $I(-2\eta) \sim L^{d+\eta}$ holds iff $d < 2 + \eta$, and that for
$d \geq 2 + \eta$ the integral is UV-dominated with $I(-2\eta) \sim L^d$. Three scope conditions
are required:

1. **Marginal boundary $d = 2 + \eta$**: At $d = 2 + \eta$ (e.g. $d = 2, \eta = 0$), the radial
   exponent $p + d = d - 2 - \eta$ vanishes, placing the integral in the marginal logarithmic
   regime $I(-2\eta) \sim L^d \log L$ rather than $L^d$; in particular, $I(0) / L^2 \to \infty$
   (`counterexample_radial_marginal_boundary_unbounded`,
   `counterexample_lattice_marginal_boundary_unbounded`).
2. **Dimension $d = 2$ when $d < 2 + \eta$**: For $d < 2 + \eta$, Eq. (6) gives
   $I(-2\eta) \sim L^{2+\eta}$, matching $L^{d+\eta}$ iff $d = 2$ (so $\eta > 0$). For
   $d = 1, \eta = 1/4$, $1 < 2 + 1/4$ holds while $I(-1/2) \sim L^{9/4}$ rather than $L^{5/4}$
   (`counterexample_radial_one_dim_ir_unbounded`, `counterexample_lattice_one_dim_ir_unbounded`).
3. **Vanishing anomalous dimension $\eta = 0$ in $d \geq 3$**: For $\eta = 0$ and $d \geq 3$, UV
   dominance yields $I(0) \sim L^d = L^{d+0}$ despite $d > 2 + 0$
   (`counterexample_radial_three_dim_zero_eta_scales`,
   `counterexample_lattice_three_dim_zero_eta_scales`).

The sharp repaired theorems (`radialSpectralIntegral_crit_gap_scaling_iff`,
`latticePowerLawSpectralSum_crit_gap_theta_iff`, and their $\eta \neq 0$ corollaries) establish the
exact necessary and sufficient condition `(d = 2 ∧ 0 < η) ∨ (3 ≤ d ∧ η = 0)`.
-/

@[expose] public section

namespace Papers.arxiv_2609_09159

open Filter
open scoped Topology

/-! ### Critical dimension criterion, sharp repair, and counterexamples -/

/-- Critical dimension IR-dominance equivalence at `α = -2η`: `d - 2 - η < 0 ↔ d < 2 + η`. -/
theorem criticalDim_lt_iff (d η : ℝ) : d - 2 - η < 0 ↔ d < 2 + η := by
  constructor <;> intro h <;> linarith

/-- Critical dimension marginal-boundary equivalence at `α = -2η`: `d - 2 - η = 0 ↔ d = 2 + η`. -/
theorem criticalDim_eq_iff (d η : ℝ) : d - 2 - η = 0 ↔ d = 2 + η := by
  constructor <;> intro h <;> linarith

/-- Critical dimension UV-dominance equivalence at `α = -2η`: `0 < d - 2 - η ↔ 2 + η < d`. -/
theorem criticalDim_gt_iff (d η : ℝ) : 0 < d - 2 - η ↔ 2 + η < d := by
  constructor <;> intro h <;> linarith

/-- For physical dimensions `2 ≤ d` and `0 < η < 1`, `d < 2 + η ↔ d = 2`. -/
theorem criticalDim_lt_iff_eq_two_of_pos_of_lt_one {d : ℕ} {η : ℝ}
    (hd : 2 ≤ d) (hη₀ : 0 < η) (hη₁ : η < 1) :
    (d : ℝ) < 2 + η ↔ d = 2 := by
  constructor
  · intro hlt; by_contra hne
    have h3 : 3 ≤ d := by omega
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr h3
    linarith
  · rintro rfl; norm_num; exact hη₀

/-- For dimensions `2 ≤ d` and `η < 1`, `d < 2 + η ↔ d = 2 ∧ 0 < η`. -/
theorem criticalDim_lt_iff_eq_two_and_pos {d : ℕ} {η : ℝ}
    (hd : 2 ≤ d) (hη₁ : η < 1) :
    (d : ℝ) < 2 + η ↔ d = 2 ∧ 0 < η := by
  constructor
  · intro hlt
    have hd2 : d = 2 := by
      by_contra hne
      have h3 : 3 ≤ d := by omega
      have hd3 : (3 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr h3
      linarith
    subst hd2; exact ⟨rfl, by norm_num at hlt; exact hlt⟩
  · rintro ⟨rfl, hη₀⟩; norm_num; exact hη₀

/-- Continuum radial integral at `α = -2η` in the IR-dominated regime `d < 2 + η`. -/
theorem tendsto_radialSpectralIntegral_crit_ir {d : ℕ} {A η : ℝ}
    (hir : (d : ℝ) < 2 + η) :
    Tendsto (fun L : ℝ ↦ radialSpectralIntegral d A η (-2 * η) L / L ^ (2 + η)) atTop
      (nhds (A * sphereSurfaceArea d * (2 * Real.pi) ^ (-2 - η) / (2 + η - (d : ℝ)))) := by
  simpa only [show 2 - (-2 * η) - η = 2 + η by ring, show -2 * η - 2 + η = -2 - η by ring,
    show 2 - (-2 * η) - η - (d : ℝ) = 2 + η - (d : ℝ) by ring] using
    tendsto_radialSpectralIntegral_ir (d := d) (A := A) (η := η) (α := -2 * η) (by linarith)

/-- Continuum radial integral at `α = -2η` on the marginal boundary `d = 2 + η`. -/
theorem tendsto_radialSpectralIntegral_crit_marginal {d : ℕ} {A η : ℝ}
    (hmarg : (d : ℝ) = 2 + η) :
    Tendsto (fun L : ℝ ↦ radialSpectralIntegral d A η (-2 * η) L / (L ^ d * Real.log L)) atTop
      (nhds (A * sphereSurfaceArea d * (2 * Real.pi) ^ (-(d : ℝ)))) :=
  tendsto_radialSpectralIntegral_marginal (by linarith)

/-- Continuum radial integral at `α = -2η` on the marginal boundary `d = 2 + η`: `I / L^d → +∞`. -/
theorem tendsto_radialSpectralIntegral_crit_marginal_div_pow {d : ℕ} {A η : ℝ}
    (hd : 1 ≤ d) (hA : 0 < A) (hmarg : (d : ℝ) = 2 + η) :
    Tendsto (fun L : ℝ ↦ radialSpectralIntegral d A η (-2 * η) L / L ^ d) atTop atTop :=
  tendsto_radialSpectralIntegral_marginal_div_pow hd hA (by linarith)

/-- Continuum radial integral at `α = -2η` in the UV-dominated regime `2 + η < d`. -/
theorem tendsto_radialSpectralIntegral_crit_uv {d : ℕ} {A η : ℝ}
    (huv : 2 + η < (d : ℝ)) :
    Tendsto (fun L : ℝ ↦ radialSpectralIntegral d A η (-2 * η) L / L ^ d) atTop
      (nhds (A * sphereSurfaceArea d * (2 * Real.pi) ^ (-(d : ℝ)) / ((d : ℝ) - 2 - η))) := by
  simpa only [show (-2 * η) + (d : ℝ) - 2 + η = (d : ℝ) - 2 - η by ring] using
    tendsto_radialSpectralIntegral_uv (d := d) (A := A) (η := η) (α := -2 * η) (by linarith)

/-- Discrete lattice spectral sum at `α = -2η` in the IR-dominated regime `d < 2 + η`. -/
theorem latticePowerLawSpectralSum_crit_theta_ir {d : ℕ} {A η : ℝ}
    (hd : 1 ≤ d) (hA : 0 < A) (hir : (d : ℝ) < 2 + η) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ L : ℕ, 3 ≤ L →
        c₁ * (L : ℝ) ^ (2 + η) ≤ latticePowerLawSpectralSum d A η (-2 * η) L ∧
        latticePowerLawSpectralSum d A η (-2 * η) L ≤ c₂ * (L : ℝ) ^ (2 + η) := by
  obtain ⟨c₁, c₂, h1, h2, h3⟩ :=
    latticePowerLawSpectralSum_theta_ir hd hA (α := -2 * η) (by linarith)
  exact ⟨c₁, c₂, h1, h2, fun L hL ↦ by
    simpa only [show 2 - (-2 * η) - η = 2 + η by ring] using h3 L hL⟩

/-- Discrete lattice spectral sum at `α = -2η` on the marginal boundary `d = 2 + η`. -/
theorem latticePowerLawSpectralSum_crit_theta_marginal {d : ℕ} {A η : ℝ}
    (hd : 1 ≤ d) (hA : 0 < A) (hmarg : (d : ℝ) = 2 + η) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ L : ℕ, 3 ≤ L →
        c₁ * ((L : ℝ) ^ d * Real.log L) ≤ latticePowerLawSpectralSum d A η (-2 * η) L ∧
        latticePowerLawSpectralSum d A η (-2 * η) L ≤ c₂ * ((L : ℝ) ^ d * Real.log L) :=
  latticePowerLawSpectralSum_theta_marginal hd hA (by linarith)

/-- Discrete lattice spectral sum at `α = -2η` in the UV-dominated regime `2 + η < d`. -/
theorem latticePowerLawSpectralSum_crit_theta_uv {d : ℕ} {A η : ℝ}
    (hd : 1 ≤ d) (hA : 0 < A) (huv : 2 + η < (d : ℝ)) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ L : ℕ, 3 ≤ L →
        c₁ * (L : ℝ) ^ d ≤ latticePowerLawSpectralSum d A η (-2 * η) L ∧
        latticePowerLawSpectralSum d A η (-2 * η) L ≤ c₂ * (L : ℝ) ^ d :=
  latticePowerLawSpectralSum_theta_uv hd hA (by linarith)

private lemma not_rpow_ratio_sandwiched {N₀ : ℕ} {f g h : ℕ → ℝ} {c₁ c₂ k₁ k₂ r : ℝ}
    (hr : r ≠ 0) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hk₁ : 0 < k₁)
    (hg_pos : ∀ L : ℕ, N₀ ≤ L → 0 < g L)
    (h_eq : ∀ L : ℕ, N₀ ≤ L → h L = g L * (L : ℝ) ^ r)
    (hf_c : ∀ L : ℕ, N₀ ≤ L → c₁ * h L ≤ f L ∧ f L ≤ c₂ * h L)
    (hf_k : ∀ L : ℕ, N₀ ≤ L → k₁ * g L ≤ f L ∧ f L ≤ k₂ * g L) : False := by
  have hbound : ∀ L : ℕ, N₀ ≤ L → k₁ / c₂ ≤ (L : ℝ) ^ r ∧ (L : ℝ) ^ r ≤ k₂ / c₁ := by
    intro L hL
    have hg := hg_pos L hL; have heq := h_eq L hL
    refine ⟨(div_le_iff₀ hc₂).mpr (le_of_mul_le_mul_left ?_ hg),
      (le_div_iff₀ hc₁).mpr (le_of_mul_le_mul_left ?_ hg)⟩
    · linarith [heq ▸ (hf_k L hL).1.trans (hf_c L hL).2,
        show c₂ * (g L * (L : ℝ) ^ r) = g L * ((L : ℝ) ^ r * c₂) by ring]
    · linarith [heq ▸ (hf_c L hL).1.trans (hf_k L hL).2,
        show c₁ * (g L * (L : ℝ) ^ r) = g L * ((L : ℝ) ^ r * c₁) by ring]
  rcases lt_or_gt_of_ne hr with hneg | hpos
  · have h0 : Tendsto (fun L : ℝ ↦ L ^ r) atTop (nhds 0) := by
      simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hneg)
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.mp h0).2 (k₁ / c₂) (div_pos hk₁ hc₂))
    obtain ⟨L₀, hL₀⟩ := exists_nat_gt M
    have hL_ge : M ≤ ((max N₀ L₀ : ℕ) : ℝ) :=
      hL₀.le.trans (Nat.cast_le.mpr (le_max_right N₀ L₀))
    linarith [hM _ hL_ge, (hbound (max N₀ L₀) (le_max_left N₀ L₀)).1]
  · obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
      (tendsto_atTop.mp (tendsto_rpow_atTop hpos) (k₂ / c₁ + 1))
    obtain ⟨L₀, hL₀⟩ := exists_nat_gt M
    have hL_ge : M ≤ ((max N₀ L₀ : ℕ) : ℝ) :=
      hL₀.le.trans (Nat.cast_le.mpr (le_max_right N₀ L₀))
    linarith [hM _ hL_ge, (hbound (max N₀ L₀) (le_max_left N₀ L₀)).2]

private lemma not_log_ratio_sandwiched {d N₀ : ℕ} {η c₁ c₂ k₁ k₂ : ℝ}
    (hN₀ : 3 ≤ N₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hmarg : (d : ℝ) = 2 + η) (f : ℕ → ℝ)
    (hf_c : ∀ L : ℕ, N₀ ≤ L →
      c₁ * (L : ℝ) ^ ((d : ℝ) + η) ≤ f L ∧ f L ≤ c₂ * (L : ℝ) ^ ((d : ℝ) + η))
    (hf_k : ∀ L : ℕ, N₀ ≤ L →
      k₁ * ((L : ℝ) ^ d * Real.log L) ≤ f L ∧ f L ≤ k₂ * ((L : ℝ) ^ d * Real.log L)) :
    False := by
  rcases le_or_gt d 2 with hd2 | hd3
  · have hle_exp : (d : ℝ) + η ≤ (d : ℝ) := by
      have hd2' : (d : ℝ) ≤ 2 := Nat.cast_le.mpr hd2
      linarith
    let L := max N₀ (Nat.ceil (Real.exp (c₂ / k₁ + 1)))
    have hLN₀ : N₀ ≤ L := le_max_left N₀ _
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow_le : (L : ℝ) ^ ((d : ℝ) + η) ≤ (L : ℝ) ^ d := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega)) hle_exp
    have hchain := (hf_k L hLN₀).1.trans ((hf_c L hLN₀).2.trans
      (mul_le_mul_of_nonneg_left hpow_le hc₂.le))
    have hlog_le : Real.log L ≤ c₂ / k₁ := by
      rw [le_div_iff₀ hk₁]
      exact le_of_mul_le_mul_left (by linarith [show k₁ * ((L : ℝ) ^ d * Real.log L) =
        (L : ℝ) ^ d * (Real.log L * k₁) by ring]) (pow_pos hL_pos d)
    have hlog_gt : c₂ / k₁ + 1 ≤ Real.log L := by
      rw [← Real.log_exp (c₂ / k₁ + 1)]
      exact Real.log_le_log (Real.exp_pos _)
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right N₀ _)))
    linarith
  · have hd_sub : 0 < (d : ℝ) - 2 := by
      have h3 : 3 ≤ d := by omega
      have hd3' : (3 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr h3
      linarith
    obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp
      (_root_.isLittleO_log_rpow_atTop hd_sub).tendsto_div_nhds_zero).2
      (c₁ / k₂) (div_pos hc₁ hk₂))
    obtain ⟨L₀, hL₀⟩ := exists_nat_gt B
    let L := max N₀ L₀
    have hLN₀ : N₀ ≤ L := le_max_left N₀ L₀
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hL_ge : B ≤ (L : ℝ) := hL₀.le.trans (Nat.cast_le.mpr (le_max_right N₀ L₀))
    have hlt := hB L hL_ge
    have hdη : (L : ℝ) ^ ((d : ℝ) + η) = (L : ℝ) ^ d * (L : ℝ) ^ ((d : ℝ) - 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hL_pos]; congr 1; linarith
    have hchain := hdη ▸ (hf_c L hLN₀).1.trans (hf_k L hLN₀).2
    have hmul_le : c₁ * (L : ℝ) ^ ((d : ℝ) - 2) ≤ k₂ * Real.log L :=
      le_of_mul_le_mul_left (by linarith [show c₁ * ((L : ℝ) ^ d * (L : ℝ) ^ ((d : ℝ) - 2)) =
        (L : ℝ) ^ d * (c₁ * (L : ℝ) ^ ((d : ℝ) - 2)) by ring]) (pow_pos hL_pos d)
    have hge : c₁ / k₂ ≤ Real.log L / (L : ℝ) ^ ((d : ℝ) - 2) := by
      rw [div_le_div_iff₀ hk₂ (Real.rpow_pos_of_pos hL_pos _)]; linarith
    linarith

private lemma eventually_theta_of_tendsto_div {F G : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hG : ∀ L : ℕ, 3 ≤ L → 0 < G (L : ℝ))
    (hlim : Tendsto (fun L : ℝ ↦ F L / G L) atTop (nhds c)) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ L : ℕ, N₀ ≤ L → (c / 2) * G L ≤ F L ∧ F L ≤ (2 * c) * G L := by
  have h1 := Filter.eventually_atTop.mp ((tendsto_order.mp hlim).1 (c / 2) (by linarith))
  have h2 := Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 (2 * c) (by linarith))
  obtain ⟨M₁, hM₁⟩ := h1; obtain ⟨M₂, hM₂⟩ := h2
  obtain ⟨N, hN⟩ := exists_nat_gt (max M₁ M₂)
  refine ⟨max 3 N, le_max_left 3 N, fun L hL ↦ ?_⟩
  have hL3 : 3 ≤ L := (le_max_left 3 N).trans hL
  have hLN : (N : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr ((le_max_right 3 N).trans hL)
  have hM : max M₁ M₂ ≤ (L : ℝ) := hN.le.trans hLN
  have hGL := hG L hL3
  exact ⟨(le_div_iff₀ hGL).mp (hM₁ (L : ℝ) ((le_max_left M₁ M₂).trans hM)).le,
    (div_le_iff₀ hGL).mp (hM₂ (L : ℝ) ((le_max_right M₁ M₂).trans hM)).le⟩

private lemma not_theta_crit_gap_of_ne {d : ℕ} {η c₁ c₂ : ℝ}
    (hd : 1 ≤ d) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hnot : ¬ ((d = 2 ∧ 0 < η) ∨ (3 ≤ d ∧ η = 0)))
    (f : ℕ → ℝ)
    (hf_ir : (d : ℝ) < 2 + η → ∃ k₁ k₂ : ℝ, ∃ N₂ : ℕ, 3 ≤ N₂ ∧ 0 < k₁ ∧ k₁ ≤ k₂ ∧
      ∀ L : ℕ, N₂ ≤ L → k₁ * (L : ℝ) ^ (2 + η) ≤ f L ∧ f L ≤ k₂ * (L : ℝ) ^ (2 + η))
    (hf_marg : (d : ℝ) = 2 + η → ∃ k₁ k₂ : ℝ, ∃ N₂ : ℕ, 3 ≤ N₂ ∧ 0 < k₁ ∧ k₁ ≤ k₂ ∧
      ∀ L : ℕ, N₂ ≤ L →
        k₁ * ((L : ℝ) ^ d * Real.log L) ≤ f L ∧ f L ≤ k₂ * ((L : ℝ) ^ d * Real.log L))
    (hf_uv : 2 + η < (d : ℝ) → ∃ k₁ k₂ : ℝ, ∃ N₂ : ℕ, 3 ≤ N₂ ∧ 0 < k₁ ∧ k₁ ≤ k₂ ∧
      ∀ L : ℕ, N₂ ≤ L → k₁ * (L : ℝ) ^ d ≤ f L ∧ f L ≤ k₂ * (L : ℝ) ^ d)
    {N₁ : ℕ} (hN₁ : 3 ≤ N₁)
    (hc : ∀ L : ℕ, N₁ ≤ L →
      c₁ * (L : ℝ) ^ ((d : ℝ) + η) ≤ f L ∧ f L ≤ c₂ * (L : ℝ) ^ ((d : ℝ) + η)) :
    False := by
  rcases lt_trichotomy (d : ℝ) (2 + η) with hir | hmarg | huv
  · have hd_ne2 : d ≠ 2 := by
      rintro rfl; exact hnot (Or.inl ⟨rfl, by norm_num at hir; exact hir⟩)
    have hr_ne : (d : ℝ) - 2 ≠ 0 := fun h0 ↦
      hd_ne2 (Nat.cast_injective (by norm_num; linarith : (d : ℝ) = (2 : ℕ)))
    obtain ⟨k₁, k₂, N₂, _, hk₁_pos, _, hk⟩ := hf_ir hir
    exact not_rpow_ratio_sandwiched (N₀ := max N₁ N₂) hr_ne hc₁ hc₂ hk₁_pos
      (fun L _ ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
      (fun L _ ↦ by rw [← Real.rpow_add (Nat.cast_pos.mpr (by omega))]; congr 1; ring)
      (fun L hL ↦ hc L ((le_max_left N₁ N₂).trans hL))
      (fun L hL ↦ hk L ((le_max_right N₁ N₂).trans hL))
  · obtain ⟨k₁, k₂, N₂, _, hk₁_pos, hk_le, hk⟩ := hf_marg hmarg
    exact not_log_ratio_sandwiched (N₀ := max N₁ N₂) (le_max_of_le_left hN₁) hc₁ hc₂ hk₁_pos
      (lt_of_lt_of_le hk₁_pos hk_le) hmarg _
      (fun L hL ↦ hc L ((le_max_left N₁ N₂).trans hL))
      (fun L hL ↦ hk L ((le_max_right N₁ N₂).trans hL))
  · have hη_ne : η ≠ 0 := by
      intro hη0; subst hη0
      have hd_le2 : d ≤ 2 := by by_contra h3; exact hnot (Or.inr ⟨by omega, rfl⟩)
      have hd2' : (d : ℝ) ≤ 2 := Nat.cast_le.mpr hd_le2
      linarith
    obtain ⟨k₁, k₂, N₂, _, hk₁_pos, _, hk⟩ := hf_uv huv
    exact not_rpow_ratio_sandwiched (N₀ := max N₁ N₂) hη_ne hc₁ hc₂ hk₁_pos
      (fun L _ ↦ pow_pos (Nat.cast_pos.mpr (by omega)) d)
      (fun L _ ↦ by rw [← Real.rpow_natCast, ← Real.rpow_add (Nat.cast_pos.mpr (by omega))])
      (fun L hL ↦ hc L ((le_max_left N₁ N₂).trans hL))
      (fun L hL ↦ hk L ((le_max_right N₁ N₂).trans hL))

/-- Sharp characterization of when `I_cont(-2η) / L^{d + η}` converges to a positive limit
(`1 ≤ d`, `0 < A`): iff `(d = 2 ∧ 0 < η) ∨ (3 ≤ d ∧ η = 0)`. -/
theorem radialSpectralIntegral_crit_gap_scaling_iff {d : ℕ} {A η : ℝ}
    (hd : 1 ≤ d) (hA : 0 < A) :
    (∃ c : ℝ, 0 < c ∧
      Tendsto (fun L : ℝ ↦ radialSpectralIntegral d A η (-2 * η) L / L ^ ((d : ℝ) + η))
        atTop (nhds c)) ↔
      (d = 2 ∧ 0 < η) ∨ (3 ≤ d ∧ η = 0) := by
  have homega : 0 < sphereSurfaceArea d := sphereSurfaceArea_pos hd
  have hpi : 0 < 2 * Real.pi := by positivity
  constructor
  · rintro ⟨c, hc_pos, hc_lim⟩
    by_contra hnot
    obtain ⟨N₁, hN₁, hc⟩ := eventually_theta_of_tendsto_div
      (F := fun L : ℝ ↦ radialSpectralIntegral d A η (-2 * η) L)
      (G := fun L : ℝ ↦ L ^ ((d : ℝ) + η)) hc_pos
      (fun (L : ℕ) (hL : 3 ≤ L) ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _) hc_lim
    exact not_theta_crit_gap_of_ne hd (half_pos hc_pos) (mul_pos two_pos hc_pos) hnot
      (fun L ↦ radialSpectralIntegral d A η (-2 * η) L)
      (fun hir ↦ by
        let c₀ := A * sphereSurfaceArea d * (2 * Real.pi) ^ (-2 - η) / (2 + η - (d : ℝ))
        have hc₀ : 0 < c₀ :=
          div_pos (mul_pos (mul_pos hA homega) (Real.rpow_pos_of_pos hpi _)) (sub_pos.mpr hir)
        obtain ⟨N₂, hN₂, hk⟩ := eventually_theta_of_tendsto_div
          (F := fun L : ℝ ↦ radialSpectralIntegral d A η (-2 * η) L)
          (G := fun L : ℝ ↦ L ^ (2 + η)) hc₀
          (fun (L : ℕ) (hL : 3 ≤ L) ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
          (tendsto_radialSpectralIntegral_crit_ir (d := d) (A := A) (η := η) hir)
        exact ⟨c₀ / 2, 2 * c₀, N₂, hN₂, half_pos hc₀, by linarith, hk⟩)
      (fun hmarg ↦ by
        let c₀ := A * sphereSurfaceArea d * (2 * Real.pi) ^ (-(d : ℝ))
        have hc₀ : 0 < c₀ := mul_pos (mul_pos hA homega) (Real.rpow_pos_of_pos hpi _)
        obtain ⟨N₂, hN₂, hk⟩ := eventually_theta_of_tendsto_div
          (F := fun L : ℝ ↦ radialSpectralIntegral d A η (-2 * η) L)
          (G := fun L : ℝ ↦ L ^ d * Real.log L) hc₀
          (fun (L : ℕ) (hL : 3 ≤ L) ↦ mul_pos (pow_pos (Nat.cast_pos.mpr (by omega)) d)
            (Real.log_pos (Nat.one_lt_cast.mpr (by omega))))
          (tendsto_radialSpectralIntegral_crit_marginal (d := d) (A := A) (η := η) hmarg)
        exact ⟨c₀ / 2, 2 * c₀, N₂, hN₂, half_pos hc₀, by linarith, hk⟩)
      (fun huv ↦ by
        let c₀ := A * sphereSurfaceArea d * (2 * Real.pi) ^ (-(d : ℝ)) / ((d : ℝ) - 2 - η)
        have hc₀ : 0 < c₀ :=
          div_pos (mul_pos (mul_pos hA homega) (Real.rpow_pos_of_pos hpi _)) (by linarith)
        obtain ⟨N₂, hN₂, hk⟩ := eventually_theta_of_tendsto_div
          (F := fun L : ℝ ↦ radialSpectralIntegral d A η (-2 * η) L)
          (G := fun L : ℝ ↦ L ^ d) hc₀
          (fun (L : ℕ) (hL : 3 ≤ L) ↦ pow_pos (Nat.cast_pos.mpr (by omega)) d)
          (tendsto_radialSpectralIntegral_crit_uv (d := d) (A := A) (η := η) huv)
        exact ⟨c₀ / 2, 2 * c₀, N₂, hN₂, half_pos hc₀, by linarith, hk⟩)
      hN₁ hc
  · rintro (⟨rfl, hη⟩ | ⟨hd3, rfl⟩)
    · have hir : ((2 : ℕ) : ℝ) < 2 + η := by norm_num; exact hη
      refine ⟨A * sphereSurfaceArea 2 * (2 * Real.pi) ^ (-2 - η) / (2 + η - ((2 : ℕ) : ℝ)),
        div_pos (mul_pos (mul_pos hA homega) (Real.rpow_pos_of_pos hpi _)) (sub_pos.mpr hir), ?_⟩
      simpa only [show 2 + η = ((2 : ℕ) : ℝ) + η by norm_num] using
        tendsto_radialSpectralIntegral_crit_ir (d := 2) (A := A) (η := η) hir
    · have h3 : 3 ≤ d := hd3
      have huv : 2 + (0 : ℝ) < (d : ℝ) := by
        have hd3' : (3 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr h3
        linarith
      refine ⟨A * sphereSurfaceArea d * (2 * Real.pi) ^ (-(d : ℝ)) / ((d : ℝ) - 2 - 0),
        div_pos (mul_pos (mul_pos hA homega) (Real.rpow_pos_of_pos hpi _)) (by linarith), ?_⟩
      simpa only [mul_zero, neg_zero, add_zero, Real.rpow_natCast] using
        tendsto_radialSpectralIntegral_crit_uv (d := d) (A := A) (η := 0) huv

/-- For `η ≠ 0` (`1 ≤ d`, `0 < A`), `I_cont(-2η) / L^{d + η}` converges to a positive limit
iff `d = 2 ∧ 0 < η`. -/
theorem radialSpectralIntegral_crit_gap_scaling_iff_of_ne_zero {d : ℕ} {A η : ℝ}
    (hd : 1 ≤ d) (hA : 0 < A) (hη : η ≠ 0) :
    (∃ c : ℝ, 0 < c ∧
      Tendsto (fun L : ℝ ↦ radialSpectralIntegral d A η (-2 * η) L / L ^ ((d : ℝ) + η))
        atTop (nhds c)) ↔
      d = 2 ∧ 0 < η := by
  rw [radialSpectralIntegral_crit_gap_scaling_iff hd hA]; simp [hη]

/-- Sharp characterization of when `I_lat(-2η)` satisfies two-sided $\Theta(L^{d + η})$ bounds
(`1 ≤ d`, `0 < A`): iff `(d = 2 ∧ 0 < η) ∨ (3 ≤ d ∧ η = 0)`. -/
theorem latticePowerLawSpectralSum_crit_gap_theta_iff {d : ℕ} {A η : ℝ}
    (hd : 1 ≤ d) (hA : 0 < A) :
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ L : ℕ, 3 ≤ L →
        c₁ * (L : ℝ) ^ ((d : ℝ) + η) ≤ latticePowerLawSpectralSum d A η (-2 * η) L ∧
        latticePowerLawSpectralSum d A η (-2 * η) L ≤ c₂ * (L : ℝ) ^ ((d : ℝ) + η)) ↔
      (d = 2 ∧ 0 < η) ∨ (3 ≤ d ∧ η = 0) := by
  constructor
  · rintro ⟨c₁, c₂, hc₁_pos, hc_le, hc⟩
    by_contra hnot
    exact not_theta_crit_gap_of_ne hd hc₁_pos (lt_of_lt_of_le hc₁_pos hc_le) hnot
      (fun L ↦ latticePowerLawSpectralSum d A η (-2 * η) L)
      (fun hir ↦ by
        obtain ⟨k₁, k₂, hk₁, hk_le, hk⟩ := latticePowerLawSpectralSum_crit_theta_ir hd hA hir
        exact ⟨k₁, k₂, 3, le_rfl, hk₁, hk_le, hk⟩)
      (fun hmarg ↦ by
        obtain ⟨k₁, k₂, hk₁, hk_le, hk⟩ :=
          latticePowerLawSpectralSum_crit_theta_marginal hd hA hmarg
        exact ⟨k₁, k₂, 3, le_rfl, hk₁, hk_le, hk⟩)
      (fun huv ↦ by
        obtain ⟨k₁, k₂, hk₁, hk_le, hk⟩ := latticePowerLawSpectralSum_crit_theta_uv hd hA huv
        exact ⟨k₁, k₂, 3, le_rfl, hk₁, hk_le, hk⟩)
      le_rfl hc
  · rintro (⟨rfl, hη⟩ | ⟨hd3, rfl⟩)
    · simpa using latticePowerLawSpectralSum_crit_theta_ir (by omega : 1 ≤ 2) hA
        (by norm_num; exact hη)
    · have huv : 2 + (0 : ℝ) < (d : ℝ) := by
        have hd3' : (3 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd3
        linarith
      simpa only [mul_zero, neg_zero, add_zero, Real.rpow_natCast] using
        latticePowerLawSpectralSum_crit_theta_uv hd hA huv

/-- For `η ≠ 0` (`1 ≤ d`, `0 < A`), `I_lat(-2η)` has $\Theta(L^{d + η})$ bounds
iff `d = 2 ∧ 0 < η`. -/
theorem latticePowerLawSpectralSum_crit_gap_theta_iff_of_ne_zero {d : ℕ} {A η : ℝ}
    (hd : 1 ≤ d) (hA : 0 < A) (hη : η ≠ 0) :
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ L : ℕ, 3 ≤ L →
        c₁ * (L : ℝ) ^ ((d : ℝ) + η) ≤ latticePowerLawSpectralSum d A η (-2 * η) L ∧
        latticePowerLawSpectralSum d A η (-2 * η) L ≤ c₂ * (L : ℝ) ^ ((d : ℝ) + η)) ↔
      d = 2 ∧ 0 < η := by
  rw [latticePowerLawSpectralSum_crit_gap_theta_iff hd hA]; simp [hη]

private lemma unbounded_of_tendsto_div_atTop {f g : ℝ → ℝ}
    (hg : ∀ L : ℝ, 2 * Real.pi < L → 0 < g L)
    (htop : Tendsto (fun L : ℝ ↦ f L / g L) atTop atTop) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 2 * Real.pi < L → f L ≤ C * g L := by
  rintro ⟨C, _, hC⟩
  obtain ⟨L, hge, hL⟩ := ((tendsto_atTop.mp htop (C + 1)).and
    (eventually_gt_atTop (2 * Real.pi))).exists
  have h1 : (C + 1) * g L ≤ f L := (le_div_iff₀ (hg L hL)).mp hge
  linarith [hC L hL, hg L hL]

/-- Counterexample (marginal boundary `d = 2, η = 0`, continuum): `2 ≥ 2 + 0` holds, yet
`I_cont(0) / L^2` diverges to `+∞` as `L → ∞`. -/
theorem counterexample_radial_marginal_boundary_tendsto :
    ((2 : ℕ) : ℝ) ≥ 2 + 0 ∧
      Tendsto (fun L : ℝ ↦ radialSpectralIntegral 2 1 0 0 L / L ^ 2) atTop atTop := by
  refine ⟨by norm_num, ?_⟩
  simpa using tendsto_radialSpectralIntegral_crit_marginal_div_pow
    (d := 2) (A := 1) (η := 0) (by omega) zero_lt_one (by norm_num)

/-- Counterexample (marginal boundary `d = 2, η = 0`, continuum): `I_cont(0)` is not `O(L^2)`. -/
theorem counterexample_radial_marginal_boundary_unbounded :
    ((2 : ℕ) : ℝ) ≥ 2 + 0 ∧
      ¬ ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 2 * Real.pi < L →
        radialSpectralIntegral 2 1 0 0 L ≤ C * L ^ 2 :=
  ⟨by norm_num, unbounded_of_tendsto_div_atTop
    (fun L hL ↦ pow_pos (lt_trans (by positivity) hL) 2)
    counterexample_radial_marginal_boundary_tendsto.2⟩

/-- Counterexample (marginal boundary `d = 2, η = 0`, discrete lattice):
`I_lat(0)` is not `O(L^2)`. -/
theorem counterexample_lattice_marginal_boundary_unbounded :
    ((2 : ℕ) : ℝ) ≥ 2 + 0 ∧
      ¬ ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 3 ≤ L →
        latticePowerLawSpectralSum 2 1 0 0 L ≤ C * (L : ℝ) ^ 2 := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨C, _, hC⟩
  obtain ⟨c₁, _, hc₁_pos, _, hk⟩ :=
    latticePowerLawSpectralSum_crit_theta_marginal (d := 2) (A := 1) (η := 0)
      (by omega) zero_lt_one (by norm_num)
  let L := max 3 (Nat.ceil (Real.exp (C / c₁ + 1)))
  have hL3 : 3 ≤ L := le_max_left 3 _
  have h1 : c₁ * ((L : ℝ) ^ 2 * Real.log L) ≤ latticePowerLawSpectralSum 2 1 0 0 L := by
    simpa using (hk L hL3).1
  have h2 := hC L hL3
  have hlog_le : Real.log L ≤ C / c₁ := by
    rw [le_div_iff₀ hc₁_pos]
    exact le_of_mul_le_mul_left (by linarith [show c₁ * ((L : ℝ) ^ 2 * Real.log L) =
      (L : ℝ) ^ 2 * (Real.log L * c₁) by ring]) (pow_pos (Nat.cast_pos.mpr (by omega)) 2)
  have hlog_gt : C / c₁ + 1 ≤ Real.log L := by
    rw [← Real.log_exp (C / c₁ + 1)]
    exact Real.log_le_log (Real.exp_pos _)
      ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 3 _))
  linarith

/-- Counterexample (non-2D IR case `d = 1, η = 1/4`, continuum): `I_cont(-1/2) / L^{5/4} → +∞`. -/
theorem counterexample_radial_one_dim_ir_tendsto :
    ((1 : ℕ) : ℝ) < 2 + 1 / 4 ∧
      Tendsto (fun L : ℝ ↦ radialSpectralIntegral 1 1 (1 / 4) (-1 / 2) L /
        L ^ (1 + 1 / 4 : ℝ)) atTop atTop := by
  refine ⟨by norm_num, ?_⟩
  have hlim := tendsto_radialSpectralIntegral_crit_ir (d := 1) (A := 1) (η := 1 / 4) (by norm_num)
  have hlim_pos :
      0 < 1 * sphereSurfaceArea 1 * (2 * Real.pi) ^ (-2 - (1 / 4 : ℝ)) /
        (2 + (1 / 4 : ℝ) - ((1 : ℕ) : ℝ)) := by
    have := sphereSurfaceArea_pos (by omega : 1 ≤ 1)
    have : 0 < 2 * Real.pi := by positivity
    positivity
  have hprod :
      Tendsto (fun L : ℝ ↦
        (radialSpectralIntegral 1 1 (1 / 4) (-1 / 2) L / L ^ (2 + (1 / 4 : ℝ))) * L)
        atTop atTop := by
    rw [show (-2 * (1 / 4 : ℝ)) = -1 / 2 by norm_num] at hlim
    exact hlim.pos_mul_atTop hlim_pos tendsto_id
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  have hsplit : L ^ (2 + (1 / 4 : ℝ)) = L ^ (1 + 1 / 4 : ℝ) * L := by
    rw [show (2 + (1 / 4 : ℝ)) = (1 + 1 / 4 : ℝ) + 1 by norm_num, Real.rpow_add hL, Real.rpow_one]
  rw [hsplit, ← div_div, div_mul_cancel₀ _ hL.ne']

/-- Counterexample (non-2D IR case `d = 1, η = 1/4`, continuum):
`I_cont(-1/2)` is not `O(L^{5/4})`. -/
theorem counterexample_radial_one_dim_ir_unbounded :
    ((1 : ℕ) : ℝ) < 2 + 1 / 4 ∧
      ¬ ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 2 * Real.pi < L →
        radialSpectralIntegral 1 1 (1 / 4) (-1 / 2) L ≤ C * L ^ (1 + 1 / 4 : ℝ) :=
  ⟨by norm_num, unbounded_of_tendsto_div_atTop
    (fun L hL ↦ Real.rpow_pos_of_pos (lt_trans (by positivity) hL) _)
    counterexample_radial_one_dim_ir_tendsto.2⟩

/-- Counterexample (non-2D IR case `d = 1, η = 1/4`, discrete lattice):
`I_lat(-1/2)` is not `O(L^{5/4})`. -/
theorem counterexample_lattice_one_dim_ir_unbounded :
    ((1 : ℕ) : ℝ) < 2 + 1 / 4 ∧
      ¬ ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 3 ≤ L →
        latticePowerLawSpectralSum 1 1 (1 / 4) (-1 / 2) L ≤ C * (L : ℝ) ^ (1 + 1 / 4 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨C, _, hC⟩
  obtain ⟨c₁, _, hc₁_pos, _, hk⟩ :=
    latticePowerLawSpectralSum_crit_theta_ir (d := 1) (A := 1) (η := 1 / 4)
      (by omega) zero_lt_one (by norm_num)
  let L := max 3 (Nat.ceil (C / c₁) + 1)
  have hL3 : 3 ≤ L := le_max_left 3 _
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_pos : (0 : ℝ) < (L : ℝ) ^ (1 + 1 / 4 : ℝ) := Real.rpow_pos_of_pos hL_pos _
  have h1 : c₁ * (L : ℝ) ^ (2 + (1 / 4 : ℝ)) ≤
      latticePowerLawSpectralSum 1 1 (1 / 4) (-1 / 2) L := by
    simpa only [show (-2 * (1 / 4 : ℝ)) = -1 / 2 by norm_num] using (hk L hL3).1
  have h2 := hC L hL3
  have hsplit : (L : ℝ) ^ (2 + (1 / 4 : ℝ)) = (L : ℝ) ^ (1 + 1 / 4 : ℝ) * (L : ℝ) := by
    rw [show (2 + (1 / 4 : ℝ)) = (1 + 1 / 4 : ℝ) + 1 by norm_num, Real.rpow_add hL_pos,
      Real.rpow_one]
  have hchain := hsplit ▸ h1.trans h2
  have hL_le : (L : ℝ) ≤ C / c₁ := by
    rw [le_div_iff₀ hc₁_pos]
    exact le_of_mul_le_mul_left (by linarith [show c₁ * ((L : ℝ) ^ (1 + 1 / 4 : ℝ) * (L : ℝ)) =
      (L : ℝ) ^ (1 + 1 / 4 : ℝ) * ((L : ℝ) * c₁) by ring]) hpow_pos
  have hL_gt : C / c₁ < (L : ℝ) := by
    have hceil : C / c₁ < (Nat.ceil (C / c₁) : ℝ) + 1 := by linarith [Nat.le_ceil (C / c₁)]
    have hmax : ((Nat.ceil (C / c₁) + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast le_max_right 3 (Nat.ceil (C / c₁) + 1)
    push_cast at hmax; linarith
  linarith

/-- Counterexample (`d = 3, η = 0`, continuum): `¬ (3 < 2 + 0)`, yet `I_cont(0) / L^{3 + 0}`
converges to a positive limit because UV dominance gives `L^d = L^{d + 0}` when `η = 0`. -/
theorem counterexample_radial_three_dim_zero_eta_scales :
    ¬ (((3 : ℕ) : ℝ) < 2 + 0) ∧
      ∃ c : ℝ, 0 < c ∧
        Tendsto (fun L : ℝ ↦ radialSpectralIntegral 3 1 0 (-2 * 0) L / L ^ ((3 : ℝ) + 0))
          atTop (nhds c) :=
  ⟨by norm_num,
   (radialSpectralIntegral_crit_gap_scaling_iff (by omega : 1 ≤ 3) zero_lt_one (η := 0)).mpr
     (Or.inr ⟨le_rfl, rfl⟩)⟩

/-- Counterexample (`d = 3, η = 0`, discrete lattice): `¬ (3 < 2 + 0)`, yet `I_lat(0)` satisfies
two-sided `Θ(L^{3 + 0})` bounds. -/
theorem counterexample_lattice_three_dim_zero_eta_scales :
    ¬ (((3 : ℕ) : ℝ) < 2 + 0) ∧
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
        ∀ L : ℕ, 3 ≤ L →
          c₁ * (L : ℝ) ^ ((3 : ℝ) + 0) ≤ latticePowerLawSpectralSum 3 1 0 (-2 * 0) L ∧
          latticePowerLawSpectralSum 3 1 0 (-2 * 0) L ≤ c₂ * (L : ℝ) ^ ((3 : ℝ) + 0) :=
  ⟨by norm_num,
   (latticePowerLawSpectralSum_crit_gap_theta_iff (by omega : 1 ≤ 3) zero_lt_one (η := 0)).mpr
     (Or.inr ⟨le_rfl, rfl⟩)⟩

end Papers.arxiv_2609_09159
