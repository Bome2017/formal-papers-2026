module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Poland, Gordon Rogelberg, "Maximally
   heavy dynamics in the causal diamond", arXiv:2603.28853 (v1),
   https://arxiv.org/abs/2603.28853v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Papers.arxiv_2603_28853.Defs

import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Path-Independent Combinations, Monodromy, Cross-Ratio Inversion, and 2D Conformal Blocks

Formalizes the path-independent radial combinations (`\label{eq:path-ind}`, `main.tex:321-328`)
and the monodromy, cross-ratio inversion, and 1D/2D conformal block identities of Section 4.2
(`main.tex:1508-1540`) of Poland and Rogelberg, `arXiv:2603.28853v1`, under standard Lean axioms.

## Main declarations

- `pathIndepPair`, `pathIndepPair_eq_ofReal`, `radialMonomial_symm_eq_pathIndepPair`:
  path-independent pairing $(\rho/\bar{\rho})^{k/2} + (\bar{\rho}/\rho)^{k/2}$, its factorization
  $(\rho\bar{\rho})^{-k/2}(\rho^k + \bar{\rho}^k)$, and symmetrized radial-monomial expansion.
- `radialProductAnalytic_monodromy`, `pathIndepPairAnalytic_monodromy`,
  `chiralRadialSum_trivialMonodromy_iff`, `chiralRadialSum_even_halfMonodromy_iff`:
  analytic continuation under $(\theta_1, \theta_2) \mapsto (\theta_1 + 2\pi, \theta_2 - 2\pi)$,
  proving trivial monodromy of $\rho^{\Delta_\phi} + \bar{\rho}^{\Delta_\phi}$ iff
  $\Delta_\phi \in \mathbb{Z}$ (Bose half-twist iff $\Delta_\phi \in 2\mathbb{Z}$).
- `zOfUV`, `zBarOfUV`, `zOfUV_mul_zBarOfUV`, `one_sub_zOfUV_mul_one_sub_zBarOfUV`,
  `zOfUV_prod_eq`, `zBarOfUV_prod_eq`: inverse cross-ratio coordinate formulas $(u, v) \mapsto
  (z, \bar{z})$ and their quadratic verification.
- `conformalBlock1D`, `hasSum_conformalBlock1D`, `conformalBlock2D`, `conformalBlock2D_chiral`,
  `conformalBlock2D_spin_neg`: standard 1D hypergeometric conformal block $k_h(z) =
  z^h {}_2F_1(h, h; 2h; z)$ on $|z| < 1$ and symmetrized 2D global conformal block
  $G_{\Delta, \ell}(z, \bar{z})$.

## Source correspondence

- `\label{eq:path-ind}` (`main.tex:321-328, 1510-1512`): `pathIndepPair`,
  `pathIndepPair_eq_ofReal`, `radialMonomial_symm_eq_pathIndepPair`,
  `chiralRadialSum_trivialMonodromy_iff`.
- `main.tex:1514-1520`: `chiralRadialSum_even_halfMonodromy_iff`, `zOfUV`, `zBarOfUV`,
  `zOfUV_mul_zBarOfUV`, `one_sub_zOfUV_mul_one_sub_zBarOfUV`.
- `main.tex:1538-1540`: `conformalBlock1D`, `hasSum_conformalBlock1D`, `conformalBlock2D`,
  `conformalBlock2D_chiral`, `conformalBlock2D_spin_neg`.
-/

public section

namespace Papers.arxiv_2603_28853

open Complex Filter Real

/-! ### 1. Path-independent radial combinations -/

/-- Path-independent radial ratio pairing
$(\rho_1 / \rho_2)^{k/2} + (\rho_2 / \rho_1)^{k/2}$ (`\label{eq:path-ind}`). -/
noncomputable def pathIndepPair (k : ℤ) (r₁ r₂ : ℂ) : ℂ :=
  (r₁ / r₂) ^ ((k : ℂ) / 2) + (r₂ / r₁) ^ ((k : ℂ) / 2)

theorem pathIndepPair_def :
    pathIndepPair = fun (k : ℤ) (r₁ r₂ : ℂ) ↦
      (r₁ / r₂) ^ ((k : ℂ) / 2) + (r₂ / r₁) ^ ((k : ℂ) / 2) := by rfl

@[simp, grind =] theorem pathIndepPair_apply (k : ℤ) (r₁ r₂ : ℂ) :
    pathIndepPair k r₁ r₂ = (r₁ / r₂) ^ ((k : ℂ) / 2) + (r₂ / r₁) ^ ((k : ℂ) / 2) := by rfl

theorem pathIndepPair_swap (k : ℤ) (r₁ r₂ : ℂ) :
    pathIndepPair k r₂ r₁ = pathIndepPair k r₁ r₂ := by
  simp only [pathIndepPair_apply, add_comm]

theorem pathIndepPair_neg (k : ℤ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    pathIndepPair (-k) (r₁ : ℂ) (r₂ : ℂ) = pathIndepPair k (r₁ : ℂ) (r₂ : ℂ) := by
  have h12 : (0 : ℝ) < r₁ / r₂ := div_pos hr₁ hr₂
  have h21 : (0 : ℝ) < r₂ / r₁ := div_pos hr₂ hr₁
  simp only [pathIndepPair_apply, ← Complex.ofReal_div, Int.cast_neg, neg_div]
  rw [show ((k : ℂ) / 2 : ℂ) = (((k : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
    show -(((k : ℝ) / 2 : ℝ) : ℂ) = ((-((k : ℝ) / 2) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow h12.le, ← Complex.ofReal_cpow h21.le,
    ← Complex.ofReal_cpow h12.le, ← Complex.ofReal_cpow h21.le,
    Real.rpow_neg h12.le, Real.rpow_neg h21.le,
    ← Real.inv_rpow h12.le, ← Real.inv_rpow h21.le, inv_div, inv_div, add_comm]

theorem pathIndepPair_zero (r₁ r₂ : ℂ) :
    pathIndepPair 0 r₁ r₂ = 2 := by
  simp [pathIndepPair_apply]; norm_num

theorem pathIndepPair_diag (k : ℤ) {r : ℂ} (hr : r ≠ 0) :
    pathIndepPair k r r = 2 := by
  simp [pathIndepPair_apply, div_self hr]; norm_num

/-- Exact real factorization $(\rho_1/\rho_2)^{k/2} + (\rho_2/\rho_1)^{k/2} =
(\rho_1 \rho_2)^{-k/2}(\rho_1^k + \rho_2^k)$ (`main.tex:1510`). -/
theorem pathIndepPair_real_eq (k : ℤ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (r₁ / r₂) ^ ((k : ℝ) / 2) + (r₂ / r₁) ^ ((k : ℝ) / 2) =
      (r₁ * r₂) ^ (-((k : ℝ) / 2)) * (r₁ ^ k + r₂ ^ k) := by
  have hk1 : -((k : ℝ) / 2) + (k : ℝ) = (k : ℝ) / 2 := by ring
  have h1 : (r₁ * r₂) ^ (-((k : ℝ) / 2)) * r₁ ^ k = (r₁ / r₂) ^ ((k : ℝ) / 2) := by
    calc (r₁ * r₂) ^ (-((k : ℝ) / 2)) * r₁ ^ k
        = (r₁ ^ (-((k : ℝ) / 2)) * r₂ ^ (-((k : ℝ) / 2))) * r₁ ^ (k : ℝ) := by
          rw [Real.mul_rpow hr₁.le hr₂.le, Real.rpow_intCast]
      _ = (r₁ ^ (-((k : ℝ) / 2)) * r₁ ^ (k : ℝ)) * (r₂ ^ ((k : ℝ) / 2))⁻¹ := by
          rw [Real.rpow_neg hr₂.le]; ring
      _ = r₁ ^ ((k : ℝ) / 2) / r₂ ^ ((k : ℝ) / 2) := by
          rw [← Real.rpow_add hr₁, hk1, ← div_eq_mul_inv]
      _ = (r₁ / r₂) ^ ((k : ℝ) / 2) := by rw [Real.div_rpow hr₁.le hr₂.le]
  have h2 : (r₁ * r₂) ^ (-((k : ℝ) / 2)) * r₂ ^ k = (r₂ / r₁) ^ ((k : ℝ) / 2) := by
    calc (r₁ * r₂) ^ (-((k : ℝ) / 2)) * r₂ ^ k
        = (r₁ ^ (-((k : ℝ) / 2)) * r₂ ^ (-((k : ℝ) / 2))) * r₂ ^ (k : ℝ) := by
          rw [Real.mul_rpow hr₁.le hr₂.le, Real.rpow_intCast]
      _ = (r₂ ^ (-((k : ℝ) / 2)) * r₂ ^ (k : ℝ)) * (r₁ ^ ((k : ℝ) / 2))⁻¹ := by
          rw [Real.rpow_neg hr₁.le]; ring
      _ = r₂ ^ ((k : ℝ) / 2) / r₁ ^ ((k : ℝ) / 2) := by
          rw [← Real.rpow_add hr₂, hk1, ← div_eq_mul_inv]
      _ = (r₂ / r₁) ^ ((k : ℝ) / 2) := by rw [Real.div_rpow hr₂.le hr₁.le]
  rw [mul_add, h1, h2]

/-- Complex factorization $(\rho_1/\rho_2)^{k/2} + (\rho_2/\rho_1)^{k/2} =
(\rho_1 \rho_2)^{-k/2}(\rho_1^k + \rho_2^k)$ on positive reals (`main.tex:1510`). -/
theorem pathIndepPair_eq_ofReal (k : ℤ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    pathIndepPair k (r₁ : ℂ) (r₂ : ℂ) =
      ((r₁ * r₂ : ℝ) : ℂ) ^ (-((k : ℂ) / 2)) * ((r₁ : ℂ) ^ k + (r₂ : ℂ) ^ k) := by
  rw [pathIndepPair_apply, ← Complex.ofReal_div, ← Complex.ofReal_div,
    show ((k : ℂ) / 2 : ℂ) = (((k : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
    show -(((k : ℝ) / 2 : ℝ) : ℂ) = ((-((k : ℝ) / 2) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (div_pos hr₁ hr₂).le, ← Complex.ofReal_cpow (div_pos hr₂ hr₁).le,
    ← Complex.ofReal_cpow (mul_pos hr₁ hr₂).le, ← Complex.ofReal_add, ← Complex.ofReal_zpow,
    ← Complex.ofReal_zpow, ← Complex.ofReal_add, ← Complex.ofReal_mul,
    pathIndepPair_real_eq k hr₁ hr₂]

/-- Symmetrized radial-monomial pairing (`main.tex:326`) rewritten in path-independent form. -/
theorem radialMonomial_symm_eq_pathIndepPair {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {h hb : ℝ} {k : ℤ} (hk : h - hb = (k : ℝ) / 2) :
    ((r₁ * r₂ : ℝ) : ℂ) ^ ((h + hb : ℝ) : ℂ) * pathIndepPair k (r₁ : ℂ) (r₂ : ℂ) =
      ((r₁ ^ (2 * h) * r₂ ^ (2 * hb) + r₁ ^ (2 * hb) * r₂ ^ (2 * h) : ℝ) : ℂ) := by
  have hk' : ((k : ℂ) / 2 : ℂ) = ((h - hb : ℝ) : ℂ) := by
    exact_mod_cast hk.symm
  rw [pathIndepPair_apply, hk', ← Complex.ofReal_div, ← Complex.ofReal_div,
    ← Complex.ofReal_cpow (mul_pos hr₁ hr₂).le, ← Complex.ofReal_cpow (div_pos hr₁ hr₂).le,
    ← Complex.ofReal_cpow (div_pos hr₂ hr₁).le, ← Complex.ofReal_add, ← Complex.ofReal_mul]
  congr 1
  rw [Real.mul_rpow hr₁.le hr₂.le, Real.div_rpow hr₁.le hr₂.le, Real.div_rpow hr₂.le hr₁.le,
    mul_add]
  have h1 : r₁ ^ (h + hb) * r₂ ^ (h + hb) * (r₁ ^ (h - hb) / r₂ ^ (h - hb)) =
      r₁ ^ (2 * h) * r₂ ^ (2 * hb) := by
    calc r₁ ^ (h + hb) * r₂ ^ (h + hb) * (r₁ ^ (h - hb) / r₂ ^ (h - hb))
        = (r₁ ^ (h + hb) * r₁ ^ (h - hb)) * (r₂ ^ (h + hb) / r₂ ^ (h - hb)) := by ring
      _ = r₁ ^ ((h + hb) + (h - hb)) * r₂ ^ ((h + hb) - (h - hb)) := by
          rw [← Real.rpow_add hr₁, ← Real.rpow_sub hr₂]
      _ = r₁ ^ (2 * h) * r₂ ^ (2 * hb) := by ring_nf
  have h2 : r₁ ^ (h + hb) * r₂ ^ (h + hb) * (r₂ ^ (h - hb) / r₁ ^ (h - hb)) =
      r₁ ^ (2 * hb) * r₂ ^ (2 * h) := by
    calc r₁ ^ (h + hb) * r₂ ^ (h + hb) * (r₂ ^ (h - hb) / r₁ ^ (h - hb))
        = (r₁ ^ (h + hb) / r₁ ^ (h - hb)) * (r₂ ^ (h + hb) * r₂ ^ (h - hb)) := by ring
      _ = r₁ ^ ((h + hb) - (h - hb)) * r₂ ^ ((h + hb) + (h - hb)) := by
          rw [← Real.rpow_sub hr₁, ← Real.rpow_add hr₂]
      _ = r₁ ^ (2 * hb) * r₂ ^ (2 * h) := by ring_nf
  rw [h1, h2]

/-- Integer-spin form when $h - \bar{h} = \ell \in \mathbb{Z}$. -/
theorem radialMonomial_symm_eq_pathIndepPair_int {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {h hb : ℝ} {ℓ : ℤ} (hℓ : h - hb = (ℓ : ℝ)) :
    ((r₁ * r₂ : ℝ) : ℂ) ^ ((h + hb : ℝ) : ℂ) * pathIndepPair (2 * ℓ) (r₁ : ℂ) (r₂ : ℂ) =
      ((r₁ ^ (2 * h) * r₂ ^ (2 * hb) + r₁ ^ (2 * hb) * r₂ ^ (2 * h) : ℝ) : ℂ) :=
  radialMonomial_symm_eq_pathIndepPair hr₁ hr₂ (by push_cast; linarith)

/-! ### 2. Analytic continuation and monodromy characterization -/

/-- Complex phase periodicity $e^{2\pi i c} = 1 \iff c \in \mathbb{Z}$. -/
theorem cexp_two_pi_I_mul_eq_one_iff (c : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (c : ℂ)) = 1 ↔ ∃ n : ℤ, c = (n : ℝ) := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hmul : (2 * Real.pi * Complex.I) * (c : ℂ) = (2 * Real.pi * Complex.I) * (n : ℂ) := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using hn
    have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero]
    exact Complex.ofReal_inj.mp (mul_left_cancel₀ hne hmul)
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩

/-- Analytic continuation of $(\rho_1 \rho_2)^\Delta$ to angular phases $(\theta_1, \theta_2)$. -/
noncomputable def radialProductAnalytic (Δ r₁ r₂ θ₁ θ₂ : ℝ) : ℂ :=
  ((r₁ * r₂ : ℝ) : ℂ) ^ (Δ : ℂ) * Complex.exp (Complex.I * ((Δ * (θ₁ + θ₂) : ℝ) : ℂ))

theorem radialProductAnalytic_def :
    radialProductAnalytic = fun (Δ r₁ r₂ θ₁ θ₂ : ℝ) ↦
      ((r₁ * r₂ : ℝ) : ℂ) ^ (Δ : ℂ) * Complex.exp (Complex.I * ((Δ * (θ₁ + θ₂) : ℝ) : ℂ)) := by rfl

@[simp, grind =] theorem radialProductAnalytic_apply (Δ r₁ r₂ θ₁ θ₂ : ℝ) :
    radialProductAnalytic Δ r₁ r₂ θ₁ θ₂ =
      ((r₁ * r₂ : ℝ) : ℂ) ^ (Δ : ℂ) * Complex.exp (Complex.I * ((Δ * (θ₁ + θ₂) : ℝ) : ℂ)) := by rfl

/-- $(\rho_1 \rho_2)^\Delta$ is strictly invariant under the analytic-continuation monodromy
$(\theta_1, \theta_2) \mapsto (\theta_1 + 2\pi, \theta_2 - 2\pi)$ for every $\Delta \in \mathbb{R}$.
-/
theorem radialProductAnalytic_monodromy (Δ r₁ r₂ θ₁ θ₂ : ℝ) :
    radialProductAnalytic Δ r₁ r₂ (θ₁ + 2 * Real.pi) (θ₂ - 2 * Real.pi) =
      radialProductAnalytic Δ r₁ r₂ θ₁ θ₂ := by
  simp only [radialProductAnalytic_apply]
  rw [show θ₁ + 2 * Real.pi + (θ₂ - 2 * Real.pi) = θ₁ + θ₂ by ring]

/-- Analytic continuation of `pathIndepPair k` to angular phases $(\theta_1, \theta_2)$. -/
noncomputable def pathIndepPairAnalytic (k : ℤ) (r₁ r₂ θ₁ θ₂ : ℝ) : ℂ :=
  ((r₁ / r₂ : ℝ) : ℂ) ^ ((k : ℂ) / 2) *
      Complex.exp (Complex.I * ((((k : ℝ) / 2) * (θ₁ - θ₂) : ℝ) : ℂ)) +
    ((r₂ / r₁ : ℝ) : ℂ) ^ ((k : ℂ) / 2) *
      Complex.exp (Complex.I * ((((k : ℝ) / 2) * (θ₂ - θ₁) : ℝ) : ℂ))

theorem pathIndepPairAnalytic_def :
    pathIndepPairAnalytic = fun (k : ℤ) (r₁ r₂ θ₁ θ₂ : ℝ) ↦
      ((r₁ / r₂ : ℝ) : ℂ) ^ ((k : ℂ) / 2) *
          Complex.exp (Complex.I * ((((k : ℝ) / 2) * (θ₁ - θ₂) : ℝ) : ℂ)) +
        ((r₂ / r₁ : ℝ) : ℂ) ^ ((k : ℂ) / 2) *
          Complex.exp (Complex.I * ((((k : ℝ) / 2) * (θ₂ - θ₁) : ℝ) : ℂ)) := by rfl

@[simp, grind =] theorem pathIndepPairAnalytic_apply (k : ℤ) (r₁ r₂ θ₁ θ₂ : ℝ) :
    pathIndepPairAnalytic k r₁ r₂ θ₁ θ₂ =
      ((r₁ / r₂ : ℝ) : ℂ) ^ ((k : ℂ) / 2) *
          Complex.exp (Complex.I * ((((k : ℝ) / 2) * (θ₁ - θ₂) : ℝ) : ℂ)) +
        ((r₂ / r₁ : ℝ) : ℂ) ^ ((k : ℂ) / 2) *
          Complex.exp (Complex.I * ((((k : ℝ) / 2) * (θ₂ - θ₁) : ℝ) : ℂ)) := by rfl

theorem pathIndepPairAnalytic_zero (k : ℤ) (r₁ r₂ : ℝ) :
    pathIndepPairAnalytic k r₁ r₂ 0 0 = pathIndepPair k (r₁ : ℂ) (r₂ : ℂ) := by
  simp [pathIndepPairAnalytic_apply, pathIndepPair_apply]

/-- For every $k \in \mathbb{Z}$, `pathIndepPairAnalytic k` has trivial monodromy under
$(\theta_1, \theta_2) \mapsto (\theta_1 + 2\pi, \theta_2 - 2\pi)$ (`\label{eq:path-ind}`). -/
theorem pathIndepPairAnalytic_monodromy (k : ℤ) (r₁ r₂ θ₁ θ₂ : ℝ) :
    pathIndepPairAnalytic k r₁ r₂ (θ₁ + 2 * Real.pi) (θ₂ - 2 * Real.pi) =
      pathIndepPairAnalytic k r₁ r₂ θ₁ θ₂ := by
  have hexp (s : ℝ) (hs : s = 1 ∨ s = -1) :
      Complex.exp (Complex.I * ((((k : ℝ) / 2) * (s * (4 * Real.pi)) : ℝ) : ℂ)) = 1 := by
    have hZ : ∃ n : ℤ, (s * (k : ℝ) : ℝ) = (n : ℝ) := by
      rcases hs with rfl | rfl
      · exact ⟨k, by ring⟩
      · exact ⟨-k, by push_cast; ring⟩
    have h1 := (cexp_two_pi_I_mul_eq_one_iff (s * (k : ℝ))).mpr hZ
    have harg : Complex.I * ((((k : ℝ) / 2) * (s * (4 * Real.pi)) : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * ((s * (k : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg]; exact h1
  simp only [pathIndepPairAnalytic_apply]
  have h1 : (((k : ℝ) / 2) * ((θ₁ + 2 * Real.pi) - (θ₂ - 2 * Real.pi))) =
      ((k : ℝ) / 2) * (θ₁ - θ₂) + ((k : ℝ) / 2) * (1 * (4 * Real.pi)) := by ring
  have h2 : (((k : ℝ) / 2) * ((θ₂ - 2 * Real.pi) - (θ₁ + 2 * Real.pi))) =
      ((k : ℝ) / 2) * (θ₂ - θ₁) + ((k : ℝ) / 2) * (-1 * (4 * Real.pi)) := by ring
  rw [h1, h2]
  simp only [Complex.ofReal_add, mul_add, Complex.exp_add, hexp 1 (Or.inl rfl),
    hexp (-1) (Or.inr rfl), mul_one]

/-- Under a half-period twist $(\theta_1, \theta_2) \mapsto (\theta_1 + \pi, \theta_2 - \pi)$,
`pathIndepPairAnalytic k` picks up the spin sign $(-1)^k$ (`main.tex:1514`). -/
theorem pathIndepPairAnalytic_halfMonodromy (k : ℤ) (r₁ r₂ θ₁ θ₂ : ℝ) :
    pathIndepPairAnalytic k r₁ r₂ (θ₁ + Real.pi) (θ₂ - Real.pi) =
      (-1 : ℂ) ^ k * pathIndepPairAnalytic k r₁ r₂ θ₁ θ₂ := by
  have hexp (s : ℝ) (hs : s = 1 ∨ s = -1) :
      Complex.exp (Complex.I * ((((k : ℝ) / 2) * (s * (2 * Real.pi)) : ℝ) : ℂ)) = (-1 : ℂ) ^ k := by
    have hpow : Complex.exp ((Real.pi : ℂ) * Complex.I) ^ k = (-1 : ℂ) ^ k := by
      rw [Complex.exp_mul_I, Complex.cos_pi, Complex.sin_pi]; simp
    have hmul : Complex.exp ((Real.pi : ℂ) * Complex.I) ^ k =
        Complex.exp ((k : ℂ) * ((Real.pi : ℂ) * Complex.I)) :=
      (Complex.exp_int_mul ((Real.pi : ℂ) * Complex.I) k).symm
    rcases hs with rfl | rfl
    · rw [← hpow, hmul]; congr 1; push_cast; ring
    · have hinv : ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k := by
        rw [← inv_zpow, inv_neg, inv_one]
      rw [← hinv, ← hpow, hmul, ← Complex.exp_neg]; congr 1; push_cast; ring
  simp only [pathIndepPairAnalytic_apply]
  have h1 : (((k : ℝ) / 2) * ((θ₁ + Real.pi) - (θ₂ - Real.pi))) =
      ((k : ℝ) / 2) * (θ₁ - θ₂) + ((k : ℝ) / 2) * (1 * (2 * Real.pi)) := by ring
  have h2 : (((k : ℝ) / 2) * ((θ₂ - Real.pi) - (θ₁ + Real.pi))) =
      ((k : ℝ) / 2) * (θ₂ - θ₁) + ((k : ℝ) / 2) * (-1 * (2 * Real.pi)) := by ring
  rw [h1, h2]
  simp only [Complex.ofReal_add, mul_add, Complex.exp_add, hexp 1 (Or.inl rfl),
    hexp (-1) (Or.inr rfl)]
  ring

/-- Analytic continuation of the leading non-identity chiral term $\rho_1^{\Delta_\phi} +
\rho_2^{\Delta_\phi}$ along angular phases $(\theta_1, \theta_2)$ (`main.tex:1509-1512`). -/
noncomputable def chiralRadialSumAnalytic (Δφ r₁ r₂ θ₁ θ₂ : ℝ) : ℂ :=
  (r₁ : ℂ) ^ (Δφ : ℂ) * Complex.exp (Complex.I * ((Δφ * θ₁ : ℝ) : ℂ)) +
    (r₂ : ℂ) ^ (Δφ : ℂ) * Complex.exp (Complex.I * ((Δφ * θ₂ : ℝ) : ℂ))

theorem chiralRadialSumAnalytic_def :
    chiralRadialSumAnalytic = fun (Δφ r₁ r₂ θ₁ θ₂ : ℝ) ↦
      (r₁ : ℂ) ^ (Δφ : ℂ) * Complex.exp (Complex.I * ((Δφ * θ₁ : ℝ) : ℂ)) +
        (r₂ : ℂ) ^ (Δφ : ℂ) * Complex.exp (Complex.I * ((Δφ * θ₂ : ℝ) : ℂ)) := by rfl

@[simp, grind =] theorem chiralRadialSumAnalytic_apply (Δφ r₁ r₂ θ₁ θ₂ : ℝ) :
    chiralRadialSumAnalytic Δφ r₁ r₂ θ₁ θ₂ =
      (r₁ : ℂ) ^ (Δφ : ℂ) * Complex.exp (Complex.I * ((Δφ * θ₁ : ℝ) : ℂ)) +
        (r₂ : ℂ) ^ (Δφ : ℂ) * Complex.exp (Complex.I * ((Δφ * θ₂ : ℝ) : ℂ)) := by rfl

theorem chiralRadialSumAnalytic_zero (Δφ r₁ r₂ : ℝ) :
    chiralRadialSumAnalytic Δφ r₁ r₂ 0 0 = (r₁ : ℂ) ^ (Δφ : ℂ) + (r₂ : ℂ) ^ (Δφ : ℂ) := by
  simp [chiralRadialSumAnalytic_apply]

/-- Leading chiral sum $\rho_1^{\Delta_\phi} + \rho_2^{\Delta_\phi}$ has trivial monodromy under
$(\theta_1, \theta_2) \mapsto (2\pi, -2\pi)$ if and only if $\Delta_\phi \in \mathbb{Z}$
(`main.tex:1512`). -/
theorem chiralRadialSum_trivialMonodromy_iff {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (Δφ : ℝ) :
    chiralRadialSumAnalytic Δφ r₁ r₂ (2 * Real.pi) (-(2 * Real.pi)) =
        chiralRadialSumAnalytic Δφ r₁ r₂ 0 0 ↔
      ∃ n : ℤ, Δφ = (n : ℝ) := by
  have ha : 0 < r₁ ^ Δφ := Real.rpow_pos_of_pos hr₁ Δφ
  have hb : 0 < r₂ ^ Δφ := Real.rpow_pos_of_pos hr₂ Δφ
  have h1 : (r₁ : ℂ) ^ (Δφ : ℂ) = ((r₁ ^ Δφ : ℝ) : ℂ) := (Complex.ofReal_cpow hr₁.le Δφ).symm
  have h2 : (r₂ : ℂ) ^ (Δφ : ℂ) = ((r₂ ^ Δφ : ℝ) : ℂ) := (Complex.ofReal_cpow hr₂.le Δφ).symm
  constructor
  · intro heq
    have hre := congrArg Complex.re heq
    simp only [chiralRadialSumAnalytic_apply, h1, h2] at hre
    have hcos_re (x : ℝ) (θ : ℝ) :
        (((x : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).re) = x * Real.cos θ := by
      rw [mul_comm Complex.I, Complex.exp_mul_I, mul_add, Complex.add_re,
        ← Complex.ofReal_cos, ← Complex.ofReal_mul, Complex.ofReal_re,
        ← mul_assoc, ← Complex.ofReal_sin, ← Complex.ofReal_mul,
        Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
    simp only [Complex.add_re] at hre
    rw [hcos_re (r₁ ^ Δφ) (Δφ * (2 * Real.pi)), hcos_re (r₂ ^ Δφ) (Δφ * -(2 * Real.pi)),
      hcos_re (r₁ ^ Δφ) (Δφ * 0), hcos_re (r₂ ^ Δφ) (Δφ * 0),
      mul_neg, Real.cos_neg, ← add_mul, mul_zero, Real.cos_zero, mul_one, mul_one] at hre
    have hcos : Real.cos (Δφ * (2 * Real.pi)) = 1 := by
      have hpos : r₁ ^ Δφ + r₂ ^ Δφ ≠ 0 := (add_pos ha hb).ne'
      exact mul_left_cancel₀ hpos (hre.trans (mul_one _).symm)
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff (Δφ * (2 * Real.pi))).mp hcos
    refine ⟨n, ?_⟩
    exact mul_right_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) hn.symm
  · rintro ⟨n, rfl⟩
    have hp : Complex.exp (2 * Real.pi * Complex.I * (n : ℂ)) = 1 :=
      (cexp_two_pi_I_mul_eq_one_iff (n : ℝ)).mpr ⟨n, rfl⟩
    have hm : Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ))) = 1 := by
      rw [Complex.exp_neg, hp, inv_one]
    simp only [chiralRadialSumAnalytic_apply, mul_zero, Complex.ofReal_zero, Complex.exp_zero,
      mul_one]
    rw [show Complex.I * (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * (n : ℂ) by push_cast; ring,
      show Complex.I * (((n : ℝ) * -(2 * Real.pi) : ℝ) : ℂ) =
        -(2 * Real.pi * Complex.I * (n : ℂ)) by push_cast; ring,
      hp, hm, mul_one, mul_one]

/-- Positive-dimension specialization of `chiralRadialSum_trivialMonodromy_iff`
($\Delta_\phi \in \mathbb{Z}^+$, `main.tex:1512`). -/
theorem chiralRadialSum_trivialMonodromy_pos_iff {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {Δφ : ℝ} (hΔφ : 0 < Δφ) :
    chiralRadialSumAnalytic Δφ r₁ r₂ (2 * Real.pi) (-(2 * Real.pi)) =
        chiralRadialSumAnalytic Δφ r₁ r₂ 0 0 ↔
      ∃ n : ℕ, 0 < n ∧ Δφ = (n : ℝ) := by
  rw [chiralRadialSum_trivialMonodromy_iff hr₁ hr₂]
  constructor
  · rintro ⟨n, rfl⟩
    have hn : 0 < n := Int.cast_pos.mp hΔφ
    refine ⟨n.toNat, Int.lt_toNat.mpr hn, ?_⟩
    exact_mod_cast (Int.toNat_of_nonneg hn.le).symm
  · rintro ⟨n, _, rfl⟩
    exact ⟨(n : ℤ), by push_cast; rfl⟩

/-- Bose even-spin half-twist monodromy characterization: invariance under
$(\theta_1, \theta_2) \mapsto (\pi, -\pi)$ holds if and only if $\Delta_\phi \in 2\mathbb{Z}$
(`main.tex:1514`). -/
theorem chiralRadialSum_even_halfMonodromy_iff {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (Δφ : ℝ) :
    chiralRadialSumAnalytic Δφ r₁ r₂ Real.pi (-Real.pi) =
        chiralRadialSumAnalytic Δφ r₁ r₂ 0 0 ↔
      ∃ n : ℤ, Δφ = 2 * (n : ℝ) := by
  have ha : 0 < r₁ ^ Δφ := Real.rpow_pos_of_pos hr₁ Δφ
  have hb : 0 < r₂ ^ Δφ := Real.rpow_pos_of_pos hr₂ Δφ
  have h1 : (r₁ : ℂ) ^ (Δφ : ℂ) = ((r₁ ^ Δφ : ℝ) : ℂ) := (Complex.ofReal_cpow hr₁.le Δφ).symm
  have h2 : (r₂ : ℂ) ^ (Δφ : ℂ) = ((r₂ ^ Δφ : ℝ) : ℂ) := (Complex.ofReal_cpow hr₂.le Δφ).symm
  constructor
  · intro heq
    have hre := congrArg Complex.re heq
    simp only [chiralRadialSumAnalytic_apply, h1, h2] at hre
    have hcos_re (x : ℝ) (θ : ℝ) :
        (((x : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).re) = x * Real.cos θ := by
      rw [mul_comm Complex.I, Complex.exp_mul_I, mul_add, Complex.add_re,
        ← Complex.ofReal_cos, ← Complex.ofReal_mul, Complex.ofReal_re,
        ← mul_assoc, ← Complex.ofReal_sin, ← Complex.ofReal_mul,
        Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
    simp only [Complex.add_re] at hre
    rw [hcos_re (r₁ ^ Δφ) (Δφ * Real.pi), hcos_re (r₂ ^ Δφ) (Δφ * -Real.pi),
      hcos_re (r₁ ^ Δφ) (Δφ * 0), hcos_re (r₂ ^ Δφ) (Δφ * 0),
      mul_neg, Real.cos_neg, ← add_mul, mul_zero, Real.cos_zero, mul_one, mul_one] at hre
    have hcos : Real.cos ((Δφ / 2) * (2 * Real.pi)) = 1 := by
      have hpos : r₁ ^ Δφ + r₂ ^ Δφ ≠ 0 := (add_pos ha hb).ne'
      rw [show (Δφ / 2) * (2 * Real.pi) = Δφ * Real.pi by ring]
      exact mul_left_cancel₀ hpos (hre.trans (mul_one _).symm)
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff ((Δφ / 2) * (2 * Real.pi))).mp hcos
    refine ⟨n, ?_⟩
    have hhalf : Δφ / 2 = (n : ℝ) :=
      mul_right_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) hn.symm
    linarith
  · rintro ⟨n, rfl⟩
    have hp : Complex.exp (2 * Real.pi * Complex.I * (n : ℂ)) = 1 :=
      (cexp_two_pi_I_mul_eq_one_iff (n : ℝ)).mpr ⟨n, rfl⟩
    have hm : Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ))) = 1 := by
      rw [Complex.exp_neg, hp, inv_one]
    simp only [chiralRadialSumAnalytic_apply, mul_zero, Complex.ofReal_zero, Complex.exp_zero,
      mul_one]
    rw [show Complex.I * (((2 * (n : ℝ)) * Real.pi : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * (n : ℂ) by push_cast; ring,
      show Complex.I * (((2 * (n : ℝ)) * -Real.pi : ℝ) : ℂ) =
        -(2 * Real.pi * Complex.I * (n : ℂ)) by push_cast; ring,
      hp, hm, mul_one, mul_one]

/-! ### 3. Cross-ratio coordinate inversion `(u, v) ↦ (z, z̄)` -/

/-- Holomorphic cross-ratio branch $z(u, v) = \frac{1}{2}(-\sqrt{(u - v + 1)^2 - 4u} + u - v + 1)$
(`main.tex:1518`). -/
noncomputable def zOfUV (u v : ℝ) : ℝ :=
  (-(Real.sqrt ((u - v + 1) ^ 2 - 4 * u)) + u - v + 1) / 2

theorem zOfUV_def :
    zOfUV = fun u v : ℝ ↦ (-(Real.sqrt ((u - v + 1) ^ 2 - 4 * u)) + u - v + 1) / 2 := by rfl

@[simp, grind =] theorem zOfUV_apply (u v : ℝ) :
    zOfUV u v = (-(Real.sqrt ((u - v + 1) ^ 2 - 4 * u)) + u - v + 1) / 2 := by rfl

/-- Anti-holomorphic cross-ratio branch
$\bar{z}(u, v) = \frac{1}{2}(\sqrt{(u - v + 1)^2 - 4u} + u - v + 1)$ (`main.tex:1519`). -/
noncomputable def zBarOfUV (u v : ℝ) : ℝ :=
  (Real.sqrt ((u - v + 1) ^ 2 - 4 * u) + u - v + 1) / 2

theorem zBarOfUV_def :
    zBarOfUV = fun u v : ℝ ↦ (Real.sqrt ((u - v + 1) ^ 2 - 4 * u) + u - v + 1) / 2 := by rfl

@[simp, grind =] theorem zBarOfUV_apply (u v : ℝ) :
    zBarOfUV u v = (Real.sqrt ((u - v + 1) ^ 2 - 4 * u) + u - v + 1) / 2 := by rfl

theorem zOfUV_le_zBarOfUV (u v : ℝ) : zOfUV u v ≤ zBarOfUV u v := by
  rw [zOfUV_apply, zBarOfUV_apply]
  linarith [Real.sqrt_nonneg ((u - v + 1) ^ 2 - 4 * u)]

theorem zOfUV_add_zBarOfUV (u v : ℝ) : zOfUV u v + zBarOfUV u v = u - v + 1 := by
  rw [zOfUV_apply, zBarOfUV_apply]; ring

/-- Quadratic root product $z(u, v) \bar{z}(u, v) = u$ whenever $(u - v + 1)^2 - 4u \ge 0$. -/
theorem zOfUV_mul_zBarOfUV {u v : ℝ} (hdisc : 0 ≤ (u - v + 1) ^ 2 - 4 * u) :
    zOfUV u v * zBarOfUV u v = u := by
  rw [zOfUV_apply, zBarOfUV_apply]
  have hsq : Real.sqrt ((u - v + 1) ^ 2 - 4 * u) ^ 2 = (u - v + 1) ^ 2 - 4 * u :=
    Real.sq_sqrt hdisc
  linarith

/-- Crossing quadratic product $(1 - z(u, v))(1 - \bar{z}(u, v)) = v$ whenever
$(u - v + 1)^2 - 4u \ge 0$. -/
theorem one_sub_zOfUV_mul_one_sub_zBarOfUV {u v : ℝ} (hdisc : 0 ≤ (u - v + 1) ^ 2 - 4 * u) :
    (1 - zOfUV u v) * (1 - zBarOfUV u v) = v := by
  have hsum := zOfUV_add_zBarOfUV u v
  have hmul := zOfUV_mul_zBarOfUV hdisc
  linarith [show (1 - zOfUV u v) * (1 - zBarOfUV u v) =
    1 - (zOfUV u v + zBarOfUV u v) + zOfUV u v * zBarOfUV u v by ring]

private lemma uvDiscriminant_prod_eq (z₁ z₂ : ℝ) :
    (z₁ * z₂ - (1 - z₁) * (1 - z₂) + 1) ^ 2 - 4 * (z₁ * z₂) = (z₂ - z₁) ^ 2 := by ring

theorem zOfUV_prod_eq {z₁ z₂ : ℝ} (h : z₁ ≤ z₂) :
    zOfUV (z₁ * z₂) ((1 - z₁) * (1 - z₂)) = z₁ := by
  rw [zOfUV_apply, uvDiscriminant_prod_eq, Real.sqrt_sq (sub_nonneg.mpr h)]
  ring

theorem zBarOfUV_prod_eq {z₁ z₂ : ℝ} (h : z₁ ≤ z₂) :
    zBarOfUV (z₁ * z₂) ((1 - z₁) * (1 - z₂)) = z₂ := by
  rw [zBarOfUV_apply, uvDiscriminant_prod_eq, Real.sqrt_sq (sub_nonneg.mpr h)]
  ring

/-- When $u, v > 0$, $(u - v + 1)^2 - 4u \ge 0$, $u - v + 1 > 0$, and $1 - u + v > 0$, both
branches $z(u, v)$ and $\bar{z}(u, v)$ lie in $(0, 1)$. -/
theorem zOfUV_zBarOfUV_mem_Ioo {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hdisc : 0 ≤ (u - v + 1) ^ 2 - 4 * u) (hsum : 0 < u - v + 1) (hsub : 0 < 1 - u + v) :
    zOfUV u v ∈ Set.Ioo 0 1 ∧ zBarOfUV u v ∈ Set.Ioo 0 1 := by
  have hle := zOfUV_le_zBarOfUV u v
  have hadd := zOfUV_add_zBarOfUV u v
  have hmul := zOfUV_mul_zBarOfUV hdisc
  have h1mul := one_sub_zOfUV_mul_one_sub_zBarOfUV hdisc
  have hz_pos : 0 < zOfUV u v := by
    by_contra hle0
    have h0 : zOfUV u v ≤ 0 := not_lt.mp hle0
    rcases le_or_gt (zBarOfUV u v) 0 with hb0 | hb0
    · linarith
    · nlinarith
  have hzBar_pos : 0 < zBarOfUV u v := lt_of_lt_of_le hz_pos hle
  have hzBar_lt : zBarOfUV u v < 1 := by
    by_contra hge1
    have h1 : 1 ≤ zBarOfUV u v := not_lt.mp hge1
    rcases le_or_gt (zOfUV u v) 1 with hz1 | hz1
    · nlinarith
    · linarith
  exact ⟨⟨hz_pos, lt_of_le_of_lt hle hzBar_lt⟩, ⟨hzBar_pos, hzBar_lt⟩⟩

/-! ### 4. 1D and 2D global conformal blocks (`main.tex:1538-1540`) -/

/-- Standard 1D global conformal block $k_h(z) = z^h {}_2F_1(h, h; 2h; z)$ (`main.tex:1540`). -/
noncomputable def conformalBlock1D (h z : ℂ) : ℂ :=
  z ^ h * ordinaryHypergeometric h h (2 * h) z

theorem conformalBlock1D_def :
    conformalBlock1D = fun h z : ℂ ↦ z ^ h * ordinaryHypergeometric h h (2 * h) z := by rfl

@[simp, grind =] theorem conformalBlock1D_apply (h z : ℂ) :
    conformalBlock1D h z = z ^ h * ordinaryHypergeometric h h (2 * h) z := by rfl

theorem conformalBlock1D_zero_right {h : ℂ} (hh : h ≠ 0) :
    conformalBlock1D h 0 = 0 := by
  rw [conformalBlock1D_apply, Complex.zero_cpow hh, zero_mul]

/-- Power-series `tsum` expansion of `conformalBlock1D`. -/
theorem conformalBlock1D_eq_tsum (h z : ℂ) :
    conformalBlock1D h z =
      z ^ h * ∑' n : ℕ, (((Nat.factorial n : ℂ)⁻¹) * (ascPochhammer ℂ n).eval h ^ 2 *
        ((ascPochhammer ℂ n).eval (2 * h))⁻¹) * z ^ n := by
  rw [conformalBlock1D_apply, ordinaryHypergeometric_eq_tsum]
  refine congrArg (z ^ h * ·) (tsum_congr fun n ↦ ?_)
  simp only [smul_eq_mul, sq]
  ring

/-- The hypergeometric power series for $k_h(z)$ has convergence radius $\ge 1$ for every
$h \in \mathbb{C}$. -/
theorem one_le_radius_conformalBlock1D (h : ℂ) :
    (1 : ENNReal) ≤ (ordinaryHypergeometricSeries ℂ h h (2 * h)).radius := by
  by_cases h1 : ∃ k : ℕ, (k : ℂ) = -h
  · obtain ⟨k, hk⟩ := h1
    have hneg : h = -(k : ℂ) := by rw [hk, neg_neg]
    rw [hneg, ordinaryHypergeometric_radius_top_of_neg_nat₁]
    exact le_top
  · by_cases h2 : ∃ k : ℕ, (k : ℂ) = -(2 * h)
    · obtain ⟨k, hk⟩ := h2
      have hneg : 2 * h = -(k : ℂ) := by rw [hk, neg_neg]
      rw [hneg, ordinaryHypergeometric_radius_top_of_neg_nat₃]
      exact le_top
    · have hne : ∀ k : ℕ, (k : ℂ) ≠ -h ∧ (k : ℂ) ≠ -h ∧ (k : ℂ) ≠ -(2 * h) := fun k ↦
        ⟨fun hk ↦ h1 ⟨k, hk⟩, fun hk ↦ h1 ⟨k, hk⟩, fun hk ↦ h2 ⟨k, hk⟩⟩
      rw [ordinaryHypergeometricSeries_radius_eq_one ℂ h h (2 * h) hne]

/-- Summability of the 1D conformal block power series on the open unit disk $\|z\| < 1$. -/
theorem summable_conformalBlock1D {h z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ ↦
      z ^ h * (((Nat.factorial n : ℂ)⁻¹) * (ascPochhammer ℂ n).eval h ^ 2 *
        ((ascPochhammer ℂ n).eval (2 * h))⁻¹) * z ^ n := by
  have hz_ball : z ∈ Metric.eball (0 : ℂ) (ordinaryHypergeometricSeries ℂ h h (2 * h)).radius := by
    rw [Metric.mem_eball, edist_zero_right]
    exact lt_of_lt_of_le (eNorm_lt_coe.mpr hz) (one_le_radius_conformalBlock1D h)
  have hs := ((ordinaryHypergeometricSeries ℂ h h (2 * h)).summable hz_ball).mul_left (z ^ h)
  refine hs.congr fun n ↦ ?_
  rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, sq]
  ring

/-- `HasSum` for the 1D conformal block power series on $\|z\| < 1$. -/
theorem hasSum_conformalBlock1D {h z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦
      z ^ h * (((Nat.factorial n : ℂ)⁻¹) * (ascPochhammer ℂ n).eval h ^ 2 *
        ((ascPochhammer ℂ n).eval (2 * h))⁻¹) * z ^ n)
      (conformalBlock1D h z) := by
  have hz_ball : z ∈ Metric.eball (0 : ℂ) (ordinaryHypergeometricSeries ℂ h h (2 * h)).radius := by
    rw [Metric.mem_eball, edist_zero_right]
    exact lt_of_lt_of_le (eNorm_lt_coe.mpr hz) (one_le_radius_conformalBlock1D h)
  have hs := ((ordinaryHypergeometricSeries ℂ h h (2 * h)).hasSum hz_ball).mul_left (z ^ h)
  rw [conformalBlock1D_apply]
  refine hs.congr_fun fun n ↦ ?_
  rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, sq]
  ring

/-- Symmetrized 2D global conformal block
$G_{\Delta, \ell}(z_1, z_2) = \frac{1}{2}(k_{(\Delta+\ell)/2}(z_1) k_{(\Delta-\ell)/2}(z_2) +
k_{(\Delta+\ell)/2}(z_2) k_{(\Delta-\ell)/2}(z_1))$ (`main.tex:1538`). -/
noncomputable def conformalBlock2D (Δ ℓ z₁ z₂ : ℂ) : ℂ :=
  (conformalBlock1D ((Δ + ℓ) / 2) z₁ * conformalBlock1D ((Δ - ℓ) / 2) z₂ +
    conformalBlock1D ((Δ + ℓ) / 2) z₂ * conformalBlock1D ((Δ - ℓ) / 2) z₁) / 2

theorem conformalBlock2D_def :
    conformalBlock2D = fun Δ ℓ z₁ z₂ : ℂ ↦
      (conformalBlock1D ((Δ + ℓ) / 2) z₁ * conformalBlock1D ((Δ - ℓ) / 2) z₂ +
        conformalBlock1D ((Δ + ℓ) / 2) z₂ * conformalBlock1D ((Δ - ℓ) / 2) z₁) / 2 := by rfl

@[simp, grind =] theorem conformalBlock2D_apply (Δ ℓ z₁ z₂ : ℂ) :
    conformalBlock2D Δ ℓ z₁ z₂ =
      (conformalBlock1D ((Δ + ℓ) / 2) z₁ * conformalBlock1D ((Δ - ℓ) / 2) z₂ +
        conformalBlock1D ((Δ + ℓ) / 2) z₂ * conformalBlock1D ((Δ - ℓ) / 2) z₁) / 2 := by rfl

/-- Chiral exchange symmetry $z_1 \leftrightarrow z_2$ of `conformalBlock2D`. -/
theorem conformalBlock2D_chiral (Δ ℓ z₁ z₂ : ℂ) :
    conformalBlock2D Δ ℓ z₂ z₁ = conformalBlock2D Δ ℓ z₁ z₂ := by
  rw [conformalBlock2D_apply, conformalBlock2D_apply, add_comm]

/-- Spin-flip symmetry $\ell \leftrightarrow -\ell$ of `conformalBlock2D`. -/
theorem conformalBlock2D_spin_neg (Δ ℓ z₁ z₂ : ℂ) :
    conformalBlock2D Δ (-ℓ) z₁ z₂ = conformalBlock2D Δ ℓ z₁ z₂ := by
  rw [conformalBlock2D_apply, conformalBlock2D_apply,
    show (Δ + -ℓ) / 2 = (Δ - ℓ) / 2 by ring,
    show (Δ - -ℓ) / 2 = (Δ + ℓ) / 2 by ring]
  ring

theorem conformalBlock2D_diag (Δ ℓ z : ℂ) :
    conformalBlock2D Δ ℓ z z =
      conformalBlock1D ((Δ + ℓ) / 2) z * conformalBlock1D ((Δ - ℓ) / 2) z := by
  rw [conformalBlock2D_apply]; ring

theorem conformalBlock2D_scalar (Δ z₁ z₂ : ℂ) :
    conformalBlock2D Δ 0 z₁ z₂ =
      conformalBlock1D (Δ / 2) z₁ * conformalBlock1D (Δ / 2) z₂ := by
  simp only [conformalBlock2D_apply, add_zero, sub_zero]
  ring

theorem conformalBlock2D_ofUV_chiral (Δ ℓ : ℂ) (u v : ℝ) :
    conformalBlock2D Δ ℓ (zBarOfUV u v : ℂ) (zOfUV u v : ℂ) =
      conformalBlock2D Δ ℓ (zOfUV u v : ℂ) (zBarOfUV u v : ℂ) :=
  conformalBlock2D_chiral Δ ℓ (zOfUV u v : ℂ) (zBarOfUV u v : ℂ)

end Papers.arxiv_2603_28853
