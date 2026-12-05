module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lee Ricketson, Jingwei Hu, "An explicit,
   energy-conserving particle-in-cell scheme for relativistic plasmas", arXiv:2605.18542 (v1),
   https://arxiv.org/abs/2605.18542v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2605_18542.Defs
public import Papers.arxiv_2605_18542.Optimization

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Temporal Accuracy Scaling of the Relativistic Energy-Conserving PIC Schemes

This module formalizes the temporal accuracy scaling analysis of the relativistic
energy-conserving particle-in-cell schemes of Ricketson and Hu (`arXiv:2605.18542v1`), proving
that the Higuera–Cary midpoint velocity scheme achieves $\delta = \mathcal{O}(\Delta t^3)$ and
$\Gamma^n = 1 + \mathcal{O}(\Delta t^3)$, while the alternative trapezoidal-velocity scheme
achieves $\delta = \mathcal{O}(\Delta t^4)$ and $\Gamma^n = 1 + \mathcal{O}(\Delta t^4)$,
preserving second-order accuracy $\mathbf{u}^{n+1} - \mathbf{u}^\dagger =
\mathcal{O}(\Delta t^3)$ (respectively $\mathcal{O}(\Delta t^4)$) in both cases.

## Main declarations

- `hc_vel_diff_decomp`, `hc_midpoint_vel_diff`: Exact velocity-difference identities for the
  Higuera–Cary midpoint scheme.
- `alt_vel_diff_decomp`, `alt_trapezoidal_vel_diff`: Exact velocity-difference identities for
  the alternative trapezoidal-velocity scheme.
- `abs_lorentzFactor_sub_le`: Global Lipschitz continuity of $\gamma(\mathbf{u})$ with
  Lipschitz constant $1 / c$.
- `lorentzFactorTaylor2`, `lorentzFactor_taylor2_bound`: Second-order Taylor expansion of
  $\gamma(\mathbf{u} + \mathbf{a})$ with explicit cubic remainder bound
  $(2 / c^3) \|\mathbf{a}\|^3$.
- `midpoint_lorentzFactor_bound`: Explicit $\mathcal{O}(\Delta t^2)$ midpoint Lorentz factor
  defect bound.
- `relGammaFactor_sub_one_le`: Quantitative perturbation bounds for $|\Gamma^n - 1|$ and
  $\|\mathbf{u}^{n+1} - \mathbf{u}^\dagger\|$ in terms of $|\delta|$.
- `hc_scheme_accuracy_scaling`: $\mathcal{O}(\Delta t^3)$ scaling of $\delta$, $\Gamma^n - 1$,
  and $\mathbf{u}^{n+1} - \mathbf{u}^\dagger$ as $\Delta t \to 0$ for the Higuera–Cary scheme.
- `relDeltaOfVel`, `relGammaFactorOfVel`, `relOptVelocityOfVel`,
  `alt_scheme_accuracy_scaling`, `alt_scheme_accuracy_scaling_via_velToProper`:
  $\mathcal{O}(\Delta t^4)$ scaling as $\Delta t \to 0$ for the alternative trapezoidal scheme.

## Source correspondence

- `main.tex`, Section 3.3 (`Accuracy`), Appendix B
  (`sec:App_Gammascaling`, `eq:gamma_expansion`), and Appendix C (`sec:alt_version`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2605_18542

open scoped Asymptotics RealInnerProductSpace Topology
open Filter

public section

/-! ### Exact algebraic velocity-difference identities -/

/-- Exact algebraic decomposition of the velocity discrepancy
$\mathbf{v}^* - \frac{\mathbf{u}^\dagger + \mathbf{u}^n}{\gamma^\dagger + \gamma^n}$
into a Lorentz-factor midpoint defect and a proper-velocity midpoint defect. -/
theorem hc_vel_diff_decomp (c : ℝ) (un ustar udag : Vec3) :
    properToVel c ustar - (lorentzFactor c udag + lorentzFactor c un)⁻¹ • (udag + un) =
      (2 / (lorentzFactor c ustar * (lorentzFactor c udag + lorentzFactor c un))) •
        (((lorentzFactor c udag + lorentzFactor c un) / 2 - lorentzFactor c ustar) • ustar +
          lorentzFactor c ustar • (ustar - (1 / 2 : ℝ) • (udag + un))) := by
  have hγs : lorentzFactor c ustar ≠ 0 := ne_of_gt (lorentzFactor_pos c ustar)
  have hγsum : lorentzFactor c udag + lorentzFactor c un ≠ 0 := by
    linarith [lorentzFactor_pos c udag, lorentzFactor_pos c un]
  rw [properToVel_def]
  simp only [smul_add, smul_sub, sub_smul, smul_smul]
  have hc1 : (2 / (lorentzFactor c ustar * (lorentzFactor c udag + lorentzFactor c un))) *
      ((lorentzFactor c udag + lorentzFactor c un) / 2) = (lorentzFactor c ustar)⁻¹ := by
    field_simp [hγs, hγsum]
  have hc2 : (2 / (lorentzFactor c ustar * (lorentzFactor c udag + lorentzFactor c un))) *
      lorentzFactor c ustar = (lorentzFactor c udag + lorentzFactor c un)⁻¹ * 2 := by
    field_simp [hγs, hγsum]
  have hc3 : (2 / (lorentzFactor c ustar * (lorentzFactor c udag + lorentzFactor c un))) *
      (lorentzFactor c ustar * (1 / 2 : ℝ)) = (lorentzFactor c udag + lorentzFactor c un)⁻¹ := by
    field_simp [hγs, hγsum]
  rw [hc1, hc2, hc3]
  module

/-- Exact identity for the midpoint proper-velocity discrepancy
$\mathbf{u}^* - \frac{1}{2}(\mathbf{u}^\dagger + \mathbf{u}^n)$ in terms of field interpolation
differences. -/
theorem hc_midpoint_vel_diff (c dt : ℝ) (un ustar udag E_star E_half B_star B_half : Vec3)
    (hstar : ustar = un + (dt / 2) • (E_star + vecCross (properToVel c ustar) B_star))
    (hdag : udag = un + dt • (E_half + vecCross (properToVel c ustar) B_half)) :
    ustar - (1 / 2 : ℝ) • (udag + un) =
      (dt / 2) • ((E_star - E_half) + vecCross (properToVel c ustar) (B_star - B_half)) := by
  conv_lhs => rw [hstar, hdag]
  simp only [vecCross_sub_right]
  ext i
  simp
  ring

/-- Exact algebraic decomposition of the trapezoidal velocity difference
$\frac{\mathbf{u}^{**} + \mathbf{u}^n}{\gamma^{**} + \gamma^n} -
\frac{\mathbf{u}^\dagger + \mathbf{u}^n}{\gamma^\dagger + \gamma^n}$. -/
theorem alt_vel_diff_decomp (c : ℝ) (un uss udag : Vec3) :
    (lorentzFactor c uss + lorentzFactor c un)⁻¹ • (uss + un) -
      (lorentzFactor c udag + lorentzFactor c un)⁻¹ • (udag + un) =
      (lorentzFactor c uss + lorentzFactor c un)⁻¹ • (uss - udag) +
        ((lorentzFactor c udag - lorentzFactor c uss) /
          ((lorentzFactor c uss + lorentzFactor c un) *
            (lorentzFactor c udag + lorentzFactor c un))) • (udag + un) := by
  have hγss : lorentzFactor c uss + lorentzFactor c un ≠ 0 := by
    linarith [lorentzFactor_pos c uss, lorentzFactor_pos c un]
  have hγdag : lorentzFactor c udag + lorentzFactor c un ≠ 0 := by
    linarith [lorentzFactor_pos c udag, lorentzFactor_pos c un]
  simp only [smul_add, smul_sub]
  have hcoef : (lorentzFactor c uss + lorentzFactor c un)⁻¹ -
      (lorentzFactor c udag + lorentzFactor c un)⁻¹ =
      (lorentzFactor c udag - lorentzFactor c uss) /
        ((lorentzFactor c uss + lorentzFactor c un) *
          (lorentzFactor c udag + lorentzFactor c un)) := by
    field_simp [hγss, hγdag]
    ring
  rw [← hcoef, sub_smul]
  module

/-- Exact identity for $\mathbf{u}^{**} - \mathbf{u}^\dagger$ in the alternative trapezoidal
scheme in terms of field interpolation differences. -/
theorem alt_trapezoidal_vel_diff (dt : ℝ) (un uss udag vstar E_star E_half B_star B_half : Vec3)
    (hss : uss = un + dt • (E_star + vecCross vstar B_star))
    (hdag : udag = un + dt • (E_half + vecCross vstar B_half)) :
    uss - udag = dt • ((E_star - E_half) + vecCross vstar (B_star - B_half)) := by
  rw [hss, hdag]
  simp only [smul_add, vecCross_sub_right]
  module

/-! ### Lipschitz continuity and second-order Taylor expansion of $\gamma(\mathbf{u})$ -/

private lemma norm_le_c_mul_lorentzFactor {c : ℝ} (hc : 0 < c) (u : Vec3) :
    ‖u‖ ≤ c * lorentzFactor c u := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hc)
  have hsq : ‖u‖ ^ 2 ≤ (c * lorentzFactor c u) ^ 2 := by
    rw [mul_pow, sq_lorentzFactor]
    have hmul : c ^ 2 * (1 + ‖u‖ ^ 2 / c ^ 2) = c ^ 2 + ‖u‖ ^ 2 := by
      field_simp [hc2]
    nlinarith [sq_pos_of_pos hc]
  nlinarith [norm_nonneg u, mul_nonneg (le_of_lt hc) (le_of_lt (lorentzFactor_pos c u))]

/-- Global Lipschitz bound $|\gamma(\mathbf{u}_1) - \gamma(\mathbf{u}_2)| \le
\|\mathbf{u}_1 - \mathbf{u}_2\| / c$ for $c > 0$. -/
theorem abs_lorentzFactor_sub_le {c : ℝ} (hc : 0 < c) (u₁ u₂ : Vec3) :
    |lorentzFactor c u₁ - lorentzFactor c u₂| ≤ ‖u₁ - u₂‖ / c := by
  set γ₁ := lorentzFactor c u₁
  set γ₂ := lorentzFactor c u₂
  have hγsum_pos : 0 < γ₁ + γ₂ := by linarith [lorentzFactor_pos c u₁, lorentzFactor_pos c u₂]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hc)
  have hdiff_sq : γ₁ ^ 2 - γ₂ ^ 2 = (‖u₁‖ ^ 2 - ‖u₂‖ ^ 2) / c ^ 2 := by
    have h1 := sq_lorentzFactor c u₁
    have h2 := sq_lorentzFactor c u₂
    calc
      γ₁ ^ 2 - γ₂ ^ 2 = (1 + ‖u₁‖ ^ 2 / c ^ 2) - (1 + ‖u₂‖ ^ 2 / c ^ 2) := by rw [h1, h2]
      _ = (‖u₁‖ ^ 2 - ‖u₂‖ ^ 2) / c ^ 2 := by ring
  have hprod : |γ₁ - γ₂| * (γ₁ + γ₂) =
      |‖u₁‖ - ‖u₂‖| * (‖u₁‖ + ‖u₂‖) / c ^ 2 := by
    rw [← abs_of_pos hγsum_pos, ← abs_mul,
      show (γ₁ - γ₂) * (γ₁ + γ₂) = γ₁ ^ 2 - γ₂ ^ 2 by ring, hdiff_sq,
      abs_div, abs_of_pos (sq_pos_of_pos hc),
      show ‖u₁‖ ^ 2 - ‖u₂‖ ^ 2 = (‖u₁‖ - ‖u₂‖) * (‖u₁‖ + ‖u₂‖) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg u₁) (norm_nonneg u₂))]
  have hnorm_sum : ‖u₁‖ + ‖u₂‖ ≤ c * (γ₁ + γ₂) := by
    linarith [norm_le_c_mul_lorentzFactor hc u₁, norm_le_c_mul_lorentzFactor hc u₂]
  have hnum : |‖u₁‖ - ‖u₂‖| * (‖u₁‖ + ‖u₂‖) ≤ ‖u₁ - u₂‖ * (c * (γ₁ + γ₂)) :=
    mul_le_mul (abs_norm_sub_norm_le u₁ u₂) hnorm_sum
      (add_nonneg (norm_nonneg u₁) (norm_nonneg u₂)) (norm_nonneg (u₁ - u₂))
  have hbound : |γ₁ - γ₂| * (γ₁ + γ₂) ≤ (‖u₁ - u₂‖ / c) * (γ₁ + γ₂) := by
    rw [hprod]
    calc
      |‖u₁‖ - ‖u₂‖| * (‖u₁‖ + ‖u₂‖) / c ^ 2
          ≤ (‖u₁ - u₂‖ * (c * (γ₁ + γ₂))) / c ^ 2 :=
            div_le_div_of_nonneg_right hnum (sq_nonneg c)
      _ = (‖u₁ - u₂‖ / c) * (γ₁ + γ₂) := by field_simp [hc2]
  exact le_of_mul_le_mul_right hbound hγsum_pos

/-- Second-order Taylor polynomial of $\gamma(\mathbf{u} + \mathbf{a})$ about $\mathbf{u}$:
$\gamma(\mathbf{u}) + \frac{\langle \mathbf{a}, \mathbf{u} \rangle}{c^2 \gamma(\mathbf{u})} +
\frac{\|\mathbf{a}\|^2 - (\langle \mathbf{a}, \mathbf{v} \rangle / c)^2}
{2 c^2 \gamma(\mathbf{u})}$. -/
noncomputable def lorentzFactorTaylor2 (c : ℝ) (u a : Vec3) : ℝ :=
  lorentzFactor c u + ⟪a, u⟫ / (c ^ 2 * lorentzFactor c u) +
    (‖a‖ ^ 2 - (⟪a, properToVel c u⟫ / c) ^ 2) / (2 * c ^ 2 * lorentzFactor c u)

lemma lorentzFactorTaylor2_def (c : ℝ) (u a : Vec3) :
    lorentzFactorTaylor2 c u a =
      lorentzFactor c u + ⟪a, u⟫ / (c ^ 2 * lorentzFactor c u) +
        (‖a‖ ^ 2 - (⟪a, properToVel c u⟫ / c) ^ 2) / (2 * c ^ 2 * lorentzFactor c u) := by
  unfold lorentzFactorTaylor2; rfl

/-- Explicit cubic remainder bound $|\gamma(\mathbf{u} + \mathbf{a}) - T_2(\mathbf{u}, \mathbf{a})|
\le (2 / c^3) \|\mathbf{a}\|^3$ for the second-order Taylor expansion of $\gamma$. -/
theorem lorentzFactor_taylor2_bound {c : ℝ} (hc : 0 < c) (u a : Vec3) :
    |lorentzFactor c (u + a) - lorentzFactorTaylor2 c u a| ≤ (2 / c ^ 3) * ‖a‖ ^ 3 := by
  set γ := lorentzFactor c u
  set γa := lorentzFactor c (u + a)
  set L := ⟪a, u⟫ / (c ^ 2 * γ)
  set Q := (‖a‖ ^ 2 - (⟪a, properToVel c u⟫ / c) ^ 2) / (2 * c ^ 2 * γ)
  have hγ1 : 1 ≤ γ := one_le_lorentzFactor c u
  have hγpos : 0 < γ := lorentzFactor_pos c u
  have hγa1 : 1 ≤ γa := one_le_lorentzFactor c (u + a)
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hγ_ne : γ ≠ 0 := ne_of_gt hγpos
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc
  have hT2_eq : lorentzFactorTaylor2 c u a = γ + L + Q := lorentzFactorTaylor2_def c u a
  have hinner_v : ⟪a, properToVel c u⟫ / c = c * L := by
    rw [properToVel_def, inner_smul_right]
    dsimp only [L, γ]
    field_simp [hc_ne, hγ_ne]
  have hQ_eq : Q = (‖a‖ ^ 2 - c ^ 2 * L ^ 2) / (2 * c ^ 2 * γ) := by
    dsimp only [Q]
    rw [hinner_v, mul_pow]
  have hL_abs : |L| ≤ ‖a‖ / c := by
    dsimp only [L]
    rw [abs_div, abs_of_pos (mul_pos hc2_pos hγpos)]
    have hcs : |⟪a, u⟫| ≤ ‖a‖ * (c * γ) :=
      le_trans (abs_real_inner_le_norm a u)
        (mul_le_mul_of_nonneg_left (norm_le_c_mul_lorentzFactor hc u) (norm_nonneg a))
    calc
      |⟪a, u⟫| / (c ^ 2 * γ) ≤ (‖a‖ * (c * γ)) / (c ^ 2 * γ) :=
        div_le_div_of_nonneg_right hcs (le_of_lt (mul_pos hc2_pos hγpos))
      _ = ‖a‖ / c := by field_simp [hc_ne, hγ_ne]
  have hQ_nonneg : 0 ≤ Q := by
    rw [hQ_eq]
    refine div_nonneg ?_ (by positivity)
    have hLsq : c ^ 2 * L ^ 2 ≤ ‖a‖ ^ 2 := by
      have habs := abs_le.mp hL_abs
      have hL2 : L ^ 2 ≤ (‖a‖ / c) ^ 2 := by
        nlinarith [norm_nonneg a, div_nonneg (norm_nonneg a) (le_of_lt hc)]
      calc
        c ^ 2 * L ^ 2 ≤ c ^ 2 * (‖a‖ / c) ^ 2 :=
          mul_le_mul_of_nonneg_left hL2 (le_of_lt hc2_pos)
        _ = ‖a‖ ^ 2 := by field_simp [hc_ne]
    linarith
  have hQ_le : Q ≤ ‖a‖ ^ 2 / (2 * c ^ 2 * γ) := by
    rw [hQ_eq]
    exact div_le_div_of_nonneg_right (by linarith [mul_nonneg (sq_nonneg c) (sq_nonneg L)])
      (by positivity)
  have hQ_le_half : Q ≤ ‖a‖ ^ 2 / (2 * c ^ 2) := by
    calc
      Q ≤ ‖a‖ ^ 2 / (2 * c ^ 2 * γ) := hQ_le
      _ ≤ ‖a‖ ^ 2 / (2 * c ^ 2) :=
          div_le_div_of_nonneg_left (sq_nonneg ‖a‖) (by positivity)
            (by simpa using mul_le_mul_of_nonneg_left hγ1 (by positivity : 0 ≤ 2 * c ^ 2))
  rw [hT2_eq]
  by_cases hsmall : ‖a‖ ≤ (6 / 7 : ℝ) * c * γ
  · have hL_γ : |L| ≤ (6 / 7 : ℝ) * γ := by
      calc
        |L| ≤ ‖a‖ / c := hL_abs
        _ ≤ ((6 / 7 : ℝ) * c * γ) / c :=
            div_le_div_of_nonneg_right hsmall (le_of_lt hc)
        _ = (6 / 7 : ℝ) * γ := by field_simp [hc_ne]
    have hT2_ge : (1 / 7 : ℝ) ≤ γ + L + Q := by
      have hL_low : -((6 / 7 : ℝ) * γ) ≤ L := (abs_le.mp hL_γ).1
      linarith
    have hsum_ge : (8 / 7 : ℝ) ≤ γa + (γ + L + Q) := by linarith
    have hQ_lin : Q ≤ (3 / 7 : ℝ) * (‖a‖ / c) := by
      have h1 : Q ≤ (‖a‖ / (2 * c ^ 2 * γ)) * ‖a‖ := by
        calc
          Q ≤ ‖a‖ ^ 2 / (2 * c ^ 2 * γ) := hQ_le
          _ = (‖a‖ / (2 * c ^ 2 * γ)) * ‖a‖ := by ring
      have h2 : ‖a‖ / (2 * c ^ 2 * γ) ≤ (3 / 7 : ℝ) / c := by
        rw [div_le_div_iff₀ (by positivity) hc]
        nlinarith
      calc
        Q ≤ (‖a‖ / (2 * c ^ 2 * γ)) * ‖a‖ := h1
        _ ≤ ((3 / 7 : ℝ) / c) * ‖a‖ :=
            mul_le_mul_of_nonneg_right h2 (norm_nonneg a)
        _ = (3 / 7 : ℝ) * (‖a‖ / c) := by ring
    have hsq_diff : γa ^ 2 - (γ + L + Q) ^ 2 = -(2 * L * Q + Q ^ 2) := by
      have hγa_sq : γa ^ 2 = γ ^ 2 + 2 * ⟪a, u⟫ / c ^ 2 + ‖a‖ ^ 2 / c ^ 2 := by
        have h1 := sq_lorentzFactor c (u + a)
        have h2 := sq_lorentzFactor c u
        have hnorm_add : ‖u + a‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪a, u⟫ + ‖a‖ ^ 2 := by
          rw [norm_add_sq_real, real_inner_comm]
        calc
          γa ^ 2 = 1 + (‖u‖ ^ 2 + 2 * ⟪a, u⟫ + ‖a‖ ^ 2) / c ^ 2 := by rw [h1, hnorm_add]
          _ = (1 + ‖u‖ ^ 2 / c ^ 2) + 2 * ⟪a, u⟫ / c ^ 2 + ‖a‖ ^ 2 / c ^ 2 := by ring
          _ = γ ^ 2 + 2 * ⟪a, u⟫ / c ^ 2 + ‖a‖ ^ 2 / c ^ 2 := by rw [← h2]
      have h2γL : 2 * γ * L = 2 * ⟪a, u⟫ / c ^ 2 := by
        dsimp only [L]
        field_simp [hc_ne, hγ_ne]
      have hL2_2γQ : L ^ 2 + 2 * γ * Q = ‖a‖ ^ 2 / c ^ 2 := by
        rw [hQ_eq]
        field_simp [hc_ne, hγ_ne]
        ring
      calc
        γa ^ 2 - (γ + L + Q) ^ 2
            = (γ ^ 2 + 2 * ⟪a, u⟫ / c ^ 2 + ‖a‖ ^ 2 / c ^ 2) -
                (γ ^ 2 + 2 * γ * L + (L ^ 2 + 2 * γ * Q) + 2 * L * Q + Q ^ 2) := by
              rw [hγa_sq]; ring
        _ = -(2 * L * Q + Q ^ 2) := by rw [h2γL, hL2_2γQ]; ring
    have hrem_sq : |γa ^ 2 - (γ + L + Q) ^ 2| ≤ (17 / 14 : ℝ) * (‖a‖ / c) ^ 3 := by
      rw [hsq_diff, abs_neg]
      have ht_nonneg : 0 ≤ ‖a‖ / c := div_nonneg (norm_nonneg a) (le_of_lt hc)
      have h1 : 2 * |L| * Q ≤ 2 * (‖a‖ / c) * (‖a‖ ^ 2 / (2 * c ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hL_abs zero_le_two) hQ_le_half hQ_nonneg
          (by positivity)
      have h2 : Q ^ 2 ≤ ((3 / 7 : ℝ) * (‖a‖ / c)) * (‖a‖ ^ 2 / (2 * c ^ 2)) := by
        rw [sq]
        exact mul_le_mul hQ_lin hQ_le_half hQ_nonneg (by positivity)
      calc
        |2 * L * Q + Q ^ 2| ≤ |2 * L * Q| + |Q ^ 2| := abs_add_le _ _
        _ = 2 * |L| * Q + Q ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg hQ_nonneg,
              abs_of_nonneg (sq_nonneg Q)]
        _ ≤ 2 * (‖a‖ / c) * (‖a‖ ^ 2 / (2 * c ^ 2)) +
              ((3 / 7 : ℝ) * (‖a‖ / c)) * (‖a‖ ^ 2 / (2 * c ^ 2)) := by linarith
        _ = (17 / 14 : ℝ) * (‖a‖ / c) ^ 3 := by ring
    have hprod_eq : |γa - (γ + L + Q)| * (γa + (γ + L + Q)) = |γa ^ 2 - (γ + L + Q) ^ 2| := by
      rw [← abs_of_pos (by linarith : 0 < γa + (γ + L + Q)), ← abs_mul]
      ring_nf
    have hdiv_bound : |γa - (γ + L + Q)| * (8 / 7 : ℝ) ≤
        ((17 / 16 : ℝ) * (‖a‖ / c) ^ 3) * (8 / 7 : ℝ) := by
      calc
        |γa - (γ + L + Q)| * (8 / 7 : ℝ)
            ≤ |γa - (γ + L + Q)| * (γa + (γ + L + Q)) :=
              mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
        _ = |γa ^ 2 - (γ + L + Q) ^ 2| := hprod_eq
        _ ≤ (17 / 14 : ℝ) * (‖a‖ / c) ^ 3 := hrem_sq
        _ = ((17 / 16 : ℝ) * (‖a‖ / c) ^ 3) * (8 / 7 : ℝ) := by ring
    have hfin : |γa - (γ + L + Q)| ≤ (17 / 16 : ℝ) * (‖a‖ / c) ^ 3 :=
      le_of_mul_le_mul_right hdiv_bound (by norm_num)
    calc
      |γa - (γ + L + Q)| ≤ (17 / 16 : ℝ) * (‖a‖ / c) ^ 3 := hfin
      _ ≤ 2 * (‖a‖ / c) ^ 3 := by
          have ht3 : 0 ≤ (‖a‖ / c) ^ 3 := pow_nonneg (div_nonneg (norm_nonneg a) (le_of_lt hc)) 3
          linarith
      _ = (2 / c ^ 3) * ‖a‖ ^ 3 := by ring
  · push Not at hsmall
    set t := ‖a‖ / c
    have ht_gt : (6 / 7 : ℝ) * γ < t := by
      dsimp only [t]
      rw [lt_div_iff₀ hc]
      linarith
    have hγ_lt : γ < (7 / 6 : ℝ) * t := by linarith
    have ht_ge : (6 / 7 : ℝ) ≤ t := by linarith
    have hL_bounds : -t ≤ L ∧ L ≤ t := abs_le.mp hL_abs
    rw [show (2 / c ^ 3) * ‖a‖ ^ 3 = 2 * t ^ 3 by dsimp only [t]; ring]
    rw [abs_le]
    have hQ_t : Q ≤ (1 / 2 : ℝ) * t ^ 2 := by
      rw [show (1 / 2 : ℝ) * t ^ 2 = ‖a‖ ^ 2 / (2 * c ^ 2) by dsimp only [t]; ring]
      exact hQ_le_half
    have ht_lin_pos : 0 ≤ 7 * t - 6 := by linarith
    have ht_quad_pos : 0 ≤ 84 * t ^ 2 + 51 * t - 48 := by
      have : (36 / 49 : ℝ) ≤ t ^ 2 := by nlinarith
      linarith
    by_cases hinner_nonpos : ⟪a, u⟫ ≤ 0
    · have hL_nonpos : L ≤ 0 := div_nonpos_of_nonpos_of_nonneg hinner_nonpos (by positivity)
      have hγa_le : γa ≤ γ + (1 / 2 : ℝ) * t ^ 2 := by
        have hsq : γa ^ 2 ≤ (γ + (1 / 2 : ℝ) * t ^ 2) ^ 2 := by
          have h1 := sq_lorentzFactor c (u + a)
          have h2 := sq_lorentzFactor c u
          have hnorm_add : ‖u + a‖ ^ 2 ≤ ‖u‖ ^ 2 + ‖a‖ ^ 2 := by
            rw [norm_add_sq_real, real_inner_comm]
            linarith
          have hγa2 : γa ^ 2 ≤ γ ^ 2 + t ^ 2 := by
            calc
              γa ^ 2 = 1 + ‖u + a‖ ^ 2 / c ^ 2 := h1
              _ ≤ 1 + (‖u‖ ^ 2 + ‖a‖ ^ 2) / c ^ 2 := by gcongr
              _ = γ ^ 2 + t ^ 2 := by rw [h2]; dsimp only [t]; ring
          nlinarith [sq_nonneg t]
        nlinarith [sq_nonneg t]
      constructor
      · have hpoly : 0 ≤ (1 / 294 : ℝ) * ((7 * t - 6) * (84 * t ^ 2 + 51 * t - 6) + 258) := by
          have : 0 ≤ 84 * t ^ 2 + 51 * t - 6 := by linarith
          positivity
        have hid : (1 / 294 : ℝ) * ((7 * t - 6) * (84 * t ^ 2 + 51 * t - 6) + 258) +
            (5 / 294 : ℝ) * t = 1 - (7 / 6 : ℝ) * t - (1 / 2 : ℝ) * t ^ 2 + 2 * t ^ 3 := by ring
        have ht_nonneg : 0 ≤ (5 / 294 : ℝ) * t := by positivity
        linarith
      · have hpoly : 0 ≤ (t / 98) * ((7 * t - 6) * (28 * t + 17) + 4) := by positivity
        have hid : (t / 98) * ((7 * t - 6) * (28 * t + 17) + 4) =
            2 * t ^ 3 - (t + (1 / 2 : ℝ) * t ^ 2) := by ring
        linarith [hL_bounds.1]
    · push Not at hinner_nonpos
      have hL_pos : 0 < L := div_pos hinner_nonpos (mul_pos hc2_pos hγpos)
      have hγa_le : γa ≤ γ + t := by
        have hlip := abs_lorentzFactor_sub_le hc (u + a) u
        rw [add_sub_cancel_left] at hlip
        linarith [(abs_le.mp hlip).2]
      constructor
      · have hpoly : 0 ≤ (1 / 294 : ℝ) * ((7 * t - 6) * (84 * t ^ 2 + 51 * t - 48) + 6) := by
          positivity
        have hid : (1 / 294 : ℝ) * ((7 * t - 6) * (84 * t ^ 2 + 51 * t - 48) + 6) +
            (5 / 294 : ℝ) * t = 1 - (13 / 6 : ℝ) * t - (1 / 2 : ℝ) * t ^ 2 + 2 * t ^ 3 := by ring
        have ht_nonneg : 0 ≤ (5 / 294 : ℝ) * t := by positivity
        linarith [hL_bounds.2]
      · have hpoly : 0 ≤ (1 / 294 : ℝ) * ((7 * t - 6) * (84 * t ^ 2 + 72 * t - 30) + 114) := by
          have : 0 ≤ 84 * t ^ 2 + 72 * t - 30 := by linarith
          positivity
        have hid : (1 / 294 : ℝ) * ((7 * t - 6) * (84 * t ^ 2 + 72 * t - 30) + 114) +
            (5 / 294 : ℝ) * t = 2 * t ^ 3 - ((13 / 6 : ℝ) * t - 1) := by ring
        have ht_nonneg : 0 ≤ (5 / 294 : ℝ) * t := by positivity
        linarith

/-- Explicit $\mathcal{O}(\Delta t^2)$ bound on the midpoint Lorentz factor defect
$\left|\frac{\gamma(\mathbf{u}^\dagger) + \gamma(\mathbf{u}^n)}{2} -
\gamma(\mathbf{u}^*)\right|$ for $0 \le \Delta t \le 1$. -/
theorem midpoint_lorentzFactor_bound {c dt K₁ K₂ : ℝ} (hc : 0 < c)
    (hdt0 : 0 ≤ dt) (hdt1 : dt ≤ 1)
    {un ustar udag : Vec3}
    (hun : ‖un - ustar‖ ≤ K₁ * dt)
    (hudag : ‖udag - ustar‖ ≤ K₁ * dt)
    (hmid : ‖(1 / 2 : ℝ) • (udag + un) - ustar‖ ≤ K₂ * dt ^ 3) :
    |(lorentzFactor c udag + lorentzFactor c un) / 2 - lorentzFactor c ustar| ≤
      (K₂ / c + K₁ ^ 2 / (2 * c ^ 2) + 2 * K₁ ^ 3 / c ^ 3) * dt ^ 2 := by
  set an := un - ustar
  set adag := udag - ustar
  set γs := lorentzFactor c ustar
  set vs := properToVel c ustar
  have hγs1 : 1 ≤ γs := one_le_lorentzFactor c ustar
  have hγs_pos : 0 < γs := lorentzFactor_pos c ustar
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc
  have han_eq : ustar + an = un := add_sub_cancel ustar un
  have hadag_eq : ustar + adag = udag := add_sub_cancel ustar udag
  have hmid_a : (1 / 2 : ℝ) • (adag + an) = (1 / 2 : ℝ) • (udag + un) - ustar := by
    dsimp only [adag, an]
    simp only [smul_add, smul_sub]
    module
  set Rn := lorentzFactor c un - lorentzFactorTaylor2 c ustar an
  set Rdag := lorentzFactor c udag - lorentzFactorTaylor2 c ustar adag
  have hRn : |Rn| ≤ (2 / c ^ 3) * ‖an‖ ^ 3 := by
    dsimp only [Rn]; rw [← han_eq]; exact lorentzFactor_taylor2_bound hc ustar an
  have hRdag : |Rdag| ≤ (2 / c ^ 3) * ‖adag‖ ^ 3 := by
    dsimp only [Rdag]; rw [← hadag_eq]; exact lorentzFactor_taylor2_bound hc ustar adag
  set Lmid := ⟪(1 / 2 : ℝ) • (udag + un) - ustar, ustar⟫ / (c ^ 2 * γs)
  set Qmid := ((‖adag‖ ^ 2 - (⟪adag, vs⟫ / c) ^ 2) +
    (‖an‖ ^ 2 - (⟪an, vs⟫ / c) ^ 2)) / (4 * c ^ 2 * γs)
  have hdecomp : (lorentzFactor c udag + lorentzFactor c un) / 2 - γs =
      Lmid + Qmid + (Rdag + Rn) / 2 := by
    have h1 : lorentzFactor c un = lorentzFactorTaylor2 c ustar an + Rn := by
      dsimp only [Rn]; ring
    have h2 : lorentzFactor c udag = lorentzFactorTaylor2 c ustar adag + Rdag := by
      dsimp only [Rdag]; ring
    rw [h1, h2, lorentzFactorTaylor2_def, lorentzFactorTaylor2_def]
    dsimp only [Lmid, Qmid]
    rw [← hmid_a, inner_smul_left, starRingEnd_apply, star_trivial, inner_add_left]
    ring
  have hdt3 : dt ^ 3 ≤ dt ^ 2 := by
    have hmul : dt ^ 2 * dt ≤ dt ^ 2 * 1 := mul_le_mul_of_nonneg_left hdt1 (sq_nonneg dt)
    linarith [show dt ^ 3 = dt ^ 2 * dt by ring]
  have hLmid : |Lmid| ≤ (K₂ / c) * dt ^ 2 := by
    dsimp only [Lmid]
    rw [abs_div, abs_of_pos (mul_pos hc2_pos hγs_pos)]
    have hcs : |⟪(1 / 2 : ℝ) • (udag + un) - ustar, ustar⟫| ≤
        ‖(1 / 2 : ℝ) • (udag + un) - ustar‖ * (c * γs) :=
      le_trans (abs_real_inner_le_norm _ _)
        (mul_le_mul_of_nonneg_left (norm_le_c_mul_lorentzFactor hc ustar) (norm_nonneg _))
    have hK2_nonneg : 0 ≤ K₂ * dt ^ 3 := le_trans (norm_nonneg _) hmid
    calc
      |⟪(1 / 2 : ℝ) • (udag + un) - ustar, ustar⟫| / (c ^ 2 * γs)
          ≤ (‖(1 / 2 : ℝ) • (udag + un) - ustar‖ * (c * γs)) / (c ^ 2 * γs) :=
            div_le_div_of_nonneg_right hcs (le_of_lt (mul_pos hc2_pos hγs_pos))
      _ = ‖(1 / 2 : ℝ) • (udag + un) - ustar‖ / c := by field_simp [hc_ne, ne_of_gt hγs_pos]
      _ ≤ (K₂ * dt ^ 3) / c := div_le_div_of_nonneg_right hmid (le_of_lt hc)
      _ = (K₂ / c) * dt ^ 3 := by ring
      _ ≤ (K₂ / c) * dt ^ 2 := by
          by_cases hdt_eq : dt = 0
          · simp [hdt_eq]
          · have hdt_pos : 0 < dt := lt_of_le_of_ne hdt0 (Ne.symm hdt_eq)
            have hK2 : 0 ≤ K₂ := nonneg_of_mul_nonneg_left hK2_nonneg (pow_pos hdt_pos 3)
            exact mul_le_mul_of_nonneg_left hdt3 (div_nonneg hK2 (le_of_lt hc))
  have hQmid : |Qmid| ≤ (K₁ ^ 2 / (2 * c ^ 2)) * dt ^ 2 := by
    dsimp only [Qmid]
    have hnum_le : (‖adag‖ ^ 2 - (⟪adag, vs⟫ / c) ^ 2) +
        (‖an‖ ^ 2 - (⟪an, vs⟫ / c) ^ 2) ≤ ‖adag‖ ^ 2 + ‖an‖ ^ 2 := by
      linarith [sq_nonneg (⟪adag, vs⟫ / c), sq_nonneg (⟪an, vs⟫ / c)]
    have hK1_dt : 0 ≤ K₁ * dt := le_trans (norm_nonneg an) hun
    have han_sq : ‖an‖ ^ 2 ≤ (K₁ * dt) ^ 2 := pow_le_pow_left₀ (norm_nonneg an) hun 2
    have hadag_sq : ‖adag‖ ^ 2 ≤ (K₁ * dt) ^ 2 := pow_le_pow_left₀ (norm_nonneg adag) hudag 2
    have hnum_abs : |(‖adag‖ ^ 2 - (⟪adag, vs⟫ / c) ^ 2) +
        (‖an‖ ^ 2 - (⟪an, vs⟫ / c) ^ 2)| ≤ 2 * (K₁ * dt) ^ 2 := by
      rw [abs_le]
      constructor
      · have hadag_cs : (⟪adag, vs⟫ / c) ^ 2 ≤ ‖adag‖ ^ 2 := by
          have hcs := abs_real_inner_le_norm adag vs
          have hvs : ‖vs‖ ≤ c := le_of_lt (norm_properToVel_lt hc ustar)
          have hdiv : |⟪adag, vs⟫ / c| ≤ ‖adag‖ := by
            rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
            exact le_trans hcs (mul_le_mul_of_nonneg_left hvs (norm_nonneg adag))
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hdiv 2
        have han_cs : (⟪an, vs⟫ / c) ^ 2 ≤ ‖an‖ ^ 2 := by
          have hcs := abs_real_inner_le_norm an vs
          have hvs : ‖vs‖ ≤ c := le_of_lt (norm_properToVel_lt hc ustar)
          have hdiv : |⟪an, vs⟫ / c| ≤ ‖an‖ := by
            rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
            exact le_trans hcs (mul_le_mul_of_nonneg_left hvs (norm_nonneg an))
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hdiv 2
        linarith
      · linarith
    rw [abs_div, abs_of_pos (by positivity : 0 < 4 * c ^ 2 * γs)]
    calc
      |(‖adag‖ ^ 2 - (⟪adag, vs⟫ / c) ^ 2) + (‖an‖ ^ 2 - (⟪an, vs⟫ / c) ^ 2)| /
          (4 * c ^ 2 * γs)
          ≤ (2 * (K₁ * dt) ^ 2) / (4 * c ^ 2 * γs) :=
            div_le_div_of_nonneg_right hnum_abs (by positivity)
      _ ≤ (2 * (K₁ * dt) ^ 2) / (4 * c ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (by simpa using mul_le_mul_of_nonneg_left hγs1 (by positivity : 0 ≤ 4 * c ^ 2))
      _ = (K₁ ^ 2 / (2 * c ^ 2)) * dt ^ 2 := by ring
  have hRmid : |(Rdag + Rn) / 2| ≤ (2 * K₁ ^ 3 / c ^ 3) * dt ^ 2 := by
    have hK1_dt : 0 ≤ K₁ * dt := le_trans (norm_nonneg an) hun
    have han_cub : ‖an‖ ^ 3 ≤ (K₁ * dt) ^ 3 := pow_le_pow_left₀ (norm_nonneg an) hun 3
    have hadag_cub : ‖adag‖ ^ 3 ≤ (K₁ * dt) ^ 3 := pow_le_pow_left₀ (norm_nonneg adag) hudag 3
    have hK1_3_dt3 : 0 ≤ K₁ ^ 3 * dt ^ 3 := by
      have : 0 ≤ (K₁ * dt) ^ 3 := pow_nonneg hK1_dt 3
      linarith [show (K₁ * dt) ^ 3 = K₁ ^ 3 * dt ^ 3 by ring]
    rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    calc
      |Rdag + Rn| / 2 ≤ (|Rdag| + |Rn|) / 2 :=
          div_le_div_of_nonneg_right (abs_add_le Rdag Rn) zero_le_two
      _ ≤ ((2 / c ^ 3) * ‖adag‖ ^ 3 + (2 / c ^ 3) * ‖an‖ ^ 3) / 2 := by gcongr
      _ ≤ ((2 / c ^ 3) * (K₁ * dt) ^ 3 + (2 / c ^ 3) * (K₁ * dt) ^ 3) / 2 := by gcongr
      _ = (2 / c ^ 3) * (K₁ ^ 3 * dt ^ 3) := by ring
      _ ≤ (2 / c ^ 3) * (K₁ ^ 3 * dt ^ 2) := by
          by_cases hdt_eq : dt = 0
          · simp [hdt_eq]
          · have hdt_pos : 0 < dt := lt_of_le_of_ne hdt0 (Ne.symm hdt_eq)
            have hK1_3 : 0 ≤ K₁ ^ 3 := nonneg_of_mul_nonneg_left hK1_3_dt3 (pow_pos hdt_pos 3)
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdt3 hK1_3) (by positivity)
      _ = (2 * K₁ ^ 3 / c ^ 3) * dt ^ 2 := by ring
  rw [hdecomp]
  calc
    |Lmid + Qmid + (Rdag + Rn) / 2|
        ≤ |Lmid + Qmid| + |(Rdag + Rn) / 2| := abs_add_le _ _
    _ ≤ |Lmid| + |Qmid| + |(Rdag + Rn) / 2| := by linarith [abs_add_le Lmid Qmid]
    _ ≤ (K₂ / c) * dt ^ 2 + (K₁ ^ 2 / (2 * c ^ 2)) * dt ^ 2 +
          (2 * K₁ ^ 3 / c ^ 3) * dt ^ 2 := by linarith
    _ = (K₂ / c + K₁ ^ 2 / (2 * c ^ 2) + 2 * K₁ ^ 3 / c ^ 3) * dt ^ 2 := by ring

/-! ### Quantitative scaling bounds for $\delta$, $\Gamma^n$, and
$\|\mathbf{u}^{n+1} - \mathbf{u}^\dagger\|$ -/

/-- When $\|\mathbf{u}^\dagger\| \ge u_{\min} > 0$ and
$|\delta| \le u_{\min}^2 / (4 c^2 \gamma^\dagger)$, both $|\Gamma^n - 1|$ and
$\|\mathbf{u}^{n+1} - \mathbf{u}^\dagger\|$ are bounded linearly in $|\delta|$. -/
theorem relGammaFactor_sub_one_le {c u_min : ℝ} (hc : 0 < c) (hu_min : 0 < u_min)
    {un ustar udag : Vec3} (hudag_min : u_min ≤ ‖udag‖)
    (hdelta : |relDelta c un ustar udag| ≤
      u_min ^ 2 / (4 * c ^ 2 * lorentzFactor c udag)) :
    |relGammaFactor c un ustar udag - 1| ≤
        ((2 * lorentzFactor c udag + 1) * c ^ 2 / u_min ^ 2) *
          |relDelta c un ustar udag| ∧
      ‖relOptVelocity c un ustar udag - udag‖ ≤
        ((2 * lorentzFactor c udag + 1) * c ^ 2 / u_min ^ 2) *
          ‖udag‖ * |relDelta c un ustar udag| := by
  set δ := relDelta c un ustar udag
  set γ := lorentzFactor c udag
  have hγ1 : 1 ≤ γ := one_le_lorentzFactor c udag
  have hγpos : 0 < γ := lorentzFactor_pos c udag
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc
  have humin2_pos : 0 < u_min ^ 2 := sq_pos_of_pos hu_min
  have hudag_ne : udag ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hγ_sub : γ ^ 2 - 1 = ‖udag‖ ^ 2 / c ^ 2 := by
    have := sq_lorentzFactor c udag
    linarith
  have hγ_sub_ge : u_min ^ 2 / c ^ 2 ≤ γ ^ 2 - 1 := by
    rw [hγ_sub]
    exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hc2_pos)
  have hγ_sub_pos : 0 < γ ^ 2 - 1 := lt_of_lt_of_le (div_pos humin2_pos hc2_pos) hγ_sub_ge
  have hδ_le_γ : |δ| ≤ γ / 4 := by
    have hu_le_cγ : u_min ^ 2 ≤ c ^ 2 * γ ^ 2 := by
      have : ‖udag‖ ≤ c * γ := norm_le_c_mul_lorentzFactor hc udag
      nlinarith [norm_nonneg udag]
    calc
      |δ| ≤ u_min ^ 2 / (4 * c ^ 2 * γ) := hdelta
      _ ≤ (c ^ 2 * γ ^ 2) / (4 * c ^ 2 * γ) :=
          div_le_div_of_nonneg_right hu_le_cγ (by positivity)
      _ = γ / 4 := by field_simp [ne_of_gt hc2_pos, ne_of_gt hγpos]
  set r := (2 * δ * γ + δ ^ 2) / (γ ^ 2 - 1)
  have hr_abs : |r| ≤ ((9 / 4 : ℝ) * γ * c ^ 2 / u_min ^ 2) * |δ| := by
    have hnum : |2 * δ * γ + δ ^ 2| ≤ (9 / 4 : ℝ) * γ * |δ| := by
      have hδ2 : |δ ^ 2| ≤ (γ / 4) * |δ| := by
        rw [abs_pow, sq]
        exact mul_le_mul_of_nonneg_right hδ_le_γ (abs_nonneg δ)
      calc
        |2 * δ * γ + δ ^ 2| ≤ |2 * δ * γ| + |δ ^ 2| := abs_add_le _ _
        _ = 2 * γ * |δ| + |δ ^ 2| := by
            rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hγpos]; ring
        _ ≤ 2 * γ * |δ| + (γ / 4) * |δ| := by linarith
        _ = (9 / 4 : ℝ) * γ * |δ| := by ring
    dsimp only [r]
    rw [abs_div, abs_of_pos hγ_sub_pos]
    calc
      |2 * δ * γ + δ ^ 2| / (γ ^ 2 - 1)
          ≤ ((9 / 4 : ℝ) * γ * |δ|) / (u_min ^ 2 / c ^ 2) :=
            div_le_div₀ (by positivity) hnum (div_pos humin2_pos hc2_pos) hγ_sub_ge
      _ = ((9 / 4 : ℝ) * γ * c ^ 2 / u_min ^ 2) * |δ| := by
          field_simp [ne_of_gt hc2_pos, ne_of_gt humin2_pos]
  have hr_le : |r| ≤ 9 / 16 := by
    calc
      |r| ≤ ((9 / 4 : ℝ) * γ * c ^ 2 / u_min ^ 2) * |δ| := hr_abs
      _ ≤ ((9 / 4 : ℝ) * γ * c ^ 2 / u_min ^ 2) * (u_min ^ 2 / (4 * c ^ 2 * γ)) :=
          mul_le_mul_of_nonneg_left hdelta (by positivity)
      _ = 9 / 16 := by field_simp [ne_of_gt hc2_pos, ne_of_gt humin2_pos, ne_of_gt hγpos]; ring
  have h1r_ge : (1 / 4 : ℝ) ≤ 1 + r := by
    have := (abs_le.mp hr_le).1
    linarith
  have hsqrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 + r) := by
    calc
      (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (1 + r) := Real.sqrt_le_sqrt (by linarith)
  have hΓ_eq : relGammaFactor c un ustar udag = Real.sqrt (1 + r) := by
    rw [relGammaFactor_eq_alt hc hudag_ne, relGammaFactorAlt_def]
  have hΓ_sub : |relGammaFactor c un ustar udag - 1| ≤
      ((2 * γ + 1) * c ^ 2 / u_min ^ 2) * |δ| := by
    rw [hΓ_eq]
    set s := Real.sqrt (1 + r)
    have hs1 : (3 / 2 : ℝ) ≤ s + 1 := by linarith
    have hprod : |s - 1| * (s + 1) = |r| := by
      rw [← abs_of_pos (by linarith : 0 < s + 1), ← abs_mul,
        show (s - 1) * (s + 1) = s ^ 2 - 1 by ring, Real.sq_sqrt (by linarith : 0 ≤ 1 + r)]
      ring_nf
    have hstep : |s - 1| * (3 / 2 : ℝ) ≤
        (((3 / 2 : ℝ) * γ * c ^ 2 / u_min ^ 2) * |δ|) * (3 / 2 : ℝ) := by
      calc
        |s - 1| * (3 / 2 : ℝ) ≤ |s - 1| * (s + 1) :=
            mul_le_mul_of_nonneg_left hs1 (abs_nonneg _)
        _ = |r| := hprod
        _ ≤ ((9 / 4 : ℝ) * γ * c ^ 2 / u_min ^ 2) * |δ| := hr_abs
        _ = (((3 / 2 : ℝ) * γ * c ^ 2 / u_min ^ 2) * |δ|) * (3 / 2 : ℝ) := by ring
    have h32 : |s - 1| ≤ ((3 / 2 : ℝ) * γ * c ^ 2 / u_min ^ 2) * |δ| :=
      le_of_mul_le_mul_right hstep (by norm_num)
    have hcoef : (3 / 2 : ℝ) * γ * c ^ 2 / u_min ^ 2 ≤ (2 * γ + 1) * c ^ 2 / u_min ^ 2 := by
      exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt humin2_pos)
    exact le_trans h32 (mul_le_mul_of_nonneg_right hcoef (abs_nonneg δ))
  refine ⟨hΓ_sub, ?_⟩
  rw [relOptVelocity_def,
    show relGammaFactor c un ustar udag • udag - udag =
      (relGammaFactor c un ustar udag - 1) • udag by rw [sub_smul, one_smul],
    norm_smul, Real.norm_eq_abs]
  calc
    |relGammaFactor c un ustar udag - 1| * ‖udag‖
        ≤ (((2 * γ + 1) * c ^ 2 / u_min ^ 2) * |δ|) * ‖udag‖ :=
          mul_le_mul_of_nonneg_right hΓ_sub (norm_nonneg udag)
    _ = ((2 * γ + 1) * c ^ 2 / u_min ^ 2) * ‖udag‖ * |δ| := by ring

/-! ### Asymptotic accuracy scaling as $\Delta t \to 0$ -/

private lemma eventually_abs_le_one_nhds_zero : ∀ᶠ dt : ℝ in nhds 0, |dt| ≤ 1 := by
  have hmem : Metric.closedBall (0 : ℝ) 1 ∈ nhds (0 : ℝ) :=
    Metric.closedBall_mem_nhds 0 zero_lt_one
  filter_upwards [hmem] with dt hdt
  simpa [Real.dist_eq] using hdt

private lemma eventually_const_mul_abs_pow_le {K eps : ℝ} (heps : 0 < eps) {n : ℕ} (hn : 0 < n) :
    ∀ᶠ dt : ℝ in nhds 0, K * |dt| ^ n ≤ eps := by
  by_cases hK : K ≤ 0
  · refine Eventually.of_forall fun dt ↦ ?_
    have : K * |dt| ^ n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hK (pow_nonneg (abs_nonneg dt) n)
    linarith
  · push Not at hK
    have ht : ContinuousAt (fun dt : ℝ ↦ K * |dt| ^ n) 0 :=
      (continuous_const.mul ((continuous_abs.pow n))).continuousAt
    have h0 : K * |(0 : ℝ)| ^ n < eps := by
      simp [zero_pow (Nat.ne_of_gt hn), heps]
    exact (ht.eventually (Iic_mem_nhds h0))

/-- Temporal accuracy scaling for the Higuera–Cary relativistic midpoint scheme:
$\delta = \mathcal{O}(\Delta t^3)$, $\Gamma^n - 1 = \mathcal{O}(\Delta t^3)$, and
$\mathbf{u}^{n+1} - \mathbf{u}^\dagger = \mathcal{O}(\Delta t^3)$ as $\Delta t \to 0$. -/
theorem hc_scheme_accuracy_scaling {c u_min C_E C_B C_u U_max : ℝ}
    (hc : 0 < c) (hu_min : 0 < u_min)
    (un ustar udag E_star E_half B_star B_half : ℝ → Vec3)
    (hstar : ∀ dt : ℝ,
      ustar dt = un dt + (dt / 2) • (E_star dt + vecCross (properToVel c (ustar dt)) (B_star dt)))
    (hdag : ∀ dt : ℝ,
      udag dt = un dt + dt • (E_half dt + vecCross (properToVel c (ustar dt)) (B_half dt)))
    (hE : ∀ dt : ℝ, ‖E_star dt - E_half dt‖ ≤ C_E * dt ^ 2)
    (hB : ∀ dt : ℝ, ‖B_star dt - B_half dt‖ ≤ C_B * dt ^ 2)
    (hudag_un : ∀ dt : ℝ, ‖udag dt - un dt‖ ≤ C_u * |dt|)
    (hun_ustar : ∀ dt : ℝ, ‖un dt - ustar dt‖ ≤ C_u * |dt|)
    (hudag_ustar : ∀ dt : ℝ, ‖udag dt - ustar dt‖ ≤ C_u * |dt|)
    (hU_max : ∀ dt : ℝ, ‖ustar dt‖ ≤ U_max)
    (hu_min_le : ∀ dt : ℝ, u_min ≤ ‖udag dt‖) :
    (fun dt ↦ relDelta c (un dt) (ustar dt) (udag dt)) =O[nhds 0] (fun dt ↦ dt ^ 3) ∧
      (fun dt ↦ relGammaFactor c (un dt) (ustar dt) (udag dt) - 1) =O[nhds 0] (fun dt ↦ dt ^ 3) ∧
      (fun dt ↦ relOptVelocity c (un dt) (ustar dt) (udag dt) - udag dt) =O[nhds 0]
        (fun dt ↦ dt ^ 3) := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc
  have hCE : 0 ≤ C_E := by have := hE 1; norm_num at this; exact le_trans (norm_nonneg _) this
  have hCB : 0 ≤ C_B := by have := hB 1; norm_num at this; exact le_trans (norm_nonneg _) this
  have hCu : 0 ≤ C_u := by have := hudag_un 1; norm_num at this; exact le_trans (norm_nonneg _) this
  have hU : 0 ≤ U_max := le_trans (norm_nonneg (ustar 0)) (hU_max 0)
  set K₂ := (C_E + c * C_B) / 2
  set K_γ := K₂ / c + C_u ^ 2 / (2 * c ^ 2) + 2 * C_u ^ 3 / c ^ 3
  set K_v := K_γ * U_max + K₂
  set K_δ := K_v * C_u / c ^ 2
  have hK₂_nonneg : 0 ≤ K₂ := by dsimp only [K₂]; positivity
  have hKγ_nonneg : 0 ≤ K_γ := by dsimp only [K_γ]; positivity
  have hKv_nonneg : 0 ≤ K_v := by dsimp only [K_v]; positivity
  have hKδ_nonneg : 0 ≤ K_δ := by dsimp only [K_δ]; positivity
  have hmid_bound : ∀ dt : ℝ,
      ‖ustar dt - (1 / 2 : ℝ) • (udag dt + un dt)‖ ≤ K₂ * |dt| ^ 3 := by
    intro dt
    rw [hc_midpoint_vel_diff c dt (un dt) (ustar dt) (udag dt) (E_star dt) (E_half dt)
      (B_star dt) (B_half dt) (hstar dt) (hdag dt), norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    have hcross : ‖vecCross (properToVel c (ustar dt)) (B_star dt - B_half dt)‖ ≤
        c * (C_B * dt ^ 2) :=
      le_trans (norm_vecCross_le _ _)
        (mul_le_mul (le_of_lt (norm_properToVel_lt hc (ustar dt))) (hB dt)
          (norm_nonneg _) (le_of_lt hc))
    have hsum : ‖(E_star dt - E_half dt) +
        vecCross (properToVel c (ustar dt)) (B_star dt - B_half dt)‖ ≤
        (C_E + c * C_B) * dt ^ 2 := by
      calc
        ‖(E_star dt - E_half dt) +
            vecCross (properToVel c (ustar dt)) (B_star dt - B_half dt)‖
            ≤ ‖E_star dt - E_half dt‖ +
                ‖vecCross (properToVel c (ustar dt)) (B_star dt - B_half dt)‖ := norm_add_le _ _
        _ ≤ C_E * dt ^ 2 + c * (C_B * dt ^ 2) := by linarith [hE dt]
        _ = (C_E + c * C_B) * dt ^ 2 := by ring
    calc
      (|dt| / 2) * ‖(E_star dt - E_half dt) +
          vecCross (properToVel c (ustar dt)) (B_star dt - B_half dt)‖
          ≤ (|dt| / 2) * ((C_E + c * C_B) * dt ^ 2) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = K₂ * |dt| ^ 3 := by
          dsimp only [K₂]; rw [← sq_abs]; ring
  have hδ_ev : ∀ᶠ dt : ℝ in nhds 0,
      |relDelta c (un dt) (ustar dt) (udag dt)| ≤ K_δ * |dt| ^ 3 := by
    filter_upwards [eventually_abs_le_one_nhds_zero] with dt hdt1
    have hγ_mid : |(lorentzFactor c (udag dt) + lorentzFactor c (un dt)) / 2 -
        lorentzFactor c (ustar dt)| ≤ K_γ * dt ^ 2 := by
      have hm := midpoint_lorentzFactor_bound hc (abs_nonneg dt) hdt1
        (hun_ustar dt) (hudag_ustar dt)
        (by rw [norm_sub_rev]; exact hmid_bound dt)
      rwa [sq_abs] at hm
    have hv_diff : ‖properToVel c (ustar dt) -
        (lorentzFactor c (udag dt) + lorentzFactor c (un dt))⁻¹ • (udag dt + un dt)‖ ≤
        K_v * dt ^ 2 := by
      rw [hc_vel_diff_decomp]
      set γs := lorentzFactor c (ustar dt)
      set γsum := lorentzFactor c (udag dt) + lorentzFactor c (un dt)
      have hγs1 : 1 ≤ γs := one_le_lorentzFactor c (ustar dt)
      have hγsum2 : 2 ≤ γsum := by
        linarith [one_le_lorentzFactor c (udag dt), one_le_lorentzFactor c (un dt)]
      have hpref_pos : 0 < 2 / (γs * γsum) := by positivity
      have hpref_le1 : 2 / (γs * γsum) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      have hpref_γs : (2 / (γs * γsum)) * γs ≤ 1 := by
        have h1 : (2 / (γs * γsum)) * γs = 2 / γsum := by
          field_simp [ne_of_gt (lt_of_lt_of_le zero_lt_one hγs1),
            ne_of_gt (lt_of_lt_of_le zero_lt_two hγsum2)]
        rw [h1, div_le_one (by positivity)]; linarith
      have hdt3 : |dt| ^ 3 ≤ dt ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg dt, sq_nonneg |dt|]
      have ht1 : ‖(γsum / 2 - γs) • ustar dt‖ ≤ K_γ * U_max * dt ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs]
        calc
          |γsum / 2 - γs| * ‖ustar dt‖ ≤ (K_γ * dt ^ 2) * U_max :=
              mul_le_mul hγ_mid (hU_max dt) (norm_nonneg _) (mul_nonneg hKγ_nonneg (sq_nonneg dt))
          _ = K_γ * U_max * dt ^ 2 := by ring
      have ht2 : ‖γs • (ustar dt - (1 / 2 : ℝ) • (udag dt + un dt))‖ ≤ γs * (K₂ * |dt| ^ 3) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le zero_lt_one hγs1)]
        exact mul_le_mul_of_nonneg_left (hmid_bound dt) (by linarith)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpref_pos]
      calc
        (2 / (γs * γsum)) * ‖(γsum / 2 - γs) • ustar dt +
            γs • (ustar dt - (1 / 2 : ℝ) • (udag dt + un dt))‖
            ≤ (2 / (γs * γsum)) * (‖(γsum / 2 - γs) • ustar dt‖ +
                ‖γs • (ustar dt - (1 / 2 : ℝ) • (udag dt + un dt))‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) (le_of_lt hpref_pos)
        _ ≤ (2 / (γs * γsum)) * (K_γ * U_max * dt ^ 2 + γs * (K₂ * |dt| ^ 3)) :=
              mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hpref_pos)
        _ = (2 / (γs * γsum)) * (K_γ * U_max * dt ^ 2) +
              ((2 / (γs * γsum)) * γs) * (K₂ * |dt| ^ 3) := by ring
        _ ≤ 1 * (K_γ * U_max * dt ^ 2) + 1 * (K₂ * dt ^ 2) := by
              have h1 := mul_le_mul_of_nonneg_right hpref_le1
                (mul_nonneg (mul_nonneg hKγ_nonneg hU) (sq_nonneg dt))
              have h2 := mul_le_mul_of_nonneg_right hpref_γs
                (mul_nonneg hK₂_nonneg (pow_nonneg (abs_nonneg dt) 3))
              have h3 : K₂ * |dt| ^ 3 ≤ K₂ * dt ^ 2 := mul_le_mul_of_nonneg_left hdt3 hK₂_nonneg
              linarith
        _ = K_v * dt ^ 2 := by dsimp only [K_v]; ring
    rw [relDelta_def, inner_smul_right]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hc2_pos)]
    calc
      (c ^ 2)⁻¹ * |⟪properToVel c (ustar dt) -
          (lorentzFactor c (udag dt) + lorentzFactor c (un dt))⁻¹ • (udag dt + un dt),
          udag dt - un dt⟫|
          ≤ (c ^ 2)⁻¹ * (‖properToVel c (ustar dt) -
              (lorentzFactor c (udag dt) + lorentzFactor c (un dt))⁻¹ • (udag dt + un dt)‖ *
              ‖udag dt - un dt‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (le_of_lt (inv_pos.mpr hc2_pos))
      _ ≤ (c ^ 2)⁻¹ * ((K_v * dt ^ 2) * (C_u * |dt|)) := by
            gcongr
            exact hudag_un dt
      _ = K_δ * |dt| ^ 3 := by dsimp only [K_δ]; rw [← sq_abs dt]; ring
  have hO_delta : (fun dt ↦ relDelta c (un dt) (ustar dt) (udag dt)) =O[nhds 0]
      (fun dt ↦ dt ^ 3) := by
    refine Asymptotics.IsBigO.of_bound K_δ ?_
    filter_upwards [hδ_ev] with dt hdt
    simpa [Real.norm_eq_abs, abs_pow] using hdt
  set U_dag_max := C_u + U_max
  set Γ_max := Real.sqrt (1 + U_dag_max ^ 2 / c ^ 2)
  have hΓ_max_pos : 0 < Γ_max :=
    Real.sqrt_pos.mpr (by positivity)
  have hudag_bound : ∀ᶠ dt : ℝ in nhds 0,
      ‖udag dt‖ ≤ U_dag_max ∧ lorentzFactor c (udag dt) ≤ Γ_max := by
    filter_upwards [eventually_abs_le_one_nhds_zero] with dt hdt1
    have hu : ‖udag dt‖ ≤ U_dag_max := by
      calc
        ‖udag dt‖ = ‖(udag dt - ustar dt) + ustar dt‖ := by rw [sub_add_cancel]
        _ ≤ ‖udag dt - ustar dt‖ + ‖ustar dt‖ := norm_add_le _ _
        _ ≤ C_u * |dt| + U_max := add_le_add (hudag_ustar dt) (hU_max dt)
        _ ≤ C_u * 1 + U_max := by gcongr
        _ = U_dag_max := by dsimp only [U_dag_max]; ring
    have hγ : lorentzFactor c (udag dt) ≤ Γ_max := by
      rw [lorentzFactor_def]
      dsimp only [Γ_max]
      refine Real.sqrt_le_sqrt ?_
      have : ‖udag dt‖ ^ 2 ≤ U_dag_max ^ 2 := by nlinarith [norm_nonneg (udag dt)]
      gcongr
    exact ⟨hu, hγ⟩
  have hsmall_delta : ∀ᶠ dt : ℝ in nhds 0,
      |relDelta c (un dt) (ustar dt) (udag dt)| ≤
        u_min ^ 2 / (4 * c ^ 2 * lorentzFactor c (udag dt)) := by
    have heps : 0 < u_min ^ 2 / (4 * c ^ 2 * Γ_max) := by positivity
    filter_upwards [hδ_ev, hudag_bound,
      eventually_const_mul_abs_pow_le heps (by norm_num : 0 < 3)] with dt hδ ⟨_, hγ⟩ hsmall
    calc
      |relDelta c (un dt) (ustar dt) (udag dt)| ≤ K_δ * |dt| ^ 3 := hδ
      _ ≤ u_min ^ 2 / (4 * c ^ 2 * Γ_max) := hsmall
      _ ≤ u_min ^ 2 / (4 * c ^ 2 * lorentzFactor c (udag dt)) :=
          div_le_div_of_nonneg_left (sq_nonneg u_min)
            (mul_pos (by positivity) (lorentzFactor_pos c (udag dt)))
            (mul_le_mul_of_nonneg_left hγ (by positivity))
  set C_Γ := ((2 * Γ_max + 1) * c ^ 2 / u_min ^ 2) * K_δ
  set C_vel := C_Γ * U_dag_max
  have hO_Γ : (fun dt ↦ relGammaFactor c (un dt) (ustar dt) (udag dt) - 1) =O[nhds 0]
      (fun dt ↦ dt ^ 3) := by
    refine Asymptotics.IsBigO.of_bound C_Γ ?_
    filter_upwards [hδ_ev, hudag_bound, hsmall_delta] with dt hδ ⟨_, hγ⟩ hsm
    have hstep := (relGammaFactor_sub_one_le hc hu_min (hu_min_le dt) hsm).1
    have hcoef : (2 * lorentzFactor c (udag dt) + 1) * c ^ 2 / u_min ^ 2 ≤
        (2 * Γ_max + 1) * c ^ 2 / u_min ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg u_min)
    simp only [Real.norm_eq_abs, abs_pow]
    calc
      |relGammaFactor c (un dt) (ustar dt) (udag dt) - 1|
          ≤ ((2 * lorentzFactor c (udag dt) + 1) * c ^ 2 / u_min ^ 2) *
              |relDelta c (un dt) (ustar dt) (udag dt)| := hstep
      _ ≤ ((2 * Γ_max + 1) * c ^ 2 / u_min ^ 2) * (K_δ * |dt| ^ 3) :=
          mul_le_mul hcoef hδ (abs_nonneg _) (by positivity)
      _ = C_Γ * |dt| ^ 3 := by dsimp only [C_Γ]; ring
  have hO_vel : (fun dt ↦ relOptVelocity c (un dt) (ustar dt) (udag dt) - udag dt) =O[nhds 0]
      (fun dt ↦ dt ^ 3) := by
    refine Asymptotics.IsBigO.of_bound C_vel ?_
    filter_upwards [hδ_ev, hudag_bound, hsmall_delta] with dt hδ ⟨hu, hγ⟩ hsm
    have hstep := (relGammaFactor_sub_one_le hc hu_min (hu_min_le dt) hsm).2
    have hcoef : (2 * lorentzFactor c (udag dt) + 1) * c ^ 2 / u_min ^ 2 ≤
        (2 * Γ_max + 1) * c ^ 2 / u_min ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg u_min)
    simp only [Real.norm_eq_abs, abs_pow]
    calc
      ‖relOptVelocity c (un dt) (ustar dt) (udag dt) - udag dt‖
          ≤ ((2 * lorentzFactor c (udag dt) + 1) * c ^ 2 / u_min ^ 2) *
              ‖udag dt‖ * |relDelta c (un dt) (ustar dt) (udag dt)| := hstep
      _ ≤ (((2 * Γ_max + 1) * c ^ 2 / u_min ^ 2) * U_dag_max) * (K_δ * |dt| ^ 3) :=
          mul_le_mul (mul_le_mul hcoef hu (norm_nonneg _) (by positivity)) hδ
            (abs_nonneg _) (by positivity)
      _ = C_vel * |dt| ^ 3 := by dsimp only [C_vel, C_Γ]; ring
  exact ⟨hO_delta, hO_Γ, hO_vel⟩

/-! ### Alternative trapezoidal-velocity scheme ($\mathcal{O}(\Delta t^4)$ scaling) -/

/-- Perturbation parameter $\delta$ evaluated directly at a midpoint velocity $\mathbf{v}^*$:
$\delta(\mathbf{u}^n, \mathbf{v}^*, \mathbf{u}^\dagger) =
\langle \mathbf{v}^* - \frac{\mathbf{u}^\dagger + \mathbf{u}^n}{\gamma^\dagger + \gamma^n},
\frac{\mathbf{u}^\dagger - \mathbf{u}^n}{c^2} \rangle$. -/
noncomputable def relDeltaOfVel (c : ℝ) (un vstar udag : Vec3) : ℝ :=
  ⟪vstar - (lorentzFactor c udag + lorentzFactor c un)⁻¹ • (udag + un),
    (c ^ 2)⁻¹ • (udag - un)⟫

lemma relDeltaOfVel_def (c : ℝ) (un vstar udag : Vec3) :
    relDeltaOfVel c un vstar udag =
      ⟪vstar - (lorentzFactor c udag + lorentzFactor c un)⁻¹ • (udag + un),
        (c ^ 2)⁻¹ • (udag - un)⟫ := by
  unfold relDeltaOfVel; rfl

/-- Relativistic velocity scaling factor $\Gamma^n$ parameterized directly by $\mathbf{v}^*$. -/
noncomputable def relGammaFactorOfVel (c : ℝ) (un vstar udag : Vec3) : ℝ :=
  (c / ‖udag‖) * Real.sqrt ((lorentzFactor c udag + relDeltaOfVel c un vstar udag) ^ 2 - 1)

lemma relGammaFactorOfVel_def (c : ℝ) (un vstar udag : Vec3) :
    relGammaFactorOfVel c un vstar udag =
      (c / ‖udag‖) *
        Real.sqrt ((lorentzFactor c udag + relDeltaOfVel c un vstar udag) ^ 2 - 1) := by
  unfold relGammaFactorOfVel; rfl

/-- Relativistic velocity update $\Gamma^n \mathbf{u}^\dagger$ parameterized directly by
$\mathbf{v}^*$. -/
noncomputable def relOptVelocityOfVel (c : ℝ) (un vstar udag : Vec3) : Vec3 :=
  relGammaFactorOfVel c un vstar udag • udag

lemma relOptVelocityOfVel_def (c : ℝ) (un vstar udag : Vec3) :
    relOptVelocityOfVel c un vstar udag = relGammaFactorOfVel c un vstar udag • udag := by
  unfold relOptVelocityOfVel; rfl

/-- Agreement between `relDeltaOfVel`, `relGammaFactorOfVel`, `relOptVelocityOfVel` at a
subluminal velocity $\mathbf{v}^*$ ($\|\mathbf{v}^*\| < c$) and `relDelta`, `relGammaFactor`,
`relOptVelocity` evaluated at $\mathbf{u}^* = \mathrm{velToProper}(c, \mathbf{v}^*)$. -/
theorem relOfVel_eq_rel_velToProper {c : ℝ} (hc : 0 < c) (un udag : Vec3) {vstar : Vec3}
    (hv : ‖vstar‖ < c) :
    relDeltaOfVel c un vstar udag = relDelta c un (velToProper c vstar) udag ∧
      relGammaFactorOfVel c un vstar udag = relGammaFactor c un (velToProper c vstar) udag ∧
      relOptVelocityOfVel c un vstar udag =
        relOptVelocity c un (velToProper c vstar) udag := by
  have hrt : properToVel c (velToProper c vstar) = vstar := properToVel_velToProper hc hv
  have hδ : relDeltaOfVel c un vstar udag = relDelta c un (velToProper c vstar) udag := by
    rw [relDeltaOfVel_def, relDelta_def, hrt]
  have hΓ : relGammaFactorOfVel c un vstar udag =
      relGammaFactor c un (velToProper c vstar) udag := by
    rw [relGammaFactorOfVel_def, relGammaFactor_def, hδ,
      energyTargetGamma_eq_lorentzFactor_add_relDelta (ne_of_gt hc)]
  refine ⟨hδ, hΓ, ?_⟩
  rw [relOptVelocityOfVel_def, relOptVelocity_def, hΓ]

/-- Subluminality of the trapezoidal velocity average
$\mathbf{v}^* = \frac{\mathbf{u}^{**} + \mathbf{u}^n}{\gamma^{**} + \gamma^n}$ for $c > 0$. -/
lemma norm_trapezoidal_vel_lt {c : ℝ} (hc : 0 < c) (un uss : Vec3) :
    ‖(lorentzFactor c uss + lorentzFactor c un)⁻¹ • (uss + un)‖ < c := by
  set γsum := lorentzFactor c uss + lorentzFactor c un
  have hγsum_pos : 0 < γsum := by linarith [lorentzFactor_pos c uss, lorentzFactor_pos c un]
  have huss : ‖uss‖ < c * lorentzFactor c uss := by
    have hv := norm_properToVel_lt hc uss
    rw [properToVel_def, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (lorentzFactor_pos c uss)),
      inv_mul_lt_iff₀ (lorentzFactor_pos c uss)] at hv
    linarith [mul_comm (lorentzFactor c uss) c]
  have hun : ‖un‖ < c * lorentzFactor c un := by
    have hv := norm_properToVel_lt hc un
    rw [properToVel_def, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (lorentzFactor_pos c un)),
      inv_mul_lt_iff₀ (lorentzFactor_pos c un)] at hv
    linarith [mul_comm (lorentzFactor c un) c]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hγsum_pos), inv_mul_lt_iff₀ hγsum_pos]
  calc
    ‖uss + un‖ ≤ ‖uss‖ + ‖un‖ := norm_add_le uss un
    _ < c * lorentzFactor c uss + c * lorentzFactor c un := add_lt_add huss hun
    _ = γsum * c := by dsimp only [γsum]; ring

/-- Temporal accuracy scaling for the alternative trapezoidal-velocity relativistic PIC scheme:
$\mathbf{u}^{**} - \mathbf{u}^\dagger = \mathcal{O}(\Delta t^3)$,
$\delta = \mathcal{O}(\Delta t^4)$, $\Gamma^n - 1 = \mathcal{O}(\Delta t^4)$, and
$\mathbf{u}^{n+1} - \mathbf{u}^\dagger = \mathcal{O}(\Delta t^4)$ as $\Delta t \to 0$. -/
theorem alt_scheme_accuracy_scaling {c u_min C_E C_B C_u U_max : ℝ}
    (hc : 0 < c) (hu_min : 0 < u_min)
    (un uss udag E_star E_half B_star B_half : ℝ → Vec3)
    (hss : ∀ dt : ℝ,
      let vstar := (lorentzFactor c (uss dt) + lorentzFactor c (un dt))⁻¹ • (uss dt + un dt)
      uss dt = un dt + dt • (E_star dt + vecCross vstar (B_star dt)))
    (hdag : ∀ dt : ℝ,
      let vstar := (lorentzFactor c (uss dt) + lorentzFactor c (un dt))⁻¹ • (uss dt + un dt)
      udag dt = un dt + dt • (E_half dt + vecCross vstar (B_half dt)))
    (hE : ∀ dt : ℝ, ‖E_star dt - E_half dt‖ ≤ C_E * dt ^ 2)
    (hB : ∀ dt : ℝ, ‖B_star dt - B_half dt‖ ≤ C_B * dt ^ 2)
    (hudag_un : ∀ dt : ℝ, ‖udag dt - un dt‖ ≤ C_u * |dt|)
    (hU_max : ∀ dt : ℝ, ‖udag dt‖ ≤ U_max)
    (hu_min_le : ∀ dt : ℝ, u_min ≤ ‖udag dt‖) :
    let vstar : ℝ → Vec3 := fun dt ↦
      (lorentzFactor c (uss dt) + lorentzFactor c (un dt))⁻¹ • (uss dt + un dt)
    (fun dt ↦ uss dt - udag dt) =O[nhds 0] (fun dt ↦ dt ^ 3) ∧
      (fun dt ↦ relDeltaOfVel c (un dt) (vstar dt) (udag dt)) =O[nhds 0] (fun dt ↦ dt ^ 4) ∧
      (fun dt ↦ relGammaFactorOfVel c (un dt) (vstar dt) (udag dt) - 1) =O[nhds 0]
        (fun dt ↦ dt ^ 4) ∧
      (fun dt ↦ relOptVelocityOfVel c (un dt) (vstar dt) (udag dt) - udag dt) =O[nhds 0]
        (fun dt ↦ dt ^ 4) := by
  intro vstar
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc
  have hCE : 0 ≤ C_E := by have := hE 1; norm_num at this; exact le_trans (norm_nonneg _) this
  have hCB : 0 ≤ C_B := by have := hB 1; norm_num at this; exact le_trans (norm_nonneg _) this
  have hCu : 0 ≤ C_u := by have := hudag_un 1; norm_num at this; exact le_trans (norm_nonneg _) this
  have hU : 0 ≤ U_max := le_trans (norm_nonneg (udag 0)) (hU_max 0)
  set K_ss := C_E + c * C_B
  set K_δ := 2 * K_ss * C_u / c ^ 2
  have hKss_nonneg : 0 ≤ K_ss := by dsimp only [K_ss]; positivity
  have hKδ_nonneg : 0 ≤ K_δ := by dsimp only [K_δ]; positivity
  have huss_udag : ∀ dt : ℝ, ‖uss dt - udag dt‖ ≤ K_ss * |dt| ^ 3 := by
    intro dt
    have hv_lt : ‖vstar dt‖ < c := norm_trapezoidal_vel_lt hc (un dt) (uss dt)
    rw [alt_trapezoidal_vel_diff dt (un dt) (uss dt) (udag dt) (vstar dt) (E_star dt) (E_half dt)
      (B_star dt) (B_half dt) (hss dt) (hdag dt), norm_smul, Real.norm_eq_abs]
    have hcross : ‖vecCross (vstar dt) (B_star dt - B_half dt)‖ ≤ c * (C_B * dt ^ 2) :=
      le_trans (norm_vecCross_le _ _)
        (mul_le_mul (le_of_lt hv_lt) (hB dt) (norm_nonneg _) (le_of_lt hc))
    calc
      |dt| * ‖(E_star dt - E_half dt) + vecCross (vstar dt) (B_star dt - B_half dt)‖
          ≤ |dt| * (‖E_star dt - E_half dt‖ + ‖vecCross (vstar dt) (B_star dt - B_half dt)‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg dt)
      _ ≤ |dt| * (C_E * dt ^ 2 + c * (C_B * dt ^ 2)) :=
            mul_le_mul_of_nonneg_left (add_le_add (hE dt) hcross) (abs_nonneg dt)
      _ = K_ss * |dt| ^ 3 := by dsimp only [K_ss]; rw [← sq_abs]; ring
  have hO_ss : (fun dt ↦ uss dt - udag dt) =O[nhds 0] (fun dt ↦ dt ^ 3) := by
    refine Asymptotics.IsBigO.of_bound K_ss ?_
    refine Eventually.of_forall fun dt ↦ ?_
    simpa [Real.norm_eq_abs, abs_pow] using huss_udag dt
  have hδ_all : ∀ dt : ℝ,
      |relDeltaOfVel c (un dt) (vstar dt) (udag dt)| ≤ K_δ * |dt| ^ 4 := by
    intro dt
    have hv_diff : ‖vstar dt -
        (lorentzFactor c (udag dt) + lorentzFactor c (un dt))⁻¹ • (udag dt + un dt)‖ ≤
        2 * ‖uss dt - udag dt‖ := by
      dsimp only [vstar]
      rw [alt_vel_diff_decomp]
      set γss_sum := lorentzFactor c (uss dt) + lorentzFactor c (un dt)
      set γdag_sum := lorentzFactor c (udag dt) + lorentzFactor c (un dt)
      have hγss_ge : 2 ≤ γss_sum := by
        linarith [one_le_lorentzFactor c (uss dt), one_le_lorentzFactor c (un dt)]
      have hγdag_ge : 2 ≤ γdag_sum := by
        linarith [one_le_lorentzFactor c (udag dt), one_le_lorentzFactor c (un dt)]
      have hinv_ss : γss_sum⁻¹ ≤ 1 := by
        rw [inv_le_one₀ (by linarith)]; linarith
      have ht1 : ‖γss_sum⁻¹ • (uss dt - udag dt)‖ ≤ ‖uss dt - udag dt‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith))]
        exact mul_le_of_le_one_left (norm_nonneg _) hinv_ss
      have hlip : |lorentzFactor c (udag dt) - lorentzFactor c (uss dt)| ≤
          ‖uss dt - udag dt‖ / c := by
        rw [norm_sub_rev]
        exact abs_lorentzFactor_sub_le hc (udag dt) (uss dt)
      have hsum_ratio : ‖udag dt + un dt‖ / γdag_sum ≤ c := by
        rw [div_le_iff₀ (by linarith)]
        calc
          ‖udag dt + un dt‖ ≤ ‖udag dt‖ + ‖un dt‖ := norm_add_le _ _
          _ ≤ c * lorentzFactor c (udag dt) + c * lorentzFactor c (un dt) :=
              add_le_add (norm_le_c_mul_lorentzFactor hc (udag dt))
                (norm_le_c_mul_lorentzFactor hc (un dt))
          _ = c * γdag_sum := by dsimp only [γdag_sum]; ring
      have ht2 : ‖((lorentzFactor c (udag dt) - lorentzFactor c (uss dt)) /
          (γss_sum * γdag_sum)) • (udag dt + un dt)‖ ≤ ‖uss dt - udag dt‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_div,
          abs_of_pos (mul_pos (by linarith : 0 < γss_sum) (by linarith : 0 < γdag_sum))]
        have hrew : |lorentzFactor c (udag dt) - lorentzFactor c (uss dt)| / (γss_sum * γdag_sum) *
            ‖udag dt + un dt‖ =
            γss_sum⁻¹ * (|lorentzFactor c (udag dt) - lorentzFactor c (uss dt)| *
              (‖udag dt + un dt‖ / γdag_sum)) := by
          field_simp [ne_of_gt (by linarith : 0 < γss_sum), ne_of_gt (by linarith : 0 < γdag_sum)]
        rw [hrew]
        calc
          γss_sum⁻¹ * (|lorentzFactor c (udag dt) - lorentzFactor c (uss dt)| *
              (‖udag dt + un dt‖ / γdag_sum))
              ≤ 1 * ((‖uss dt - udag dt‖ / c) * c) :=
                mul_le_mul hinv_ss
                  (mul_le_mul hlip hsum_ratio (div_nonneg (norm_nonneg _) (by linarith))
                    (div_nonneg (norm_nonneg _) (le_of_lt hc)))
                  (by positivity) zero_le_one
          _ = ‖uss dt - udag dt‖ := by field_simp [hc_ne]
      calc
        ‖γss_sum⁻¹ • (uss dt - udag dt) +
            ((lorentzFactor c (udag dt) - lorentzFactor c (uss dt)) /
              (γss_sum * γdag_sum)) • (udag dt + un dt)‖
            ≤ ‖γss_sum⁻¹ • (uss dt - udag dt)‖ +
                ‖((lorentzFactor c (udag dt) - lorentzFactor c (uss dt)) /
                  (γss_sum * γdag_sum)) • (udag dt + un dt)‖ := norm_add_le _ _
        _ ≤ 2 * ‖uss dt - udag dt‖ := by linarith
    rw [relDeltaOfVel_def, inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr hc2_pos)]
    calc
      (c ^ 2)⁻¹ * |⟪vstar dt -
          (lorentzFactor c (udag dt) + lorentzFactor c (un dt))⁻¹ • (udag dt + un dt),
          udag dt - un dt⟫|
          ≤ (c ^ 2)⁻¹ * (‖vstar dt -
              (lorentzFactor c (udag dt) + lorentzFactor c (un dt))⁻¹ • (udag dt + un dt)‖ *
              ‖udag dt - un dt‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (le_of_lt (inv_pos.mpr hc2_pos))
      _ ≤ (c ^ 2)⁻¹ * ((2 * (K_ss * |dt| ^ 3)) * (C_u * |dt|)) := by
            gcongr
            · linarith [huss_udag dt]
            · exact hudag_un dt
      _ = K_δ * |dt| ^ 4 := by dsimp only [K_δ]; ring
  have hO_delta : (fun dt ↦ relDeltaOfVel c (un dt) (vstar dt) (udag dt)) =O[nhds 0]
      (fun dt ↦ dt ^ 4) := by
    refine Asymptotics.IsBigO.of_bound K_δ ?_
    refine Eventually.of_forall fun dt ↦ ?_
    simpa [Real.norm_eq_abs, abs_pow] using hδ_all dt
  set Γ_max := Real.sqrt (1 + U_max ^ 2 / c ^ 2)
  have hΓ_max_pos : 0 < Γ_max := Real.sqrt_pos.mpr (by positivity)
  have hγ_le : ∀ dt : ℝ, lorentzFactor c (udag dt) ≤ Γ_max := by
    intro dt
    rw [lorentzFactor_def]
    dsimp only [Γ_max]
    refine Real.sqrt_le_sqrt ?_
    have : ‖udag dt‖ ^ 2 ≤ U_max ^ 2 := by nlinarith [norm_nonneg (udag dt), hU_max dt]
    gcongr
  have hsmall_delta : ∀ᶠ dt : ℝ in nhds 0,
      |relDeltaOfVel c (un dt) (vstar dt) (udag dt)| ≤
        u_min ^ 2 / (4 * c ^ 2 * lorentzFactor c (udag dt)) := by
    have heps : 0 < u_min ^ 2 / (4 * c ^ 2 * Γ_max) := by positivity
    filter_upwards [eventually_const_mul_abs_pow_le heps (by norm_num : 0 < 4)] with dt hsmall
    calc
      |relDeltaOfVel c (un dt) (vstar dt) (udag dt)| ≤ K_δ * |dt| ^ 4 := hδ_all dt
      _ ≤ u_min ^ 2 / (4 * c ^ 2 * Γ_max) := hsmall
      _ ≤ u_min ^ 2 / (4 * c ^ 2 * lorentzFactor c (udag dt)) :=
          div_le_div_of_nonneg_left (sq_nonneg u_min)
            (mul_pos (by positivity) (lorentzFactor_pos c (udag dt)))
            (mul_le_mul_of_nonneg_left (hγ_le dt) (by positivity))
  set C_Γ := ((2 * Γ_max + 1) * c ^ 2 / u_min ^ 2) * K_δ
  set C_vel := C_Γ * U_max
  have hO_Γ : (fun dt ↦ relGammaFactorOfVel c (un dt) (vstar dt) (udag dt) - 1) =O[nhds 0]
      (fun dt ↦ dt ^ 4) := by
    refine Asymptotics.IsBigO.of_bound C_Γ ?_
    filter_upwards [hsmall_delta] with dt hsm
    have hv_lt : ‖vstar dt‖ < c := norm_trapezoidal_vel_lt hc (un dt) (uss dt)
    have hrel := relOfVel_eq_rel_velToProper hc (un dt) (udag dt) hv_lt
    rw [hrel.1] at hsm
    have hstep := (relGammaFactor_sub_one_le hc hu_min (hu_min_le dt) hsm).1
    rw [← hrel.1, ← hrel.2.1] at hstep
    have hcoef : (2 * lorentzFactor c (udag dt) + 1) * c ^ 2 / u_min ^ 2 ≤
        (2 * Γ_max + 1) * c ^ 2 / u_min ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith [hγ_le dt]) (sq_nonneg u_min)
    simp only [Real.norm_eq_abs, abs_pow]
    calc
      |relGammaFactorOfVel c (un dt) (vstar dt) (udag dt) - 1|
          ≤ ((2 * lorentzFactor c (udag dt) + 1) * c ^ 2 / u_min ^ 2) *
              |relDeltaOfVel c (un dt) (vstar dt) (udag dt)| := hstep
      _ ≤ ((2 * Γ_max + 1) * c ^ 2 / u_min ^ 2) * (K_δ * |dt| ^ 4) :=
          mul_le_mul hcoef (hδ_all dt) (abs_nonneg _) (by positivity)
      _ = C_Γ * |dt| ^ 4 := by dsimp only [C_Γ]; ring
  have hO_vel : (fun dt ↦ relOptVelocityOfVel c (un dt) (vstar dt) (udag dt) - udag dt) =O[nhds 0]
      (fun dt ↦ dt ^ 4) := by
    refine Asymptotics.IsBigO.of_bound C_vel ?_
    filter_upwards [hsmall_delta] with dt hsm
    have hv_lt : ‖vstar dt‖ < c := norm_trapezoidal_vel_lt hc (un dt) (uss dt)
    have hrel := relOfVel_eq_rel_velToProper hc (un dt) (udag dt) hv_lt
    rw [hrel.1] at hsm
    have hstep := (relGammaFactor_sub_one_le hc hu_min (hu_min_le dt) hsm).2
    rw [← hrel.1, ← hrel.2.2] at hstep
    have hcoef : (2 * lorentzFactor c (udag dt) + 1) * c ^ 2 / u_min ^ 2 ≤
        (2 * Γ_max + 1) * c ^ 2 / u_min ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith [hγ_le dt]) (sq_nonneg u_min)
    simp only [Real.norm_eq_abs, abs_pow]
    calc
      ‖relOptVelocityOfVel c (un dt) (vstar dt) (udag dt) - udag dt‖
          ≤ ((2 * lorentzFactor c (udag dt) + 1) * c ^ 2 / u_min ^ 2) *
              ‖udag dt‖ * |relDeltaOfVel c (un dt) (vstar dt) (udag dt)| := hstep
      _ ≤ (((2 * Γ_max + 1) * c ^ 2 / u_min ^ 2) * U_max) * (K_δ * |dt| ^ 4) :=
          mul_le_mul (mul_le_mul hcoef (hU_max dt) (norm_nonneg _) (by positivity)) (hδ_all dt)
            (abs_nonneg _) (by positivity)
      _ = C_vel * |dt| ^ 4 := by dsimp only [C_vel, C_Γ]; ring
  exact ⟨hO_ss, hO_delta, hO_Γ, hO_vel⟩

/-- Reformulation of `alt_scheme_accuracy_scaling` in terms of `relDelta`, `relGammaFactor`, and
`relOptVelocity` evaluated at the effective proper velocity
$\mathbf{u}_{\mathrm{eff}}^* = \mathrm{velToProper}(c, \mathbf{v}^*)$. -/
theorem alt_scheme_accuracy_scaling_via_velToProper {c u_min C_E C_B C_u U_max : ℝ}
    (hc : 0 < c) (hu_min : 0 < u_min)
    (un uss udag E_star E_half B_star B_half : ℝ → Vec3)
    (hss : ∀ dt : ℝ,
      let vstar := (lorentzFactor c (uss dt) + lorentzFactor c (un dt))⁻¹ • (uss dt + un dt)
      uss dt = un dt + dt • (E_star dt + vecCross vstar (B_star dt)))
    (hdag : ∀ dt : ℝ,
      let vstar := (lorentzFactor c (uss dt) + lorentzFactor c (un dt))⁻¹ • (uss dt + un dt)
      udag dt = un dt + dt • (E_half dt + vecCross vstar (B_half dt)))
    (hE : ∀ dt : ℝ, ‖E_star dt - E_half dt‖ ≤ C_E * dt ^ 2)
    (hB : ∀ dt : ℝ, ‖B_star dt - B_half dt‖ ≤ C_B * dt ^ 2)
    (hudag_un : ∀ dt : ℝ, ‖udag dt - un dt‖ ≤ C_u * |dt|)
    (hU_max : ∀ dt : ℝ, ‖udag dt‖ ≤ U_max)
    (hu_min_le : ∀ dt : ℝ, u_min ≤ ‖udag dt‖) :
    let ustar_eff : ℝ → Vec3 := fun dt ↦
      velToProper c ((lorentzFactor c (uss dt) + lorentzFactor c (un dt))⁻¹ • (uss dt + un dt))
    (fun dt ↦ uss dt - udag dt) =O[nhds 0] (fun dt ↦ dt ^ 3) ∧
      (fun dt ↦ relDelta c (un dt) (ustar_eff dt) (udag dt)) =O[nhds 0] (fun dt ↦ dt ^ 4) ∧
      (fun dt ↦ relGammaFactor c (un dt) (ustar_eff dt) (udag dt) - 1) =O[nhds 0]
        (fun dt ↦ dt ^ 4) ∧
      (fun dt ↦ relOptVelocity c (un dt) (ustar_eff dt) (udag dt) - udag dt) =O[nhds 0]
        (fun dt ↦ dt ^ 4) := by
  have hmain := alt_scheme_accuracy_scaling hc hu_min un uss udag E_star E_half B_star B_half
    hss hdag hE hB hudag_un hU_max hu_min_le
  dsimp only at hmain
  refine ⟨hmain.1, ?_, ?_, ?_⟩
  · have heq : (fun dt ↦ relDelta c (un dt)
        (velToProper c ((lorentzFactor c (uss dt) + lorentzFactor c (un dt))⁻¹ •
          (uss dt + un dt))) (udag dt)) =
        (fun dt ↦ relDeltaOfVel c (un dt)
          ((lorentzFactor c (uss dt) + lorentzFactor c (un dt))⁻¹ • (uss dt + un dt))
          (udag dt)) := by
      funext dt
      exact (relOfVel_eq_rel_velToProper hc (un dt) (udag dt)
        (norm_trapezoidal_vel_lt hc (un dt) (uss dt))).1.symm
    rw [heq]; exact hmain.2.1
  · have heq : (fun dt ↦ relGammaFactor c (un dt)
        (velToProper c ((lorentzFactor c (uss dt) + lorentzFactor c (un dt))⁻¹ •
          (uss dt + un dt))) (udag dt) - 1) =
        (fun dt ↦ relGammaFactorOfVel c (un dt)
          ((lorentzFactor c (uss dt) + lorentzFactor c (un dt))⁻¹ • (uss dt + un dt))
          (udag dt) - 1) := by
      funext dt
      rw [(relOfVel_eq_rel_velToProper hc (un dt) (udag dt)
        (norm_trapezoidal_vel_lt hc (un dt) (uss dt))).2.1]
    rw [heq]; exact hmain.2.2.1
  · have heq : (fun dt ↦ relOptVelocity c (un dt)
        (velToProper c ((lorentzFactor c (uss dt) + lorentzFactor c (un dt))⁻¹ •
          (uss dt + un dt))) (udag dt) - udag dt) =
        (fun dt ↦ relOptVelocityOfVel c (un dt)
          ((lorentzFactor c (uss dt) + lorentzFactor c (un dt))⁻¹ • (uss dt + un dt))
          (udag dt) - udag dt) := by
      funext dt
      rw [(relOfVel_eq_rel_velToProper hc (un dt) (udag dt)
        (norm_trapezoidal_vel_lt hc (un dt) (uss dt))).2.2]
    rw [heq]; exact hmain.2.2.2

end

end Papers.arxiv_2605_18542
