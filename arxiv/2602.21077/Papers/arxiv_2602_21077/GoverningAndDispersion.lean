module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Constantin, Nicolas Gindrier, Otmar
   Scherzer, "Pressure beneath a periodic travelling water-wave in constant-vorticity flow over
   a flat bed", arXiv:2602.21077 (v3), https://arxiv.org/abs/2602.21077. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_21077.Defs

import Papers.arxiv_2602_21077.HyperbolicHelpers
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Governing Equations, Nondimensionalization, and Dispersion Relation

Formalization of Section 2 and Appendix 1 of Constantin, Gindrier, and Scherzer
(`arXiv:2602.21077v3`, `cgs-revised.tex`): nondimensionalization of the
free-boundary rotational Euler equations (`\ref{mc0}`–`\ref{bcp0}`, `\ref{gend}`), Fourier mode
PDE and dispersion relation (`\ref{ndv}`, `\ref{psiuv}`, `\ref{lint}`, `\ref{eqfc1}`,
`\ref{eqfc2}`), stationary waves and wave blocking (`\ref{sec:sw}`, `\ref{block}`, `\ref{sw}`),
right-propagating wave classification (`\ref{sec:wpr}`, `\ref{sir}`, `\ref{fw}`, `\ref{excl}`,
`\ref{sws}`, `\ref{excl2}`, `\ref{wa}`), and flow-reversal with critical layers (`\ref{frl0}`,
`\ref{crl0}`, `\ref{frl}`, `\ref{lsp}`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2602_21077

/-! ### 1. Nondimensionalization of the governing equations -/

private lemma deriv_comp_div_const (f : ℝ → ℝ) (c x : ℝ) :
    deriv (fun x' ↦ f (x' / c)) x = c⁻¹ * deriv f (x / c) := by
  have h : (fun x' ↦ f (x' / c)) = fun z ↦ f (c⁻¹ * z) := by ext x'; simp [div_eq_inv_mul]
  rw [h, deriv_comp_mul_left c⁻¹ f x, smul_eq_mul, div_eq_inv_mul x c]

private lemma deriv_comp_mul_div_const (f : ℝ → ℝ) (a b t : ℝ) :
    deriv (fun t' ↦ f (a * t' / b)) t = (a / b) * deriv f (a * t / b) := by
  have h : (fun t' ↦ f (a * t' / b)) = fun z ↦ f ((a / b) * z) := by ext t'; ring_nf
  rw [h, deriv_comp_mul_left (a / b) f t, smul_eq_mul]; congr 2; ring

private lemma curriedPartialX_scale (α L d X Y : ℝ) (f : ℝ → ℝ → ℝ) :
    curriedPartialX (fun X' Y' ↦ α * f (X' / L) (Y' / d)) X Y =
      (α / L) * curriedPartialX f (X / L) (Y / d) := by
  simp only [curriedPartialX_apply, deriv_const_mul_field]
  rw [deriv_comp_div_const (fun x' ↦ f x' (Y / d)) L X]; ring

private lemma curriedPartialY_scale (α L d X Y : ℝ) (f : ℝ → ℝ → ℝ) :
    curriedPartialY (fun X' Y' ↦ α * f (X' / L) (Y' / d)) X Y =
      (α / d) * curriedPartialY f (X / L) (Y / d) := by
  simp only [curriedPartialY_apply, deriv_const_mul_field]
  rw [deriv_comp_div_const (fun y' ↦ f (X / L) y') d Y]; ring

/-- Equivalence between the physical free-boundary Euler-vorticity system (`\eqref{mc0}`--
`\eqref{bcp0}`) and the nondimensional system (`\eqref{gend}`) under the scaling (`\eqref{nd}`)--
(`\eqref{pnp}`). -/
theorem satisfiesPhysicalEulerVorticity_iff_satisfiesNondimEuler
    {d g ρ P_atm Ω a L : ℝ} (hd : 0 < d) (hL : 0 < L) (hg : 0 < g) (hρ : 0 < ρ) (ha : 0 < a)
    {h : ℝ → ℝ → ℝ} {u v p : ℝ → ℝ → ℝ → ℝ}
    (hu : ∀ x y t, DifferentiableAt ℝ (fun y' ↦ u x y' t) y)
    (hp : ∀ x y t, DifferentiableAt ℝ (fun y' ↦ p x y' t) y) :
    let c₀ := Real.sqrt (g * d)
    let δ := d / L
    let ε := a / d
    let ω := Ω * Real.sqrt (d / g)
    let η : ℝ → ℝ → ℝ := fun X T ↦ a * h (X / L) (c₀ * T / L)
    let U : ℝ → ℝ → ℝ → ℝ := fun X Y T ↦ c₀ * u (X / L) (Y / d) (c₀ * T / L)
    let V : ℝ → ℝ → ℝ → ℝ := fun X Y T ↦ (d * c₀ / L) * v (X / L) (Y / d) (c₀ * T / L)
    let P := physicalPressureOfDynamic ρ g d P_atm (fun X Y T ↦ p (X / L) (Y / d) (c₀ * T / L))
    SatisfiesPhysicalEulerVorticity d g ρ P_atm Ω η U V P ↔
      SatisfiesNondimEuler δ ε ω h u v p := by
  intro c₀ δ ε ω η U V P
  have hc₀ : 0 < c₀ := Real.sqrt_pos.mpr (mul_pos hg hd)
  have hc₀_sq : c₀ ^ 2 = g * d := Real.sq_sqrt (le_of_lt (mul_pos hg hd))
  have hω_mul : ω * c₀ = Ω * d := by
    dsimp only [ω, c₀]
    calc
      Ω * Real.sqrt (d / g) * Real.sqrt (g * d) = Ω * Real.sqrt ((d / g) * (g * d)) := by
        rw [mul_assoc, ← Real.sqrt_mul (div_nonneg (le_of_lt hd) (le_of_lt hg))]
      _ = Ω * Real.sqrt (d * d) := by congr 2; field_simp [hg.ne']
      _ = Ω * d := by rw [Real.sqrt_mul_self (le_of_lt hd)]
  have hUT : ∀ X Y T, deriv (fun T' ↦ U X Y T') T =
      (c₀ ^ 2 / L) * deriv (fun t' ↦ u (X / L) (Y / d) t') (c₀ * T / L) := by
    intro X Y T; simp only [U, deriv_const_mul_field]
    rw [deriv_comp_mul_div_const (fun t' ↦ u (X / L) (Y / d) t') c₀ L T]; ring
  have hVT : ∀ X Y T, deriv (fun T' ↦ V X Y T') T =
      (d * c₀ ^ 2 / L ^ 2) * deriv (fun t' ↦ v (X / L) (Y / d) t') (c₀ * T / L) := by
    intro X Y T; simp only [V, deriv_const_mul_field]
    rw [deriv_comp_mul_div_const (fun t' ↦ v (X / L) (Y / d) t') c₀ L T]; ring
  have hPX : ∀ X Y T, curriedPartialX (fun X' Y' ↦ P X' Y' T) X Y =
      (ρ * g * d / L) * curriedPartialX (fun x' y' ↦ p x' y' (c₀ * T / L)) (X / L) (Y / d) := by
    intro X Y T
    simp only [P, physicalPressureOfDynamic_apply, curriedPartialX_apply, deriv_const_add',
      deriv_const_mul_field]
    rw [deriv_comp_div_const (fun x' ↦ p x' (Y / d) (c₀ * T / L)) L X]; ring
  have hPY : ∀ X Y T, curriedPartialY (fun X' Y' ↦ P X' Y' T) X Y =
      -ρ * g + ρ * g * curriedPartialY (fun x' y' ↦ p x' y' (c₀ * T / L)) (X / L) (Y / d) := by
    intro X Y T
    simp only [P, physicalPressureOfDynamic_apply, curriedPartialY_apply]
    have hd1 := (hasDerivAt_const Y P_atm).sub ((hasDerivAt_id Y).const_mul (ρ * g))
    have hd2 := (HasDerivAt.comp Y (hp (X / L) (Y / d) (c₀ * T / L)).hasDerivAt
      ((hasDerivAt_id Y).div_const d)).const_mul (ρ * g * d)
    have hderiv :
        deriv (fun y' ↦ P_atm - ρ * g * y' + ρ * g * d * p (X / L) (y' / d) (c₀ * T / L)) Y =
        0 - ρ * g * 1 + ρ * g * d *
          (deriv (fun y' ↦ p (X / L) y' (c₀ * T / L)) (Y / d) * (1 / d)) := (hd1.add hd2).deriv
    rw [hderiv]; field_simp [hd.ne']; ring
  have hdom_iff : ∀ X Y T,
      (-d < Y ∧ Y < η X T) ↔ (-1 < Y / d ∧ Y / d < ε * h (X / L) (c₀ * T / L)) := by
    intro X Y T; rw [lt_div_iff₀ hd, div_lt_iff₀ hd]
    have hε : ε * h (X / L) (c₀ * T / L) * d = η X T := by dsimp only [ε, η]; field_simp [hd.ne']
    rw [hε]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩
  have hmc_pt : ∀ X Y T,
      curriedDiv2D (fun X' Y' ↦ U X' Y' T) (fun X' Y' ↦ V X' Y' T) X Y = 0 ↔
        curriedDiv2D (fun x' y' ↦ u x' y' (c₀ * T / L)) (fun x' y' ↦ v x' y' (c₀ * T / L))
          (X / L) (Y / d) = 0 := by
    intro X Y T; dsimp only [U, V]
    rw [curriedDiv2D_apply, curriedDiv2D_apply,
      curriedPartialX_scale c₀ L d X Y (fun x' y' ↦ u x' y' (c₀ * T / L)),
      curriedPartialY_scale (d * c₀ / L) L d X Y (fun x' y' ↦ v x' y' (c₀ * T / L))]
    have hcoeff : d * c₀ / L / d = c₀ / L := by field_simp [hd.ne', hL.ne']
    rw [hcoeff, ← mul_add, mul_eq_zero]; simp [(div_pos hc₀ hL).ne']
  have heex_pt : ∀ X Y T,
      (deriv (fun T' ↦ U X Y T') T +
        (Ω * (Y + d) + U X Y T) * curriedPartialX (fun X' Y' ↦ U X' Y' T) X Y +
        V X Y T * (Ω + curriedPartialY (fun X' Y' ↦ U X' Y' T) X Y) =
        -(1 / ρ) * curriedPartialX (fun X' Y' ↦ P X' Y' T) X Y) ↔
      (deriv (fun t' ↦ u (X / L) (Y / d) t') (c₀ * T / L) +
        (u (X / L) (Y / d) (c₀ * T / L) + ω * (1 + Y / d)) *
          curriedPartialX (fun x' y' ↦ u x' y' (c₀ * T / L)) (X / L) (Y / d) +
        v (X / L) (Y / d) (c₀ * T / L) *
          (ω + curriedPartialY (fun x' y' ↦ u x' y' (c₀ * T / L)) (X / L) (Y / d)) =
        -curriedPartialX (fun x' y' ↦ p x' y' (c₀ * T / L)) (X / L) (Y / d)) := by
    intro X Y T; rw [hUT, hPX]; dsimp only [U]
    rw [curriedPartialX_scale c₀ L d X Y (fun x' y' ↦ u x' y' (c₀ * T / L)),
      curriedPartialY_scale c₀ L d X Y (fun x' y' ↦ u x' y' (c₀ * T / L))]
    set x := X / L; set y := Y / d; set t := c₀ * T / L
    have hY : Y = d * y := by dsimp only [y]; field_simp [hd.ne']
    have hΩY : Ω * (Y + d) = ω * c₀ * (1 + y) := by
      calc Ω * (Y + d) = (Ω * d) * (1 + y) := by rw [hY]; ring
        _ = ω * c₀ * (1 + y) := by rw [hω_mul]
    have hΩ_eq : Ω = ω * c₀ / d := by rw [eq_div_iff hd.ne', hω_mul]
    have hlhs :
        c₀ ^ 2 / L * deriv (fun t' ↦ u x y t') t +
          (Ω * (Y + d) + c₀ * u x y t) * (c₀ / L * curriedPartialX (fun x' y' ↦ u x' y' t) x y) +
          V X Y T * (Ω + c₀ / d * curriedPartialY (fun x' y' ↦ u x' y' t) x y) =
        (c₀ ^ 2 / L) * (deriv (fun t' ↦ u x y t') t +
          (u x y t + ω * (1 + y)) * curriedPartialX (fun x' y' ↦ u x' y' t) x y +
          v x y t * (ω + curriedPartialY (fun x' y' ↦ u x' y' t) x y)) := by
      rw [hΩY, hΩ_eq]; dsimp only [V, x, y, t]; field_simp [hd.ne', hL.ne']; ring
    have hrhs : -(1 / ρ) * (ρ * g * d / L * curriedPartialX (fun x' y' ↦ p x' y' t) x y) =
        (c₀ ^ 2 / L) * (-curriedPartialX (fun x' y' ↦ p x' y' t) x y) := by
      rw [hc₀_sq]; field_simp [hρ.ne', hL.ne']
    rw [hlhs, hrhs]; exact mul_right_inj' (div_pos (sq_pos_of_pos hc₀) hL).ne'
  have heey_pt : ∀ X Y T,
      (deriv (fun T' ↦ V X Y T') T +
        (Ω * (Y + d) + U X Y T) * curriedPartialX (fun X' Y' ↦ V X' Y' T) X Y +
        V X Y T * curriedPartialY (fun X' Y' ↦ V X' Y' T) X Y =
        -(1 / ρ) * curriedPartialY (fun X' Y' ↦ P X' Y' T) X Y - g) ↔
      (δ ^ 2 * (deriv (fun t' ↦ v (X / L) (Y / d) t') (c₀ * T / L) +
        (u (X / L) (Y / d) (c₀ * T / L) + ω * (1 + Y / d)) *
          curriedPartialX (fun x' y' ↦ v x' y' (c₀ * T / L)) (X / L) (Y / d) +
        v (X / L) (Y / d) (c₀ * T / L) *
          curriedPartialY (fun x' y' ↦ v x' y' (c₀ * T / L)) (X / L) (Y / d)) =
        -curriedPartialY (fun x' y' ↦ p x' y' (c₀ * T / L)) (X / L) (Y / d)) := by
    intro X Y T; rw [hVT, hPY]; dsimp only [V]
    rw [curriedPartialX_scale (d * c₀ / L) L d X Y (fun x' y' ↦ v x' y' (c₀ * T / L)),
      curriedPartialY_scale (d * c₀ / L) L d X Y (fun x' y' ↦ v x' y' (c₀ * T / L))]
    set x := X / L; set y := Y / d; set t := c₀ * T / L
    have hY : Y = d * y := by dsimp only [y]; field_simp [hd.ne']
    have hΩY : Ω * (Y + d) = ω * c₀ * (1 + y) := by
      calc Ω * (Y + d) = (Ω * d) * (1 + y) := by rw [hY]; ring
        _ = ω * c₀ * (1 + y) := by rw [hω_mul]
    have hlhs :
        d * c₀ ^ 2 / L ^ 2 * deriv (fun t' ↦ v x y t') t +
          (Ω * (Y + d) + U X Y T) *
            (d * c₀ / L / L * curriedPartialX (fun x' y' ↦ v x' y' t) x y) +
          (d * c₀ / L * v x y t) *
            (d * c₀ / L / d * curriedPartialY (fun x' y' ↦ v x' y' t) x y) =
        g * (δ ^ 2 * (deriv (fun t' ↦ v x y t') t +
          (u x y t + ω * (1 + y)) * curriedPartialX (fun x' y' ↦ v x' y' t) x y +
          v x y t * curriedPartialY (fun x' y' ↦ v x' y' t) x y)) := by
      rw [hΩY]; dsimp only [U, δ, x, y, t]; field_simp [hd.ne', hL.ne']; simp only [hc₀_sq]; ring
    have hrhs : -(1 / ρ) * (-ρ * g + ρ * g * curriedPartialY (fun x' y' ↦ p x' y' t) x y) - g =
        g * (-curriedPartialY (fun x' y' ↦ p x' y' t) x y) := by field_simp [hρ.ne']; ring
    rw [hlhs, hrhs]; exact mul_right_inj' hg.ne'
  have hvort_pt : ∀ X Y T,
      (curriedPartialY (fun X' Y' ↦ U X' Y' T + Ω * (Y' + d)) X Y -
        curriedPartialX (fun X' Y' ↦ V X' Y' T) X Y = Ω) ↔
      (curriedPartialY (fun x' y' ↦ u x' y' (c₀ * T / L)) (X / L) (Y / d) =
        δ ^ 2 * curriedPartialX (fun x' y' ↦ v x' y' (c₀ * T / L)) (X / L) (Y / d)) := by
    intro X Y T; rw [curriedPartialY_apply]
    have hd1 := (HasDerivAt.comp Y (hu (X / L) (Y / d) (c₀ * T / L)).hasDerivAt
      ((hasDerivAt_id Y).div_const d)).const_mul c₀
    have hd2 := ((hasDerivAt_id Y).add_const d).const_mul Ω
    have hderiv : deriv (fun y' ↦ U X y' T + Ω * (y' + d)) Y =
        c₀ * (deriv (fun y' ↦ u (X / L) y' (c₀ * T / L)) (Y / d) * (1 / d)) + Ω * 1 :=
      (hd1.add hd2).deriv
    rw [hderiv]; dsimp only [V]
    rw [curriedPartialX_scale (d * c₀ / L) L d X Y (fun x' y' ↦ v x' y' (c₀ * T / L))]
    set x := X / L; set y := Y / d; set t := c₀ * T / L
    have hfac : c₀ / d ≠ 0 := (div_pos hc₀ hd).ne'
    constructor
    · intro h1; apply mul_left_cancel₀ hfac
      have h2 : c₀ / d * curriedPartialY (fun x' y' ↦ u x' y' t) x y =
          d * c₀ / L / L * curriedPartialX (fun x' y' ↦ v x' y' t) x y := by
        rw [curriedPartialY_apply]
        have hmul : c₀ / d * deriv (fun y' ↦ u x y' t) y =
            c₀ * (deriv (fun y' ↦ u x y' t) y * (1 / d)) := by ring
        linarith
      rw [h2]; dsimp only [δ]; field_simp [hd.ne', hL.ne']
    · intro h1; rw [curriedPartialY_apply] at h1
      have h2 := congr_arg (fun z : ℝ ↦ (c₀ / d) * z) h1
      have hmul : c₀ * (deriv (fun y' ↦ u x y' t) y * (1 / d)) =
          c₀ / d * deriv (fun y' ↦ u x y' t) y := by ring
      have h3 : c₀ / d * (δ ^ 2 * curriedPartialX (fun x' y' ↦ v x' y' t) x y) =
          d * c₀ / L / L * curriedPartialX (fun x' y' ↦ v x' y' t) x y := by
        dsimp only [δ]; field_simp [hd.ne', hL.ne']
      linarith
  have hkin_pt : ∀ X T,
      (V X (η X T) T = deriv (fun T' ↦ η X T') T +
        (Ω * (η X T + d) + U X (η X T) T) * deriv (fun X' ↦ η X' T) X) ↔
      (v (X / L) (ε * h (X / L) (c₀ * T / L)) (c₀ * T / L) =
        ε * (deriv (fun t' ↦ h (X / L) t') (c₀ * T / L) +
          (u (X / L) (ε * h (X / L) (c₀ * T / L)) (c₀ * T / L) +
            ω * (1 + ε * h (X / L) (c₀ * T / L))) *
            deriv (fun x' ↦ h x' (c₀ * T / L)) (X / L))) := by
    intro X T; set x := X / L; set t := c₀ * T / L
    have hη_div : η X T / d = ε * h x t := by dsimp only [η, ε, x, t]; field_simp [hd.ne']
    have hΩη : Ω * (η X T + d) = ω * c₀ * (1 + ε * h x t) := by
      have hη_eq : η X T = d * (ε * h x t) := by rw [← hη_div]; field_simp [hd.ne']
      calc Ω * (η X T + d) = (Ω * d) * (1 + ε * h x t) := by rw [hη_eq]; ring
        _ = ω * c₀ * (1 + ε * h x t) := by rw [hω_mul]
    have hηT : deriv (fun T' ↦ η X T') T = (a * c₀ / L) * deriv (fun t' ↦ h x t') t := by
      simp only [η, deriv_const_mul_field]
      rw [deriv_comp_mul_div_const (fun t' ↦ h x t') c₀ L T]; ring
    have hηX : deriv (fun X' ↦ η X' T) X = (a / L) * deriv (fun x' ↦ h x' t) x := by
      simp only [η, deriv_const_mul_field]; rw [deriv_comp_div_const (fun x' ↦ h x' t) L X]; ring
    rw [hηT, hηX]; dsimp only [V, U, x, t]; rw [hη_div, hΩη]
    have hrhs_eq : a * c₀ / L * deriv (fun t' ↦ h x t') t +
        (ω * c₀ * (1 + ε * h x t) + c₀ * u x (ε * h x t) t) * (a / L * deriv (fun x' ↦ h x' t) x) =
        (d * c₀ / L) * (ε * (deriv (fun t' ↦ h x t') t +
          (u x (ε * h x t) t + ω * (1 + ε * h x t)) * deriv (fun x' ↦ h x' t) x)) := by
      dsimp only [ε]; field_simp [hd.ne', hL.ne']; ring
    rw [hrhs_eq]; exact mul_right_inj' (div_pos (mul_pos hd hc₀) hL).ne'
  have hdyn_pt : ∀ X T, P X (η X T) T = P_atm ↔
      p (X / L) (ε * h (X / L) (c₀ * T / L)) (c₀ * T / L) = ε * h (X / L) (c₀ * T / L) := by
    intro X T; set x := X / L; set t := c₀ * T / L
    have hη_div : η X T / d = ε * h x t := by dsimp only [η, ε, x, t]; field_simp [hd.ne']
    have hP_val : P X (η X T) T = P_atm + (ρ * g * d) * (p x (ε * h x t) t - ε * h x t) := by
      dsimp only [P, x, t]; rw [physicalPressureOfDynamic_apply, hη_div]
      have hη_eq : η X T = a * h x t := rfl
      rw [hη_eq]; dsimp only [ε]; field_simp [hd.ne']; ring
    rw [hP_val]; have hfac : ρ * g * d ≠ 0 := (mul_pos (mul_pos hρ hg) hd).ne'
    constructor
    · intro h1; exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_left hfac)
    · intro h1; rw [h1, sub_self, mul_zero, add_zero]
  have hX : ∀ x : ℝ, (L * x) / L = x := fun x ↦ by field_simp [hL.ne']
  have hY : ∀ y : ℝ, (d * y) / d = y := fun y ↦ by field_simp [hd.ne']
  have hT : ∀ t : ℝ, (c₀ * ((L / c₀) * t)) / L = t := fun t ↦ by field_simp [hc₀.ne', hL.ne']
  have hY0 : (-d) / d = -1 := by field_simp [hd.ne']
  rw [satisfiesPhysicalEulerVorticity_def, satisfiesNondimEuler_def]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y t hy1 hy2
      have hdom := (hdom_iff (L * x) (d * y) ((L / c₀) * t)).mpr
        (by rw [hX, hY, hT]; exact ⟨hy1, hy2⟩)
      have hp_eq := (hmc_pt (L * x) (d * y) ((L / c₀) * t)).mp
        (h1 (L * x) (d * y) ((L / c₀) * t) hdom.1 hdom.2)
      rwa [hX, hY, hT] at hp_eq
    · intro x y t hy1 hy2
      have hdom := (hdom_iff (L * x) (d * y) ((L / c₀) * t)).mpr
        (by rw [hX, hY, hT]; exact ⟨hy1, hy2⟩)
      have hp_eq := (heex_pt (L * x) (d * y) ((L / c₀) * t)).mp
        (h2 (L * x) (d * y) ((L / c₀) * t) hdom.1 hdom.2)
      rwa [hX, hY, hT] at hp_eq
    · intro x y t hy1 hy2
      have hdom := (hdom_iff (L * x) (d * y) ((L / c₀) * t)).mpr
        (by rw [hX, hY, hT]; exact ⟨hy1, hy2⟩)
      have hp_eq := (heey_pt (L * x) (d * y) ((L / c₀) * t)).mp
        (h3 (L * x) (d * y) ((L / c₀) * t) hdom.1 hdom.2)
      rwa [hX, hY, hT] at hp_eq
    · intro x t
      have hbed := h5 (L * x) ((L / c₀) * t); dsimp only [V] at hbed
      rw [hX, hY0, hT, mul_eq_zero] at hbed
      exact hbed.resolve_left (div_pos (mul_pos hd hc₀) hL).ne'
    · intro x t
      have hp_eq := (hkin_pt (L * x) ((L / c₀) * t)).mp (h6 (L * x) ((L / c₀) * t))
      rwa [hX, hT] at hp_eq
    · intro x t
      have hp_eq := (hdyn_pt (L * x) ((L / c₀) * t)).mp (h7 (L * x) ((L / c₀) * t))
      rwa [hX, hT] at hp_eq
    · intro x y t hy1 hy2
      have hdom := (hdom_iff (L * x) (d * y) ((L / c₀) * t)).mpr
        (by rw [hX, hY, hT]; exact ⟨hy1, hy2⟩)
      have hp_eq := (hvort_pt (L * x) (d * y) ((L / c₀) * t)).mp
        (h4 (L * x) (d * y) ((L / c₀) * t) hdom.1 hdom.2)
      rwa [hX, hY, hT] at hp_eq
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro X Y T hY1 hY2; have hdom := (hdom_iff X Y T).mp ⟨hY1, hY2⟩
      exact (hmc_pt X Y T).mpr (h1 (X / L) (Y / d) (c₀ * T / L) hdom.1 hdom.2)
    · intro X Y T hY1 hY2; have hdom := (hdom_iff X Y T).mp ⟨hY1, hY2⟩
      exact (heex_pt X Y T).mpr (h2 (X / L) (Y / d) (c₀ * T / L) hdom.1 hdom.2)
    · intro X Y T hY1 hY2; have hdom := (hdom_iff X Y T).mp ⟨hY1, hY2⟩
      exact (heey_pt X Y T).mpr (h3 (X / L) (Y / d) (c₀ * T / L) hdom.1 hdom.2)
    · intro X Y T hY1 hY2; have hdom := (hdom_iff X Y T).mp ⟨hY1, hY2⟩
      exact (hvort_pt X Y T).mpr (h7 (X / L) (Y / d) (c₀ * T / L) hdom.1 hdom.2)
    · intro X T; dsimp only [V]; rw [hY0, h4 (X / L) (c₀ * T / L), mul_zero]
    · intro X T; exact (hkin_pt X T).mpr (h5 (X / L) (c₀ * T / L))
    · intro X T; exact (hdyn_pt X T).mpr (h6 (X / L) (c₀ * T / L))

/-! ### 2. Fourier mode PDE, stream function, and dispersion relation -/

private lemma hasDerivAt_argX (k : ℕ) (x : ℝ) :
    HasDerivAt (fun x' : ℝ ↦ 2 * Real.pi * k * x') (2 * Real.pi * k) x := by
  simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * k)

private lemma hasDerivAt_argY (δ : ℝ) (k : ℕ) (y : ℝ) :
    HasDerivAt (fun y' : ℝ ↦ 2 * Real.pi * k * δ * (y' + 1)) (2 * Real.pi * k * δ) y := by
  simpa using ((hasDerivAt_id y).add_const 1).const_mul (2 * Real.pi * k * δ)

private lemma hasDerivAt_modeU_x (δ : ℝ) (k : ℕ) (γ x y : ℝ) :
    HasDerivAt (fun x' ↦ modeU δ k γ x' y)
      (-2 * Real.pi * k * δ * γ * Real.cosh (2 * Real.pi * k * δ * (y + 1)) *
        Real.cos (2 * Real.pi * k * x)) x := by
  have hfun : (fun x' ↦ modeU δ k γ x' y) = fun x' ↦
      -δ * γ * Real.cosh (2 * Real.pi * k * δ * (y + 1)) * Real.sin (2 * Real.pi * k * x') := by
    ext x'; simp [modeU_apply]
  rw [hfun]
  convert ((hasDerivAt_argX k x).sin).const_mul
    (-δ * γ * Real.cosh (2 * Real.pi * k * δ * (y + 1))) using 1; ring

private lemma hasDerivAt_modeU_y (δ : ℝ) (k : ℕ) (γ x y : ℝ) :
    HasDerivAt (fun y' ↦ modeU δ k γ x y')
      (-2 * Real.pi * k * δ ^ 2 * γ * Real.sinh (2 * Real.pi * k * δ * (y + 1)) *
        Real.sin (2 * Real.pi * k * x)) y := by
  have hfun : (fun y' ↦ modeU δ k γ x y') = fun y' ↦
      -δ * γ * Real.cosh (2 * Real.pi * k * δ * (y' + 1)) * Real.sin (2 * Real.pi * k * x) := by
    ext y'; simp [modeU_apply]
  rw [hfun]
  convert (((hasDerivAt_argY δ k y).cosh).const_mul (-δ * γ)).mul_const
    (Real.sin (2 * Real.pi * k * x)) using 1; ring

private lemma hasDerivAt_modePsi_x (δ : ℝ) (k : ℕ) (γ x y : ℝ) :
    HasDerivAt (fun x' ↦ modePsi δ k γ x' y)
      (-(γ / (2 * Real.pi * k)) * (2 * Real.pi * k) *
        Real.sinh (2 * Real.pi * k * δ * (y + 1)) * Real.cos (2 * Real.pi * k * x)) x := by
  have hfun : (fun x' ↦ modePsi δ k γ x' y) = fun x' ↦
      -(γ / (2 * Real.pi * k)) * Real.sinh (2 * Real.pi * k * δ * (y + 1)) *
        Real.sin (2 * Real.pi * k * x') := by ext x'; simp [modePsi_apply]
  rw [hfun]
  convert ((hasDerivAt_argX k x).sin).const_mul
    (-(γ / (2 * Real.pi * k)) * Real.sinh (2 * Real.pi * k * δ * (y + 1))) using 1; ring

private lemma hasDerivAt_modePsi_y (δ : ℝ) (k : ℕ) (γ x y : ℝ) :
    HasDerivAt (fun y' ↦ modePsi δ k γ x y')
      (-(γ / (2 * Real.pi * k)) * (2 * Real.pi * k * δ) *
        Real.cosh (2 * Real.pi * k * δ * (y + 1)) * Real.sin (2 * Real.pi * k * x)) y := by
  have hfun : (fun y' ↦ modePsi δ k γ x y') = fun y' ↦
      -(γ / (2 * Real.pi * k)) * Real.sinh (2 * Real.pi * k * δ * (y' + 1)) *
        Real.sin (2 * Real.pi * k * x) := by ext y'; simp [modePsi_apply]
  rw [hfun]
  convert (((hasDerivAt_argY δ k y).sinh).const_mul (-(γ / (2 * Real.pi * k)))).mul_const
    (Real.sin (2 * Real.pi * k * x)) using 1; ring

/-- Horizontal partial derivative `\partial_x \hat{v}_k(x, y)` of `modeV`. -/
theorem curriedPartialX_modeV (δ : ℝ) (k : ℕ) (γ x y : ℝ) :
    curriedPartialX (modeV δ k γ) x y =
      -2 * Real.pi * k * γ * Real.sinh (2 * Real.pi * k * δ * (y + 1)) *
        Real.sin (2 * Real.pi * k * x) := by
  have hfun : (fun x' ↦ modeV δ k γ x' y) = fun x' ↦
      γ * Real.sinh (2 * Real.pi * k * δ * (y + 1)) * Real.cos (2 * Real.pi * k * x') := by
    ext x'; simp [modeV_apply]
  rw [curriedPartialX_apply, hfun,
    (((hasDerivAt_argX k x).cos).const_mul (γ * Real.sinh (2 * Real.pi * k * δ * (y + 1)))).deriv]
  ring

/-- Vertical partial derivative `\partial_y \hat{v}_k(x, y)` of `modeV`. -/
theorem curriedPartialY_modeV (δ : ℝ) (k : ℕ) (γ x y : ℝ) :
    curriedPartialY (modeV δ k γ) x y =
      2 * Real.pi * k * δ * γ * Real.cosh (2 * Real.pi * k * δ * (y + 1)) *
        Real.cos (2 * Real.pi * k * x) := by
  have hfun : (fun y' ↦ modeV δ k γ x y') = fun y' ↦
      γ * Real.sinh (2 * Real.pi * k * δ * (y' + 1)) * Real.cos (2 * Real.pi * k * x) := by
    ext y'; simp [modeV_apply]
  rw [curriedPartialY_apply, hfun,
    ((((hasDerivAt_argY δ k y).sinh).const_mul γ).mul_const (Real.cos (2 * Real.pi * k * x))).deriv]
  ring

/-- Second horizontal partial derivative `\partial_{xx} \hat{v}_k(x, y)` of `modeV`. -/
theorem curriedPartialXX_modeV (δ : ℝ) (k : ℕ) (γ x y : ℝ) :
    curriedPartialXX (modeV δ k γ) x y = -(2 * Real.pi * k) ^ 2 * modeV δ k γ x y := by
  rw [curriedPartialXX_apply]
  have hfun : (fun x' ↦ curriedPartialX (modeV δ k γ) x' y) = fun x' ↦
      -2 * Real.pi * k * γ * Real.sinh (2 * Real.pi * k * δ * (y + 1)) *
        Real.sin (2 * Real.pi * k * x') := by ext x'; exact curriedPartialX_modeV δ k γ x' y
  rw [hfun, (((hasDerivAt_argX k x).sin).const_mul (-2 * Real.pi * k * γ *
    Real.sinh (2 * Real.pi * k * δ * (y + 1)))).deriv, modeV_apply]; ring

/-- Second vertical partial derivative `\partial_{yy} \hat{v}_k(x, y)` of `modeV`. -/
theorem curriedPartialYY_modeV (δ : ℝ) (k : ℕ) (γ x y : ℝ) :
    curriedPartialYY (modeV δ k γ) x y = (2 * Real.pi * k * δ) ^ 2 * modeV δ k γ x y := by
  rw [curriedPartialYY_apply]
  have hfun : (fun y' ↦ curriedPartialY (modeV δ k γ) x y') = fun y' ↦
      2 * Real.pi * k * δ * γ * Real.cosh (2 * Real.pi * k * δ * (y' + 1)) *
        Real.cos (2 * Real.pi * k * x) := by ext y'; exact curriedPartialY_modeV δ k γ x y'
  rw [hfun, ((((hasDerivAt_argY δ k y).cosh).const_mul (2 * Real.pi * k * δ * γ)).mul_const
    (Real.cos (2 * Real.pi * k * x))).deriv, modeV_apply]; ring

/-- Every Fourier mode `modeV δ k γ` solves `\delta^2 \hat{v}_{xx} + \hat{v}_{yy} = 0`
(`\eqref{ndv}`). -/
theorem modeV_laplacian_eq_zero (δ : ℝ) (k : ℕ) (γ x y : ℝ) :
    δ ^ 2 * curriedPartialXX (modeV δ k γ) x y + curriedPartialYY (modeV δ k γ) x y = 0 := by
  rw [curriedPartialXX_modeV, curriedPartialYY_modeV]; ring

/-- Horizontal partial derivative `\partial_x \hat{u}_k(x, y)` of `modeU`. -/
theorem curriedPartialX_modeU (δ : ℝ) (k : ℕ) (γ x y : ℝ) :
    curriedPartialX (modeU δ k γ) x y =
      -2 * Real.pi * k * δ * γ * Real.cosh (2 * Real.pi * k * δ * (y + 1)) *
        Real.cos (2 * Real.pi * k * x) :=
  (hasDerivAt_modeU_x δ k γ x y).deriv

/-- Vertical partial derivative `\partial_y \hat{u}_k(x, y)` of `modeU`. -/
theorem curriedPartialY_modeU (δ : ℝ) (k : ℕ) (γ x y : ℝ) :
    curriedPartialY (modeU δ k γ) x y =
      -2 * Real.pi * k * δ ^ 2 * γ * Real.sinh (2 * Real.pi * k * δ * (y + 1)) *
        Real.sin (2 * Real.pi * k * x) :=
  (hasDerivAt_modeU_y δ k γ x y).deriv

/-- Horizontal partial derivative `\partial_x \hat{\psi}_k(x, y)` of `modePsi`. -/
theorem curriedPartialX_modePsi (δ : ℝ) (k : ℕ) (γ x y : ℝ) :
    curriedPartialX (modePsi δ k γ) x y =
      -(γ / (2 * Real.pi * k)) * (2 * Real.pi * k) *
        Real.sinh (2 * Real.pi * k * δ * (y + 1)) * Real.cos (2 * Real.pi * k * x) :=
  (hasDerivAt_modePsi_x δ k γ x y).deriv

/-- Vertical partial derivative `\partial_y \hat{\psi}_k(x, y)` of `modePsi`. -/
theorem curriedPartialY_modePsi (δ : ℝ) (k : ℕ) (γ x y : ℝ) :
    curriedPartialY (modePsi δ k γ) x y =
      -(γ / (2 * Real.pi * k)) * (2 * Real.pi * k * δ) *
        Real.cosh (2 * Real.pi * k * δ * (y + 1)) * Real.sin (2 * Real.pi * k * x) :=
  (hasDerivAt_modePsi_y δ k γ x y).deriv

/-- Stream-function relation `\hat{\psi}_y = \hat{u}` (`\eqref{psiuv}`) for `k \ge 1`. -/
theorem curriedPartialY_modePsi_eq_modeU (δ : ℝ) {k : ℕ} (hk : 1 ≤ k) (γ x y : ℝ) :
    curriedPartialY (modePsi δ k γ) x y = modeU δ k γ x y := by
  have hk_pos : (0 : ℝ) < 2 * Real.pi * k :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (Nat.cast_pos.mpr (by omega))
  rw [curriedPartialY_modePsi, modeU_apply]; field_simp [hk_pos.ne']

/-- Stream-function relation `-\hat{\psi}_x = \hat{v}` (`\eqref{psiuv}`) for `k \ge 1`. -/
theorem neg_curriedPartialX_modePsi_eq_modeV (δ : ℝ) {k : ℕ} (hk : 1 ≤ k) (γ x y : ℝ) :
    -curriedPartialX (modePsi δ k γ) x y = modeV δ k γ x y := by
  have hk_pos : (0 : ℝ) < 2 * Real.pi * k :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (Nat.cast_pos.mpr (by omega))
  rw [curriedPartialX_modePsi, modeV_apply]; field_simp [hk_pos.ne']

/-- Horizontal partial derivative `\partial_x \hat{p}_k(x, y)` of `modeP`. -/
theorem curriedPartialX_modeP (δ ω cHat : ℝ) (k : ℕ) (γ x y : ℝ) :
    curriedPartialX (modeP δ ω cHat k γ) x y =
      (cHat - ω * (1 + y)) * curriedPartialX (modeU δ k γ) x y +
        ω * curriedPartialX (modePsi δ k γ) x y := by
  rw [curriedPartialX_apply, curriedPartialX_modeU, curriedPartialX_modePsi]
  exact (((hasDerivAt_modeU_x δ k γ x y).const_mul (cHat - ω * (1 + y))).add
    ((hasDerivAt_modePsi_x δ k γ x y).const_mul ω)).deriv

/-- Vertical partial derivative `\partial_y \hat{p}_k(x, y)` of `modeP`. -/
theorem curriedPartialY_modeP (δ ω cHat : ℝ) (k : ℕ) (γ x y : ℝ) :
    curriedPartialY (modeP δ ω cHat k γ) x y =
      -ω * modeU δ k γ x y +
        (cHat - ω * (1 + y)) * curriedPartialY (modeU δ k γ) x y +
        ω * curriedPartialY (modePsi δ k γ) x y := by
  rw [curriedPartialY_apply, curriedPartialY_modeU, curriedPartialY_modePsi]
  have hlin : HasDerivAt (fun y' : ℝ ↦ cHat - ω * (1 + y')) (-ω) y := by
    simpa using (((hasDerivAt_id y).const_add 1).const_mul ω).const_sub cHat
  exact ((hlin.mul (hasDerivAt_modeU_y δ k γ x y)).add
    ((hasDerivAt_modePsi_y δ k γ x y).const_mul ω)).deriv

/-- Derivative `h_k'(x)` of the `k`-th surface wave mode `modeH`. -/
theorem deriv_modeH (δ ω cHat : ℝ) (k : ℕ) (γ x : ℝ) :
    deriv (modeH δ ω cHat k γ) x =
      (-δ * (cHat - ω) * γ * Real.cosh (2 * Real.pi * k * δ) -
        ω * (γ / (2 * Real.pi * k)) * Real.sinh (2 * Real.pi * k * δ)) *
        (2 * Real.pi * k) * Real.cos (2 * Real.pi * k * x) := by
  have hfun : modeH δ ω cHat k γ = fun x' ↦
      (-δ * (cHat - ω) * γ * Real.cosh (2 * Real.pi * k * δ) -
        ω * (γ / (2 * Real.pi * k)) * Real.sinh (2 * Real.pi * k * δ)) *
        Real.sin (2 * Real.pi * k * x') := by ext x'; rw [modeH_apply]; ring
  rw [hfun, (((hasDerivAt_argX k x).sin).const_mul (-δ * (cHat - ω) * γ *
    Real.cosh (2 * Real.pi * k * δ) -
    ω * (γ / (2 * Real.pi * k)) * Real.sinh (2 * Real.pi * k * δ))).deriv]; ring

/-- A `k`-th Fourier mode (`k \ge 1`, `\delta > 0`) solves the linearized travelling-wave system
(`\eqref{lint}`) if and only if `\gamma` and `\hat{c} - \omega` satisfy the dispersion equation
(`\eqref{eqfc1}`). -/
theorem satisfiesLinearizedTravellingWave_mode_iff {δ : ℝ} (hδ : 0 < δ) (ω cHat : ℝ)
    {k : ℕ} (hk : 1 ≤ k) (γ : ℝ) :
    SatisfiesLinearizedTravellingWave δ ω cHat (modeH δ ω cHat k γ) (modeU δ k γ)
      (modeV δ k γ) (modeP δ ω cHat k γ) ↔
      γ * dispersionPoly δ ω k (cHat - ω) = 0 := by
  have hk_pos : (0 : ℝ) < 2 * Real.pi * k :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (Nat.cast_pos.mpr (by omega))
  have hs_pos : 0 < 2 * Real.pi * k * δ := mul_pos hk_pos hδ
  have h1 : ∀ x y, -1 < y → y < 0 → curriedDiv2D (modeU δ k γ) (modeV δ k γ) x y = 0 := by
    intro x y _ _; rw [curriedDiv2D_apply, curriedPartialX_modeU, curriedPartialY_modeV]; ring
  have h2 : ∀ x y, -1 < y → y < 0 →
      (cHat - ω * (1 + y)) * curriedPartialX (modeU δ k γ) x y - ω * modeV δ k γ x y =
        curriedPartialX (modeP δ ω cHat k γ) x y := by
    intro x y _ _
    rw [curriedPartialX_modeP, ← neg_curriedPartialX_modePsi_eq_modeV δ hk γ x y]; ring
  have h7 : ∀ x y, -1 < y → y < 0 →
      curriedPartialY (modeU δ k γ) x y = δ ^ 2 * curriedPartialX (modeV δ k γ) x y := by
    intro x y _ _; rw [curriedPartialY_modeU, curriedPartialX_modeV]; ring
  have h3 : ∀ x y, -1 < y → y < 0 →
      (cHat - ω * (1 + y)) * δ ^ 2 * curriedPartialX (modeV δ k γ) x y =
        curriedPartialY (modeP δ ω cHat k γ) x y := by
    intro x y hy1 hy2
    rw [curriedPartialY_modeP, curriedPartialY_modePsi_eq_modeU δ hk γ x y, h7 x y hy1 hy2]; ring
  have h4 : ∀ x, modeV δ k γ x (-1) = 0 := by intro x; rw [modeV_apply]; simp
  have h6 : ∀ x, modeP δ ω cHat k γ x 0 = modeH δ ω cHat k γ x := by
    intro x; rw [modeP_apply, modeU_apply, modePsi_apply, modeH_apply]; ring
  rw [satisfiesLinearizedTravellingWave_def]
  have hcond5 :
      (∀ x, modeV δ k γ x 0 = (ω - cHat) * deriv (modeH δ ω cHat k γ) x) ↔
        γ * dispersionPoly δ ω k (cHat - ω) = 0 := by
    have hpt : ∀ x,
        modeV δ k γ x 0 - (ω - cHat) * deriv (modeH δ ω cHat k γ) x =
          -(2 * Real.pi * k * δ * Real.cosh (2 * Real.pi * k * δ)) *
            (γ * dispersionPoly δ ω k (cHat - ω)) * Real.cos (2 * Real.pi * k * x) := by
      intro x
      rw [modeV_apply, deriv_modeH, dispersionPoly_apply, Real.tanh_eq_sinh_div_cosh]
      set u := 2 * Real.pi * k; set v := u * δ; set C := Real.cosh v; set S := Real.sinh v
      have hC : C ≠ 0 := (cosh_pos v).ne'
      have hu_ne : u ≠ 0 := hk_pos.ne'
      have harg0 : u * δ * (0 + 1) = v := by ring
      rw [harg0]; dsimp only [S, C]; have hv_eq : v = u * δ := rfl; rw [hv_eq]
      field_simp [hu_ne, hδ.ne', hC]; ring
    have hfac : -(2 * Real.pi * k * δ * Real.cosh (2 * Real.pi * k * δ)) ≠ 0 :=
      neg_ne_zero.mpr (mul_pos hs_pos (cosh_pos _)).ne'
    constructor
    · intro h5; have h0 := sub_eq_zero.mpr (h5 0)
      rw [hpt 0, mul_zero, Real.cos_zero, mul_one, mul_eq_zero] at h0
      exact h0.resolve_left hfac
    · intro hdisp x; apply sub_eq_zero.mp; rw [hpt x, hdisp, mul_zero, zero_mul]
  constructor
  · rintro ⟨_, _, _, _, h5, _, _⟩; exact hcond5.mp h5
  · intro hdisp; exact ⟨h1, h2, h3, h4, hcond5.mpr hdisp, h6, h7⟩

/-- Quadratic root formula (`\eqref{eqfc2}`) for `dispersionPoly δ ω k w = 0` (`k \ge 1`,
`\delta > 0`). -/
theorem dispersionPoly_eq_zero_iff {δ : ℝ} (hδ : 0 < δ) (ω : ℝ) {k : ℕ} (hk : 1 ≤ k) (w : ℝ) :
    dispersionPoly δ ω k w = 0 ↔
      w = dispersionBranchPlus (Real.tanh (2 * Real.pi * k * δ) / (2 * Real.pi * k * δ)) ω ∨
      w = dispersionBranchMinus (Real.tanh (2 * Real.pi * k * δ) / (2 * Real.pi * k * δ)) ω := by
  have hk_pos : (0 : ℝ) < 2 * Real.pi * k :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (Nat.cast_pos.mpr (by omega))
  rw [dispersionPoly_apply, dispersionBranchPlus_def, dispersionBranchMinus_def]
  set s := Real.tanh (2 * Real.pi * k * δ) / (2 * Real.pi * k * δ)
  have hs_pos : 0 < s := (tanh_div_self_mem_Ioo (mul_pos hk_pos hδ)).1
  have hrad : 0 ≤ (ω * s) ^ 2 / 4 + s := by nlinarith [sq_nonneg (ω * s)]
  have hsq_form :
      w ^ 2 + ω * Real.tanh (2 * Real.pi * k * δ) / (2 * Real.pi * k * δ) * w -
          Real.tanh (2 * Real.pi * k * δ) / (2 * Real.pi * k * δ) =
        (w + ω * s / 2) ^ 2 - Real.sqrt ((ω * s) ^ 2 / 4 + s) ^ 2 := by
    rw [Real.sq_sqrt hrad]; dsimp only [s]; ring
  rw [hsq_form, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]
  constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith

/-- Non-superposition of Fourier modes: for fixed `\delta > 0`, `\omega`, and `\hat{c}`, at most one
wavenumber `k \ge 1` can satisfy the dispersion relation `dispersionPoly δ ω k (ĉ - ω) = 0`. -/
theorem dispersionPoly_unique_mode {δ : ℝ} (hδ : 0 < δ) (ω cHat : ℝ)
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (h₁ : dispersionPoly δ ω k₁ (cHat - ω) = 0)
    (h₂ : dispersionPoly δ ω k₂ (cHat - ω) = 0) : k₁ = k₂ := by
  have hu₁ : 0 < 2 * Real.pi * k₁ * δ :=
    mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (Nat.cast_pos.mpr (by omega))) hδ
  have hu₂ : 0 < 2 * Real.pi * k₂ * δ :=
    mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (Nat.cast_pos.mpr (by omega))) hδ
  set s₁ := Real.tanh (2 * Real.pi * k₁ * δ) / (2 * Real.pi * k₁ * δ)
  set s₂ := Real.tanh (2 * Real.pi * k₂ * δ) / (2 * Real.pi * k₂ * δ)
  have hs₁ : 0 < s₁ := (tanh_div_self_mem_Ioo hu₁).1
  have hs₂ : 0 < s₂ := (tanh_div_self_mem_Ioo hu₂).1
  have hs_eq : s₁ = s₂ := by
    rcases (dispersionPoly_eq_zero_iff hδ ω hk₁ (cHat - ω)).mp h₁ with hp₁ | hm₁ <;>
    rcases (dispersionPoly_eq_zero_iff hδ ω hk₂ (cHat - ω)).mp h₂ with hp₂ | hm₂
    · exact (dispersionBranchPlus_strictMonoOn ω).injOn hs₁ hs₂ (hp₁.symm.trans hp₂)
    · exfalso; linarith [dispersionBranchPlus_pos hs₁ ω, dispersionBranchMinus_neg hs₂ ω]
    · exfalso; linarith [dispersionBranchMinus_neg hs₁ ω, dispersionBranchPlus_pos hs₂ ω]
    · exact (dispersionBranchMinus_strictAntiOn ω).injOn hs₁ hs₂ (hm₁.symm.trans hm₂)
  have hu_eq : 2 * Real.pi * k₁ * δ = 2 * Real.pi * k₂ * δ :=
    tanh_div_self_strictAntiOn.injOn hu₁ hu₂ hs_eq
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hcast : (k₁ : ℝ) = (k₂ : ℝ) := by
    apply mul_left_cancel₀ hpi.ne'; apply mul_right_cancel₀ hδ.ne'; linarith
  exact Nat.cast_injective hcast

/-! ### 3. Stationary waves and wave blocking (`ĉ = 0`) -/

private lemma stationaryVorticitySq_eq_div {δ : ℝ} (hδ : 0 < δ) :
    let s := Real.tanh (2 * Real.pi * δ) / (2 * Real.pi * δ)
    0 < s ∧ s < 1 ∧ stationaryVorticitySq δ = s / (1 - s) := by
  have hu : 0 < 2 * Real.pi * δ := mul_pos (mul_pos (by norm_num) Real.pi_pos) hδ
  refine ⟨(tanh_div_self_mem_Ioo hu).1, (tanh_div_self_mem_Ioo hu).2, ?_⟩
  rw [stationaryVorticitySq_def]; field_simp [hu.ne']

/-- The `+` dispersion branch gives a stationary wave (`\hat{c}_+ = 0`) if and only if
`\omega < 0` and `\omega^2 = \mathrm{stationaryVorticitySq}(\delta)` (`\eqref{block}`,
`\eqref{sw}`). -/
theorem nondimSpeedPlus_eq_zero_iff {δ : ℝ} (hδ : 0 < δ) (ω : ℝ) :
    nondimSpeedPlus δ ω = 0 ↔ ω < 0 ∧ ω ^ 2 = stationaryVorticitySq δ := by
  obtain ⟨hs0, hs1, hstat_eq⟩ := stationaryVorticitySq_eq_div hδ
  set s := Real.tanh (2 * Real.pi * δ) / (2 * Real.pi * δ)
  have hhalf : 0 < 1 - s / 2 := by linarith
  have hrad : 0 ≤ (ω * s) ^ 2 / 4 + s := by nlinarith [sq_nonneg (ω * s)]
  rw [nondimSpeedPlus_def, dispersionBranchPlus_def, hstat_eq]
  have hrearr : ω + (-(ω * s) / 2 + Real.sqrt ((ω * s) ^ 2 / 4 + s)) = 0 ↔
      Real.sqrt ((ω * s) ^ 2 / 4 + s) = -ω * (1 - s / 2) := by constructor <;> intro h <;> linarith
  rw [hrearr]
  constructor
  · intro h
    have hpos_rhs : 0 < -ω * (1 - s / 2) := by
      rw [← h]; exact Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (ω * s)])
    have hω_neg : ω < 0 := by nlinarith
    have hsq := congr_arg (fun z : ℝ ↦ z ^ 2) h; simp only [Real.sq_sqrt hrad] at hsq
    refine ⟨hω_neg, ?_⟩; rw [eq_div_iff (sub_pos.mpr hs1).ne']; linarith
  · rintro ⟨hω_neg, hω_sq⟩
    have hnonneg_rhs : 0 ≤ -ω * (1 - s / 2) := by nlinarith
    rw [eq_div_iff (sub_pos.mpr hs1).ne'] at hω_sq
    rw [Real.sqrt_eq_iff_eq_sq hrad hnonneg_rhs]; linarith

/-- The `-` dispersion branch gives a stationary wave (`\hat{c}_- = 0`) if and only if
`0 < \omega` and `\omega^2 = \mathrm{stationaryVorticitySq}(\delta)` (`\eqref{block}`,
`\eqref{sw}`). -/
theorem nondimSpeedMinus_eq_zero_iff {δ : ℝ} (hδ : 0 < δ) (ω : ℝ) :
    nondimSpeedMinus δ ω = 0 ↔ 0 < ω ∧ ω ^ 2 = stationaryVorticitySq δ := by
  have hplus := nondimSpeedPlus_eq_zero_iff hδ (-ω)
  rw [nondimSpeedPlus_def, dispersionBranchPlus_def] at hplus
  rw [nondimSpeedMinus_def, dispersionBranchMinus_def]
  have hsq : (-ω * (Real.tanh (2 * Real.pi * δ) / (2 * Real.pi * δ))) ^ 2 / 4 +
      Real.tanh (2 * Real.pi * δ) / (2 * Real.pi * δ) =
      (ω * (Real.tanh (2 * Real.pi * δ) / (2 * Real.pi * δ))) ^ 2 / 4 +
        Real.tanh (2 * Real.pi * δ) / (2 * Real.pi * δ) := by ring
  rw [hsq] at hplus
  have hneg_eq :
      ω + (-(ω * (Real.tanh (2 * Real.pi * δ) / (2 * Real.pi * δ))) / 2 -
        Real.sqrt ((ω * (Real.tanh (2 * Real.pi * δ) / (2 * Real.pi * δ))) ^ 2 / 4 +
          Real.tanh (2 * Real.pi * δ) / (2 * Real.pi * δ))) = 0 ↔
      -ω + (-(-ω * (Real.tanh (2 * Real.pi * δ) / (2 * Real.pi * δ))) / 2 +
        Real.sqrt ((ω * (Real.tanh (2 * Real.pi * δ) / (2 * Real.pi * δ))) ^ 2 / 4 +
          Real.tanh (2 * Real.pi * δ) / (2 * Real.pi * δ))) = 0 := by
    constructor <;> intro h <;> linarith
  rw [hneg_eq, hplus]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linear_combination h2⟩

/-- Combined stationary-wave blocking condition (`\eqref{block}`): either `\hat{c}_+ = 0` or
`\hat{c}_- = 0` holds if and only if `\omega^2 = \mathrm{stationaryVorticitySq}(\delta)`. -/
theorem nondimSpeed_eq_zero_iff {δ : ℝ} (hδ : 0 < δ) (ω : ℝ) :
    (nondimSpeedPlus δ ω = 0 ∨ nondimSpeedMinus δ ω = 0) ↔
      ω ^ 2 = stationaryVorticitySq δ := by
  have hu : 0 < 2 * Real.pi * δ := mul_pos (mul_pos (by norm_num) Real.pi_pos) hδ
  rw [nondimSpeedPlus_eq_zero_iff hδ, nondimSpeedMinus_eq_zero_iff hδ]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  · intro h
    have hstat_pos : 0 < stationaryVorticitySq δ := by
      rw [stationaryVorticitySq_def]; exact tanh_div_sub_tanh_pos hu
    have hω_ne : ω ≠ 0 := by intro h0; rw [h0, sq, zero_mul] at h; linarith
    rcases lt_or_gt_of_ne hω_ne with hneg | hpos
    · exact Or.inl ⟨hneg, h⟩
    · exact Or.inr ⟨hpos, h⟩

/-- For any nonzero vorticity `\omega \ne 0`, there exists a unique shallowness parameter
`\delta > 0` satisfying `\omega^2 = \mathrm{stationaryVorticitySq}(\delta)` (`\eqref{block}`). -/
theorem existsUnique_depthParam_stationary {ω : ℝ} (hω : ω ≠ 0) :
    ∃! δ : ℝ, 0 < δ ∧ ω ^ 2 = stationaryVorticitySq δ := by
  obtain ⟨s, hs_pos, hfs⟩ := exists_tanh_div_sub_tanh_eq (sq_pos_of_ne_zero hω)
  have h2pi : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hmul : 2 * Real.pi * (s / (2 * Real.pi)) = s := by field_simp [h2pi.ne']
  refine ⟨s / (2 * Real.pi), ⟨div_pos hs_pos h2pi, ?_⟩, ?_⟩
  · rw [stationaryVorticitySq_def, hmul, hfs]
  · rintro δ' ⟨hδ', hstat⟩; rw [stationaryVorticitySq_def] at hstat
    have hu_eq : 2 * Real.pi * δ' = s :=
      tanh_div_sub_tanh_strictAntiOn.injOn (mul_pos h2pi hδ') hs_pos (hstat.symm.trans hfs.symm)
    rw [eq_div_iff h2pi.ne']; linarith

/-- For any `\delta > 0`, there exists a unique `\omega > 0` satisfying
`\omega^2 = \mathrm{stationaryVorticitySq}(\delta)` (`\eqref{sw}`). -/
theorem existsUnique_vorticity_pos_stationary {δ : ℝ} (hδ : 0 < δ) :
    ∃! ω : ℝ, 0 < ω ∧ ω ^ 2 = stationaryVorticitySq δ := by
  have hu : 0 < 2 * Real.pi * δ := mul_pos (mul_pos (by norm_num) Real.pi_pos) hδ
  have hstat_pos : 0 < stationaryVorticitySq δ := by
    rw [stationaryVorticitySq_def]; exact tanh_div_sub_tanh_pos hu
  refine ⟨Real.sqrt (stationaryVorticitySq δ),
    ⟨Real.sqrt_pos.mpr hstat_pos, Real.sq_sqrt (le_of_lt hstat_pos)⟩, ?_⟩
  rintro ω' ⟨hω', hsq⟩; rw [← hsq, Real.sqrt_sq (le_of_lt hω')]

/-! ### 4. Right-propagating wave classification (`ĉ > 0`) -/

/-- In irrotational flow (`\omega = 0`), the `+` branch equals
`\sqrt{\tanh(2\pi\delta)/(2\pi\delta)}` (`\eqref{sir}`). -/
theorem nondimSpeedPlus_irrotational (δ : ℝ) :
    nondimSpeedPlus δ 0 = Real.sqrt (Real.tanh (2 * Real.pi * δ) / (2 * Real.pi * δ)) := by
  rw [nondimSpeedPlus_def, dispersionBranchPlus_def]; simp

/-- In irrotational flow (`\omega = 0`), `\hat{c}_+ > 0` (`\eqref{sir}`). -/
theorem nondimSpeedPlus_irrotational_pos {δ : ℝ} (hδ : 0 < δ) :
    0 < nondimSpeedPlus δ 0 := by
  have hu : 0 < 2 * Real.pi * δ := mul_pos (mul_pos (by norm_num) Real.pi_pos) hδ
  rw [nondimSpeedPlus_irrotational]; exact Real.sqrt_pos.mpr (tanh_div_self_mem_Ioo hu).1

/-- In irrotational flow (`\omega = 0`), `\hat{c}_- < 0`. -/
theorem nondimSpeedMinus_irrotational_neg {δ : ℝ} (hδ : 0 < δ) :
    nondimSpeedMinus δ 0 < 0 := by
  have hu : 0 < 2 * Real.pi * δ := mul_pos (mul_pos (by norm_num) Real.pi_pos) hδ
  rw [nondimSpeedMinus_def, dispersionBranchMinus_def]
  simp only [zero_add, zero_mul, neg_zero, zero_div, zero_sub, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Left.neg_neg_iff]
  exact Real.sqrt_pos.mpr (tanh_div_self_mem_Ioo hu).1

/-- Fast wave branch: `\hat{c}_+ > \omega` for all `\delta > 0` and `\omega \in \mathbb{R}`
(`\eqref{fw}`). -/
theorem ω_lt_nondimSpeedPlus {δ : ℝ} (hδ : 0 < δ) (ω : ℝ) :
    ω < nondimSpeedPlus δ ω := by
  have hu : 0 < 2 * Real.pi * δ := mul_pos (mul_pos (by norm_num) Real.pi_pos) hδ
  rw [nondimSpeedPlus_def]; linarith [dispersionBranchPlus_pos (tanh_div_self_mem_Ioo hu).1 ω]

/-- Slow wave branch upper bound: `\hat{c}_- < \omega` for all `\delta > 0` and
`\omega \in \mathbb{R}`. -/
theorem nondimSpeedMinus_lt_ω {δ : ℝ} (hδ : 0 < δ) (ω : ℝ) :
    nondimSpeedMinus δ ω < ω := by
  have hu : 0 < 2 * Real.pi * δ := mul_pos (mul_pos (by norm_num) Real.pi_pos) hδ
  rw [nondimSpeedMinus_def]; linarith [dispersionBranchMinus_neg (tanh_div_self_mem_Ioo hu).1 ω]

/-- In a favourable current (`\omega > 0`), slow waves propagate to the right (`\hat{c}_- > 0`)
if and only if `\omega^2 > \mathrm{stationaryVorticitySq}(\delta)` (`\eqref{excl}`,
`\eqref{sws}`). -/
theorem nondimSpeedMinus_pos_iff {δ : ℝ} (hδ : 0 < δ) {ω : ℝ} (hω : 0 < ω) :
    0 < nondimSpeedMinus δ ω ↔ stationaryVorticitySq δ < ω ^ 2 := by
  obtain ⟨hs0, hs1, hstat_eq⟩ := stationaryVorticitySq_eq_div hδ
  set s := Real.tanh (2 * Real.pi * δ) / (2 * Real.pi * δ)
  have hhalf : 0 < 1 - s / 2 := by linarith
  rw [nondimSpeedMinus_def, dispersionBranchMinus_def, hstat_eq]
  have hrearr : 0 < ω + (-(ω * s) / 2 - Real.sqrt ((ω * s) ^ 2 / 4 + s)) ↔
      Real.sqrt ((ω * s) ^ 2 / 4 + s) < ω * (1 - s / 2) := by constructor <;> intro h <;> linarith
  rw [hrearr, Real.sqrt_lt' (mul_pos hω hhalf), div_lt_iff₀ (sub_pos.mpr hs1)]
  constructor <;> intro h <;> linarith

/-- In an adverse current (`\omega < 0`), `\hat{c}_- < 0` always holds. -/
theorem nondimSpeedMinus_neg_of_neg {δ : ℝ} (hδ : 0 < δ) {ω : ℝ} (hω : ω < 0) :
    nondimSpeedMinus δ ω < 0 :=
  lt_trans (nondimSpeedMinus_lt_ω hδ ω) hω

/-- In an adverse current (`\omega < 0`), right-propagating waves (`\hat{c}_+ > 0`) exist if and
only if `\omega^2 < \mathrm{stationaryVorticitySq}(\delta)` (`\eqref{excl2}`, `\eqref{wa}`). -/
theorem nondimSpeedPlus_pos_iff_of_neg {δ : ℝ} (hδ : 0 < δ) {ω : ℝ} (hω : ω < 0) :
    0 < nondimSpeedPlus δ ω ↔ ω ^ 2 < stationaryVorticitySq δ := by
  obtain ⟨hs0, hs1, hstat_eq⟩ := stationaryVorticitySq_eq_div hδ
  set s := Real.tanh (2 * Real.pi * δ) / (2 * Real.pi * δ)
  have hhalf : 0 < 1 - s / 2 := by linarith
  rw [nondimSpeedPlus_def, dispersionBranchPlus_def, hstat_eq]
  have hrearr : 0 < ω + (-(ω * s) / 2 + Real.sqrt ((ω * s) ^ 2 / 4 + s)) ↔
      -ω * (1 - s / 2) < Real.sqrt ((ω * s) ^ 2 / 4 + s) := by constructor <;> intro h <;> linarith
  rw [hrearr]
  have hlhs_pos : 0 < -ω * (1 - s / 2) := mul_pos (neg_pos.mpr hω) hhalf
  rw [← Real.sqrt_sq (le_of_lt hlhs_pos), Real.sqrt_lt_sqrt_iff (sq_nonneg _),
    lt_div_iff₀ (sub_pos.mpr hs1)]
  constructor <;> intro h <;> linarith

/-! ### 5. Flow-reversal and critical layer -/

/-- Assuming `\hat{c} \ge 0`, the relative flow `y \mapsto \hat{c} - \omega(1 + y)` takes both
strictly positive and strictly negative values on `[-1, 0]` if and only if
`0 < \hat{c} < \omega` (`\eqref{frl0}`). -/
theorem flowReversal_iff_lt {ω cHat : ℝ} (hc : 0 ≤ cHat) :
    ((∃ y₁ ∈ Set.Icc (-1 : ℝ) 0, 0 < cHat - ω * (1 + y₁)) ∧
      (∃ y₂ ∈ Set.Icc (-1 : ℝ) 0, cHat - ω * (1 + y₂) < 0)) ↔
      0 < cHat ∧ cHat < ω := by
  constructor
  · rintro ⟨⟨y₁, hy₁, hpos⟩, ⟨y₂, hy₂, hneg⟩⟩
    rw [Set.mem_Icc] at hy₁ hy₂
    have hω_pos : 0 < ω := by
      by_contra hle; push Not at hle
      have hnonpos : ω * (1 + y₂) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (by linarith)
      linarith
    have hc_pos : 0 < cHat := by
      have hnonneg : 0 ≤ ω * (1 + y₁) := mul_nonneg (le_of_lt hω_pos) (by linarith)
      linarith
    have hc_lt : cHat < ω := by
      have hle1 : ω * (1 + y₂) ≤ ω := by nlinarith
      linarith
    exact ⟨hc_pos, hc_lt⟩
  · rintro ⟨hc_pos, hc_lt⟩
    exact ⟨⟨-1, ⟨le_rfl, by norm_num⟩, by linarith⟩, ⟨0, ⟨by norm_num, le_rfl⟩, by linarith⟩⟩

/-- `0 < \hat{c} < \omega` holds if and only if `\omega > 0` and the critical level
`y_0 = (\hat{c} - \omega)/\omega` lies in `(-1, 0)` (`\eqref{crl0}`). -/
theorem lt_iff_criticalLevel_mem_Ioo (ω cHat : ℝ) :
    (0 < cHat ∧ cHat < ω) ↔ 0 < ω ∧ criticalLevel ω cHat ∈ Set.Ioo (-1) 0 := by
  rw [criticalLevel_def, Set.mem_Ioo]
  constructor
  · rintro ⟨hc_pos, hc_lt⟩; have hω : 0 < ω := lt_trans hc_pos hc_lt
    rw [lt_div_iff₀ hω, div_lt_iff₀ hω]; exact ⟨hω, by linarith, by linarith⟩
  · rintro ⟨hω, h1, h2⟩; rw [lt_div_iff₀ hω] at h1; rw [div_lt_iff₀ hω] at h2
    exact ⟨by linarith, by linarith⟩

/-- Combined flow-reversal equivalence (`\eqref{frl0}`, `\eqref{crl0}`) for `\hat{c} \ge 0`. -/
theorem flowReversal_iff_criticalLevel_mem_Ioo {ω cHat : ℝ} (hc : 0 ≤ cHat) :
    ((∃ y₁ ∈ Set.Icc (-1 : ℝ) 0, 0 < cHat - ω * (1 + y₁)) ∧
      (∃ y₂ ∈ Set.Icc (-1 : ℝ) 0, cHat - ω * (1 + y₂) < 0)) ↔
      0 < ω ∧ criticalLevel ω cHat ∈ Set.Ioo (-1) 0 :=
  (flowReversal_iff_lt hc).trans (lt_iff_criticalLevel_mem_Ioo ω cHat)

/-- For `\delta > 0` and `\omega > 0`, the critical level `y_0 = (\hat{c}_- - \omega)/\omega` of
the slow wave lies in `(-1, 0)` if and only if `\omega^2 > \mathrm{stationaryVorticitySq}(\delta)`
(`\eqref{frl}`). -/
theorem criticalLevel_nondimSpeedMinus_mem_Ioo_iff {δ : ℝ} (hδ : 0 < δ) {ω : ℝ} (hω : 0 < ω) :
    criticalLevel ω (nondimSpeedMinus δ ω) ∈ Set.Ioo (-1) 0 ↔
      stationaryVorticitySq δ < ω ^ 2 := by
  rw [← nondimSpeedMinus_pos_iff hδ hω]
  have h := lt_iff_criticalLevel_mem_Ioo ω (nondimSpeedMinus δ ω)
  have hlt := nondimSpeedMinus_lt_ω hδ ω
  tauto

/-- Explicit formula (`\eqref{lsp}`) for the critical level `y_0` of the slow wave
`\hat{c}_-` when `\delta > 0` and `\omega > 0`. -/
theorem criticalLevel_nondimSpeedMinus_eq {δ : ℝ} (hδ : 0 < δ) {ω : ℝ} (hω : 0 < ω) :
    criticalLevel ω (nondimSpeedMinus δ ω) =
      -(Real.tanh (2 * Real.pi * δ) / (4 * Real.pi * δ)) *
        (1 + Real.sqrt (1 + 8 * Real.pi * δ / (ω ^ 2 * Real.tanh (2 * Real.pi * δ)))) := by
  have hu : 0 < 2 * Real.pi * δ := mul_pos (mul_pos (by norm_num) Real.pi_pos) hδ
  have ht : 0 < Real.tanh (2 * Real.pi * δ) := tanh_pos_of_pos hu
  set s := Real.tanh (2 * Real.pi * δ) / (2 * Real.pi * δ)
  have hs : 0 < s := (tanh_div_self_mem_Ioo hu).1
  have hinner_nonneg : 0 ≤ 1 + 8 * Real.pi * δ / (ω ^ 2 * Real.tanh (2 * Real.pi * δ)) := by
    positivity
  have hsqrt_id : Real.sqrt ((ω * s) ^ 2 / 4 + s) =
      (ω * s / 2) * Real.sqrt (1 + 8 * Real.pi * δ / (ω ^ 2 * Real.tanh (2 * Real.pi * δ))) := by
    have hωs_pos : 0 < ω * s / 2 := by positivity
    rw [← Real.sqrt_sq (le_of_lt hωs_pos), ← Real.sqrt_mul (sq_nonneg _)]
    congr 1; dsimp only [s]; field_simp [hu.ne', ht.ne', hω.ne']; ring
  rw [criticalLevel_def, nondimSpeedMinus_def, dispersionBranchMinus_def]
  change (ω + (-(ω * s) / 2 - Real.sqrt ((ω * s) ^ 2 / 4 + s)) - ω) / ω = _
  rw [hsqrt_id]; dsimp only [s]; field_simp [hu.ne', hω.ne']; ring

end Papers.arxiv_2602_21077
