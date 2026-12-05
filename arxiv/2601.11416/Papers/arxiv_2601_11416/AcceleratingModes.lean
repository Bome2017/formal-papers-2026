module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey A. Ponomarenko, Morteza Hajati,
   "Wigner picture of partially coherent accelerating beams", arXiv:2601.11416 (v1),
   https://arxiv.org/abs/2601.11416. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Airy

import PaperLib.Analysis.SpecialFunctions.AiryAsymptotics
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Airy Eigenmodes and Propagating Accelerating Beams (Equations 6–8)

This module formalizes the Airy eigenfunctions of the Stark Hamiltonian $\hat{H} = \hat{k}^2 / 2
+ \hat{x}$ and the propagating accelerating Airy beams from Equations (6)–(8) of
S. A. Ponomarenko and M. Hajati, *Wigner picture of partially coherent accelerating beams*,
`arXiv:2601.11416v1`, together with the Case-1 disproof of the literal cubic phase $e^{iz^3/6}$
printed in Eq. (8).

## Main declarations

* `Papers.arxiv_2601_11416.airyEigenfunction`,
  `Papers.arxiv_2601_11416.airyEigenfunction_ode`: Airy eigenfunctions
  $\Psi_\varepsilon(x, 0) = \mathrm{Ai}[2^{1/3}(x - \varepsilon)]$ satisfying
  $\hat{H}\Psi_\varepsilon = \varepsilon \Psi_\varepsilon$ (Eqs. 6–7).
* `Papers.arxiv_2601_11416.airyBeam`,
  `Papers.arxiv_2601_11416.airyBeam_zero`,
  `Papers.arxiv_2601_11416.normSq_airyBeam`,
  `Papers.arxiv_2601_11416.airyBeam_paraxial_pde`: repaired propagating Airy eigenmodes
  $\Psi_\varepsilon(x, z) = e^{-iz^3/3} e^{izx} e^{-i\varepsilon z} \Psi_\varepsilon(x - z^2/2, 0)$
  solving Eq. (1) with nonspreading parabolic trajectory $x = z^2/2$ (Eq. 8).
* `Papers.arxiv_2601_11416.literalAiryBeam`,
  `Papers.arxiv_2601_11416.literal_airyBeam_paraxial_pde_false`: counterexample refuting the
  literal cubic phase $e^{iz^3/6}$ printed in Eq. (8).

## Source correspondence

* `Wigner_picture_of_partially_coherent_accelerating_beams.tex`:
  - Eq. (6) (line 80) and Eq. (7) (, line 84): `airyEigenfunction`,
    `airyEigenfunction_ode`.
  - Eq. (8) (, line 88): `airyBeam`, `airyBeam_zero`, `normSq_airyBeam`,
    `airyBeam_paraxial_pde`, `literalAiryBeam`, `literal_airyBeam_paraxial_pde_false`.

## Formalization Notes

* Eq. (8) ( at line 89 of
  `Wigner_picture_of_partially_coherent_accelerating_beams.tex`, `arXiv:2601.11416v1`) prints
  the cubic phase factor $e^{i z^3 / 6}$, whereas exact compatibility with
  $i\partial_z \Psi = -\tfrac{1}{2}\partial_x^2 \Psi$ requires $e^{-i z^3 / 3}$
  (see `README.md#formalization-notes`).
-/

public section

noncomputable section

open Complex Filter
open scoped Topology

namespace Papers.arxiv_2601_11416

private lemma hasDerivAt_cexp_ofReal {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp ((f s : ℂ) * I))
      (((f' : ℂ) * I) * Complex.exp ((f t : ℂ) * I)) t :=
  (hf.ofReal_comp.mul_const I).cexp.congr_deriv (mul_comm _ _)

private lemma two_rpow_one_third_cube : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  norm_num

/-- The initial scaled shifted Airy eigenmode `Ψ_ε(x, 0) = Ai(2^(1/3) (x - ε))` (Eq. 7). -/
def airyEigenfunction (ε x : ℝ) : ℝ :=
  Real.airyAi ((2 : ℝ) ^ (1 / 3 : ℝ) * (x - ε))

theorem airyEigenfunction_def (ε x : ℝ) :
    airyEigenfunction ε x = Real.airyAi ((2 : ℝ) ^ (1 / 3 : ℝ) * (x - ε)) := by
  rfl

@[fun_prop]
theorem continuous_airyEigenfunction (ε : ℝ) : Continuous (airyEigenfunction ε) := by
  unfold airyEigenfunction
  exact Real.continuous_airyAi.comp (continuous_const.mul (continuous_id.sub continuous_const))

@[fun_prop]
theorem differentiable_airyEigenfunction (ε : ℝ) : Differentiable ℝ (airyEigenfunction ε) := by
  unfold airyEigenfunction
  exact Real.differentiable_airyAi.comp (Differentiable.const_mul (differentiable_id.sub_const _) _)

/-- First derivative of `airyEigenfunction ε` at `x`. -/
theorem hasDerivAt_airyEigenfunction (ε x : ℝ) :
    HasDerivAt (airyEigenfunction ε)
      ((2 : ℝ) ^ (1 / 3 : ℝ) * deriv Real.airyAi ((2 : ℝ) ^ (1 / 3 : ℝ) * (x - ε))) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ (2 : ℝ) ^ (1 / 3 : ℝ) * (y - ε))
      ((2 : ℝ) ^ (1 / 3 : ℝ)) x := by
    simpa using ((hasDerivAt_id x).sub_const ε).const_mul ((2 : ℝ) ^ (1 / 3 : ℝ))
  have hAi := (Real.differentiable_airyAi ((2 : ℝ) ^ (1 / 3 : ℝ) * (x - ε))).hasDerivAt
  refine (hAi.comp x hlin).congr_deriv ?_
  ring

/-- **Airy eigenvalue ODE** (Eq. 6): `-(1 / 2) Ψ_ε''(x, 0) + x Ψ_ε(x, 0) = ε Ψ_ε(x, 0)`. -/
theorem airyEigenfunction_ode (ε x : ℝ) :
    -(1 / 2 : ℝ) * deriv (deriv (airyEigenfunction ε)) x + x * airyEigenfunction ε x =
      ε * airyEigenfunction ε x := by
  have hderiv : deriv (airyEigenfunction ε) =
      fun y ↦ (2 : ℝ) ^ (1 / 3 : ℝ) * deriv Real.airyAi ((2 : ℝ) ^ (1 / 3 : ℝ) * (y - ε)) :=
    funext fun y ↦ (hasDerivAt_airyEigenfunction ε y).deriv
  have hd_Ai : Differentiable ℝ (deriv Real.airyAi) := by
    simpa only [iteratedDeriv_one] using
      Real.contDiff_airyAi.differentiable_iteratedDeriv 1 (by simp)
  have hlin : HasDerivAt (fun y : ℝ ↦ (2 : ℝ) ^ (1 / 3 : ℝ) * (y - ε))
      ((2 : ℝ) ^ (1 / 3 : ℝ)) x := by
    simpa using ((hasDerivAt_id x).sub_const ε).const_mul ((2 : ℝ) ^ (1 / 3 : ℝ))
  have h2 := ((hd_Ai ((2 : ℝ) ^ (1 / 3 : ℝ) * (x - ε))).hasDerivAt.comp x hlin).const_mul
    ((2 : ℝ) ^ (1 / 3 : ℝ))
  rw [Real.deriv_deriv_airyAi] at h2
  rw [hderiv]
  change -(1 / 2 : ℝ) * deriv (fun y ↦ (2 : ℝ) ^ (1 / 3 : ℝ) *
      (deriv Real.airyAi ∘ fun y ↦ (2 : ℝ) ^ (1 / 3 : ℝ) * (y - ε)) y) x +
      x * airyEigenfunction ε x = ε * airyEigenfunction ε x
  rw [h2.deriv]
  have hc : ((2 : ℝ) ^ (1 / 3 : ℝ) * ((2 : ℝ) ^ (1 / 3 : ℝ) * (x - ε) *
      Real.airyAi ((2 : ℝ) ^ (1 / 3 : ℝ) * (x - ε)) * (2 : ℝ) ^ (1 / 3 : ℝ))) =
      ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 * (x - ε) * airyEigenfunction ε x := by
    rw [airyEigenfunction_def]; ring
  rw [hc, two_rpow_one_third_cube]
  ring

/-- **Repaired propagating accelerating Airy beam (Eq. 8)**:
`Ψ_ε(x, z) = exp(-i z³ / 3) exp(i z x) exp(-i ε z) Ψ_ε(x - z² / 2, 0)`. -/
def airyBeam (ε x z : ℝ) : ℂ :=
  Complex.exp (((-(z ^ 3 / 3) : ℝ) : ℂ) * Complex.I) *
    Complex.exp (((z * x : ℝ) : ℂ) * Complex.I) *
    Complex.exp (((-(ε * z) : ℝ) : ℂ) * Complex.I) *
    ((airyEigenfunction ε (x - z ^ 2 / 2) : ℝ) : ℂ)

theorem airyBeam_def (ε x z : ℝ) :
    airyBeam ε x z =
      Complex.exp (((-(z ^ 3 / 3) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((z * x : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((-(ε * z) : ℝ) : ℂ) * Complex.I) *
        ((airyEigenfunction ε (x - z ^ 2 / 2) : ℝ) : ℂ) := by
  rfl

@[simp]
theorem airyBeam_zero (ε x : ℝ) : airyBeam ε x 0 = (airyEigenfunction ε x : ℂ) := by
  simp [airyBeam_def]

/-- Nonspreading intensity profile of the accelerating Airy beam along `x - z² / 2` (Eq. 8). -/
theorem normSq_airyBeam (ε x z : ℝ) :
    ‖airyBeam ε x z‖ ^ 2 = (airyEigenfunction ε (x - z ^ 2 / 2)) ^ 2 := by
  rw [airyBeam_def, norm_mul, norm_mul, norm_mul,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
    one_mul, one_mul, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma airyBeam_factor (ε y t : ℝ) :
    airyBeam ε y t = Complex.exp (((-(t ^ 3 / 3) + t * y - ε * t : ℝ) : ℂ) * I) *
      ((airyEigenfunction ε (y - t ^ 2 / 2) : ℝ) : ℂ) := by
  rw [airyBeam_def]
  have hreord : Complex.exp (((-(t ^ 3 / 3) : ℝ) : ℂ) * I) *
      Complex.exp (((t * y : ℝ) : ℂ) * I) *
      Complex.exp (((-(ε * t) : ℝ) : ℂ) * I) *
      ((airyEigenfunction ε (y - t ^ 2 / 2) : ℝ) : ℂ) =
      (Complex.exp (((-(t ^ 3 / 3) : ℝ) : ℂ) * I) *
        Complex.exp (((t * y : ℝ) : ℂ) * I) *
        Complex.exp (((-(ε * t) : ℝ) : ℂ) * I)) *
        ((airyEigenfunction ε (y - t ^ 2 / 2) : ℝ) : ℂ) := by ring
  rw [hreord, ← Complex.exp_add, ← Complex.exp_add]
  congr 3
  push_cast
  ring

private lemma hasDerivAt_airyBeam_x (ε y z : ℝ) :
    HasDerivAt (fun s : ℝ ↦ airyBeam ε s z)
      (Complex.exp (((-(z ^ 3 / 3) + z * y - ε * z : ℝ) : ℂ) * I) *
        (((z : ℂ) * I) * ((airyEigenfunction ε (y - z ^ 2 / 2) : ℝ) : ℂ) +
          (((2 : ℝ) ^ (1 / 3 : ℝ) * deriv Real.airyAi
            ((2 : ℝ) ^ (1 / 3 : ℝ) * (y - z ^ 2 / 2 - ε)) : ℝ) : ℂ))) y := by
  let c : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
  let Φ : ℝ → ℂ := fun s ↦ Complex.exp (((-(z ^ 3 / 3) + z * s - ε * z : ℝ) : ℂ) * I)
  have hΦd : HasDerivAt Φ (((z : ℂ) * I) * Φ y) y := by
    have ha : HasDerivAt (fun s : ℝ ↦ -(z ^ 3 / 3) + z * s - ε * z) z y := by
      simpa using ((((hasDerivAt_id y).const_mul z).const_add (-(z ^ 3 / 3))).sub_const
        (ε * z)).congr_deriv (by ring)
    exact (hasDerivAt_cexp_ofReal ha).congr_deriv (by dsimp only [Φ])
  have hAid : HasDerivAt (fun s : ℝ ↦ ((airyEigenfunction ε (s - z ^ 2 / 2) : ℝ) : ℂ))
      ((c * deriv Real.airyAi (c * (y - z ^ 2 / 2 - ε)) : ℝ) : ℂ) y := by
    have hcomp := (hasDerivAt_airyEigenfunction ε (y - z ^ 2 / 2)).comp y
      ((hasDerivAt_id y).sub_const _)
    refine hcomp.ofReal_comp.congr_deriv ?_
    dsimp only [c]; push_cast; ring
  have hfun : (fun s : ℝ ↦ airyBeam ε s z) =
      Φ * fun s ↦ ((airyEigenfunction ε (s - z ^ 2 / 2) : ℝ) : ℂ) :=
    funext fun s ↦ airyBeam_factor ε s z
  rw [hfun]
  exact (hΦd.mul hAid).congr_deriv (by dsimp only [Φ, c]; ring)

private lemma differentiable_deriv_airyBeam_x (ε z : ℝ) :
    Differentiable ℝ (fun y : ℝ ↦ deriv (fun s : ℝ ↦ airyBeam ε s z) y) := by
  let c : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
  let Φ : ℝ → ℂ := fun y ↦ Complex.exp (((-(z ^ 3 / 3) + z * y - ε * z : ℝ) : ℂ) * I)
  have hdx : (fun y : ℝ ↦ deriv (fun s : ℝ ↦ airyBeam ε s z) y) =
      fun y : ℝ ↦ Φ y * (((z : ℂ) * I) *
        ((airyEigenfunction ε (y - z ^ 2 / 2) : ℝ) : ℂ) +
        ((c * deriv Real.airyAi (c * (y - z ^ 2 / 2 - ε)) : ℝ) : ℂ)) :=
    funext fun y ↦ (hasDerivAt_airyBeam_x ε y z).deriv
  rw [hdx]
  have hd_Ai : Differentiable ℝ (deriv Real.airyAi) := by
    simpa only [iteratedDeriv_one] using
      Real.contDiff_airyAi.differentiable_iteratedDeriv 1 (by simp)
  intro y
  have h1 : DifferentiableAt ℝ Φ y := by dsimp only [Φ]; fun_prop
  have h2 : DifferentiableAt ℝ
      (fun s : ℝ ↦ ((airyEigenfunction ε (s - z ^ 2 / 2) : ℝ) : ℂ)) y := by
    have hcomp := (hasDerivAt_airyEigenfunction ε (y - z ^ 2 / 2)).comp y
      ((hasDerivAt_id y).sub_const _)
    exact hcomp.ofReal_comp.differentiableAt
  have h3 : DifferentiableAt ℝ (fun s : ℝ ↦
      ((c * deriv Real.airyAi (c * (s - z ^ 2 / 2 - ε)) : ℝ) : ℂ)) y := by
    have hlin : HasDerivAt (fun s : ℝ ↦ c * (s - z ^ 2 / 2 - ε)) c y := by
      simpa using (((hasDerivAt_id y).sub_const _).sub_const _).const_mul c
    have hd := ((hd_Ai (c * (y - z ^ 2 / 2 - ε))).hasDerivAt.comp y hlin).const_mul c
    exact hd.ofReal_comp.differentiableAt
  exact h1.mul ((h2.const_mul _).add h3)

/-- **Repaired Airy beam satisfies the paraxial Schrödinger PDE (Eq. 1)**:
`i ∂_z Ψ_ε(x, z) = -(1 / 2) ∂_x² Ψ_ε(x, z)` for all `ε, x, z : ℝ`. -/
theorem airyBeam_paraxial_pde (ε x z : ℝ) :
    Complex.I * deriv (fun t : ℝ ↦ airyBeam ε x t) z =
      -(1 / 2 : ℂ) * deriv (fun y : ℝ ↦ deriv (fun s : ℝ ↦ airyBeam ε s z) y) x := by
  let c : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
  let Φ : ℝ → ℝ → ℂ := fun y t ↦
    Complex.exp (((-(t ^ 3 / 3) + t * y - ε * t : ℝ) : ℂ) * Complex.I)
  have hd_Ai : Differentiable ℝ (deriv Real.airyAi) := by
    simpa only [iteratedDeriv_one] using
      Real.contDiff_airyAi.differentiable_iteratedDeriv 1 (by simp)
  have hΦ_t : HasDerivAt (fun t : ℝ ↦ Φ x t)
      ((((-z ^ 2 + x - ε : ℝ) : ℂ) * I) * Φ x z) z := by
    have ha : HasDerivAt (fun t : ℝ ↦ -(t ^ 3 / 3) + t * x - ε * t) (-z ^ 2 + x - ε) z := by
      have h1 := (((hasDerivAt_id z).pow 3).div_const 3).neg
      have h2 := (hasDerivAt_id z).mul_const x
      have h3 := (hasDerivAt_id z).const_mul ε
      exact ((h1.add h2).sub h3).congr_deriv (by simp only [id_eq]; ring)
    exact (hasDerivAt_cexp_ofReal ha).congr_deriv (by dsimp only [Φ])
  have hAi_t : HasDerivAt (fun t : ℝ ↦ ((airyEigenfunction ε (x - t ^ 2 / 2) : ℝ) : ℂ))
      (((-z * c * deriv Real.airyAi (c * (x - z ^ 2 / 2 - ε)) : ℝ) : ℂ)) z := by
    have harg : HasDerivAt (fun t : ℝ ↦ x - t ^ 2 / 2) (-z) z := by
      simpa using (((hasDerivAt_id z).pow 2).div_const 2).const_sub x
    have hcomp := (hasDerivAt_airyEigenfunction ε (x - z ^ 2 / 2)).comp z harg
    refine hcomp.ofReal_comp.congr_deriv ?_
    dsimp only [c]; push_cast; ring
  have h_dt : deriv (fun t : ℝ ↦ airyBeam ε x t) z =
      Φ x z * ((((-z ^ 2 + x - ε : ℝ) : ℂ) * I) *
        ((airyEigenfunction ε (x - z ^ 2 / 2) : ℝ) : ℂ) +
        ((-z * c * deriv Real.airyAi (c * (x - z ^ 2 / 2 - ε)) : ℝ) : ℂ)) := by
    have hfun : (fun t : ℝ ↦ airyBeam ε x t) =
        (fun t : ℝ ↦ Φ x t) * fun t : ℝ ↦ ((airyEigenfunction ε (x - t ^ 2 / 2) : ℝ) : ℂ) :=
      funext fun t ↦ airyBeam_factor ε x t
    rw [hfun, (hΦ_t.mul hAi_t).deriv]
    ring
  have hΦ_x (y : ℝ) : HasDerivAt (fun s : ℝ ↦ Φ s z) (((z : ℂ) * I) * Φ y z) y := by
    have ha : HasDerivAt (fun s : ℝ ↦ -(z ^ 3 / 3) + z * s - ε * z) z y := by
      simpa using ((((hasDerivAt_id y).const_mul z).const_add (-(z ^ 3 / 3))).sub_const
        (ε * z)).congr_deriv (by ring)
    exact (hasDerivAt_cexp_ofReal ha).congr_deriv (by dsimp only [Φ])
  have hAi_x (y : ℝ) : HasDerivAt (fun s : ℝ ↦ ((airyEigenfunction ε (s - z ^ 2 / 2) : ℝ) : ℂ))
      (((c * deriv Real.airyAi (c * (y - z ^ 2 / 2 - ε)) : ℝ) : ℂ)) y := by
    have hcomp := (hasDerivAt_airyEigenfunction ε (y - z ^ 2 / 2)).comp y
      ((hasDerivAt_id y).sub_const _)
    refine hcomp.ofReal_comp.congr_deriv ?_
    dsimp only [c]; push_cast; ring
  have hAi'_x (y : ℝ) :
      HasDerivAt (fun s : ℝ ↦ ((c * deriv Real.airyAi (c * (s - z ^ 2 / 2 - ε)) : ℝ) : ℂ))
        ((2 * (y - z ^ 2 / 2 - ε) * airyEigenfunction ε (y - z ^ 2 / 2) : ℝ) : ℂ) y := by
    have hlin : HasDerivAt (fun s : ℝ ↦ c * (s - z ^ 2 / 2 - ε)) c y := by
      simpa using (((hasDerivAt_id y).sub_const _).sub_const _).const_mul c
    have hd := ((hd_Ai (c * (y - z ^ 2 / 2 - ε))).hasDerivAt.comp y hlin).const_mul c
    rw [Real.deriv_deriv_airyAi] at hd
    refine hd.ofReal_comp.congr_deriv ?_
    have hcube : c * (c * (y - z ^ 2 / 2 - ε) * Real.airyAi (c * (y - z ^ 2 / 2 - ε)) * c) =
        2 * (y - z ^ 2 / 2 - ε) * airyEigenfunction ε (y - z ^ 2 / 2) := by
      have hc3 : c ^ 3 = 2 := two_rpow_one_third_cube
      rw [airyEigenfunction_def]
      calc c * (c * (y - z ^ 2 / 2 - ε) * Real.airyAi (c * (y - z ^ 2 / 2 - ε)) * c)
          = c ^ 3 * (y - z ^ 2 / 2 - ε) * Real.airyAi (c * (y - z ^ 2 / 2 - ε)) := by ring
        _ = 2 * (y - z ^ 2 / 2 - ε) * Real.airyAi (c * (y - z ^ 2 / 2 - ε)) := by rw [hc3]
    rw [hcube]
  have h_dx_fun : (fun y : ℝ ↦ deriv (fun s : ℝ ↦ airyBeam ε s z) y) =
      fun y : ℝ ↦ Φ y z * (((z : ℂ) * I) *
        ((airyEigenfunction ε (y - z ^ 2 / 2) : ℝ) : ℂ) +
        ((c * deriv Real.airyAi (c * (y - z ^ 2 / 2 - ε)) : ℝ) : ℂ)) :=
    funext fun y ↦ (hasDerivAt_airyBeam_x ε y z).deriv
  have h_dxx : deriv (fun y : ℝ ↦ deriv (fun s : ℝ ↦ airyBeam ε s z) y) x =
      Φ x z * ((-(z : ℂ) ^ 2 + 2 * ((x - z ^ 2 / 2 - ε : ℝ) : ℂ)) *
        ((airyEigenfunction ε (x - z ^ 2 / 2) : ℝ) : ℂ) +
        2 * (z : ℂ) * I *
          ((c * deriv Real.airyAi (c * (x - z ^ 2 / 2 - ε)) : ℝ) : ℂ)) := by
    rw [h_dx_fun]
    have hd2 := (hΦ_x x).mul (((hAi_x x).const_mul ((z : ℂ) * I)).add (hAi'_x x))
    have hder := hd2.deriv
    rw [show (fun y : ℝ ↦ Φ y z * ((z : ℂ) * I *
        ((airyEigenfunction ε (y - z ^ 2 / 2) : ℝ) : ℂ) +
        ((c * deriv Real.airyAi (c * (y - z ^ 2 / 2 - ε)) : ℝ) : ℂ))) =
        (fun y ↦ Φ y z) * ((fun y ↦ (z : ℂ) * I *
          ((airyEigenfunction ε (y - z ^ 2 / 2) : ℝ) : ℂ)) +
          (fun y ↦ ((c * deriv Real.airyAi (c * (y - z ^ 2 / 2 - ε)) : ℝ) : ℂ))) from rfl, hder]
    calc ((z : ℂ) * I * Φ x z) *
          ((z : ℂ) * I * ((airyEigenfunction ε (x - z ^ 2 / 2) : ℝ) : ℂ) +
            ((c * deriv Real.airyAi (c * (x - z ^ 2 / 2 - ε)) : ℝ) : ℂ)) +
          Φ x z * ((z : ℂ) * I *
            ((c * deriv Real.airyAi (c * (x - z ^ 2 / 2 - ε)) : ℝ) : ℂ) +
            ((2 * (x - z ^ 2 / 2 - ε) * airyEigenfunction ε (x - z ^ 2 / 2) : ℝ) : ℂ))
        = Φ x z * (((I * I) * (z : ℂ) ^ 2 +
            2 * ((x - z ^ 2 / 2 - ε : ℝ) : ℂ)) *
            ((airyEigenfunction ε (x - z ^ 2 / 2) : ℝ) : ℂ) +
            2 * (z : ℂ) * I *
              ((c * deriv Real.airyAi (c * (x - z ^ 2 / 2 - ε)) : ℝ) : ℂ)) := by
          push_cast; ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  rw [h_dt, h_dxx]
  have h1 : I * (Φ x z * ((((-z ^ 2 + x - ε : ℝ) : ℂ) * I) *
      ((airyEigenfunction ε (x - z ^ 2 / 2) : ℝ) : ℂ) +
      ((-z * c * deriv Real.airyAi (c * (x - z ^ 2 / 2 - ε)) : ℝ) : ℂ))) =
      Φ x z * (((I * I) * ((-z ^ 2 + x - ε : ℝ) : ℂ)) *
        ((airyEigenfunction ε (x - z ^ 2 / 2) : ℝ) : ℂ) -
        (z : ℂ) * I * ((c * deriv Real.airyAi (c * (x - z ^ 2 / 2 - ε)) : ℝ) : ℂ)) := by
    push_cast; ring
  rw [h1, Complex.I_mul_I]
  push_cast
  ring

/-- Literal Eq. (8) Airy beam formula printed in the paper with the
cubic phase `exp(i z³ / 6)`. -/
def literalAiryBeam (ε x z : ℝ) : ℂ :=
  Complex.exp (((z ^ 3 / 6 : ℝ) : ℂ) * Complex.I) *
    Complex.exp (((z * x : ℝ) : ℂ) * Complex.I) *
    Complex.exp (((-(ε * z) : ℝ) : ℂ) * Complex.I) *
    ((airyEigenfunction ε (x - z ^ 2 / 2) : ℝ) : ℂ)

/-- **Case-1 disproof of literal Eq. (8)**: `literalAiryBeam` with phase
`exp(i z³ / 6)` violates Eq. (1) `i ∂_z Ψ = -(1 / 2) ∂_x² Ψ` at `(ε, x, z) = (0, 1 / 2, 1)`. -/
theorem literal_airyBeam_paraxial_pde_false :
    Complex.I * deriv (fun t : ℝ ↦ literalAiryBeam 0 (1 / 2) t) 1 ≠
      -(1 / 2 : ℂ) * deriv (fun y : ℝ ↦ deriv (fun s : ℝ ↦ literalAiryBeam 0 s 1) y) (1 / 2) := by
  let θ : ℝ → ℂ := fun t ↦ Complex.exp (((t ^ 3 / 2 : ℝ) : ℂ) * I)
  have hrel (s t : ℝ) : literalAiryBeam 0 s t = θ t * airyBeam 0 s t := by
    rw [literalAiryBeam, airyBeam_def]
    dsimp only [θ]
    rw [show Complex.exp (((t ^ 3 / 6 : ℝ) : ℂ) * I) =
        Complex.exp (((t ^ 3 / 2 : ℝ) : ℂ) * I) *
          Complex.exp (((-(t ^ 3 / 3) : ℝ) : ℂ) * I) by
      rw [← Complex.exp_add]; congr 2; push_cast; ring]
    ring
  have hθ_d : HasDerivAt θ ((((3 / 2 : ℝ) : ℂ) * I) * θ 1) 1 := by
    have ha : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 2) (3 / 2) 1 := by
      simpa using (((hasDerivAt_id (1 : ℝ)).pow 3).div_const 2).congr_deriv (by norm_num)
    exact (hasDerivAt_cexp_ofReal ha).congr_deriv (by dsimp only [θ])
  have hbeam_t : DifferentiableAt ℝ (fun t : ℝ ↦ airyBeam 0 (1 / 2) t) 1 := by
    have heq : (fun t : ℝ ↦ airyBeam 0 (1 / 2) t) =
        fun t : ℝ ↦ Complex.exp (((-(t ^ 3 / 3) + t * (1 / 2) - 0 * t : ℝ) : ℂ) * I) *
          ((airyEigenfunction 0 (1 / 2 - t ^ 2 / 2) : ℝ) : ℂ) :=
      funext fun t ↦ airyBeam_factor 0 (1 / 2) t
    rw [heq]
    have h1 : DifferentiableAt ℝ
        (fun t : ℝ ↦ Complex.exp (((-(t ^ 3 / 3) + t * (1 / 2) - 0 * t : ℝ) : ℂ) * I)) 1 := by
      fun_prop
    have h2 : DifferentiableAt ℝ
        (fun t : ℝ ↦ ((airyEigenfunction 0 (1 / 2 - t ^ 2 / 2) : ℝ) : ℂ)) 1 := by
      have ha : HasDerivAt (fun t : ℝ ↦ 1 / 2 - t ^ 2 / 2) (-1) 1 :=
        (((hasDerivAt_pow 2 (1 : ℝ)).div_const 2).const_sub (1 / 2)).congr_deriv (by norm_num)
      exact ((hasDerivAt_airyEigenfunction 0 (1 / 2 - 1 ^ 2 / 2)).comp 1
        ha).ofReal_comp.differentiableAt
    exact h1.mul h2
  have h_dt : deriv (fun t : ℝ ↦ literalAiryBeam 0 (1 / 2) t) 1 =
      (((3 / 2 : ℝ) : ℂ) * I) * (θ 1 * airyBeam 0 (1 / 2) 1) +
        θ 1 * deriv (fun t : ℝ ↦ airyBeam 0 (1 / 2) t) 1 := by
    have hfun : (fun t : ℝ ↦ literalAiryBeam 0 (1 / 2) t) =
        θ * fun t ↦ airyBeam 0 (1 / 2) t := funext fun t ↦ hrel (1 / 2) t
    rw [hfun, (hθ_d.mul hbeam_t.hasDerivAt).deriv]
    ring
  have h_dxx : deriv (fun y : ℝ ↦ deriv (fun s : ℝ ↦ literalAiryBeam 0 s 1) y) (1 / 2) =
      θ 1 * deriv (fun y : ℝ ↦ deriv (fun s : ℝ ↦ airyBeam 0 s 1) y) (1 / 2) := by
    have h1 : (fun y : ℝ ↦ deriv (fun s : ℝ ↦ literalAiryBeam 0 s 1) y) =
        fun y ↦ θ 1 * deriv (fun s : ℝ ↦ airyBeam 0 s 1) y := by
      ext y
      have hfun : (fun s : ℝ ↦ literalAiryBeam 0 s 1) = fun s ↦ θ 1 * airyBeam 0 s 1 :=
        funext fun s ↦ hrel s 1
      rw [hfun, deriv_const_mul (θ 1) (hasDerivAt_airyBeam_x 0 y 1).differentiableAt]
    rw [h1, deriv_const_mul (θ 1) (differentiable_deriv_airyBeam_x 0 1 (1 / 2))]
  intro hEq
  rw [h_dt, h_dxx] at hEq
  have hpde := airyBeam_paraxial_pde 0 (1 / 2) 1
  have hcancel : I * ((((3 / 2 : ℝ) : ℂ) * I) * (θ 1 * airyBeam 0 (1 / 2) 1) +
      θ 1 * deriv (fun t : ℝ ↦ airyBeam 0 (1 / 2) t) 1) =
      (-(3 / 2 : ℂ)) * (θ 1 * airyBeam 0 (1 / 2) 1) +
        θ 1 * (I * deriv (fun t : ℝ ↦ airyBeam 0 (1 / 2) t) 1) := by
    calc I * ((((3 / 2 : ℝ) : ℂ) * I) * (θ 1 * airyBeam 0 (1 / 2) 1) +
          θ 1 * deriv (fun t : ℝ ↦ airyBeam 0 (1 / 2) t) 1)
        = (I * I) * (3 / 2 : ℂ) * (θ 1 * airyBeam 0 (1 / 2) 1) +
            θ 1 * (I * deriv (fun t : ℝ ↦ airyBeam 0 (1 / 2) t) 1) := by push_cast; ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  rw [hcancel, hpde] at hEq
  have hzero : (-(3 / 2 : ℂ)) * (θ 1 * airyBeam 0 (1 / 2) 1) = 0 := by
    linear_combination hEq
  have hAi0 : Real.airyAi 0 > 0 := Real.airyAi_pos_of_nonneg le_rfl
  have hbeam_ne : airyBeam 0 (1 / 2) 1 ≠ 0 := by
    rw [airyBeam_def, airyEigenfunction_def,
      show (1 / 2 : ℝ) - 1 ^ 2 / 2 - 0 = 0 by ring, mul_zero]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
      (Complex.exp_ne_zero _)) (Complex.ofReal_ne_zero.mpr hAi0.ne')
  have hθ_ne : θ 1 ≠ 0 := Complex.exp_ne_zero _
  have h32_ne : (-(3 / 2 : ℂ)) ≠ 0 := by norm_num
  exact h32_ne ((mul_eq_zero.mp hzero).resolve_right (mul_ne_zero hθ_ne hbeam_ne))

end Papers.arxiv_2601_11416
