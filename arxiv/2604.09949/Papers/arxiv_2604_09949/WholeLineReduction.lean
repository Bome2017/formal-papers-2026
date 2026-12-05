module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishad Shahmurov, "Vorticity-Response
   Blowup in Axisymmetric Models", arXiv:2604.09949, https://arxiv.org/abs/2604.09949. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Whole-Line Normalization, Periodic Zero Mode, and Riccati--Diffusion Factorization

Formalizes Sections 1--3 of Rishad Shahmurov, *"Vorticity-Response Blowup in Axisymmetric Models"*
(`arXiv:2604.09949`):

1. The sign-parametric 1D Hou--Li vorticity model `(u, \psi, \omega)` and whole-line reduction to
   the velocity-gradient variables `(u, q, V)` with `q = \psi_x` and `V = 2 \psi`.
2. The periodic integrated `q`-equation with the nonlocal zero mode `C(t)`.
3. The complex Riccati--diffusion reduction for `\sigma = c^2` and the two-channel real
   Riccati--diffusion factorization `(a_+, a_-)` for `\sigma = -c^2`, together with the recovery
   formulas `(q, u) = ((a_+ + a_-)/2, (a_+ - a_-)/(2c))`.

## Main declarations

* `Papers.arxiv_2604_09949.timeDeriv`, `Papers.arxiv_2604_09949.spaceDeriv`,
  `Papers.arxiv_2604_09949.spaceDeriv2`: partial time and spatial derivatives on time-first
  fields `ℝ → ℝ → E`.
* `Papers.arxiv_2604_09949.IsHouLiModel`, `Papers.arxiv_2604_09949.IsQVelocityModel`,
  `Papers.arxiv_2604_09949.IsPeriodicQModel`,
  `Papers.arxiv_2604_09949.IsComplexRiccatiModel`,
  `Papers.arxiv_2604_09949.IsTwoChannelModel`: pointwise PDE predicates on time domains
  `T : Set ℝ`.
* `Papers.arxiv_2604_09949.isQVelocityModel_of_isHouLiModel`,
  `Papers.arxiv_2604_09949.isHouLiModel_of_isQVelocityModel`: whole-line reduction forward
  and converse equivalences (`prop:qsystem`).
* `Papers.arxiv_2604_09949.integral_spaceDeriv_eq_zero_of_periodic`,
  `Papers.arxiv_2604_09949.isPeriodicQModel_of_isHouLiModel`: periodic zero-mean property and
  exact zero mode `C(t) = \sigma \langle u^2 \rangle - 3 \langle q^2 \rangle` (`prop:periodic`).
* `Papers.arxiv_2604_09949.isComplexRiccatiModel_of_isQVelocityModel`,
  `Papers.arxiv_2604_09949.isTwoChannelModel_of_isQVelocityModel`,
  `Papers.arxiv_2604_09949.isQVelocityModel_of_isTwoChannelModel`: complex and real two-channel
  factorizations (`thm:factor`) and exact channel recovery.

## Source correspondence

* Source: `arXiv:2604.09949` (`main.tex`).
* `(eq:intro-model)` -- `IsHouLiModelAt`, `IsHouLiModel`.
* `prop:qsystem` (`(eq:u-q)--(eq:Vq)`) -- `isQVelocityModel_of_isHouLiModel`,
  `isHouLiModel_of_isQVelocityModel`.
* `prop:periodic` (`(eq:periodic-q)--(eq:Ct)`) -- `periodicZeroMode`,
  `integral_spaceDeriv_eq_zero_of_periodic`, `isPeriodicQModel_of_isHouLiModel`.
* `thm:factor` (`(eq:complex)`, `(eq:channels)`) -- `IsComplexRiccatiModel`,
  `isComplexRiccatiModel_of_isQVelocityModel`, `isTwoChannelModel_of_isQVelocityModel`.
* `(eq:twochannel)--(eq:recoverqu)` -- `IsTwoChannelModel`, `qOfChannels`, `uOfChannels`,
  `isQVelocityModel_of_isTwoChannelModel`, `isHouLiModel_of_isTwoChannelModel`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_09949

open Bornology Filter MeasureTheory Set Topology
open scoped Interval

section Derivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Time partial derivative `\partial_t f(t, x)` of a time-first field `f : ℝ → ℝ → E`. -/
def timeDeriv (f : ℝ → ℝ → E) (t x : ℝ) : E :=
  deriv (fun s ↦ f s x) t

/-- First spatial partial derivative `\partial_x f(t, x)` of a time-first field. -/
def spaceDeriv (f : ℝ → ℝ → E) (t x : ℝ) : E :=
  deriv (f t) x

/-- Second spatial partial derivative `\partial_{xx} f(t, x)` of a time-first field. -/
def spaceDeriv2 (f : ℝ → ℝ → E) (t x : ℝ) : E :=
  deriv (fun y ↦ deriv (f t) y) x

/-- Definitional formula for `timeDeriv`. -/
theorem timeDeriv_def (f : ℝ → ℝ → E) (t x : ℝ) :
    timeDeriv f t x = deriv (fun s ↦ f s x) t := by rfl

/-- Definitional formula for `spaceDeriv`. -/
theorem spaceDeriv_def (f : ℝ → ℝ → E) (t x : ℝ) :
    spaceDeriv f t x = deriv (f t) x := by rfl

/-- Definitional formula for `spaceDeriv2`. -/
theorem spaceDeriv2_def (f : ℝ → ℝ → E) (t x : ℝ) :
    spaceDeriv2 f t x = deriv (fun y ↦ deriv (f t) y) x := by rfl

/-- `spaceDeriv2 f t x` coincides with `spaceDeriv (spaceDeriv f) t x`. -/
theorem spaceDeriv2_eq_spaceDeriv_spaceDeriv (f : ℝ → ℝ → E) (t x : ℝ) :
    spaceDeriv2 f t x = spaceDeriv (spaceDeriv f) t x := by rfl

/-- Time derivative of a pointwise sum. -/
lemma timeDeriv_add {f g : ℝ → ℝ → E} {t x : ℝ}
    (hf : DifferentiableAt ℝ (fun s ↦ f s x) t)
    (hg : DifferentiableAt ℝ (fun s ↦ g s x) t) :
    timeDeriv (fun s y ↦ f s y + g s y) t x = timeDeriv f t x + timeDeriv g t x :=
  deriv_add hf hg

/-- Spatial derivative of a pointwise sum. -/
lemma spaceDeriv_add {f g : ℝ → ℝ → E} {t x : ℝ}
    (hf : DifferentiableAt ℝ (f t) x) (hg : DifferentiableAt ℝ (g t) x) :
    spaceDeriv (fun s y ↦ f s y + g s y) t x = spaceDeriv f t x + spaceDeriv g t x :=
  deriv_add hf hg

/-- Second spatial derivative of a pointwise sum. -/
lemma spaceDeriv2_add {f g : ℝ → ℝ → E} {t x : ℝ}
    (hf : ContDiffAt ℝ 2 (f t) x) (hg : ContDiffAt ℝ 2 (g t) x) :
    spaceDeriv2 (fun s y ↦ f s y + g s y) t x = spaceDeriv2 f t x + spaceDeriv2 g t x := by
  have h1 : deriv (fun z ↦ f t z + g t z) =ᶠ[𝓝 x] deriv (f t) + deriv (g t) := by
    filter_upwards [(hf.eventually (by simp : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))).and
      (hg.eventually (by simp : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞)))] with y ⟨hy1, hy2⟩
    exact deriv_add (hy1.differentiableAt (by norm_num)) (hy2.differentiableAt (by norm_num))
  have hf' : DifferentiableAt ℝ (deriv (f t)) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      one_ne_zero
  have hg' : DifferentiableAt ℝ (deriv (g t)) x :=
    ((hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      one_ne_zero
  rw [spaceDeriv2_def, h1.deriv_eq, deriv_add hf' hg']
  rfl

/-- Negation commutes with `timeDeriv`. -/
lemma timeDeriv_neg (f : ℝ → ℝ → E) (t x : ℝ) :
    timeDeriv (fun s y ↦ -f s y) t x = -timeDeriv f t x :=
  deriv.neg (f := fun s ↦ f s x)

/-- Negation commutes with `spaceDeriv`. -/
lemma spaceDeriv_neg (f : ℝ → ℝ → E) (t x : ℝ) :
    spaceDeriv (fun s y ↦ -f s y) t x = -spaceDeriv f t x :=
  deriv.neg (f := f t)

/-- Negation commutes with `spaceDeriv2`. -/
lemma spaceDeriv2_neg (f : ℝ → ℝ → E) (t x : ℝ) :
    spaceDeriv2 (fun s y ↦ -f s y) t x = -spaceDeriv2 f t x := by
  have hfn : (fun y ↦ deriv (fun z ↦ -f t z) y) = -deriv (f t) :=
    funext fun y ↦ deriv.neg (f := f t)
  rw [spaceDeriv2_def, hfn, deriv.neg (f := deriv (f t)), spaceDeriv2_def]

/-- Constant scalar multiplication commutes with `timeDeriv`. -/
lemma timeDeriv_const_smul (c : ℝ) (f : ℝ → ℝ → E) (t x : ℝ) :
    timeDeriv (fun s y ↦ c • f s y) t x = c • timeDeriv f t x :=
  deriv_fun_const_smul_field c (fun s ↦ f s x)

/-- Constant scalar multiplication commutes with `spaceDeriv`. -/
lemma spaceDeriv_const_smul (c : ℝ) (f : ℝ → ℝ → E) (t x : ℝ) :
    spaceDeriv (fun s y ↦ c • f s y) t x = c • spaceDeriv f t x :=
  deriv_fun_const_smul_field c (f t)

/-- Constant scalar multiplication commutes with `spaceDeriv2`. -/
lemma spaceDeriv2_const_smul (c : ℝ) (f : ℝ → ℝ → E) (t x : ℝ) :
    spaceDeriv2 (fun s y ↦ c • f s y) t x = c • spaceDeriv2 f t x := by
  have hfn : (fun y ↦ deriv (fun z ↦ c • f t z) y) = c • deriv (f t) :=
    funext fun y ↦ deriv_fun_const_smul_field c (f t)
  rw [spaceDeriv2_def, hfn, deriv_const_smul_field c (deriv (f t)), spaceDeriv2_def]

end Derivatives

section MixedPartials

private lemma differentiableAt_prodMk_right (t x : ℝ) : DifferentiableAt ℝ (Prod.mk t) x :=
  (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x).differentiableAt

private lemma contDiffAt_prodMk_right (t x : ℝ) {n : WithTop ℕ∞} : ContDiffAt ℝ n (Prod.mk t) x :=
  contDiffAt_const.prodMk contDiffAt_id

private lemma hasDerivAt_timeDeriv_of_contDiffAt {f : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (t, x)) :
    HasDerivAt (fun s ↦ f s x) (fderiv ℝ (Function.uncurry f) (t, x) (1, 0)) t := by
  simpa [Function.comp_def] using
    ((hf.differentiableAt (by norm_num)).hasFDerivAt.comp t
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x)).hasDerivAt

private lemma hasDerivAt_spaceDeriv_of_contDiffAt {f : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (t, x)) :
    HasDerivAt (f t) (fderiv ℝ (Function.uncurry f) (t, x) (0, 1)) x := by
  simpa [Function.comp_def] using
    ((hf.differentiableAt (by norm_num)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)).hasDerivAt

private lemma contDiff_deriv_of_succ {n : ℕ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) g) :
    ContDiff ℝ (n : WithTop ℕ∞) (deriv g) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hgx : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) g x := hg.contDiffAt
  have hclm : ContDiffAt ℝ (n : WithTop ℕ∞) (fun y : ℝ ↦ fderiv ℝ g y 1) x :=
    (hgx.fderiv_right (m := (n : WithTop ℕ∞)) (by norm_cast)).clm_apply contDiffAt_const
  refine hclm.congr_of_eventuallyEq ?_
  have hne : ((n + 1 : ℕ) : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞) := by
    norm_cast
    exact ENat.natCast_ne_top (n + 1)
  filter_upwards [hgx.eventually hne] with y hy
  exact (hy.differentiableAt (by norm_cast)).hasFDerivAt.hasDerivAt.deriv.symm

/-- Symmetry of mixed partial derivatives
`timeDeriv (spaceDeriv f) t x = spaceDeriv (timeDeriv f) t x`
for jointly `C²` fields `f : ℝ → ℝ → ℝ`. -/
theorem timeDeriv_spaceDeriv_eq_spaceDeriv_timeDeriv {f : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (t, x)) :
    timeDeriv (spaceDeriv f) t x = spaceDeriv (timeDeriv f) t x := by
  let F : ℝ × ℝ → ℝ := Function.uncurry f
  have hF_fderiv : DifferentiableAt ℝ (fderiv ℝ F) (t, x) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hne2 : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞) := by simp
  have h_ts : HasDerivAt (fun s ↦ spaceDeriv f s x)
      (fderiv ℝ (fderiv ℝ F) (t, x) (1, 0) (0, 1)) t := by
    have h1 := ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (t, x)
      hF_fderiv.hasFDerivAt).comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x)
    refine h1.hasDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
      (hf.eventually hne2)] with s hs
    exact (hasDerivAt_spaceDeriv_of_contDiffAt hs).deriv
  have h_st : HasDerivAt (fun y ↦ timeDeriv f t y)
      (fderiv ℝ (fderiv ℝ F) (t, x) (0, 1) (1, 0)) x := by
    have h1 := ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (t, x)
      hF_fderiv.hasFDerivAt).comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
    refine h1.hasDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
      (hf.eventually hne2)] with y hy
    exact (hasDerivAt_timeDeriv_of_contDiffAt hy).deriv
  have hsymm : fderiv ℝ (fderiv ℝ F) (t, x) (1, 0) (0, 1) =
      fderiv ℝ (fderiv ℝ F) (t, x) (0, 1) (1, 0) :=
    hf.isSymmSndFDerivAt (by norm_num) (1, 0) (0, 1)
  rw [timeDeriv_def, h_ts.deriv, spaceDeriv_def, h_st.deriv, hsymm]

/-- Spatial derivative commutes with `spaceDeriv2` (`\partial_x (\partial_{xx} f)`). -/
theorem spaceDeriv_spaceDeriv2_eq_spaceDeriv2_spaceDeriv (f : ℝ → ℝ → ℝ) (t x : ℝ) :
    spaceDeriv (spaceDeriv2 f) t x = spaceDeriv2 (spaceDeriv f) t x := by rfl

/-- Regularity of `spaceDeriv f` from joint `C^3` regularity of `f` on `T ×ˢ univ`. -/
lemma contDiffAt_spaceDeriv_of_contDiffOn {T : Set ℝ} (hT : IsOpen T) {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 (Function.uncurry f) (T ×ˢ univ)) {t : ℝ} (ht : t ∈ T) (x : ℝ) :
    ContDiffAt ℝ 2 (Function.uncurry (spaceDeriv f)) (t, x) := by
  have hopen : IsOpen (T ×ˢ (univ : Set ℝ)) := hT.prod isOpen_univ
  have hfat : ContDiffAt ℝ 3 (Function.uncurry f) (t, x) :=
    hf.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ x⟩)
  have hclm : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (0, 1)) (t, x) :=
    (hfat.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  refine hclm.congr_of_eventuallyEq ?_
  filter_upwards [hfat.eventually (by simp : (3 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))] with p hp
  exact (hasDerivAt_spaceDeriv_of_contDiffAt (hp.of_le (by norm_num))).deriv

end MixedPartials

section Models

/-- Pointwise 1D Hou--Li vorticity model `(eq:intro-model)`:
`u_t + 2 \psi u_x = 2 \psi_x u + \nu u_{xx}`,
`\omega_t + 2 \psi \omega_x = \sigma (u^2)_x + \nu \omega_{xx}`, and `-\psi_{xx} = \omega`. -/
def IsHouLiModelAt (σ ν : ℝ) (u ψ ω : ℝ → ℝ → ℝ) (t x : ℝ) : Prop :=
  timeDeriv u t x + 2 * ψ t x * spaceDeriv u t x =
    2 * spaceDeriv ψ t x * u t x + ν * spaceDeriv2 u t x ∧
  timeDeriv ω t x + 2 * ψ t x * spaceDeriv ω t x =
    σ * spaceDeriv (fun s y ↦ u s y ^ 2) t x + ν * spaceDeriv2 ω t x ∧
  -spaceDeriv2 ψ t x = ω t x

/-- The 1D Hou--Li vorticity model `(eq:intro-model)` on a time set `T`. -/
def IsHouLiModel (σ ν : ℝ) (T : Set ℝ) (u ψ ω : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ T, ∀ x, IsHouLiModelAt σ ν u ψ ω t x

/-- Pointwise `(u, q, V)` velocity-gradient equations `(eq:u-q)--(eq:Vq)` without the origin
normalization condition. -/
def IsQVelocityModelAt (σ ν : ℝ) (u q V : ℝ → ℝ → ℝ) (t x : ℝ) : Prop :=
  timeDeriv u t x + V t x * spaceDeriv u t x = 2 * q t x * u t x + ν * spaceDeriv2 u t x ∧
  timeDeriv q t x + V t x * spaceDeriv q t x = q t x ^ 2 - σ * u t x ^ 2 + ν * spaceDeriv2 q t x ∧
  spaceDeriv V t x = 2 * q t x

/-- Whole-line `(u, q, V)` model `(eq:u-q)--(eq:Vq)` on a time set `T`, including `V(0, t) = 0`. -/
def IsQVelocityModel (σ ν : ℝ) (T : Set ℝ) (u q V : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ T, ∀ x, IsQVelocityModelAt σ ν u q V t x) ∧ ∀ t ∈ T, V t 0 = 0

/-- Periodic spatial zero mode `C(t) = \sigma \langle u^2 \rangle - 3 \langle q^2 \rangle` from
`(eq:Ct)`. -/
def periodicZeroMode (σ L : ℝ) (u q : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  σ * ((1 / L) * ∫ x in (0 : ℝ)..L, u t x ^ 2) -
    3 * ((1 / L) * ∫ x in (0 : ℝ)..L, q t x ^ 2)

/-- Periodic `(u, q, V)` model `(eq:periodic-q)` on a time set `T` with period `L`. -/
def IsPeriodicQModel (σ ν L : ℝ) (T : Set ℝ) (u q V : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ T, ∀ x,
    timeDeriv u t x + V t x * spaceDeriv u t x = 2 * q t x * u t x + ν * spaceDeriv2 u t x ∧
    timeDeriv q t x + V t x * spaceDeriv q t x =
      q t x ^ 2 - σ * u t x ^ 2 + ν * spaceDeriv2 q t x + periodicZeroMode σ L u q t ∧
    spaceDeriv V t x = 2 * q t x

/-- Complex Riccati--diffusion model `(eq:complex)` on `T`. -/
def IsComplexRiccatiModel (ν : ℝ) (T : Set ℝ) (Z : ℝ → ℝ → ℂ) (V : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ T, ∀ x,
    timeDeriv Z t x + (V t x : ℂ) * spaceDeriv Z t x = Z t x ^ 2 + (ν : ℂ) * spaceDeriv2 Z t x ∧
    spaceDeriv V t x = 2 * (Z t x).re) ∧
  ∀ t ∈ T, V t 0 = 0

/-- Real two-channel Riccati--diffusion model `(eq:channels)` / `(eq:twochannel)` on `T`. -/
def IsTwoChannelModel (ν : ℝ) (T : Set ℝ) (aPos aNeg V : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ T, ∀ x,
    timeDeriv aPos t x + V t x * spaceDeriv aPos t x =
      aPos t x ^ 2 + ν * spaceDeriv2 aPos t x ∧
    timeDeriv aNeg t x + V t x * spaceDeriv aNeg t x =
      aNeg t x ^ 2 + ν * spaceDeriv2 aNeg t x ∧
    spaceDeriv V t x = aPos t x + aNeg t x) ∧
  ∀ t ∈ T, V t 0 = 0

/-- Complex Riccati variable `Z = q + i c u`. -/
def complexOfQU (c : ℝ) (q u : ℝ → ℝ → ℝ) (t x : ℝ) : ℂ :=
  (q t x : ℂ) + Complex.I * (c : ℂ) * (u t x : ℂ)

/-- Positive real Riccati channel `a_+ = q + c u`. -/
def posChannelOfQU (c : ℝ) (q u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  q t x + c * u t x

/-- Negative real Riccati channel `a_- = q - c u`. -/
def negChannelOfQU (c : ℝ) (q u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  q t x - c * u t x

/-- Recover `q = (a_+ + a_-) / 2` from the two real channels `(eq:recoverqu)`. -/
def qOfChannels (aPos aNeg : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  (aPos t x + aNeg t x) / 2

/-- Recover `u = (a_+ - a_-) / (2 c)` from the two real channels `(eq:recoverqu)`. -/
def uOfChannels (c : ℝ) (aPos aNeg : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  (aPos t x - aNeg t x) / (2 * c)

@[simp] theorem isHouLiModelAt_iff (σ ν : ℝ) (u ψ ω : ℝ → ℝ → ℝ) (t x : ℝ) :
    IsHouLiModelAt σ ν u ψ ω t x ↔
      timeDeriv u t x + 2 * ψ t x * spaceDeriv u t x =
        2 * spaceDeriv ψ t x * u t x + ν * spaceDeriv2 u t x ∧
      timeDeriv ω t x + 2 * ψ t x * spaceDeriv ω t x =
        σ * spaceDeriv (fun s y ↦ u s y ^ 2) t x + ν * spaceDeriv2 ω t x ∧
      -spaceDeriv2 ψ t x = ω t x := by rfl

@[simp] theorem isHouLiModel_iff (σ ν : ℝ) (T : Set ℝ) (u ψ ω : ℝ → ℝ → ℝ) :
    IsHouLiModel σ ν T u ψ ω ↔ ∀ t ∈ T, ∀ x, IsHouLiModelAt σ ν u ψ ω t x := by rfl

@[simp] theorem isQVelocityModelAt_iff (σ ν : ℝ) (u q V : ℝ → ℝ → ℝ) (t x : ℝ) :
    IsQVelocityModelAt σ ν u q V t x ↔
      timeDeriv u t x + V t x * spaceDeriv u t x = 2 * q t x * u t x + ν * spaceDeriv2 u t x ∧
      timeDeriv q t x + V t x * spaceDeriv q t x =
        q t x ^ 2 - σ * u t x ^ 2 + ν * spaceDeriv2 q t x ∧
      spaceDeriv V t x = 2 * q t x := by rfl

@[simp] theorem isQVelocityModel_iff (σ ν : ℝ) (T : Set ℝ) (u q V : ℝ → ℝ → ℝ) :
    IsQVelocityModel σ ν T u q V ↔
      (∀ t ∈ T, ∀ x, IsQVelocityModelAt σ ν u q V t x) ∧ ∀ t ∈ T, V t 0 = 0 := by rfl

/-- Definitional formula for `periodicZeroMode`. -/
theorem periodicZeroMode_def (σ L : ℝ) (u q : ℝ → ℝ → ℝ) (t : ℝ) :
    periodicZeroMode σ L u q t =
      σ * ((1 / L) * ∫ x in (0 : ℝ)..L, u t x ^ 2) -
        3 * ((1 / L) * ∫ x in (0 : ℝ)..L, q t x ^ 2) := by rfl

@[simp] theorem isPeriodicQModel_iff (σ ν L : ℝ) (T : Set ℝ) (u q V : ℝ → ℝ → ℝ) :
    IsPeriodicQModel σ ν L T u q V ↔
      ∀ t ∈ T, ∀ x,
        timeDeriv u t x + V t x * spaceDeriv u t x = 2 * q t x * u t x + ν * spaceDeriv2 u t x ∧
        timeDeriv q t x + V t x * spaceDeriv q t x =
          q t x ^ 2 - σ * u t x ^ 2 + ν * spaceDeriv2 q t x + periodicZeroMode σ L u q t ∧
        spaceDeriv V t x = 2 * q t x := by rfl

@[simp] theorem isComplexRiccatiModel_iff (ν : ℝ) (T : Set ℝ) (Z : ℝ → ℝ → ℂ) (V : ℝ → ℝ → ℝ) :
    IsComplexRiccatiModel ν T Z V ↔
      (∀ t ∈ T, ∀ x,
        timeDeriv Z t x + (V t x : ℂ) * spaceDeriv Z t x =
          Z t x ^ 2 + (ν : ℂ) * spaceDeriv2 Z t x ∧
        spaceDeriv V t x = 2 * (Z t x).re) ∧
      ∀ t ∈ T, V t 0 = 0 := by rfl

@[simp] theorem isTwoChannelModel_iff (ν : ℝ) (T : Set ℝ) (aPos aNeg V : ℝ → ℝ → ℝ) :
    IsTwoChannelModel ν T aPos aNeg V ↔
      (∀ t ∈ T, ∀ x,
        timeDeriv aPos t x + V t x * spaceDeriv aPos t x =
          aPos t x ^ 2 + ν * spaceDeriv2 aPos t x ∧
        timeDeriv aNeg t x + V t x * spaceDeriv aNeg t x =
          aNeg t x ^ 2 + ν * spaceDeriv2 aNeg t x ∧
        spaceDeriv V t x = aPos t x + aNeg t x) ∧
      ∀ t ∈ T, V t 0 = 0 := by rfl

@[simp] theorem complexOfQU_apply (c : ℝ) (q u : ℝ → ℝ → ℝ) (t x : ℝ) :
    complexOfQU c q u t x = (q t x : ℂ) + Complex.I * (c : ℂ) * (u t x : ℂ) := by rfl

@[simp] theorem posChannelOfQU_apply (c : ℝ) (q u : ℝ → ℝ → ℝ) (t x : ℝ) :
    posChannelOfQU c q u t x = q t x + c * u t x := by rfl

@[simp] theorem negChannelOfQU_apply (c : ℝ) (q u : ℝ → ℝ → ℝ) (t x : ℝ) :
    negChannelOfQU c q u t x = q t x - c * u t x := by rfl

@[simp] theorem qOfChannels_apply (aPos aNeg : ℝ → ℝ → ℝ) (t x : ℝ) :
    qOfChannels aPos aNeg t x = (aPos t x + aNeg t x) / 2 := by rfl

@[simp] theorem uOfChannels_apply (c : ℝ) (aPos aNeg : ℝ → ℝ → ℝ) (t x : ℝ) :
    uOfChannels c aPos aNeg t x = (aPos t x - aNeg t x) / (2 * c) := by rfl

end Models

section WholeLineProp

private lemma spaceDeriv_sq_eq {u : ℝ → ℝ → ℝ} {t x : ℝ} (hu : DifferentiableAt ℝ (u t) x) :
    spaceDeriv (fun s y ↦ u s y ^ 2) t x = 2 * u t x * spaceDeriv u t x := by
  have h := (hu.hasDerivAt.fun_pow 2).deriv
  rw [spaceDeriv_def, spaceDeriv_def]
  simpa [pow_one] using h.trans (by ring)

private lemma contDiffOn_spaceDeriv_three {T : Set ℝ} (hT : IsOpen T) {ψ : ℝ → ℝ → ℝ}
    (hψ : ContDiffOn ℝ 4 (Function.uncurry ψ) (T ×ˢ univ)) :
    ContDiffOn ℝ 3 (Function.uncurry (spaceDeriv ψ)) (T ×ˢ univ) := by
  have hopen : IsOpen (T ×ˢ (univ : Set ℝ)) := hT.prod isOpen_univ
  intro p hp
  have hp4 : ContDiffAt ℝ 4 (Function.uncurry ψ) p := hψ.contDiffAt (hopen.mem_nhds hp)
  have hclm : ContDiffAt ℝ 3 (fun z : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry ψ) z (0, 1)) p :=
    (hp4.fderiv_right (m := 3) (by norm_num)).clm_apply contDiffAt_const
  refine (hclm.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hp4.eventually (by simp : (4 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))] with z hz
  exact (hasDerivAt_spaceDeriv_of_contDiffAt (hz.of_le (by norm_num))).deriv

private lemma contDiffAt_timeDeriv_of_contDiffOn {T : Set ℝ} (hT : IsOpen T) {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 (Function.uncurry f) (T ×ˢ univ)) {t : ℝ} (ht : t ∈ T) (x : ℝ) :
    ContDiffAt ℝ 2 (Function.uncurry (timeDeriv f)) (t, x) := by
  have hopen : IsOpen (T ×ˢ (univ : Set ℝ)) := hT.prod isOpen_univ
  have hfat : ContDiffAt ℝ 3 (Function.uncurry f) (t, x) :=
    hf.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ x⟩)
  have hclm : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (1, 0)) (t, x) :=
    (hfat.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  refine hclm.congr_of_eventuallyEq ?_
  filter_upwards [hfat.eventually (by simp : (3 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))] with p hp
  exact (hasDerivAt_timeDeriv_of_contDiffAt (hp.of_le (by norm_num))).deriv

private lemma contDiffAt_spaceDeriv2_of_contDiffOn {T : Set ℝ} (hT : IsOpen T) {q : ℝ → ℝ → ℝ}
    (hq : ContDiffOn ℝ 3 (Function.uncurry q) (T ×ˢ univ)) {t : ℝ} (ht : t ∈ T) (x : ℝ) :
    ContDiffAt ℝ 1 (Function.uncurry (spaceDeriv2 q)) (t, x) := by
  have hqx_at : ContDiffAt ℝ 2 (Function.uncurry (spaceDeriv q)) (t, x) :=
    contDiffAt_spaceDeriv_of_contDiffOn hT hq ht x
  have hclm : ContDiffAt ℝ 1
      (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry (spaceDeriv q)) p (0, 1)) (t, x) :=
    (hqx_at.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  refine hclm.congr_of_eventuallyEq ?_
  filter_upwards [hqx_at.eventually (by simp : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))] with p hp
  exact (hasDerivAt_spaceDeriv_of_contDiffAt hp).deriv

private lemma hasDerivAt_qResidual (σ ν : ℝ) {u q V : ℝ → ℝ → ℝ} {T : Set ℝ}
    (hT : IsOpen T)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (T ×ˢ univ))
    (hq : ContDiffOn ℝ 3 (Function.uncurry q) (T ×ˢ univ))
    (hV : ∀ s ∈ T, Differentiable ℝ (V s))
    {t : ℝ} (ht : t ∈ T) (x : ℝ) :
    HasDerivAt
      (fun y ↦ timeDeriv q t y + V t y * spaceDeriv q t y - q t y ^ 2 +
        σ * u t y ^ 2 - ν * spaceDeriv2 q t y)
      (spaceDeriv (timeDeriv q) t x +
        (spaceDeriv V t x * spaceDeriv q t x + V t x * spaceDeriv2 q t x) -
        2 * q t x * spaceDeriv q t x + σ * (2 * u t x * spaceDeriv u t x) -
        ν * spaceDeriv (spaceDeriv2 q) t x) x := by
  have hopen : IsOpen (T ×ˢ (univ : Set ℝ)) := hT.prod isOpen_univ
  have hqAt : ContDiffAt ℝ 3 (Function.uncurry q) (t, x) :=
    hq.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ x⟩)
  have huAt : ContDiffAt ℝ 2 (Function.uncurry u) (t, x) :=
    hu.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ x⟩)
  have hu_sp : DifferentiableAt ℝ (u t) x :=
    (huAt.differentiableAt (by norm_num)).comp x (differentiableAt_prodMk_right t x)
  have hq_sp : DifferentiableAt ℝ (q t) x :=
    (hqAt.differentiableAt (by norm_num)).comp x (differentiableAt_prodMk_right t x)
  have hqt_sp : DifferentiableAt ℝ (timeDeriv q t) x :=
    ((contDiffAt_timeDeriv_of_contDiffOn hT hq ht x).differentiableAt (by norm_num)).comp x
      (differentiableAt_prodMk_right t x)
  have hqx_sp : DifferentiableAt ℝ (spaceDeriv q t) x :=
    ((contDiffAt_spaceDeriv_of_contDiffOn hT hq ht x).differentiableAt (by norm_num)).comp x
      (differentiableAt_prodMk_right t x)
  have hqxx_sp : DifferentiableAt ℝ (spaceDeriv2 q t) x :=
    ((contDiffAt_spaceDeriv2_of_contDiffOn hT hq ht x).differentiableAt one_ne_zero).comp x
      (differentiableAt_prodMk_right t x)
  have hVqx : HasDerivAt (fun y ↦ V t y * spaceDeriv q t y)
      (spaceDeriv V t x * spaceDeriv q t x + V t x * spaceDeriv2 q t x) x :=
    (hV t ht x).hasDerivAt.mul hqx_sp.hasDerivAt
  have hq2 : HasDerivAt (fun y ↦ q t y ^ 2) (2 * q t x * spaceDeriv q t x) x := by
    convert hq_sp.hasDerivAt.fun_pow 2 using 1
    rw [spaceDeriv_def]
    ring
  have hu2 : HasDerivAt (fun y ↦ u t y ^ 2) (2 * u t x * spaceDeriv u t x) x := by
    convert hu_sp.hasDerivAt.fun_pow 2 using 1
    rw [spaceDeriv_def]
    ring
  exact (((hqt_sp.hasDerivAt.add hVqx).sub hq2).add (hu2.const_mul σ)).sub
    (hqxx_sp.hasDerivAt.const_mul ν)

private lemma neg_spaceDeriv_eq_comm {q : ℝ → ℝ → ℝ} {t x : ℝ}
    (hqAt : ContDiffAt ℝ 2 (Function.uncurry q) (t, x)) :
    timeDeriv (fun s w ↦ -spaceDeriv q s w) t x = -spaceDeriv (timeDeriv q) t x ∧
    spaceDeriv (fun s w ↦ -spaceDeriv q s w) t x = -spaceDeriv2 q t x ∧
    spaceDeriv2 (fun s w ↦ -spaceDeriv q s w) t x = -spaceDeriv (spaceDeriv2 q) t x := by
  refine ⟨?_, ?_, ?_⟩
  · rw [timeDeriv_neg, timeDeriv_spaceDeriv_eq_spaceDeriv_timeDeriv hqAt]
  · rw [spaceDeriv_neg, ← spaceDeriv2_eq_spaceDeriv_spaceDeriv]
  · exact spaceDeriv2_neg (spaceDeriv q) t x

private lemma residual_spaceDeriv_eq_zero {σ ν : ℝ} {u ψ ω : ℝ → ℝ → ℝ} {T : Set ℝ}
    (hT : IsOpen T) (hu : ContDiffOn ℝ 2 (Function.uncurry u) (T ×ˢ univ))
    (hψ : ContDiffOn ℝ 4 (Function.uncurry ψ) (T ×ˢ univ))
    (hsol : IsHouLiModel σ ν T u ψ ω) :
    let q := spaceDeriv ψ
    let V : ℝ → ℝ → ℝ := fun s y ↦ 2 * ψ s y
    ∀ t ∈ T, ∀ y,
      timeDeriv q t y + V t y * spaceDeriv q t y - q t y ^ 2 + σ * u t y ^ 2 -
        ν * spaceDeriv2 q t y =
      timeDeriv q t 0 + V t 0 * spaceDeriv q t 0 - q t 0 ^ 2 + σ * u t 0 ^ 2 -
        ν * spaceDeriv2 q t 0 := by
  intro q V t ht y
  have hopen : IsOpen (T ×ˢ (univ : Set ℝ)) := hT.prod isOpen_univ
  have hqcd : ContDiffOn ℝ 3 (Function.uncurry q) (T ×ˢ univ) :=
    contDiffOn_spaceDeriv_three hT hψ
  have hVdiff : ∀ s ∈ T, Differentiable ℝ (V s) := fun s hs z ↦ by
    have hψat : ContDiffAt ℝ 4 (Function.uncurry ψ) (s, z) :=
      hψ.contDiffAt (hopen.mem_nhds ⟨hs, mem_univ z⟩)
    exact ((hψat.differentiableAt (by norm_num)).comp z
      (differentiableAt_prodMk_right s z)).const_mul 2
  let R : ℝ → ℝ → ℝ := fun s z ↦
    timeDeriv q s z + V s z * spaceDeriv q s z - q s z ^ 2 + σ * u s z ^ 2 - ν * spaceDeriv2 q s z
  have hres : ∀ z, HasDerivAt (R t)
      (spaceDeriv (timeDeriv q) t z +
        (spaceDeriv V t z * spaceDeriv q t z + V t z * spaceDeriv2 q t z) -
        2 * q t z * spaceDeriv q t z + σ * (2 * u t z * spaceDeriv u t z) -
        ν * spaceDeriv (spaceDeriv2 q) t z) z :=
    fun z ↦ hasDerivAt_qResidual σ ν hT hu hqcd hVdiff ht z
  have hR_diff : Differentiable ℝ (R t) := fun z ↦ (hres z).differentiableAt
  have hRx_zero : ∀ z, deriv (R t) z = 0 := fun z ↦ by
    have hqAt : ContDiffAt ℝ 3 (Function.uncurry q) (t, z) :=
      hqcd.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ z⟩)
    have huAt : ContDiffAt ℝ 2 (Function.uncurry u) (t, z) :=
      hu.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ z⟩)
    have hu_sp : DifferentiableAt ℝ (u t) z :=
      (huAt.differentiableAt (by norm_num)).comp z (differentiableAt_prodMk_right t z)
    have hψ_sp : DifferentiableAt ℝ (ψ t) z :=
      ((hψ.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ z⟩)).differentiableAt (by norm_num)).comp z
        (differentiableAt_prodMk_right t z)
    have hVxe : spaceDeriv V t z = 2 * q t z :=
      (hψ_sp.hasDerivAt.const_mul 2).deriv
    obtain ⟨hswap1, hswap2, hswap3⟩ :=
      neg_spaceDeriv_eq_comm (hqAt.of_le (m := 2) (by norm_num))
    have hωfun : ∀ s ∈ T, ∀ w, ω s w = -spaceDeriv q s w := fun s hs w ↦
      (hsol s hs w).2.2.symm
    have hω_at : timeDeriv ω t z = timeDeriv (fun s w ↦ -spaceDeriv q s w) t z := by
      have hev : (fun s ↦ ω s z) =ᶠ[𝓝 t] fun s ↦ -spaceDeriv q s z := by
        filter_upwards [hT.mem_nhds ht] with s hs
        exact hωfun s hs z
      exact hev.deriv_eq
    have hωx_at : spaceDeriv ω t z = spaceDeriv (fun s w ↦ -spaceDeriv q s w) t z := by
      simp only [spaceDeriv_def]
      congr 1; funext w; exact hωfun t ht w
    have hωxx_at : spaceDeriv2 ω t z = spaceDeriv2 (fun s w ↦ -spaceDeriv q s w) t z := by
      simp only [spaceDeriv2_def]
      congr 1; funext w; congr 1; funext v; exact hωfun t ht v
    have hωz := (hsol t ht z).2.1
    have hsq : spaceDeriv (fun s w ↦ u s w ^ 2) t z = 2 * u t z * spaceDeriv u t z :=
      spaceDeriv_sq_eq hu_sp
    have hVeq : (2 : ℝ) * ψ t z = V t z := rfl
    rw [hω_at, hωx_at, hωxx_at, hswap1, hswap2, hswap3, hsq, hVeq] at hωz
    rw [(hres z).deriv, hVxe]
    linarith
  exact is_const_of_deriv_eq_zero hR_diff hRx_zero y 0

/-- **Whole-line velocity-gradient reduction (forward direction)**: Any smooth solution
`(u, \psi, \omega)` of the 1D Hou--Li model with `\psi(0, t) = 0`, bounded `\psi(t, \cdot)`, and
spatial decay of `u, q, q_t, q_x, q_{xx}` satisfies the whole-line `(u, q, V)` system for
`q = \psi_x` and `V = 2 \psi`. -/
theorem isQVelocityModel_of_isHouLiModel {σ ν : ℝ} {T : Set ℝ} (hT : IsOpen T)
    {u ψ ω : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (T ×ˢ univ))
    (hψ : ContDiffOn ℝ 4 (Function.uncurry ψ) (T ×ˢ univ))
    (hsol : IsHouLiModel σ ν T u ψ ω)
    (hnorm : ∀ t ∈ T, ψ t 0 = 0)
    (hψbdd : ∀ t ∈ T, ∃ B, ∀ x, |ψ t x| ≤ B)
    (hdecU : ∀ t ∈ T, Tendsto (u t) (cobounded ℝ) (𝓝 0))
    (hdecQ : ∀ t ∈ T, Tendsto (spaceDeriv ψ t) (cobounded ℝ) (𝓝 0))
    (hdecQt : ∀ t ∈ T, Tendsto (timeDeriv (spaceDeriv ψ) t) (cobounded ℝ) (𝓝 0))
    (hdecQx : ∀ t ∈ T, Tendsto (spaceDeriv2 ψ t) (cobounded ℝ) (𝓝 0))
    (hdecQxx : ∀ t ∈ T, Tendsto (spaceDeriv (spaceDeriv2 ψ) t) (cobounded ℝ) (𝓝 0)) :
    IsQVelocityModel σ ν T u (spaceDeriv ψ) (fun s y ↦ 2 * ψ s y) := by
  let q := spaceDeriv ψ
  let V : ℝ → ℝ → ℝ := fun s y ↦ 2 * ψ s y
  have hopen : IsOpen (T ×ˢ (univ : Set ℝ)) := hT.prod isOpen_univ
  have hVx : ∀ t ∈ T, ∀ x, spaceDeriv V t x = 2 * q t x := fun t ht x ↦ by
    have hψ_sp : DifferentiableAt ℝ (ψ t) x :=
      ((hψ.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ x⟩)).differentiableAt (by norm_num)).comp x
        (differentiableAt_prodMk_right t x)
    exact (hψ_sp.hasDerivAt.const_mul 2).deriv
  refine ⟨fun t ht x ↦ ?_, fun t ht ↦ by simp [hnorm t ht]⟩
  obtain ⟨huEq, -, -⟩ := hsol t ht x
  refine ⟨huEq, ?_, hVx t ht x⟩
  let R : ℝ → ℝ → ℝ := fun s y ↦
    timeDeriv q s y + V s y * spaceDeriv q s y - q s y ^ 2 + σ * u s y ^ 2 - ν * spaceDeriv2 q s y
  have hR_const : ∀ y, R t y = R t x := fun y ↦ by
    have hy0 := residual_spaceDeriv_eq_zero hT hu hψ hsol t ht y
    have hx0 := residual_spaceDeriv_eq_zero hT hu hψ hsol t ht x
    exact hy0.trans hx0.symm
  have hR_tendsto : Tendsto (fun y ↦ R t y) atTop (𝓝 0) := by
    have hle : (atTop : Filter ℝ) ≤ cobounded ℝ := IsOrderBornology.atTop_le_cobounded
    obtain ⟨B, hB⟩ := hψbdd t ht
    have hVqx : Tendsto (fun y ↦ V t y * spaceDeriv q t y) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_)
        (by simpa using (((hdecQx t ht).mono_left hle).norm.const_mul (2 * B)))
      have hVy : |V t y| ≤ 2 * B := by
        simp only [V, abs_mul, Nat.abs_ofNat]
        linarith [hB y]
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right hVy (abs_nonneg _)
    have ht1 := (hdecQt t ht).mono_left hle
    have hq0 := ((hdecQ t ht).mono_left hle).pow 2
    have hu0 := (((hdecU t ht).mono_left hle).pow 2).const_mul σ
    have hqxx0 := ((hdecQxx t ht).mono_left hle).const_mul ν
    have hlim : Tendsto (fun y ↦ R t y) atTop (𝓝 (0 + 0 - 0 ^ 2 + σ * 0 ^ 2 - ν * 0)) :=
      (((ht1.add hVqx).sub hq0).add hu0).sub hqxx0
    simpa using hlim
  have hconst_lim : Tendsto (fun _ : ℝ ↦ R t x) atTop (𝓝 (R t x)) := tendsto_const_nhds
  have hRx0 : R t x = 0 :=
    (tendsto_nhds_unique (hR_tendsto.congr hR_const) hconst_lim).symm
  dsimp only [R] at hRx0
  linarith

/-- **Whole-line velocity-gradient reduction (converse direction)**: Any smooth solution
`(u, q, V)` of the whole-line `(u, q, V)` system produces a solution `(u, \psi, \omega)` of the
1D Hou--Li model via `\psi = V / 2` and `\omega = -q_x`. -/
theorem isHouLiModel_of_isQVelocityModel {σ ν : ℝ} {T : Set ℝ} (hT : IsOpen T)
    {u q V : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (T ×ˢ univ))
    (hq : ContDiffOn ℝ 3 (Function.uncurry q) (T ×ˢ univ))
    (hV : ContDiffOn ℝ 3 (Function.uncurry V) (T ×ˢ univ))
    (hsol : IsQVelocityModel σ ν T u q V) :
    IsHouLiModel σ ν T u (fun s y ↦ V s y / 2) (fun s y ↦ -spaceDeriv q s y) := by
  have hopen : IsOpen (T ×ˢ (univ : Set ℝ)) := hT.prod isOpen_univ
  have hVdiff : ∀ t ∈ T, Differentiable ℝ (V t) := fun t ht x ↦
    ((hV.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ x⟩)).differentiableAt (by norm_num)).comp x
      (differentiableAt_prodMk_right t x)
  intro t ht x
  obtain ⟨huEq, -, hVx⟩ := hsol.1 t ht x
  have hψx : spaceDeriv (fun s y ↦ V s y / 2) t x = q t x := by
    have h := ((hVdiff t ht x).hasDerivAt.div_const 2).deriv
    rw [spaceDeriv_def] at hVx ⊢
    change deriv (fun y ↦ V t y / 2) x = q t x
    rw [h, hVx]
    ring
  have hψxx : spaceDeriv2 (fun s y ↦ V s y / 2) t x = spaceDeriv q t x := by
    rw [spaceDeriv2_def]
    have hfn : (fun y ↦ deriv (fun z ↦ V t z / 2) y) = q t := funext fun y ↦ by
      have h := ((hVdiff t ht y).hasDerivAt.div_const 2).deriv
      have hVy := (hsol.1 t ht y).2.2
      rw [spaceDeriv_def] at hVy
      rw [h, hVy]
      ring
    rw [hfn, spaceDeriv_def]
  have hqAt : ContDiffAt ℝ 3 (Function.uncurry q) (t, x) :=
    hq.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ x⟩)
  have huAt : ContDiffAt ℝ 2 (Function.uncurry u) (t, x) :=
    hu.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ x⟩)
  have hu_sp : DifferentiableAt ℝ (u t) x :=
    (huAt.differentiableAt (by norm_num)).comp x (differentiableAt_prodMk_right t x)
  have hres := hasDerivAt_qResidual σ ν hT hu hq hVdiff ht x
  have h_const : (fun y ↦ timeDeriv q t y + V t y * spaceDeriv q t y - q t y ^ 2 +
      σ * u t y ^ 2 - ν * spaceDeriv2 q t y) = fun _ ↦ 0 := funext fun y ↦ by
    linarith [(hsol.1 t ht y).2.1]
  have h_deriv_zero :
      spaceDeriv (timeDeriv q) t x +
        (spaceDeriv V t x * spaceDeriv q t x + V t x * spaceDeriv2 q t x) -
        2 * q t x * spaceDeriv q t x + σ * (2 * u t x * spaceDeriv u t x) -
        ν * spaceDeriv (spaceDeriv2 q) t x = 0 := by
    have hd0 := hres.deriv
    rw [h_const, deriv_const x (0 : ℝ)] at hd0
    exact hd0.symm
  obtain ⟨hswap1, hswap2, hswap3⟩ :=
    neg_spaceDeriv_eq_comm (hqAt.of_le (m := 2) (by norm_num))
  refine ⟨?_, ?_, by rw [hψxx]⟩
  · rw [hψx]
    linear_combination huEq
  · have hsq : spaceDeriv (fun s z ↦ u s z ^ 2) t x = 2 * u t x * spaceDeriv u t x :=
      spaceDeriv_sq_eq hu_sp
    have h2ψ : 2 * (V t x / 2) = V t x := by ring
    rw [hswap1, hswap2, hswap3, hsq, h2ψ]
    rw [hVx] at h_deriv_zero
    linarith

end WholeLineProp

section PeriodicProp

private lemma periodic_deriv {f : ℝ → ℝ} {L : ℝ} (h : Function.Periodic f L) :
    Function.Periodic (deriv f) L := fun x ↦ by
  have heq : (fun y ↦ f (y + L)) = f := funext h
  rw [← deriv_comp_add_const f L x, heq]

/-- **Periodic zero-mean property**: If `\psi(t, \cdot)` is `C^1` and `L`-periodic, then
`\int_0^L \psi_x(t, x)\,dx = 0`. -/
theorem integral_spaceDeriv_eq_zero_of_periodic {L : ℝ} {ψ : ℝ → ℝ → ℝ}
    (hper : ∀ t, Function.Periodic (ψ t) L) (hψ : ∀ t, ContDiff ℝ 1 (ψ t)) (t : ℝ) :
    ∫ x in (0 : ℝ)..L, spaceDeriv ψ t x = 0 := by
  have hderiv : ∀ x ∈ uIcc 0 L, HasDerivAt (ψ t) (spaceDeriv ψ t x) x := fun x _ ↦
    ((hψ t).differentiable one_ne_zero x).hasDerivAt
  have hcont : Continuous (spaceDeriv ψ t) :=
    (contDiff_deriv_of_succ (n := 0) (by simpa using hψ t)).continuous
  have hint : IntervalIntegrable (spaceDeriv ψ t) volume 0 L :=
    hcont.intervalIntegrable 0 L
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simpa using sub_eq_zero.mpr (hper t 0)

/-- **Periodic integrated `q`-equation**: For a smooth solution `(u, \psi, \omega)` of the 1D
Hou--Li model on a periodic interval of length `L > 0` with `L`-periodic `\psi`, the integrated
`q`-equation carries the spatial zero mode
`C(t) = \sigma \langle u^2 \rangle - 3 \langle q^2 \rangle`. -/
theorem isPeriodicQModel_of_isHouLiModel {σ ν L : ℝ} (hL : 0 < L) {T : Set ℝ} (hT : IsOpen T)
    {u ψ ω : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (T ×ˢ univ))
    (hψ : ContDiffOn ℝ 4 (Function.uncurry ψ) (T ×ˢ univ))
    (hper : ∀ t ∈ T, Function.Periodic (ψ t) L)
    (hsol : IsHouLiModel σ ν T u ψ ω) :
    IsPeriodicQModel σ ν L T u (spaceDeriv ψ) (fun s y ↦ 2 * ψ s y) := by
  let q := spaceDeriv ψ
  let V : ℝ → ℝ → ℝ := fun s y ↦ 2 * ψ s y
  have hopen : IsOpen (T ×ˢ (univ : Set ℝ)) := hT.prod isOpen_univ
  have hqcd : ContDiffOn ℝ 3 (Function.uncurry q) (T ×ˢ univ) :=
    contDiffOn_spaceDeriv_three hT hψ
  have hVdiff : ∀ t ∈ T, Differentiable ℝ (V t) := fun t ht x ↦
    (((hψ.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ x⟩)).differentiableAt
      (by norm_num)).comp x (differentiableAt_prodMk_right t x)).const_mul 2
  have hVx : ∀ t ∈ T, ∀ x, spaceDeriv V t x = 2 * q t x := fun t ht x ↦ by
    have hψ_sp : DifferentiableAt ℝ (ψ t) x :=
      ((hψ.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ x⟩)).differentiableAt (by norm_num)).comp x
        (differentiableAt_prodMk_right t x)
    exact (hψ_sp.hasDerivAt.const_mul 2).deriv
  intro t ht x
  obtain ⟨huEq, -, -⟩ := hsol t ht x
  refine ⟨huEq, ?_, hVx t ht x⟩
  let R : ℝ → ℝ → ℝ := fun s y ↦
    timeDeriv q s y + V s y * spaceDeriv q s y - q s y ^ 2 + σ * u s y ^ 2 - ν * spaceDeriv2 q s y
  have hR_const : ∀ y, R t y = R t x := fun y ↦ by
    have hy0 := residual_spaceDeriv_eq_zero hT hu hψ hsol t ht y
    have hx0 := residual_spaceDeriv_eq_zero hT hu hψ hsol t ht x
    exact hy0.trans hx0.symm
  have hψt_diff : ∀ y, HasDerivAt (timeDeriv ψ t) (timeDeriv q t y) y := fun y ↦ by
    have hψAt : ContDiffAt ℝ 2 (Function.uncurry ψ) (t, y) :=
      (hψ.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ y⟩)).of_le (m := 2) (by norm_num)
    have hqt : timeDeriv q t y = spaceDeriv (timeDeriv ψ) t y :=
      timeDeriv_spaceDeriv_eq_spaceDeriv_timeDeriv hψAt
    have hψ3 : ContDiffOn ℝ 3 (Function.uncurry ψ) (T ×ˢ univ) :=
      hψ.of_le (by norm_num)
    have hdiff : DifferentiableAt ℝ (timeDeriv ψ t) y :=
      ((contDiffAt_timeDeriv_of_contDiffOn hT hψ3 ht y).differentiableAt (by norm_num)).comp y
        (differentiableAt_prodMk_right t y)
    rw [hqt]
    exact hdiff.hasDerivAt
  have hψ_contDiff_slice : ContDiff ℝ 3 (ψ t) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    exact ((hψ.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ y⟩)).of_le (m := 3) (by norm_num)).comp y
      (contDiffAt_prodMk_right t y)
  have hq_contDiff_slice : ContDiff ℝ 2 (q t) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    exact ((hqcd.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ y⟩)).of_le (m := 2) (by norm_num)).comp y
      (contDiffAt_prodMk_right t y)
  have hu_contDiff_slice : ContDiff ℝ 2 (u t) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    exact (hu.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ y⟩)).comp y (contDiffAt_prodMk_right t y)
  have hqx_cont : Continuous (spaceDeriv q t) :=
    (contDiff_deriv_of_succ (n := 1) hq_contDiff_slice).continuous
  have hqxx_cont : Continuous (spaceDeriv2 q t) :=
    (contDiff_deriv_of_succ (n := 0) (contDiff_deriv_of_succ (n := 1) hq_contDiff_slice)).continuous
  have hqt_cont : Continuous (timeDeriv q t) :=
    continuous_iff_continuousAt.mpr fun y ↦
      ((contDiffAt_timeDeriv_of_contDiffOn hT hqcd ht y).continuousAt).comp
        ((contDiffAt_prodMk_right (n := 0) t y).continuousAt)
  have hint_qt : IntervalIntegrable (timeDeriv q t) volume 0 L := hqt_cont.intervalIntegrable 0 L
  have hI_qt : ∫ y in (0 : ℝ)..L, timeDeriv q t y = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hψt_diff y) hint_qt]
    have hper_t : timeDeriv ψ t L = timeDeriv ψ t 0 := by
      have hev : (fun s ↦ ψ s L) =ᶠ[𝓝 t] fun s ↦ ψ s 0 := by
        filter_upwards [hT.mem_nhds ht] with s hs
        simpa using hper s hs 0
      exact hev.deriv_eq
    rw [hper_t, sub_self]
  have hq_per : Function.Periodic (q t) L := periodic_deriv (hper t ht)
  have hqx_per : Function.Periodic (spaceDeriv q t) L := periodic_deriv hq_per
  have hV_per : Function.Periodic (V t) L := fun y ↦ by simp [V, hper t ht y]
  have hint_Vqx : IntervalIntegrable (fun y ↦ V t y * spaceDeriv q t y) volume 0 L :=
    ((hψ_contDiff_slice.continuous.const_mul 2).mul hqx_cont).intervalIntegrable 0 L
  have hI_Vqx : (∫ y in (0 : ℝ)..L, V t y * spaceDeriv q t y) =
      -2 * (∫ y in (0 : ℝ)..L, q t y ^ 2) := by
    have hV_deriv_cont : Continuous (deriv (V t)) := by
      have hV_eq : deriv (V t) = fun y ↦ 2 * q t y := funext fun y ↦ by
        rw [← spaceDeriv_def, hVx t ht y]
      rw [hV_eq]
      exact hq_contDiff_slice.continuous.const_mul 2
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun y _ ↦ (hVdiff t ht y).hasDerivAt)
      (fun y _ ↦ ((hq_contDiff_slice.differentiable (by norm_num) y)).hasDerivAt)
      (hV_deriv_cont.intervalIntegrable 0 L)
      (hqx_cont.intervalIntegrable 0 L)
    have hbd : V t L * q t L - V t 0 * q t 0 = 0 := by
      rw [show V t L = V t 0 by simpa using hV_per 0, show q t L = q t 0 by simpa using hq_per 0,
        sub_self]
    have h2q : (∫ y in (0 : ℝ)..L, deriv (V t) y * q t y) =
        2 * (∫ y in (0 : ℝ)..L, q t y ^ 2) := by
      calc (∫ y in (0 : ℝ)..L, deriv (V t) y * q t y)
          = ∫ y in (0 : ℝ)..L, 2 * q t y ^ 2 := by
            refine intervalIntegral.integral_congr fun y _ ↦ ?_
            have hv := hVx t ht y
            rw [spaceDeriv_def] at hv
            rw [hv]; ring
        _ = 2 * (∫ y in (0 : ℝ)..L, q t y ^ 2) := intervalIntegral.integral_const_mul _ _
    change (∫ y in (0 : ℝ)..L, V t y * deriv (q t) y) = _
    rw [hibp, hbd, zero_sub, h2q]
    ring
  have hI_qxx : ∫ y in (0 : ℝ)..L, spaceDeriv2 q t y = 0 := by
    have hderiv : ∀ y ∈ uIcc 0 L, HasDerivAt (spaceDeriv q t) (spaceDeriv2 q t y) y :=
      fun y _ ↦ (((contDiff_deriv_of_succ (n := 1) hq_contDiff_slice).differentiable
        one_ne_zero y)).hasDerivAt
    have hint_qxx : IntervalIntegrable (spaceDeriv2 q t) volume 0 L :=
      hqxx_cont.intervalIntegrable 0 L
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_qxx]
    simpa [spaceDeriv_def] using sub_eq_zero.mpr (hqx_per 0)
  have hint_q2 : IntervalIntegrable (fun y ↦ q t y ^ 2) volume 0 L :=
    (hq_contDiff_slice.continuous.pow 2).intervalIntegrable 0 L
  have hint_u2 : IntervalIntegrable (fun y ↦ σ * u t y ^ 2) volume 0 L :=
    ((hu_contDiff_slice.continuous.pow 2).const_mul σ).intervalIntegrable 0 L
  have hint_qxx : IntervalIntegrable (fun y ↦ ν * spaceDeriv2 q t y) volume 0 L :=
    (hqxx_cont.const_mul ν).intervalIntegrable 0 L
  have h_sum_int : (∫ y in (0 : ℝ)..L, R t y) = L * R t x := by
    rw [intervalIntegral.integral_congr fun y _ ↦ hR_const y, intervalIntegral.integral_const]
    simp [smul_eq_mul]
  have h_lhs_int : (∫ y in (0 : ℝ)..L, R t y) =
      σ * (∫ y in (0 : ℝ)..L, u t y ^ 2) - 3 * (∫ y in (0 : ℝ)..L, q t y ^ 2) := by
    have hR_eq : (∫ y in (0 : ℝ)..L, R t y) =
        ((∫ y in (0 : ℝ)..L, timeDeriv q t y) +
          (∫ y in (0 : ℝ)..L, V t y * spaceDeriv q t y) -
          (∫ y in (0 : ℝ)..L, q t y ^ 2)) +
          (∫ y in (0 : ℝ)..L, σ * u t y ^ 2) -
          (∫ y in (0 : ℝ)..L, ν * spaceDeriv2 q t y) := by
      rw [← intervalIntegral.integral_add hint_qt hint_Vqx,
        ← intervalIntegral.integral_sub (hint_qt.add hint_Vqx) hint_q2,
        ← intervalIntegral.integral_add ((hint_qt.add hint_Vqx).sub hint_q2) hint_u2,
        ← intervalIntegral.integral_sub (((hint_qt.add hint_Vqx).sub hint_q2).add hint_u2)
          hint_qxx]
    have hu2int : (∫ y in (0 : ℝ)..L, σ * u t y ^ 2) = σ * (∫ y in (0 : ℝ)..L, u t y ^ 2) :=
      intervalIntegral.integral_const_mul _ _
    have hqxxint : (∫ y in (0 : ℝ)..L, ν * spaceDeriv2 q t y) =
        ν * (∫ y in (0 : ℝ)..L, spaceDeriv2 q t y) :=
      intervalIntegral.integral_const_mul _ _
    rw [hR_eq, hI_qt, hI_Vqx, hu2int, hqxxint, hI_qxx]
    ring
  have hC : R t x = periodicZeroMode σ L u q t := by
    have hL0 : L ≠ 0 := hL.ne'
    have heq : L * R t x =
        σ * (∫ y in (0 : ℝ)..L, u t y ^ 2) - 3 * (∫ y in (0 : ℝ)..L, q t y ^ 2) :=
      h_sum_int.symm.trans h_lhs_int
    rw [periodicZeroMode]
    calc R t x = (L * R t x) / L := by field_simp [hL0]
      _ = (σ * (∫ y in (0 : ℝ)..L, u t y ^ 2) - 3 * (∫ y in (0 : ℝ)..L, q t y ^ 2)) / L := by
          rw [heq]
      _ = σ * ((1 / L) * (∫ x in (0 : ℝ)..L, u t x ^ 2)) -
            3 * ((1 / L) * (∫ x in (0 : ℝ)..L, q t x ^ 2)) := by
          field_simp [hL0]
  dsimp only [R] at hC
  linarith

end PeriodicProp

section Factorization

private lemma complexOfQU_timeDeriv {c : ℝ} {q u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hq : DifferentiableAt ℝ (fun s ↦ q s x) t)
    (hu : DifferentiableAt ℝ (fun s ↦ u s x) t) :
    timeDeriv (complexOfQU c q u) t x =
      Complex.ofReal (timeDeriv q t x) +
        Complex.I * (c : ℂ) * Complex.ofReal (timeDeriv u t x) := by
  have hq' := hq.hasDerivAt.ofReal_comp
  have hu' := (hu.hasDerivAt.ofReal_comp).const_mul (Complex.I * (c : ℂ))
  have had : HasDerivAt (fun s ↦ complexOfQU c q u s x)
      (Complex.ofReal (timeDeriv q t x) +
        Complex.I * (c : ℂ) * Complex.ofReal (timeDeriv u t x)) t := by
    convert hq'.fun_add hu' using 1
    · ext s; simp [complexOfQU, mul_assoc]
    · simp [timeDeriv_def, mul_assoc]
  exact had.deriv

private lemma complexOfQU_spaceDeriv {c : ℝ} {q u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hq : DifferentiableAt ℝ (q t) x) (hu : DifferentiableAt ℝ (u t) x) :
    spaceDeriv (complexOfQU c q u) t x =
      Complex.ofReal (spaceDeriv q t x) +
        Complex.I * (c : ℂ) * Complex.ofReal (spaceDeriv u t x) := by
  have hq' := hq.hasDerivAt.ofReal_comp
  have hu' := (hu.hasDerivAt.ofReal_comp).const_mul (Complex.I * (c : ℂ))
  have had : HasDerivAt (complexOfQU c q u t)
      (Complex.ofReal (spaceDeriv q t x) +
        Complex.I * (c : ℂ) * Complex.ofReal (spaceDeriv u t x)) x := by
    convert hq'.fun_add hu' using 1
    · ext y; simp [complexOfQU, mul_assoc]
    · simp [spaceDeriv_def, mul_assoc]
  exact had.deriv

private lemma complexOfQU_spaceDeriv2 {c : ℝ} {q u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hq : ContDiffAt ℝ 2 (q t) x) (hu : ContDiffAt ℝ 2 (u t) x) :
    spaceDeriv2 (complexOfQU c q u) t x =
      Complex.ofReal (spaceDeriv2 q t x) +
        Complex.I * (c : ℂ) * Complex.ofReal (spaceDeriv2 u t x) := by
  have hne2 : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞) := by simp
  have h1 : deriv (complexOfQU c q u t) =ᶠ[𝓝 x] fun y ↦
      Complex.ofReal (deriv (q t) y) + Complex.I * (c : ℂ) * Complex.ofReal (deriv (u t) y) := by
    filter_upwards [(hq.eventually hne2).and (hu.eventually hne2)] with y ⟨hyq, hyu⟩
    exact complexOfQU_spaceDeriv (hyq.differentiableAt (by norm_num))
      (hyu.differentiableAt (by norm_num))
  have hqd : DifferentiableAt ℝ (deriv (q t)) x :=
    ((hq.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      one_ne_zero
  have hud : DifferentiableAt ℝ (deriv (u t)) x :=
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      one_ne_zero
  have had : HasDerivAt (fun y ↦ Complex.ofReal (deriv (q t) y) +
      Complex.I * (c : ℂ) * Complex.ofReal (deriv (u t) y))
      (Complex.ofReal (spaceDeriv2 q t x) +
        Complex.I * (c : ℂ) * Complex.ofReal (spaceDeriv2 u t x)) x := by
    convert (hqd.hasDerivAt.ofReal_comp).fun_add
      ((hud.hasDerivAt.ofReal_comp).const_mul (Complex.I * (c : ℂ))) using 1
    simp [spaceDeriv2_def]
  rw [spaceDeriv2_def, h1.deriv_eq, had.deriv]

private lemma timeDeriv_linear_comb (a b : ℝ) {f g : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : DifferentiableAt ℝ (fun s ↦ f s x) t)
    (hg : DifferentiableAt ℝ (fun s ↦ g s x) t) :
    timeDeriv (fun s y ↦ a * f s y + b * g s y) t x =
      a * timeDeriv f t x + b * timeDeriv g t x := by
  have hd : HasDerivAt (fun s ↦ a * f s x + b * g s x)
      (a * timeDeriv f t x + b * timeDeriv g t x) t :=
    (hf.hasDerivAt.const_mul a).fun_add (hg.hasDerivAt.const_mul b)
  exact hd.deriv

private lemma spaceDeriv_linear_comb (a b : ℝ) {f g : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : DifferentiableAt ℝ (f t) x) (hg : DifferentiableAt ℝ (g t) x) :
    spaceDeriv (fun s y ↦ a * f s y + b * g s y) t x =
      a * spaceDeriv f t x + b * spaceDeriv g t x := by
  have hd : HasDerivAt (fun y ↦ a * f t y + b * g t y)
      (a * spaceDeriv f t x + b * spaceDeriv g t x) x :=
    (hf.hasDerivAt.const_mul a).fun_add (hg.hasDerivAt.const_mul b)
  exact hd.deriv

private lemma spaceDeriv2_linear_comb (a b : ℝ) {f g : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : ContDiffAt ℝ 2 (f t) x) (hg : ContDiffAt ℝ 2 (g t) x) :
    spaceDeriv2 (fun s y ↦ a * f s y + b * g s y) t x =
      a * spaceDeriv2 f t x + b * spaceDeriv2 g t x := by
  have hf' : ContDiffAt ℝ 2 (fun y ↦ a • f t y) x :=
    (contDiffAt_const (c := a)).smul hf
  have hg' : ContDiffAt ℝ 2 (fun y ↦ b • g t y) x :=
    (contDiffAt_const (c := b)).smul hg
  change spaceDeriv2 (fun s y ↦ a • f s y + b • g s y) t x = _
  rw [spaceDeriv2_add hf' hg', spaceDeriv2_const_smul, spaceDeriv2_const_smul]
  simp [smul_eq_mul]

/-- **Complex Riccati--diffusion factorization (positive sign `\sigma = c^2`)**: When
`\sigma = c^2`, the complex combination `Z = q + i c u` turns the whole-line `(u, q, V)` system
into `Z_t + V Z_x = Z^2 + \nu Z_{xx}` with `V_x = 2 \mathrm{Re}\,Z`. -/
theorem isComplexRiccatiModel_of_isQVelocityModel {c ν : ℝ} {T : Set ℝ} {u q V : ℝ → ℝ → ℝ}
    (hsol : IsQVelocityModel (c ^ 2) ν T u q V)
    (hu_t : ∀ t ∈ T, ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hq_t : ∀ t ∈ T, ∀ x, DifferentiableAt ℝ (fun s ↦ q s x) t)
    (hu_x : ∀ t ∈ T, ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hq_x : ∀ t ∈ T, ∀ x, ContDiffAt ℝ 2 (q t) x) :
    IsComplexRiccatiModel ν T (complexOfQU c q u) V := by
  refine ⟨fun t ht x ↦ ?_, hsol.2⟩
  obtain ⟨huEq, hqEq, hVx⟩ := hsol.1 t ht x
  have hu1 : DifferentiableAt ℝ (u t) x := (hu_x t ht x).differentiableAt (by norm_num)
  have hq1 : DifferentiableAt ℝ (q t) x := (hq_x t ht x).differentiableAt (by norm_num)
  rw [complexOfQU_timeDeriv (hq_t t ht x) (hu_t t ht x), complexOfQU_spaceDeriv hq1 hu1,
    complexOfQU_spaceDeriv2 (hq_x t ht x) (hu_x t ht x), complexOfQU_apply]
  refine ⟨?_, ?_⟩
  · have hqC : ((timeDeriv q t x + V t x * spaceDeriv q t x : ℝ) : ℂ) =
        ((q t x ^ 2 - c ^ 2 * u t x ^ 2 + ν * spaceDeriv2 q t x : ℝ) : ℂ) :=
      congrArg Complex.ofReal hqEq
    have huC : ((timeDeriv u t x + V t x * spaceDeriv u t x : ℝ) : ℂ) =
        ((2 * q t x * u t x + ν * spaceDeriv2 u t x : ℝ) : ℂ) :=
      congrArg Complex.ofReal huEq
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat] at hqC huC ⊢
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination hqC + (Complex.I * (c : ℂ)) * huC - ((u t x : ℂ) * (c : ℂ)) ^ 2 * hI2
  · simp [hVx]

/-- **Two-channel real Riccati--diffusion factorization (negative sign `\sigma = -c^2`)**: When
`\sigma = -c^2`, the two real channels `a_\pm = q \pm c u` decouple the whole-line `(u, q, V)`
system into two real Riccati--diffusion equations coupled via `V_x = a_+ + a_-`. -/
theorem isTwoChannelModel_of_isQVelocityModel {c ν : ℝ} {T : Set ℝ} {u q V : ℝ → ℝ → ℝ}
    (hsol : IsQVelocityModel (-(c ^ 2)) ν T u q V)
    (hu_t : ∀ t ∈ T, ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hq_t : ∀ t ∈ T, ∀ x, DifferentiableAt ℝ (fun s ↦ q s x) t)
    (hu_x : ∀ t ∈ T, ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hq_x : ∀ t ∈ T, ∀ x, ContDiffAt ℝ 2 (q t) x) :
    IsTwoChannelModel ν T (posChannelOfQU c q u) (negChannelOfQU c q u) V := by
  refine ⟨fun t ht x ↦ ?_, hsol.2⟩
  obtain ⟨huEq, hqEq, hVx⟩ := hsol.1 t ht x
  have hu1 : DifferentiableAt ℝ (u t) x := (hu_x t ht x).differentiableAt (by norm_num)
  have hq1 : DifferentiableAt ℝ (q t) x := (hq_x t ht x).differentiableAt (by norm_num)
  have hpos_eq : posChannelOfQU c q u = fun s y ↦ 1 * q s y + c * u s y := by
    ext s y; simp [posChannelOfQU]
  have hneg_eq : negChannelOfQU c q u = fun s y ↦ 1 * q s y + (-c) * u s y := by
    ext s y; simp [negChannelOfQU]; ring
  rw [hpos_eq, hneg_eq]
  rw [timeDeriv_linear_comb 1 c (hq_t t ht x) (hu_t t ht x),
    spaceDeriv_linear_comb 1 c hq1 hu1,
    spaceDeriv2_linear_comb 1 c (hq_x t ht x) (hu_x t ht x),
    timeDeriv_linear_comb 1 (-c) (hq_t t ht x) (hu_t t ht x),
    spaceDeriv_linear_comb 1 (-c) hq1 hu1,
    spaceDeriv2_linear_comb 1 (-c) (hq_x t ht x) (hu_x t ht x)]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination hqEq + c * huEq
  · linear_combination hqEq - c * huEq
  · rw [hVx]; ring

/-- **Channel recovery**: For `c ≠ 0`, any regular solution `(a_+, a_-, V)` of the two-channel
system recovers a solution `(u, q, V)` of the whole-line `(u, q, V)` system with `\sigma = -c^2`
via `q = (a_+ + a_-) / 2` and `u = (a_+ - a_-) / (2 c)`. -/
theorem isQVelocityModel_of_isTwoChannelModel {c ν : ℝ} (hc : c ≠ 0) {T : Set ℝ}
    {aPos aNeg V : ℝ → ℝ → ℝ}
    (hsol : IsTwoChannelModel ν T aPos aNeg V)
    (hp_t : ∀ t ∈ T, ∀ x, DifferentiableAt ℝ (fun s ↦ aPos s x) t)
    (hn_t : ∀ t ∈ T, ∀ x, DifferentiableAt ℝ (fun s ↦ aNeg s x) t)
    (hp_x : ∀ t ∈ T, ∀ x, ContDiffAt ℝ 2 (aPos t) x)
    (hn_x : ∀ t ∈ T, ∀ x, ContDiffAt ℝ 2 (aNeg t) x) :
    IsQVelocityModel (-(c ^ 2)) ν T (uOfChannels c aPos aNeg) (qOfChannels aPos aNeg) V := by
  refine ⟨fun t ht x ↦ ?_, hsol.2⟩
  obtain ⟨hpEq, hnEq, hVx⟩ := hsol.1 t ht x
  have hp1 : DifferentiableAt ℝ (aPos t) x := (hp_x t ht x).differentiableAt (by norm_num)
  have hn1 : DifferentiableAt ℝ (aNeg t) x := (hn_x t ht x).differentiableAt (by norm_num)
  have hq_eq : qOfChannels aPos aNeg = fun s y ↦ (1 / 2) * aPos s y + (1 / 2) * aNeg s y := by
    ext s y; simp [qOfChannels]; ring
  have hu_eq : uOfChannels c aPos aNeg =
      fun s y ↦ (2 * c)⁻¹ * aPos s y + (-(2 * c)⁻¹) * aNeg s y := by
    ext s y; simp [uOfChannels]; ring
  rw [isQVelocityModelAt_iff, hq_eq, hu_eq]
  rw [timeDeriv_linear_comb (2 * c)⁻¹ (-(2 * c)⁻¹) (hp_t t ht x) (hn_t t ht x),
    spaceDeriv_linear_comb (2 * c)⁻¹ (-(2 * c)⁻¹) hp1 hn1,
    spaceDeriv2_linear_comb (2 * c)⁻¹ (-(2 * c)⁻¹) (hp_x t ht x) (hn_x t ht x),
    timeDeriv_linear_comb (1 / 2) (1 / 2) (hp_t t ht x) (hn_t t ht x),
    spaceDeriv_linear_comb (1 / 2) (1 / 2) hp1 hn1,
    spaceDeriv2_linear_comb (1 / 2) (1 / 2) (hp_x t ht x) (hn_x t ht x)]
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hc]
    linarith
  · field_simp [hc]
    linarith
  · rw [hVx]; ring

/-- **Full Hou--Li recovery from two real channels**: For `c ≠ 0` and smooth two-channel solutions
`(a_+, a_-, V)`, setting `q = (a_+ + a_-)/2`, `u = (a_+ - a_-)/(2c)`, `\psi = V/2`, and
`\omega = -q_x` produces a solution `(u, \psi, \omega)` of the 1D Hou--Li model with
`\sigma = -c^2`. -/
theorem isHouLiModel_of_isTwoChannelModel {c ν : ℝ} (hc : c ≠ 0) {T : Set ℝ} (hT : IsOpen T)
    {aPos aNeg V : ℝ → ℝ → ℝ}
    (hp : ContDiffOn ℝ 3 (Function.uncurry aPos) (T ×ˢ univ))
    (hn : ContDiffOn ℝ 3 (Function.uncurry aNeg) (T ×ˢ univ))
    (hV : ContDiffOn ℝ 3 (Function.uncurry V) (T ×ˢ univ))
    (hsol : IsTwoChannelModel ν T aPos aNeg V) :
    IsHouLiModel (-(c ^ 2)) ν T (uOfChannels c aPos aNeg) (fun s y ↦ V s y / 2)
      (fun s y ↦ -spaceDeriv (qOfChannels aPos aNeg) s y) := by
  have hopen : IsOpen (T ×ˢ (univ : Set ℝ)) := hT.prod isOpen_univ
  have hp_at : ∀ t ∈ T, ∀ x, ContDiffAt ℝ 3 (Function.uncurry aPos) (t, x) := fun t ht x ↦
    hp.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ x⟩)
  have hn_at : ∀ t ∈ T, ∀ x, ContDiffAt ℝ 3 (Function.uncurry aNeg) (t, x) := fun t ht x ↦
    hn.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ x⟩)
  have hqcd : ContDiffOn ℝ 3 (Function.uncurry (qOfChannels aPos aNeg)) (T ×ˢ univ) := by
    change ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ (aPos p.1 p.2 + aNeg p.1 p.2) / 2) (T ×ˢ univ)
    exact (hp.add hn).div_const 2
  have hucd : ContDiffOn ℝ 2 (Function.uncurry (uOfChannels c aPos aNeg)) (T ×ˢ univ) := by
    change ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ (aPos p.1 p.2 - aNeg p.1 p.2) / (2 * c)) (T ×ˢ univ)
    exact ((hp.sub hn).div_const (2 * c)).of_le (by norm_num)
  have hqv := isQVelocityModel_of_isTwoChannelModel hc hsol
    (fun t ht x ↦ by
      simpa [Function.comp_def] using
        ((hp_at t ht x).differentiableAt (by norm_num)).comp t
          (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).differentiableAt)
    (fun t ht x ↦ by
      simpa [Function.comp_def] using
        ((hn_at t ht x).differentiableAt (by norm_num)).comp t
          (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).differentiableAt)
    (fun t ht x ↦ ((hp_at t ht x).of_le (m := 2) (by norm_num)).comp x
      (contDiffAt_prodMk_right t x))
    (fun t ht x ↦ ((hn_at t ht x).of_le (m := 2) (by norm_num)).comp x
      (contDiffAt_prodMk_right t x))
  exact isHouLiModel_of_isQVelocityModel hT hucd hqcd hV hqv

/-- Recover `q = \mathrm{Re}\,Z` from the complex Riccati variable `Z = q + i c u`. -/
def qOfComplex (Z : ℝ → ℝ → ℂ) (t x : ℝ) : ℝ := (Z t x).re

/-- Recover `u = \mathrm{Im}\,Z / c` from the complex Riccati variable `Z = q + i c u`. -/
def uOfComplex (c : ℝ) (Z : ℝ → ℝ → ℂ) (t x : ℝ) : ℝ := (Z t x).im / c

@[simp] theorem qOfComplex_apply (Z : ℝ → ℝ → ℂ) (t x : ℝ) :
    qOfComplex Z t x = (Z t x).re := by rfl

@[simp] theorem uOfComplex_apply (c : ℝ) (Z : ℝ → ℝ → ℂ) (t x : ℝ) :
    uOfComplex c Z t x = (Z t x).im / c := by rfl

private lemma deriv_re_eq {f : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    deriv (fun y ↦ (f y).re) x = (deriv f x).re :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt).deriv

private lemma deriv_im_eq {f : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    deriv (fun y ↦ (f y).im) x = (deriv f x).im :=
  (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt).deriv

private lemma deriv2_re_eq {f : ℝ → ℂ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    deriv (fun y ↦ deriv (fun z ↦ (f z).re) y) x = (deriv (deriv f) x).re := by
  have hev : (fun y ↦ deriv (fun z ↦ (f z).re) y) =ᶠ[𝓝 x] fun y ↦ (deriv f y).re := by
    filter_upwards [hf.eventually (by simp : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))] with y hy
    exact deriv_re_eq (hy.differentiableAt (by norm_num))
  have hdf : DifferentiableAt ℝ (deriv f) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      one_ne_zero
  rw [hev.deriv_eq, deriv_re_eq hdf]

private lemma deriv2_im_eq {f : ℝ → ℂ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    deriv (fun y ↦ deriv (fun z ↦ (f z).im) y) x = (deriv (deriv f) x).im := by
  have hev : (fun y ↦ deriv (fun z ↦ (f z).im) y) =ᶠ[𝓝 x] fun y ↦ (deriv f y).im := by
    filter_upwards [hf.eventually (by simp : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))] with y hy
    exact deriv_im_eq (hy.differentiableAt (by norm_num))
  have hdf : DifferentiableAt ℝ (deriv f) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      one_ne_zero
  rw [hev.deriv_eq, deriv_im_eq hdf]

/-- **Complex Riccati recovery**: For `c ≠ 0`, any regular solution `(Z, V)` of the complex
Riccati--diffusion equation recovers a solution `(u, q, V)` of the whole-line `(u, q, V)` system
with `\sigma = c^2` via `q = \mathrm{Re}\,Z` and `u = \mathrm{Im}\,Z / c`. -/
theorem isQVelocityModel_of_isComplexRiccatiModel {c ν : ℝ} (hc : c ≠ 0) {T : Set ℝ}
    {Z : ℝ → ℝ → ℂ} {V : ℝ → ℝ → ℝ}
    (hsol : IsComplexRiccatiModel ν T Z V)
    (hZ_t : ∀ t ∈ T, ∀ x, DifferentiableAt ℝ (fun s ↦ Z s x) t)
    (hZ_x : ∀ t ∈ T, ∀ x, ContDiffAt ℝ 2 (Z t) x) :
    IsQVelocityModel (c ^ 2) ν T (uOfComplex c Z) (qOfComplex Z) V := by
  refine ⟨fun t ht x ↦ ?_, hsol.2⟩
  obtain ⟨hZEq, hVx⟩ := hsol.1 t ht x
  have hZ1 : DifferentiableAt ℝ (Z t) x := (hZ_x t ht x).differentiableAt (by norm_num)
  have hre_eq := congrArg Complex.re hZEq
  have him_eq := congrArg Complex.im hZEq
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, sq, Complex.add_im, Complex.mul_im, add_zero] at hre_eq him_eq
  have hqt : timeDeriv (qOfComplex Z) t x = (timeDeriv Z t x).re :=
    deriv_re_eq (hZ_t t ht x)
  have hqx : spaceDeriv (qOfComplex Z) t x = (spaceDeriv Z t x).re :=
    deriv_re_eq hZ1
  have hqxx : spaceDeriv2 (qOfComplex Z) t x = (spaceDeriv2 Z t x).re :=
    deriv2_re_eq (hZ_x t ht x)
  have hut : timeDeriv (uOfComplex c Z) t x = (timeDeriv Z t x).im / c := by
    have h1 : HasDerivAt (fun s ↦ (Z s x).im) (timeDeriv Z t x).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hZ_t t ht x).hasDerivAt
    exact (h1.div_const c).deriv
  have hux : spaceDeriv (uOfComplex c Z) t x = (spaceDeriv Z t x).im / c := by
    have h1 : HasDerivAt (fun y ↦ (Z t y).im) (spaceDeriv Z t x).im x :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hZ1.hasDerivAt
    exact (h1.div_const c).deriv
  have huxx : spaceDeriv2 (uOfComplex c Z) t x = (spaceDeriv2 Z t x).im / c := by
    have hfn : uOfComplex c Z = fun s y ↦ c⁻¹ • (Z s y).im := by
      ext s y; simp [uOfComplex, div_eq_inv_mul]
    rw [hfn, spaceDeriv2_const_smul, smul_eq_mul, inv_mul_eq_div]
    exact congrArg (· / c) (deriv2_im_eq (hZ_x t ht x))
  rw [isQVelocityModelAt_iff, hqt, hqx, hqxx, hut, hux, huxx, qOfComplex_apply, uOfComplex_apply]
  refine ⟨?_, ?_, hVx⟩
  · field_simp [hc]
    linarith
  · field_simp [hc]
    linarith

/-- **Full Hou--Li recovery from the complex Riccati variable**: For `c ≠ 0` and smooth solutions
`(Z, V)` of the complex Riccati--diffusion model on an open time set `T`, setting
`q = \mathrm{Re}\,Z`, `u = \mathrm{Im}\,Z / c`, `\psi = V/2`, and `\omega = -q_x` produces a
solution `(u, \psi, \omega)` of the 1D Hou--Li model with `\sigma = c^2`. -/
theorem isHouLiModel_of_isComplexRiccatiModel {c ν : ℝ} (hc : c ≠ 0) {T : Set ℝ} (hT : IsOpen T)
    {Z : ℝ → ℝ → ℂ} {V : ℝ → ℝ → ℝ}
    (hZ : ContDiffOn ℝ 3 (Function.uncurry Z) (T ×ˢ univ))
    (hV : ContDiffOn ℝ 3 (Function.uncurry V) (T ×ˢ univ))
    (hsol : IsComplexRiccatiModel ν T Z V) :
    IsHouLiModel (c ^ 2) ν T (uOfComplex c Z) (fun s y ↦ V s y / 2)
      (fun s y ↦ -spaceDeriv (qOfComplex Z) s y) := by
  have hopen : IsOpen (T ×ˢ (univ : Set ℝ)) := hT.prod isOpen_univ
  have hZ_at : ∀ t ∈ T, ∀ x, ContDiffAt ℝ 3 (Function.uncurry Z) (t, x) := fun t ht x ↦
    hZ.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ x⟩)
  have hqcd : ContDiffOn ℝ 3 (Function.uncurry (qOfComplex Z)) (T ×ˢ univ) := by
    change ContDiffOn ℝ 3 (Complex.reCLM ∘ Function.uncurry Z) (T ×ˢ univ)
    exact Complex.reCLM.contDiff.comp_contDiffOn hZ
  have hucd : ContDiffOn ℝ 2 (Function.uncurry (uOfComplex c Z)) (T ×ˢ univ) := by
    change ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ (Complex.imCLM (Function.uncurry Z p)) / c) (T ×ˢ univ)
    exact ((Complex.imCLM.contDiff.comp_contDiffOn hZ).div_const c).of_le (by norm_num)
  have hqv := isQVelocityModel_of_isComplexRiccatiModel hc hsol
    (fun t ht x ↦ by
      simpa [Function.comp_def] using
        ((hZ_at t ht x).differentiableAt (by norm_num)).comp t
          (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).differentiableAt)
    (fun t ht x ↦ ((hZ_at t ht x).of_le (m := 2) (by norm_num)).comp x
      (contDiffAt_prodMk_right t x))
  exact isHouLiModel_of_isQVelocityModel hT hucd hqcd hV hqv

end Factorization

section Witnesses

/-- Nontrivial periodic witness: spatially constant `u(t, x) = 1` with `\psi = \omega = 0`
solves the periodic model on any period `L > 0` with nonzero zero mode `C(t) = \sigma`. -/
theorem isPeriodicQModel_const_swirl_witness {σ ν L : ℝ} (hL : 0 < L) :
    IsPeriodicQModel σ ν L univ (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) ∧
      ∀ t, periodicZeroMode σ L (fun _ _ ↦ 1) (fun _ _ ↦ 0) t = σ := by
  have hC : ∀ t, periodicZeroMode σ L (fun _ _ ↦ 1) (fun _ _ ↦ 0) t = σ := fun t ↦ by
    simp [periodicZeroMode, hL.ne']
  refine ⟨fun t _ x ↦ ?_, hC⟩
  simp [timeDeriv_def, spaceDeriv_def, spaceDeriv2_def, hC t]

/-- Explicit whole-line homogeneous Riccati witness for `IsTwoChannelModel`:
spatially flat self-similar blowup `(a_+, a_-) = ((1 - t)^{-1}, 0)` solves the two-channel system
on `Iio 1 ×ˢ univ`. -/
theorem isTwoChannelModel_flat_riccati_witness (ν : ℝ) :
    IsTwoChannelModel ν (Iio 1) (fun t _ ↦ (1 - t)⁻¹) (fun _ _ ↦ 0) (fun t x ↦ (1 - t)⁻¹ * x) := by
  refine ⟨fun t ht x ↦ ?_, fun t _ ↦ by simp⟩
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht)
  have hdt : timeDeriv (fun s _ ↦ (1 - s)⁻¹) t x = (1 - t)⁻¹ ^ 2 := by
    have hd : HasDerivAt (fun s : ℝ ↦ (1 - s)⁻¹) (-(-1 : ℝ) / (1 - t) ^ 2) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).fun_inv h1t
    simpa [timeDeriv_def, inv_pow] using hd.deriv
  have hz0 : timeDeriv (fun (_ _ : ℝ) ↦ (0 : ℝ)) t x = 0 := by simp [timeDeriv_def]
  simp [spaceDeriv_def, spaceDeriv2_def, hdt, hz0]

end Witnesses

end Papers.arxiv_2604_09949

end
