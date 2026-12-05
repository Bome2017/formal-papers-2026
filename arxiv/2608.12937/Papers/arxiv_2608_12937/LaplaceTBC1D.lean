module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasur Matrasulov, Jambul Yusupov, Matthias
   Ehrhardt, "Transparent Boundary Conditions for the Heat Equation on Metric Graphs",
   arXiv:2608.12937 (v1), https://arxiv.org/abs/2608.12937v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Laplace-Domain Analysis and One-Dimensional Transparent Boundary Conditions

Formalizes the Laplace-transform derivation of the one-dimensional transparent boundary
condition (TBC) on the real line from Section 2 of Matrasulov, Yusupov, and Ehrhardt
(`arXiv:2608.12937v1`).

## Main declarations

- `laplaceTransform`: unilateral Laplace transform $\int_0^\infty f(t)e^{-st}\,dt$.
- `laplaceTransform_deriv_of_zero`: integration-by-parts identity
  $\mathcal{L}\{g'\}(s) = s\,\mathcal{L}\{g\}(s)$ when $g(0) = 0$.
- `laplaceTransform_rpow_neg_half`: explicit transform $\mathcal{L}\{t^{-1/2}\}(s) = \sqrt{\pi/s}$.
- `halfDerivConv` / `exteriorTBCFlux` / `interiorTBCFlux`: Riemann–Liouville / Caputo
  half-derivative operator and outgoing/incoming 1D transparent boundary operators.
- `laplaceTransform_exteriorTBCFlux`: Laplace-domain flux correspondence
  $\mathcal{L}\{\mathrm{exteriorTBCFlux}(\kappa, g')\}(s)
  = -(\sqrt{s}/\kappa)\,\mathcal{L}\{g\}(s)$.
- `IsExteriorLaplaceODE` / `exteriorLaplaceProfile` / `exteriorLaplaceProfile_unique`:
  exterior spatial ODE $\hat{u}'' - (s/\kappa^2)\hat{u} = 0$ on $(0, \infty)$, unique decaying
  solution $\hat{u}(x, s) = \hat{u}(0, s)e^{-(\sqrt{s}/\kappa)x}$, and boundary flux relation
  $\hat{u}'(0, s) = -(\sqrt{s}/\kappa)\hat{u}(0, s)$.

## Source correspondence

- `main.tex`, Section 2, Eqs. (`\eqref{eq:ODE}`,
  `\eqref{eq:4}`, `\eqref{eq:flux}`, `\eqref{eq:TBC}`, `\eqref{eq:classicalTBC}`, lines 224–261).
-/

@[expose] public section

namespace Papers.arxiv_2608_12937

open MeasureTheory Filter Topology

/-- Unilateral Laplace transform $\mathcal{L}\{f\}(s) = \int_0^\infty f(t) e^{-st}\,dt$. -/
noncomputable def laplaceTransform (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), f t * Real.exp (-s * t)

theorem laplaceTransform_def (f : ℝ → ℝ) (s : ℝ) :
    laplaceTransform f s = ∫ t in Set.Ioi (0 : ℝ), f t * Real.exp (-s * t) :=
  rfl

/-- Linearity of `laplaceTransform` under scalar multiplication. -/
theorem laplaceTransform_smul (c : ℝ) (f : ℝ → ℝ) (s : ℝ) :
    laplaceTransform (fun t ↦ c * f t) s = c * laplaceTransform f s := by
  simp only [laplaceTransform_def, mul_assoc, integral_const_mul]

/-- Linearity of `laplaceTransform` under addition of integrable functions. -/
theorem laplaceTransform_add {f g : ℝ → ℝ} {s : ℝ}
    (hf : IntegrableOn (fun t ↦ f t * Real.exp (-s * t)) (Set.Ioi 0))
    (hg : IntegrableOn (fun t ↦ g t * Real.exp (-s * t)) (Set.Ioi 0)) :
    laplaceTransform (fun t ↦ f t + g t) s = laplaceTransform f s + laplaceTransform g s := by
  simp only [laplaceTransform_def, add_mul]
  exact integral_add hf hg

/-- Laplace transform of a derivative: if $g$ is continuous on $[0, \infty)$ with $g(0) = 0$,
has derivative $g'(t)$ for $t > 0$, $g(t)e^{-st} \to 0$ as $t \to \infty$, and both $g(t)e^{-st}$
and $g'(t)e^{-st}$ are integrable on $(0, \infty)$, then
$\mathcal{L}\{g'\}(s) = s\,\mathcal{L}\{g\}(s)$. -/
theorem laplaceTransform_deriv_of_zero {g g' : ℝ → ℝ} {s : ℝ}
    (hcont : ContinuousWithinAt g (Set.Ici 0) 0)
    (hg0 : g 0 = 0)
    (hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g' t) t)
    (hint_g : IntegrableOn (fun t ↦ g t * Real.exp (-s * t)) (Set.Ioi 0))
    (hint_g' : IntegrableOn (fun t ↦ g' t * Real.exp (-s * t)) (Set.Ioi 0))
    (htendsto : Tendsto (fun t ↦ g t * Real.exp (-s * t)) atTop (nhds 0)) :
    laplaceTransform g' s = s * laplaceTransform g s := by
  have hcont_prod : ContinuousWithinAt (fun t ↦ g t * Real.exp (-s * t)) (Set.Ici 0) 0 :=
    hcont.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousWithinAt)
  have hderiv_prod : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun u ↦ g u * Real.exp (-s * u))
        (g' t * Real.exp (-s * t) - s * (g t * Real.exp (-s * t))) t := by
    intro t ht
    have hexp : HasDerivAt (fun u ↦ Real.exp (-s * u)) (-s * Real.exp (-s * t)) t := by
      refine (((hasDerivAt_id t).const_mul (-s)).exp).congr_deriv ?_
      simp only [id_eq]
      ring
    convert (hderiv t ht).mul hexp using 1
    ring
  have hint_diff : IntegrableOn
      (fun t ↦ g' t * Real.exp (-s * t) - s * (g t * Real.exp (-s * t))) (Set.Ioi 0) :=
    hint_g'.sub (hint_g.const_mul s)
  have hibp := integral_Ioi_of_hasDerivAt_of_tendsto hcont_prod hderiv_prod hint_diff htendsto
  rw [integral_sub hint_g' (hint_g.const_mul s), integral_const_mul] at hibp
  simp only [hg0, zero_mul, sub_zero] at hibp
  rw [laplaceTransform_def, laplaceTransform_def]
  linarith

/-- Explicit Laplace transform $\int_0^\infty t^{-1/2} e^{-st}\,dt = \sqrt{\pi / s}$
for $s > 0$. -/
theorem laplaceTransform_rpow_neg_half {s : ℝ} (hs : 0 < s) :
    laplaceTransform (fun t ↦ t ^ (-(1 / 2 : ℝ))) s = Real.sqrt (Real.pi / s) := by
  rw [laplaceTransform_def]
  have hgamma := Real.Gamma_eq_integral (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [Real.Gamma_one_half_eq] at hgamma
  have hsub : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ ((1 / 2 : ℝ) - 1)) =
      s * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(s * t)) * (s * t) ^ ((1 / 2 : ℝ) - 1) := by
    have hsmul := MeasureTheory.integral_comp_mul_left_Ioi
      (fun x ↦ Real.exp (-x) * x ^ ((1 / 2 : ℝ) - 1)) (0 : ℝ) hs
    simp only [mul_zero] at hsmul
    rw [hsmul, smul_eq_mul]
    have hs_ne : s ≠ 0 := hs.ne'
    field_simp [hs_ne]
  rw [hsub] at hgamma
  have hfactor : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(s * t)) * (s * t) ^ ((1 / 2 : ℝ) - 1)) =
      s ^ (-(1 / 2 : ℝ)) * ∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-s * t) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hpow : (s * t) ^ ((1 / 2 : ℝ) - 1) = s ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) := by
      have hexp_eq : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
      rw [hexp_eq, Real.mul_rpow hs.le ht.le]
    rw [hpow]
    ring_nf
  rw [hfactor] at hgamma
  have hpow_mul : s * s ^ (-(1 / 2 : ℝ)) = Real.sqrt s := by
    nth_rw 1 [← Real.rpow_one s]
    rw [← Real.rpow_add hs]
    have h1 : (1 : ℝ) + -(1 / 2 : ℝ) = 1 / 2 := by norm_num
    rw [h1, Real.sqrt_eq_rpow]
  have hprod : Real.sqrt Real.pi =
      Real.sqrt s * ∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-s * t) := by
    calc Real.sqrt Real.pi
        = s * (s ^ (-(1 / 2 : ℝ)) *
            ∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-s * t)) := hgamma
      _ = (s * s ^ (-(1 / 2 : ℝ))) *
            ∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-s * t) := by ring
      _ = Real.sqrt s *
            ∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-s * t) := by rw [hpow_mul]
  rw [Real.sqrt_div Real.pi_pos.le]
  have hsqrt_s_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  field_simp [hsqrt_s_ne]
  simp only [neg_mul] at hprod ⊢
  linarith [hprod]

/-- Normalized Riemann–Liouville / Caputo half-derivative convolution operator
$$\frac{1}{\sqrt{\pi}} \int_0^t \frac{g'(\tau)}{\sqrt{t - \tau}}\,d\tau.$$ -/
noncomputable def halfDerivConv (g' : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / Real.sqrt Real.pi) * ∫ τ in Set.Ioc (0 : ℝ) t, (t - τ) ^ (-(1 / 2 : ℝ)) * g' τ

theorem halfDerivConv_def (g' : ℝ → ℝ) (t : ℝ) :
    halfDerivConv g' t =
      (1 / Real.sqrt Real.pi) * ∫ τ in Set.Ioc (0 : ℝ) t, (t - τ) ^ (-(1 / 2 : ℝ)) * g' τ :=
  rfl

/-- Outgoing-domain transparent boundary flux operator at $x = 0$ for the exterior domain
$x \ge 0$ (`\eqref{eq:TBC}`):
$$-\frac{1}{\kappa\sqrt{\pi}} \int_0^t \frac{1}{\sqrt{t - \lambda}}
\frac{\partial u(0, \lambda)}{\partial \lambda}\,d\lambda.$$ -/
noncomputable def exteriorTBCFlux (κ : ℝ) (g' : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(1 / κ) * halfDerivConv g' t

theorem exteriorTBCFlux_def (κ : ℝ) (g' : ℝ → ℝ) (t : ℝ) :
    exteriorTBCFlux κ g' t =
      -(1 / (κ * Real.sqrt Real.pi)) *
        ∫ τ in Set.Ioc (0 : ℝ) t, (t - τ) ^ (-(1 / 2 : ℝ)) * g' τ := by
  rw [exteriorTBCFlux, halfDerivConv_def]
  ring

/-- Incoming-domain transparent boundary flux operator with opposite outward normal sign
(`\eqref{eq:classicalTBC}`):
$$+\frac{1}{\kappa\sqrt{\pi}} \int_0^t \frac{1}{\sqrt{t - \lambda}}
\frac{\partial u(0, \lambda)}{\partial \lambda}\,d\lambda.$$ -/
noncomputable def interiorTBCFlux (κ : ℝ) (g' : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / κ) * halfDerivConv g' t

theorem interiorTBCFlux_def (κ : ℝ) (g' : ℝ → ℝ) (t : ℝ) :
    interiorTBCFlux κ g' t =
      (1 / (κ * Real.sqrt Real.pi)) *
        ∫ τ in Set.Ioc (0 : ℝ) t, (t - τ) ^ (-(1 / 2 : ℝ)) * g' τ := by
  rw [interiorTBCFlux, halfDerivConv_def]
  ring

/-- Laplace transform of `halfDerivConv`: for $s > 0$, if the joint kernel
$(t, \tau) \mapsto \mathbf{1}_{\tau < t}(t - \tau)^{-1/2} g'(\tau) e^{-st}$ is integrable on
$(0, \infty) \times (0, \infty)$, then
$\mathcal{L}\{\mathrm{halfDerivConv}(g')\}(s) = s^{-1/2}\,\mathcal{L}\{g'\}(s)$. -/
theorem laplaceTransform_halfDerivConv {g' : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hint_joint : Integrable
      (Set.indicator {p : ℝ × ℝ | p.2 < p.1}
        (fun p ↦ (p.1 - p.2) ^ (-(1 / 2 : ℝ)) * g' p.2 * Real.exp (-s * p.1)))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ))))) :
    laplaceTransform (halfDerivConv g') s = (1 / Real.sqrt s) * laplaceTransform g' s := by
  rw [laplaceTransform_def]
  let F : ℝ → ℝ → ℝ := fun t τ ↦
    Set.indicator {p : ℝ × ℝ | p.2 < p.1}
      (fun p ↦ (p.1 - p.2) ^ (-(1 / 2 : ℝ)) * g' p.2 * Real.exp (-s * p.1)) (t, τ)
  have h1 : (∫ t in Set.Ioi (0 : ℝ), halfDerivConv g' t * Real.exp (-s * t)) =
      (1 / Real.sqrt Real.pi) *
        ∫ t in Set.Ioi (0 : ℝ), ∫ τ in Set.Ioi (0 : ℝ), F t τ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [halfDerivConv_def, integral_Ioc_eq_integral_Ioo]
    have hset : Set.Iio t ∩ Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) t := by
      ext τ
      simp [and_comm]
    have hind : (∫ τ in Set.Ioi (0 : ℝ), F t τ) =
        ∫ τ in Set.Ioo (0 : ℝ) t,
          (t - τ) ^ (-(1 / 2 : ℝ)) * g' τ * Real.exp (-s * t) := by
      have hslice : (fun τ ↦ F t τ) =
          Set.indicator (Set.Iio t)
            (fun τ ↦ (t - τ) ^ (-(1 / 2 : ℝ)) * g' τ * Real.exp (-s * t)) := by
        ext τ
        simp [F, Set.indicator]
      rw [hslice, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        hset]
    rw [hind, integral_mul_const]
    ring
  have hint_uncurry : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
    hint_joint
  rw [h1, integral_integral_swap hint_uncurry]
  have h2 : (∫ τ in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ), F t τ) =
      Real.sqrt (Real.pi / s) * laplaceTransform g' s := by
    rw [laplaceTransform_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
    have hslice : (fun t ↦ F t τ) =
        Set.indicator (Set.Ioi τ)
          (fun t ↦ (t - τ) ^ (-(1 / 2 : ℝ)) * g' τ * Real.exp (-s * t)) := by
      ext t
      simp [F, Set.indicator]
    have hinter : Set.Ioi τ ∩ Set.Ioi (0 : ℝ) = Set.Ioi τ :=
      Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hτ.out.le)
    rw [hslice, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      hinter]
    have hshift : (∫ t in Set.Ioi τ, (t - τ) ^ (-(1 / 2 : ℝ)) * g' τ * Real.exp (-s * t)) =
        ∫ u in Set.Ioi (0 : ℝ), u ^ (-(1 / 2 : ℝ)) * g' τ * Real.exp (-s * (u + τ)) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
        ← integral_add_right_eq_self _ τ]
      congr 1 with u
      by_cases hu : 0 < u
      · have hut : τ < u + τ := by linarith
        simp [Set.mem_Ioi.mpr hu, Set.mem_Ioi.mpr hut]
      · have hut : ¬ τ < u + τ := by linarith
        simp [Set.mem_Ioi, hu, hut]
    rw [hshift]
    have hpull : (∫ u in Set.Ioi (0 : ℝ), u ^ (-(1 / 2 : ℝ)) * g' τ * Real.exp (-s * (u + τ))) =
        (g' τ * Real.exp (-s * τ)) *
          ∫ u in Set.Ioi (0 : ℝ), u ^ (-(1 / 2 : ℝ)) * Real.exp (-s * u) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      have hexp : Real.exp (-s * (u + τ)) = Real.exp (-s * u) * Real.exp (-s * τ) := by
        rw [← Real.exp_add]
        ring_nf
      rw [hexp]
      ring
    rw [hpull, ← laplaceTransform_def, laplaceTransform_rpow_neg_half hs]
    ring
  rw [h2, Real.sqrt_div Real.pi_pos.le]
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi_ne]

/-- Combined Laplace-domain TBC flux identity (`\eqref{eq:flux}` ↔ `\eqref{eq:TBC}`):
when $g(0) = 0$ and $s > 0$,
$$\mathcal{L}\{\mathrm{exteriorTBCFlux}(\kappa, g')\}(s)
= -\frac{\sqrt{s}}{\kappa}\,\mathcal{L}\{g\}(s).$$ -/
theorem laplaceTransform_exteriorTBCFlux (κ : ℝ) {g g' : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hcont : ContinuousWithinAt g (Set.Ici 0) 0)
    (hg0 : g 0 = 0)
    (hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g' t) t)
    (hint_g : IntegrableOn (fun t ↦ g t * Real.exp (-s * t)) (Set.Ioi 0))
    (hint_g' : IntegrableOn (fun t ↦ g' t * Real.exp (-s * t)) (Set.Ioi 0))
    (htendsto : Tendsto (fun t ↦ g t * Real.exp (-s * t)) atTop (nhds 0))
    (hint_joint : Integrable
      (Set.indicator {p : ℝ × ℝ | p.2 < p.1}
        (fun p ↦ (p.1 - p.2) ^ (-(1 / 2 : ℝ)) * g' p.2 * Real.exp (-s * p.1)))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ))))) :
    laplaceTransform (exteriorTBCFlux κ g') s = -(Real.sqrt s / κ) * laplaceTransform g s := by
  have heq : exteriorTBCFlux κ g' = fun t ↦ -(1 / κ) * halfDerivConv g' t := rfl
  rw [heq, laplaceTransform_smul, laplaceTransform_halfDerivConv hs hint_joint,
    laplaceTransform_deriv_of_zero hcont hg0 hderiv hint_g hint_g' htendsto]
  have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs.le
  have hsqrt_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  calc -(1 / κ) * ((1 / Real.sqrt s) * (s * laplaceTransform g s))
      = -(1 / κ) * ((1 / Real.sqrt s) * ((Real.sqrt s * Real.sqrt s) * laplaceTransform g s)) := by
        rw [hsq]
    _ = -(Real.sqrt s / κ) * laplaceTransform g s := by
        field_simp [hsqrt_ne]

/-- The exterior Laplace-domain spatial ODE (`\eqref{eq:ODE}`):
$$\frac{d^2 \hat{u}}{dx^2}(x) - \frac{s}{\kappa^2}\,\hat{u}(x) = 0, \quad x > 0.$$ -/
def IsExteriorLaplaceODE (κ s : ℝ) (uHat : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 < x →
    ∃ uHat' uHat'' : ℝ,
      HasDerivAt uHat uHat' x ∧
      HasDerivAt (deriv uHat) uHat'' x ∧
      uHat'' - (s / κ ^ 2) * uHat x = 0

/-- Bounded decaying solution on the exterior half-line $x \ge 0$ (`\eqref{eq:4}`):
$$\hat{u}(x, s) = \hat{u}_0 \exp\!\left(-\frac{\sqrt{s}}{\kappa} x\right).$$ -/
noncomputable def exteriorLaplaceProfile (κ s uHat₀ x : ℝ) : ℝ :=
  uHat₀ * Real.exp (-(Real.sqrt s / κ) * x)

theorem exteriorLaplaceProfile_def (κ s uHat₀ x : ℝ) :
    exteriorLaplaceProfile κ s uHat₀ x = uHat₀ * Real.exp (-(Real.sqrt s / κ) * x) :=
  rfl

@[simp]
theorem exteriorLaplaceProfile_zero (κ s uHat₀ : ℝ) :
    exteriorLaplaceProfile κ s uHat₀ 0 = uHat₀ := by
  simp [exteriorLaplaceProfile_def]

/-- `exteriorLaplaceProfile` has derivative $-(\sqrt{s}/\kappa)\,\mathrm{exteriorLaplaceProfile}$
at every $x \in \mathbb{R}$. -/
theorem exteriorLaplaceProfile_hasDerivAt (κ s uHat₀ x : ℝ) :
    HasDerivAt (exteriorLaplaceProfile κ s uHat₀)
      (-(Real.sqrt s / κ) * exteriorLaplaceProfile κ s uHat₀ x) x := by
  unfold exteriorLaplaceProfile
  have h1 : HasDerivAt (fun z ↦ -(Real.sqrt s / κ) * z) (-(Real.sqrt s / κ)) x := by
    simpa using (hasDerivAt_id x).const_mul (-(Real.sqrt s / κ))
  refine ((h1.exp).const_mul uHat₀).congr_deriv ?_
  ring

/-- Boundary flux relation (`\eqref{eq:flux}`) at $x = 0$:
$$\frac{d\hat{u}}{dx}(0, s) = -\frac{\sqrt{s}}{\kappa}\,\hat{u}(0, s).$$ -/
theorem exteriorLaplaceProfile_deriv_zero (κ s uHat₀ : ℝ) :
    deriv (exteriorLaplaceProfile κ s uHat₀) 0 = -(Real.sqrt s / κ) * uHat₀ := by
  rw [(exteriorLaplaceProfile_hasDerivAt κ s uHat₀ 0).deriv, exteriorLaplaceProfile_zero]

/-- `exteriorLaplaceProfile` satisfies `IsExteriorLaplaceODE` on $(0, \infty)$ for all
$\kappa > 0$ and $s > 0$. -/
theorem exteriorLaplaceProfile_satisfies_ode {κ s : ℝ} (hκ : 0 < κ) (hs : 0 < s) (uHat₀ : ℝ) :
    IsExteriorLaplaceODE κ s (exteriorLaplaceProfile κ s uHat₀) := by
  intro x _
  refine ⟨-(Real.sqrt s / κ) * exteriorLaplaceProfile κ s uHat₀ x,
    (s / κ ^ 2) * exteriorLaplaceProfile κ s uHat₀ x,
    exteriorLaplaceProfile_hasDerivAt κ s uHat₀ x, ?_, by ring⟩
  have hfn : deriv (exteriorLaplaceProfile κ s uHat₀) =
      fun z ↦ -(Real.sqrt s / κ) * exteriorLaplaceProfile κ s uHat₀ z := by
    ext z
    exact (exteriorLaplaceProfile_hasDerivAt κ s uHat₀ z).deriv
  rw [hfn]
  have h2 := (exteriorLaplaceProfile_hasDerivAt κ s uHat₀ x).const_mul (-(Real.sqrt s / κ))
  refine h2.congr_deriv ?_
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  have hκ_ne : κ ≠ 0 := hκ.ne'
  calc -(Real.sqrt s / κ) * (-(Real.sqrt s / κ) * exteriorLaplaceProfile κ s uHat₀ x)
      = (Real.sqrt s ^ 2 / κ ^ 2) * exteriorLaplaceProfile κ s uHat₀ x := by
        field_simp [hκ_ne]
    _ = (s / κ ^ 2) * exteriorLaplaceProfile κ s uHat₀ x := by rw [hsq]

/-- `exteriorLaplaceProfile` decays to $0$ as $x \to +\infty$ for $\kappa > 0$ and $s > 0$. -/
theorem exteriorLaplaceProfile_tendsto_zero {κ s : ℝ} (hκ : 0 < κ) (hs : 0 < s) (uHat₀ : ℝ) :
    Tendsto (exteriorLaplaceProfile κ s uHat₀) atTop (nhds 0) := by
  have hα : 0 < Real.sqrt s / κ := div_pos (Real.sqrt_pos.mpr hs) hκ
  have hlin : Tendsto (fun x ↦ -(Real.sqrt s / κ) * x) atTop atBot :=
    Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα)
  have hexp : Tendsto (fun x ↦ Real.exp (-(Real.sqrt s / κ) * x)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have h := hexp.const_mul uHat₀
  rw [mul_zero] at h
  exact h

/-- Uniqueness of the decaying exterior solution (`\eqref{eq:4}`): any solution $\hat{u}$ of
`IsExteriorLaplaceODE κ s` on $(0, \infty)$ that is continuous at $0$ and vanishes as
$x \to +\infty$ must equal `exteriorLaplaceProfile κ s (uHat 0)` on $[0, \infty)$. -/
theorem exteriorLaplaceProfile_unique {κ s : ℝ} (hκ : 0 < κ) (hs : 0 < s)
    {uHat : ℝ → ℝ}
    (hcont : ContinuousWithinAt uHat (Set.Ici 0) 0)
    (hode : IsExteriorLaplaceODE κ s uHat)
    (hdecay : Tendsto uHat atTop (nhds 0)) :
    ∀ x : ℝ, 0 ≤ x → uHat x = exteriorLaplaceProfile κ s (uHat 0) x := by
  set α : ℝ := Real.sqrt s / κ
  have hα : 0 < α := div_pos (Real.sqrt_pos.mpr hs) hκ
  have hα_sq : α ^ 2 = s / κ ^ 2 := by
    dsimp [α]
    rw [div_pow, Real.sq_sqrt hs.le]
  set w : ℝ → ℝ := fun x ↦ uHat x - exteriorLaplaceProfile κ s (uHat 0) x
  have hw0 : w 0 = 0 := by simp [w]
  have hw_cont : ContinuousWithinAt w (Set.Ici 0) 0 :=
    hcont.sub ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
      (uHat 0)).continuousWithinAt
  have hw_decay : Tendsto w atTop (nhds 0) := by
    simpa [w] using hdecay.sub (exteriorLaplaceProfile_tendsto_zero hκ hs (uHat 0))
  have hw_ode : ∀ x : ℝ, 0 < x →
      ∃ w' w'' : ℝ,
        HasDerivAt w w' x ∧ HasDerivAt (deriv w) w'' x ∧ w'' = α ^ 2 * w x := by
    intro x hx
    obtain ⟨u', u'', hu', hu'', heq⟩ := hode x hx
    obtain ⟨p', p'', hp', hp'', hpeq⟩ :=
      exteriorLaplaceProfile_satisfies_ode hκ hs (uHat 0) x hx
    refine ⟨u' - p', u'' - p'', hu'.sub hp', ?_, ?_⟩
    · have hev : deriv w =ᶠ[nhds x]
          fun z ↦ deriv uHat z - deriv (exteriorLaplaceProfile κ s (uHat 0)) z := by
        filter_upwards [eventually_gt_nhds hx] with z hz
        obtain ⟨uz', _, huz', _, _⟩ := hode z hz
        obtain ⟨pz', _, hpz', _, _⟩ :=
          exteriorLaplaceProfile_satisfies_ode hκ hs (uHat 0) z hz
        have hsub : HasDerivAt w (uz' - pz') z := huz'.sub hpz'
        rw [hsub.deriv, huz'.deriv, hpz'.deriv]
      exact (hu''.sub hp'').congr_of_eventuallyEq hev
    · rw [hα_sq]
      dsimp [w]
      linarith
  set f₁ : ℝ → ℝ := fun x ↦ Real.exp (-α * x) * (deriv w x + α * w x)
  have hf₁_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f₁ 0 x := by
    intro x hx
    obtain ⟨w', w'', hw', hw'', hweq⟩ := hw_ode x hx
    have hexp : HasDerivAt (fun z ↦ Real.exp (-α * z)) (-α * Real.exp (-α * x)) x := by
      refine (((hasDerivAt_id x).const_mul (-α)).exp).congr_deriv ?_
      simp only [id_eq]
      ring
    have hsum : HasDerivAt (fun z ↦ deriv w z + α * w z) (w'' + α * w') x :=
      hw''.add (hw'.const_mul α)
    refine (hexp.mul hsum).congr_deriv ?_
    rw [hw'.deriv, hweq]
    ring
  have hf₁_const : ∀ x ∈ Set.Ioi (0 : ℝ), f₁ x = f₁ 1 := by
    intro x hx
    exact (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun z hz ↦ (hf₁_deriv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ by
        rw [fderivWithin_of_isOpen isOpen_Ioi hz, (hf₁_deriv z hz).hasFDerivAt.fderiv]
        simp)
      hx (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
  set c₁ : ℝ := f₁ 1
  set f₂ : ℝ → ℝ := fun x ↦ Real.exp (α * x) * w x - (c₁ / (2 * α)) * Real.exp (2 * α * x)
  have hf₂_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f₂ 0 x := by
    intro x hx
    obtain ⟨w', _, hw', _, _⟩ := hw_ode x hx
    have hexp1 : HasDerivAt (fun z ↦ Real.exp (α * z)) (α * Real.exp (α * x)) x := by
      refine (((hasDerivAt_id x).const_mul α).exp).congr_deriv ?_
      simp only [id_eq]
      ring
    have hexp2 : HasDerivAt (fun z ↦ Real.exp (2 * α * z)) (2 * α * Real.exp (2 * α * x)) x := by
      refine (((hasDerivAt_id x).const_mul (2 * α)).exp).congr_deriv ?_
      simp only [id_eq]
      ring
    have h1 := hexp1.mul hw'
    have h2 := hexp2.const_mul (c₁ / (2 * α))
    have hlin : deriv w x + α * w x = c₁ * Real.exp (α * x) := by
      have hc := hf₁_const x hx
      change Real.exp (-α * x) * (deriv w x + α * w x) = c₁ at hc
      have hmul := congrArg (fun r ↦ Real.exp (α * x) * r) hc
      rw [← mul_assoc, ← Real.exp_add] at hmul
      have h0 : α * x + -α * x = 0 := by ring
      rw [h0, Real.exp_zero, one_mul] at hmul
      linarith
    rw [hw'.deriv] at hlin
    refine (h1.sub h2).congr_deriv ?_
    have hα_ne : α ≠ 0 := hα.ne'
    have hexp_sq : Real.exp (2 * α * x) = Real.exp (α * x) * Real.exp (α * x) := by
      rw [← Real.exp_add]
      ring_nf
    calc α * Real.exp (α * x) * w x + Real.exp (α * x) * w' -
          c₁ / (2 * α) * (2 * α * Real.exp (2 * α * x))
        = Real.exp (α * x) * (w' + α * w x) - c₁ * Real.exp (2 * α * x) := by
          field_simp [hα_ne]
          ring
      _ = Real.exp (α * x) * (c₁ * Real.exp (α * x)) -
            c₁ * (Real.exp (α * x) * Real.exp (α * x)) := by
          rw [hlin, hexp_sq]
      _ = 0 := by ring
  have hf₂_const : ∀ x ∈ Set.Ioi (0 : ℝ), f₂ x = f₂ 1 := by
    intro x hx
    exact (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun z hz ↦ (hf₂_deriv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ by
        rw [fderivWithin_of_isOpen isOpen_Ioi hz, (hf₂_deriv z hz).hasFDerivAt.fderiv]
        simp)
      hx (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
  set c₂ : ℝ := f₂ 1
  have hw_formula : ∀ x : ℝ, 0 < x →
      w x = (c₁ / (2 * α)) * Real.exp (α * x) + c₂ * Real.exp (-α * x) := by
    intro x hx
    have hc := hf₂_const x hx
    change Real.exp (α * x) * w x - c₁ / (2 * α) * Real.exp (2 * α * x) = c₂ at hc
    have hmul := congrArg (fun r ↦ Real.exp (-α * x) * r) hc
    rw [mul_sub, ← mul_assoc, ← Real.exp_add,
      show -α * x + α * x = 0 by ring, Real.exp_zero, one_mul] at hmul
    have hexp_comb : Real.exp (-α * x) * (c₁ / (2 * α) * Real.exp (2 * α * x)) =
        (c₁ / (2 * α)) * Real.exp (α * x) := by
      calc Real.exp (-α * x) * (c₁ / (2 * α) * Real.exp (2 * α * x))
          = (c₁ / (2 * α)) * (Real.exp (-α * x) * Real.exp (2 * α * x)) := by ring
        _ = (c₁ / (2 * α)) * Real.exp (-α * x + 2 * α * x) := by rw [← Real.exp_add]
        _ = (c₁ / (2 * α)) * Real.exp (α * x) := by ring_nf
    rw [hexp_comb] at hmul
    linarith
  have hc₁ : c₁ = 0 := by
    by_contra hc₁_ne
    have hdecay_term : Tendsto (fun x ↦ c₂ * Real.exp (-α * x)) atTop (nhds 0) := by
      have hlin : Tendsto (fun x ↦ -α * x) atTop atBot :=
        Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα)
      simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul c₂
    have hgrowth : Tendsto (fun x ↦ (c₁ / (2 * α)) * Real.exp (α * x)) atTop (nhds 0) := by
      have hdiff : Tendsto (fun x ↦ w x - c₂ * Real.exp (-α * x)) atTop (nhds (0 - 0)) :=
        hw_decay.sub hdecay_term
      rw [sub_zero] at hdiff
      refine hdiff.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [hw_formula x hx]
      ring
    have hexp_top : Tendsto (fun x ↦ Real.exp (α * x)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (Filter.tendsto_id.const_mul_atTop hα)
    have hscale : Tendsto (fun x ↦ ((2 * α) / c₁) * ((c₁ / (2 * α)) * Real.exp (α * x)))
        atTop (nhds 0) := by
      simpa using hgrowth.const_mul ((2 * α) / c₁)
    have hscale_eq : (fun x ↦ ((2 * α) / c₁) * ((c₁ / (2 * α)) * Real.exp (α * x))) =
        fun x ↦ Real.exp (α * x) := by
      ext x
      have hα_ne : α ≠ 0 := hα.ne'
      field_simp [hα_ne, hc₁_ne]
    rw [hscale_eq] at hscale
    exact not_tendsto_nhds_of_tendsto_atTop hexp_top 0 hscale
  have hc₂ : c₂ = 0 := by
    have hlim_rhs : Tendsto (fun x ↦ c₂ * Real.exp (-α * x)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds c₂) := by
      have hcont_rhs : Continuous (fun x ↦ c₂ * Real.exp (-α * x)) :=
        continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      have h0 : c₂ * Real.exp (-α * (0 : ℝ)) = c₂ := by simp
      have ht := (hcont_rhs.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rwa [h0] at ht
    have hlim_w : Tendsto w (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have ht := hw_cont.tendsto.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
      rwa [hw0] at ht
    have hlim_eq : Tendsto (fun x ↦ c₂ * Real.exp (-α * x)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds 0) := by
      refine hlim_w.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [hw_formula x hx, hc₁]
      ring
    exact tendsto_nhds_unique hlim_rhs hlim_eq
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · have hwx : w x = 0 := by
      rw [hw_formula x hx_pos, hc₁, hc₂]
      ring
    dsimp [w] at hwx
    linarith

end Papers.arxiv_2608_12937
